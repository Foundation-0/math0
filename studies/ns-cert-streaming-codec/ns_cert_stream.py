#!/usr/bin/env python3
"""Virtual concatenated range-tar reader for the Buckmaster–Alpöge certificate.

The public dataset ``tristanbuckmaster/navier-stokes-certificate`` stores one
POSIX tar stream, ``alpha1.tar``, cut into seven parts
(``alpha1.tar.part00`` .. ``alpha1.tar.part06``). This module seeks and reads
that stream with HTTP Range requests. Tar headers are parsed in 512-byte
blocks and file payloads are skipped unless a caller extracts one member.

The client is stdlib ``http.client`` (HTTP/1.1). Hugging Face answers with
``206 Partial Content`` and ``Accept-Ranges: bytes``. A full HTTP/2 stack is
not in the stdlib; the byte-range contract is what the reader depends on.

No network is used unless a caller builds an ``HttpRangeBackend`` or runs the
``probe`` / ``build_index`` / ``extract`` subcommands without local parts.
``python3 ns_cert_stream.py`` with no arguments runs an offline self-test.

Part sizes below are the sizes published on the dataset card (and confirmed
by ``Content-Range`` / ``X-Linked-Size`` on a live range response).
"""

from __future__ import annotations

import argparse
import ast
import gzip
import hashlib
import http.client
import io
import json
import os
import socket
import ssl
import struct
import sys
import tarfile
import tempfile
import threading
import time
import urllib.parse
import zipfile
from concurrent.futures import ThreadPoolExecutor
from typing import Callable, Optional

BLOCK = 512

PART_NAMES = tuple("alpha1.tar.part%02d" % i for i in range(7))

# Dataset card: part00..part05 are 195_000_000_000 bytes, part06 is the tail.
PART_SIZES = (
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    192_896_250_880,
)

DATASET_REPO = (
    "https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate"
)

# Hard cap used by the live probe. Callers can pass a smaller budget.
DEFAULT_PROBE_BUDGET = 60_000_000
# Leave room for sample payloads while a header walk is in progress.
DEFAULT_SAMPLE_RESERVE = 26_000_000

INDEX_FIELDS = (
    "name",
    "global_offset",
    "data_offset",
    "size",
    "part_start",
    "part_offset",
    "typeflag",
    "mtime",
)

_SPECIAL = frozenset((b"x", b"g", b"L", b"K"))
_MAX_SPECIAL_PAYLOAD = 1 << 20
_USER_AGENT = "ns-cert-stream/1.0"


def require(condition: bool, message: str) -> None:
    """Raise RuntimeError when a condition fails. Survives ``python -O``."""
    if not condition:
        raise RuntimeError(message)


class ByteBudget:
    """Strict counter of bytes received from the network.

    ``ensure`` refuses a request that would pass the cap before it is sent.
    ``commit`` records bytes that actually arrived, including a short read
    that is about to be retried. The ledger file is optional.
    """

    def __init__(self, cap: int, used: int = 0, ledger_path: Optional[str] = None) -> None:
        if cap < 0 or used < 0:
            raise ValueError("budget cap and used must be non-negative")
        if used > cap:
            raise RuntimeError("budget already exceeded: used=%d cap=%d" % (used, cap))
        self.cap = int(cap)
        self.used = int(used)
        self.ledger_path = ledger_path
        self._lock = threading.RLock()
        self._dirty = 0
        if ledger_path:
            self._save()

    def ensure(self, nbytes: int) -> None:
        if nbytes < 0:
            raise ValueError("negative budget request")
        with self._lock:
            if self.used + nbytes > self.cap:
                raise RuntimeError(
                    "HF byte budget would be exceeded: used=%d request=%d cap=%d"
                    % (self.used, nbytes, self.cap)
                )

    def try_reserve(self, nbytes: int) -> None:
        """Atomically refuse or charge ``nbytes`` before a request is sent."""
        if nbytes < 0:
            raise ValueError("negative budget request")
        with self._lock:
            if self.used + nbytes > self.cap:
                raise RuntimeError(
                    "HF byte budget would be exceeded: used=%d request=%d cap=%d"
                    % (self.used, nbytes, self.cap)
                )
            self.used += nbytes
            self._dirty += nbytes
            self._maybe_save()

    def release(self, nbytes: int) -> None:
        """Give back a reservation after a failed or short read."""
        if nbytes < 0:
            raise ValueError("negative budget release")
        if nbytes == 0:
            return
        with self._lock:
            if nbytes > self.used:
                raise RuntimeError(
                    "budget release %d exceeds used %d" % (nbytes, self.used)
                )
            self.used -= nbytes
            self._dirty -= nbytes

    def commit(self, nbytes: int) -> None:
        if nbytes < 0:
            raise ValueError("negative budget commit")
        if nbytes == 0:
            return
        with self._lock:
            self.used += nbytes
            self._dirty += nbytes
            self._maybe_save()
            if self.used > self.cap:
                raise RuntimeError(
                    "HF byte budget exceeded: used=%d cap=%d" % (self.used, self.cap)
                )

    def flush(self) -> None:
        with self._lock:
            if self.ledger_path:
                self._save()
                self._dirty = 0

    def _maybe_save(self) -> None:
        if self.ledger_path and self._dirty >= 65536:
            self._save()
            self._dirty = 0

    def _save(self) -> None:
        path = self.ledger_path
        if not path:
            return
        parent = os.path.dirname(path)
        if parent:
            os.makedirs(parent, exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as handle:
            json.dump({"used": self.used, "cap": self.cap}, handle)
            handle.write("\n")
        os.replace(tmp, path)

    @staticmethod
    def load(path: str, cap: int) -> "ByteBudget":
        if not os.path.exists(path):
            return ByteBudget(cap=cap, used=0, ledger_path=path)
        with open(path, "r", encoding="utf-8") as handle:
            raw = json.load(handle)
        used = int(raw["used"])
        return ByteBudget(cap=cap, used=used, ledger_path=path)


def archive_size(part_sizes: tuple[int, ...] = PART_SIZES) -> int:
    return sum(part_sizes)


def locate(offset: int, part_sizes: tuple[int, ...] = PART_SIZES) -> tuple[int, int]:
    """Map a global offset to ``(part_index, offset_within_part)``.

    An offset equal to the archive length is the EOF position and is reported
    as the last byte of the last part (the following read returns no bytes).
    """
    if offset < 0:
        raise ValueError("negative global offset %d" % offset)
    total = 0
    last = len(part_sizes) - 1
    for index, size in enumerate(part_sizes):
        if size < 0:
            raise ValueError("negative part size")
        next_total = total + size
        if offset < next_total:
            return index, offset - total
        if offset == next_total and index == last:
            return index, size
        total = next_total
    raise ValueError("offset %d is past the archive end %d" % (offset, total))


def parse_tar_number(field: bytes) -> int:
    """Parse a tar numeric field (POSIX octal, or GNU base-256)."""
    if not field:
        raise ValueError("empty tar numeric field")
    marker = field[0]
    if marker in (0x80, 0xFF):
        rest = field[1:]
        value = int.from_bytes(rest, "big", signed=False)
        if marker == 0xFF:
            value -= 1 << (8 * len(rest))
        return value
    text = field.split(b"\x00", 1)[0].strip(b" ")
    if text == b"":
        return 0
    for byte in text:
        if byte < 48 or byte > 55:
            raise ValueError("bad tar octal field %r" % (field,))
    return int(text, 8)


def tar_checksum(block: bytes) -> int:
    if len(block) != BLOCK:
        raise ValueError("tar header must be 512 bytes, got %d" % len(block))
    total = 0
    for index, byte in enumerate(block):
        if 148 <= index < 156:
            total += 32
        else:
            total += byte
    return total


def _decode_name(raw: bytes) -> str:
    text = raw.split(b"\x00", 1)[0]
    try:
        return text.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise RuntimeError("tar name is not utf-8: %r" % (text,)) from exc


def parse_header_name(block: bytes) -> str:
    name = _decode_name(block[0:100])
    magic = block[257:263]
    if magic in (b"ustar\x00", b"ustar "):
        prefix = _decode_name(block[345:500])
        if prefix:
            name = prefix + "/" + name
    return name


def header_checksum_ok(block: bytes) -> bool:
    if len(block) != BLOCK:
        return False
    try:
        stored = parse_tar_number(block[148:156])
    except ValueError:
        return False
    return stored == tar_checksum(block)


def parse_pax(payload: bytes) -> dict[str, str]:
    """Parse a PAX extended-header body (``LEN KEY=VALUE\\n`` records)."""
    records: dict[str, str] = {}
    cursor = 0
    limit = len(payload)
    while cursor < limit:
        if payload[cursor] in (0, 10):
            cursor += 1
            continue
        space = payload.find(b" ", cursor)
        if space < 0:
            raise RuntimeError("pax record has no length at offset %d" % cursor)
        length_text = payload[cursor:space]
        if not length_text.isdigit():
            raise RuntimeError("pax length is not decimal: %r" % (length_text,))
        length = int(length_text)
        if length < 3 or cursor + length > limit:
            raise RuntimeError(
                "pax record length %d does not fit at offset %d" % (length, cursor)
            )
        record = payload[cursor : cursor + length]
        body = record[space - cursor + 1 :]
        if body.endswith(b"\n"):
            body = body[:-1]
        key, sep, value = body.partition(b"=")
        if sep != b"=" or not key:
            raise RuntimeError("pax record is missing key=value")
        try:
            records[key.decode("utf-8")] = value.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise RuntimeError("pax record is not utf-8") from exc
        cursor += length
    return records


def _pad_size(size: int) -> int:
    if size < 0:
        raise ValueError("negative member size")
    return ((size + BLOCK - 1) // BLOCK) * BLOCK


def _as_mtime(value: str) -> int | float:
    number = float(value)
    if number.is_integer():
        return int(number)
    return number


class VirtualSplitStream:
    """Random-access view of a tar split across ordered parts.

    ``backend.read(part, offset, length)`` must return exactly ``length``
    bytes or raise. Seeks never download skipped bytes.
    """

    def __init__(self, backend, part_sizes: tuple[int, ...] = PART_SIZES) -> None:
        if not part_sizes:
            raise ValueError("part_sizes is empty")
        self.backend = backend
        self.part_sizes = tuple(int(n) for n in part_sizes)
        self.length = archive_size(self.part_sizes)
        self.pos = 0

    def tell(self) -> int:
        return self.pos

    def seek(self, offset: int, whence: int = 0) -> int:
        if whence == 0:
            target = offset
        elif whence == 1:
            target = self.pos + offset
        elif whence == 2:
            target = self.length + offset
        else:
            raise ValueError("unsupported seek whence %d" % whence)
        if target < 0 or target > self.length:
            raise ValueError("seek target %d outside 0..%d" % (target, self.length))
        self.pos = target
        return self.pos

    def read(self, n: int = -1) -> bytes:
        if n is None or n < 0:
            n = self.length - self.pos
        if n == 0 or self.pos >= self.length:
            return b""
        remaining = min(n, self.length - self.pos)
        chunks: list[bytes] = []
        while remaining > 0:
            part, local = locate(self.pos, self.part_sizes)
            room = self.part_sizes[part] - local
            if room <= 0:
                raise RuntimeError(
                    "locate produced an empty span at global offset %d" % self.pos
                )
            take = remaining if remaining < room else room
            data = self.backend.read(part, local, take)
            if len(data) != take:
                raise RuntimeError(
                    "short read on part %d at %d: wanted %d got %d"
                    % (part, local, take, len(data))
                )
            chunks.append(data)
            self.pos += take
            remaining -= take
        return b"".join(chunks)

    def close(self) -> None:
        closer = getattr(self.backend, "close", None)
        if closer is not None:
            closer()

    def __enter__(self) -> "VirtualSplitStream":
        return self

    def __exit__(self, exc_type, exc, tb) -> bool:
        self.close()
        return False


class LocalFileBackend:
    """Read split parts from local files. Does not charge a network budget."""

    def __init__(self, paths: list[str], part_sizes: tuple[int, ...]) -> None:
        if len(paths) != len(part_sizes):
            raise ValueError("local part count does not match part_sizes")
        self.paths = list(paths)
        self.part_sizes = tuple(part_sizes)
        self.bytes_read = 0

    def read(self, part: int, offset: int, length: int) -> bytes:
        if part < 0 or part >= len(self.paths):
            raise ValueError("part index %d out of range" % part)
        if offset < 0 or length < 0 or offset + length > self.part_sizes[part]:
            raise ValueError(
                "local read outside part %d: offset=%d length=%d size=%d"
                % (part, offset, length, self.part_sizes[part])
            )
        with open(self.paths[part], "rb") as handle:
            handle.seek(offset)
            data = handle.read(length)
        if len(data) != length:
            raise RuntimeError(
                "local part %d short read at %d" % (part, offset)
            )
        self.bytes_read += len(data)
        return data

    def close(self) -> None:
        return None


def _public_url(url: str) -> str:
    parsed = urllib.parse.urlsplit(url)
    return "%s://%s%s" % (parsed.scheme, parsed.netloc, parsed.path)


def _parse_content_range(value: str) -> tuple[int, int, Optional[int]]:
    if not value.startswith("bytes "):
        raise RuntimeError("Content-Range is not a byte range: %r" % (value,))
    span, _, total_text = value[6:].partition("/")
    start_text, dash, end_text = span.partition("-")
    if dash != "-" or not start_text.isdigit() or not end_text.isdigit():
        raise RuntimeError("malformed Content-Range span %r" % (value,))
    total = None if total_text == "*" else int(total_text)
    if total_text != "*" and (not total_text.isdigit()):
        raise RuntimeError("malformed Content-Range total %r" % (value,))
    return int(start_text), int(end_text), total


class HttpRangeBackend:
    """HTTP Range backend with one cached redirect and one keep-alive per part.

    The Hugging Face resolve URL is followed once per part. Later reads go
    straight at the CDN URL. A ``200`` that ignored ``Range`` is refused
    before the body is read, so a full part cannot be pulled by accident.
    """

    def __init__(
        self,
        budget: ByteBudget,
        part_names: tuple[str, ...] = PART_NAMES,
        part_sizes: tuple[int, ...] = PART_SIZES,
        repo_url: str = DATASET_REPO,
        timeout: float = 60.0,
        max_retries: int = 5,
        user_agent: str = _USER_AGENT,
        opener=None,
    ) -> None:
        if len(part_names) != len(part_sizes):
            raise ValueError("part_names and part_sizes differ in length")
        self.budget = budget
        self.part_names = tuple(part_names)
        self.part_sizes = tuple(part_sizes)
        self.repo_url = repo_url.rstrip("/")
        self.timeout = timeout
        self.max_retries = max_retries
        self.user_agent = user_agent
        self._opener = opener if opener is not None else _open_connection
        self._cdn: dict[int, str] = {}
        self._conn: dict[int, http.client.HTTPConnection] = {}
        self.resolves = 0

    def close(self) -> None:
        for conn in self._conn.values():
            try:
                conn.close()
            except OSError:
                pass
        self._conn.clear()
        flusher = getattr(self.budget, "flush", None)
        if flusher is not None:
            flusher()

    def read(self, part: int, offset: int, length: int) -> bytes:
        if part < 0 or part >= len(self.part_names):
            raise ValueError("part index %d out of range" % part)
        if offset < 0 or length < 0 or offset + length > self.part_sizes[part]:
            raise ValueError(
                "range outside part %d: offset=%d length=%d size=%d"
                % (part, offset, length, self.part_sizes[part])
            )
        if length == 0:
            return b""
        re_resolved = 0
        last_error: Optional[BaseException] = None
        for attempt in range(self.max_retries):
            self.budget.try_reserve(length)
            try:
                return self._read_once(part, offset, length)
            except _Retryable as exc:
                last_error = exc
                kept = exc.kept if exc.kept is not None else 0
                if kept > length:
                    kept = length
                self.budget.release(length - kept)
                self._drop(part)
                if exc.drop_cdn and re_resolved < 2:
                    self._cdn.pop(part, None)
                    re_resolved += 1
                delay = min(8.0, 0.25 * (2 ** attempt))
                if exc.retry_after is not None:
                    delay = exc.retry_after
                time.sleep(delay)
            except RuntimeError:
                self.budget.release(length)
                self._drop(part)
                raise
        raise RuntimeError(
            "range read failed after %d attempts on part %d offset %d length %d: %s"
            % (self.max_retries, part, offset, length, last_error)
        )

    def _read_once(self, part: int, offset: int, length: int) -> bytes:
        url = self._cdn.get(part)
        if url is None:
            url = self._resolve(part)
        parsed = urllib.parse.urlsplit(url)
        path = parsed.path
        if parsed.query:
            path = path + "?" + parsed.query
        conn = self._connection(part, parsed)
        end = offset + length - 1
        try:
            conn.request(
                "GET",
                path,
                headers={
                    "Range": "bytes=%d-%d" % (offset, end),
                    "User-Agent": self.user_agent,
                    "Accept": "*/*",
                    "Connection": "keep-alive",
                },
            )
            response = conn.getresponse()
        except (http.client.HTTPException, TimeoutError, OSError, socket.timeout) as exc:
            raise _Retryable(str(exc)) from exc
        status = response.status
        if status == 206:
            return self._take_partial(part, response, offset, end)
        if status in (301, 302, 303, 307, 308):
            self._drain(part, response)
            self._cdn.pop(part, None)
            self._drop(part)
            raise _Retryable("redirect cache missed", drop_cdn=True)
        if status in (400, 401, 403):
            self._drain(part, response)
            raise _Retryable("auth expired or rejected", drop_cdn=True)
        if status in (429, 500, 502, 503, 504):
            retry_after = _retry_after(response.headers.get("Retry-After"))
            self._drain(part, response)
            raise _Retryable("status %d" % status, retry_after=retry_after)
        if status == 200:
            # The server ignored Range. Do not read the body: it may be the
            # entire multi-gigabyte part.
            self._drop(part)
            try:
                response.close()
            except OSError:
                pass
            raise RuntimeError(
                "server returned 200 for a Range request on part %d; refusing the body"
                % part
            )
        self._drain(part, response)
        raise RuntimeError("unexpected HTTP status %d on part %d" % (status, part))

    def _take_partial(self, part, response, offset: int, end: int) -> bytes:
        content_range = response.headers.get("Content-Range")
        if not content_range:
            self._drain(part, response)
            raise RuntimeError("206 response is missing Content-Range")
        try:
            start, got_end, total = _parse_content_range(content_range)
        except RuntimeError:
            self._drain(part, response)
            raise
        if start != offset or got_end != end:
            self._drain(part, response)
            raise RuntimeError(
                "Content-Range %s does not match requested %d-%d" % (content_range, offset, end)
            )
        if total is not None and total != self.part_sizes[part]:
            self._drain(part, response)
            raise RuntimeError(
                "part %d size changed: header announced %d, Content-Range says %d"
                % (part, self.part_sizes[part], total)
            )
        expected = end - offset + 1
        try:
            data = response.read(expected)
        except http.client.IncompleteRead as exc:
            raise _Retryable(
                "incomplete read (%d bytes)" % len(exc.partial),
                kept=len(exc.partial),
            ) from exc
        except (http.client.HTTPException, TimeoutError, OSError, socket.timeout) as exc:
            raise _Retryable(str(exc)) from exc
        if len(data) != expected:
            raise _Retryable(
                "short body %d != %d" % (len(data), expected),
                kept=len(data),
            )
        if response.headers.get("Connection", "").lower() == "close":
            self._drop(part)
        return data

    def _drain(self, part: int, response) -> None:
        """Read a small error body so the budget sees it, then drop the socket.

        Anything larger than 8 KiB is closed unread. A range error must not
        be allowed to pull the rest of a part.
        """
        try:
            length = response.length
            if length is None or length > 8192:
                self._drop(part)
                try:
                    response.close()
                except OSError:
                    pass
                return
            body = response.read(length)
        except (http.client.HTTPException, TimeoutError, OSError, socket.timeout):
            self._drop(part)
            return
        if body:
            self.budget.commit(len(body))

    def _resolve(self, part: int) -> str:
        url = "%s/resolve/main/%s" % (self.repo_url, self.part_names[part])
        for _hop in range(6):
            parsed = urllib.parse.urlsplit(url)
            path = parsed.path + (("?" + parsed.query) if parsed.query else "")
            conn = self._opener(parsed, self.timeout)
            try:
                conn.request(
                    "GET",
                    path,
                    headers={
                        "Range": "bytes=0-0",
                        "User-Agent": self.user_agent,
                        "Accept": "*/*",
                        "Connection": "close",
                    },
                )
                response = conn.getresponse()
                status = response.status
                location = response.headers.get("Location")
                claimed = response.length
                if claimed is not None and claimed > 8192:
                    raise RuntimeError(
                        "resolve response for part %d is %d bytes; refusing" % (part, claimed)
                    )
                body = response.read(claimed if claimed is not None else 8192)
            except (http.client.HTTPException, TimeoutError, OSError, socket.timeout) as exc:
                raise _Retryable("resolve failed: %s" % exc) from exc
            finally:
                try:
                    conn.close()
                except OSError:
                    pass
            if body:
                self.budget.commit(len(body))
            self.resolves += 1
            if status in (301, 302, 303, 307, 308):
                if not location:
                    raise RuntimeError("redirect from %s has no Location" % _public_url(url))
                url = urllib.parse.urljoin(url, location)
                continue
            if status == 206:
                self._cdn[part] = url
                return url
            raise RuntimeError(
                "resolve of part %d returned HTTP %d from %s" % (part, status, _public_url(url))
            )
        raise RuntimeError("too many redirects resolving part %d" % part)

    def _connection(self, part: int, parsed) -> http.client.HTTPConnection:
        existing = self._conn.get(part)
        if existing is not None:
            return existing
        conn = self._opener(parsed, self.timeout)
        self._conn[part] = conn
        return conn

    def _drop(self, part: int) -> None:
        conn = self._conn.pop(part, None)
        if conn is not None:
            try:
                conn.close()
            except OSError:
                pass


class _Retryable(RuntimeError):
    def __init__(
        self,
        message: str,
        drop_cdn: bool = False,
        retry_after: Optional[float] = None,
        kept: int = 0,
    ) -> None:
        super().__init__(message)
        self.drop_cdn = drop_cdn
        self.retry_after = retry_after
        self.kept = kept


def _retry_after(value: Optional[str]) -> Optional[float]:
    if value is None:
        return None
    try:
        seconds = float(value)
    except ValueError:
        return None
    if seconds < 0:
        return None
    if seconds > 30:
        return 30.0
    return seconds


def _open_connection(parsed, timeout: float):
    port = parsed.port
    if parsed.scheme == "https":
        context = ssl.create_default_context()
        conn = http.client.HTTPSConnection(
            parsed.hostname,
            port if port is not None else 443,
            timeout=timeout,
            context=context,
        )
    elif parsed.scheme == "http":
        conn = http.client.HTTPConnection(
            parsed.hostname,
            port if port is not None else 80,
            timeout=timeout,
        )
    else:
        raise ValueError("unsupported URL scheme %s" % parsed.scheme)
    return conn


def _member_from_header(
    block: bytes,
    header_offset: int,
    part_sizes: tuple[int, ...],
    pax: dict[str, str],
    gnu_name: Optional[str],
) -> dict:
    if not header_checksum_ok(block):
        raise RuntimeError("tar header checksum failed at offset %d" % header_offset)
    name = parse_header_name(block)
    if gnu_name:
        name = gnu_name
    if "path" in pax:
        name = pax["path"]
    header_size = parse_tar_number(block[124:136])
    size = header_size
    if "size" in pax:
        size = int(pax["size"])
        if size < 0:
            raise RuntimeError("negative pax size at offset %d" % header_offset)
    typeflag = block[156:157]
    if typeflag in (b"\x00", b""):
        typeflag = b"0"
    mtime = parse_tar_number(block[136:148])
    if "mtime" in pax:
        mtime = _as_mtime(pax["mtime"])
    data_offset = header_offset + BLOCK
    part_start, part_offset = locate(header_offset, part_sizes)
    try:
        flag = typeflag.decode("ascii")
    except UnicodeDecodeError as exc:
        raise RuntimeError("typeflag is not ascii at offset %d" % header_offset) from exc
    return {
        "name": name,
        "global_offset": header_offset,
        "data_offset": data_offset,
        "size": size,
        "header_size_field": header_size,
        "part_start": part_start,
        "part_offset": part_offset,
        "typeflag": flag,
        "mtime": mtime,
    }


def walk_tar_headers(
    stream: VirtualSplitStream,
    start_offset: int = 0,
    max_entries: Optional[int] = None,
    on_entry: Optional[Callable[[dict], None]] = None,
    should_stop: Optional[Callable[[], bool]] = None,
    global_pax: Optional[dict[str, str]] = None,
) -> list[dict]:
    """Read tar headers from ``start_offset`` and skip ordinary payloads.

    PAX (``x``/``g``) and GNU long-name (``L``) bodies are small and are
    downloaded, because the following member's name or size depends on them.
    Regular file bytes are not downloaded. Returns the real members only.
    """
    if start_offset < 0:
        raise ValueError("start_offset must be non-negative")
    stream.seek(start_offset)
    entries: list[dict] = []
    pending_pax: dict[str, str] = {}
    pending_name: Optional[str] = None
    shared = dict(global_pax or {})
    while True:
        if max_entries is not None and len(entries) >= max_entries:
            break
        if should_stop is not None and should_stop():
            break
        header_offset = stream.tell()
        if header_offset >= stream.length:
            break
        if stream.length - header_offset < BLOCK:
            break
        block = stream.read(BLOCK)
        if len(block) != BLOCK:
            raise RuntimeError("short tar header at offset %d" % header_offset)
        if block == b"\x00" * BLOCK:
            break
        if not header_checksum_ok(block):
            raise RuntimeError("tar header checksum failed at offset %d" % header_offset)
        typeflag = block[156:157]
        header_size = parse_tar_number(block[124:136])
        if typeflag in _SPECIAL:
            if header_size > _MAX_SPECIAL_PAYLOAD:
                raise RuntimeError(
                    "special tar header at %d has payload %d above the %d cap"
                    % (header_offset, header_size, _MAX_SPECIAL_PAYLOAD)
                )
            payload = stream.read(header_size) if header_size else b""
            if len(payload) != header_size:
                raise RuntimeError("short special payload at offset %d" % header_offset)
            pad = _pad_size(header_size)
            stream.seek(header_offset + BLOCK + pad)
            if typeflag in (b"x", b"g"):
                parsed = parse_pax(payload)
                if typeflag == b"g":
                    shared.update(parsed)
                else:
                    pending_pax.update(parsed)
            elif typeflag == b"L":
                pending_name = _decode_name(payload)
            continue
        merged = dict(shared)
        merged.update(pending_pax)
        entry = _member_from_header(
            block, header_offset, stream.part_sizes, merged, pending_name
        )
        pending_pax = {}
        pending_name = None
        entries.append(entry)
        next_offset = entry["data_offset"] + _pad_size(entry["size"])
        if on_entry is not None:
            on_entry(entry)
        stream.seek(next_offset)
        if should_stop is not None and should_stop():
            break
    return entries


def extract_member(
    stream: VirtualSplitStream,
    entry: dict,
    out_path: str,
    verify_sha256: bool = True,
    expected_sha256: Optional[str] = None,
    chunk_size: int = 1 << 20,
) -> str:
    """Download one member. Always re-checks the tar header checksum.

    Returns the SHA-256 hex digest when ``verify_sha256`` is true, otherwise
    an empty string. A mismatch with ``expected_sha256`` or ``entry['sha256']``
    deletes the output file and raises ``RuntimeError``.
    """
    for key in ("global_offset", "data_offset", "size", "name"):
        if key not in entry:
            raise ValueError("entry is missing %s" % key)
    size = int(entry["size"])
    if size < 0:
        raise ValueError("negative entry size")
    header_offset = int(entry["global_offset"])
    stream.seek(header_offset)
    block = stream.read(BLOCK)
    if len(block) != BLOCK:
        raise RuntimeError("short header while extracting %s" % entry["name"])
    if block == b"\x00" * BLOCK or not header_checksum_ok(block):
        raise RuntimeError("tar header checksum failed while extracting %s" % entry["name"])
    header_size = parse_tar_number(block[124:136])
    recorded = entry.get("header_size_field", entry["size"])
    if header_size != int(recorded):
        raise RuntimeError(
            "header size field %d does not match the index value %d for %s"
            % (header_size, int(recorded), entry["name"])
        )
    data_offset = int(entry["data_offset"])
    if data_offset != header_offset + BLOCK:
        raise RuntimeError("data_offset is not the block after the header for %s" % entry["name"])
    parent = os.path.dirname(out_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    digest = hashlib.sha256()
    remaining = size
    stream.seek(data_offset)
    try:
        with open(out_path, "wb") as handle:
            while remaining > 0:
                take = chunk_size if chunk_size < remaining else remaining
                chunk = stream.read(take)
                if len(chunk) != take:
                    raise RuntimeError(
                        "short payload while extracting %s (%d bytes left)"
                        % (entry["name"], remaining)
                    )
                handle.write(chunk)
                if verify_sha256:
                    digest.update(chunk)
                remaining -= take
    except Exception:
        if os.path.exists(out_path):
            os.remove(out_path)
        raise
    if not verify_sha256:
        return ""
    hexdigest = digest.hexdigest()
    expected = expected_sha256 or entry.get("sha256")
    if expected is not None and hexdigest != expected:
        os.remove(out_path)
        raise RuntimeError(
            "sha256 mismatch for %s: computed %s expected %s" % (entry["name"], hexdigest, expected)
        )
    return hexdigest


def index_record(entry: dict) -> dict:
    record = {key: entry[key] for key in INDEX_FIELDS}
    # ustar size is 0 when a PAX header carries the real size (hold_splines.npz).
    if "header_size_field" in entry:
        record["header_size_field"] = entry["header_size_field"]
    return record


def append_index_line(handle, entry: dict) -> None:
    handle.write(json.dumps(index_record(entry), separators=(",", ":")))
    handle.write("\n")


def _open_text_maybe_gzip(path: str, mode: str):
    if path.endswith(".gz"):
        return gzip.open(path, mode + "t", encoding="utf-8", newline="\n")
    return open(path, mode, encoding="utf-8", newline="\n")


def build_index(
    stream: VirtualSplitStream,
    out_path: str,
    start_offset: int = 0,
    max_entries: Optional[int] = None,
) -> int:
    """Write an NDJSON (or ``.ndjson.gz``) index. Returns the entry count."""
    parent = os.path.dirname(out_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    count = 0
    with _open_text_maybe_gzip(out_path, "w") as handle:
        def _write(entry: dict) -> None:
            nonlocal count
            append_index_line(handle, entry)
            count += 1

        walk_tar_headers(
            stream,
            start_offset=start_offset,
            max_entries=max_entries,
            on_entry=_write,
        )
    return count


def _read_at(backend, part_sizes: tuple[int, ...], offset: int, length: int) -> bytes:
    if length < 0:
        raise ValueError("negative read length")
    if offset < 0:
        raise ValueError("negative read offset")
    chunks: list[bytes] = []
    remaining = length
    pos = offset
    total = archive_size(part_sizes)
    if offset + length > total:
        raise ValueError("read past archive end")
    while remaining > 0:
        part, local = locate(pos, part_sizes)
        room = part_sizes[part] - local
        if room <= 0:
            raise RuntimeError("empty part span at %d" % pos)
        take = remaining if remaining < room else room
        data = backend.read(part, local, take)
        if len(data) != take:
            raise RuntimeError(
                "short read on part %d at %d: wanted %d got %d" % (part, local, take, len(data))
            )
        chunks.append(data)
        pos += take
        remaining -= take
    return b"".join(chunks)


def _speculative_file(block: bytes, offset: int, part_sizes: tuple[int, ...]):
    """Return a regular-file entry, ``None`` at a zero block, or ``False`` on a miss.

    A miss (PAX, GNU long name, a non-ustar header, or a bad checksum) is left
    to the sequential walker. Payload bytes are never required.
    """
    if block == b"\x00" * BLOCK:
        return None
    if len(block) != BLOCK or not header_checksum_ok(block):
        return False
    if block[257:263] not in (b"ustar\x00", b"ustar "):
        return False
    if block[156:157] not in (b"0", b"\x00"):
        return False
    return _member_from_header(block, offset, part_sizes, {}, None)


def extend_index(
    backends: list,
    out_path: str,
    start_offset: int = 0,
    max_entries: Optional[int] = None,
    part_sizes: tuple[int, ...] = PART_SIZES,
    should_stop: Optional[Callable[[], bool]] = None,
    batch: int = 16,
    on_entry: Optional[Callable[[dict], None]] = None,
) -> dict:
    """Append an NDJSON header index from ``start_offset`` without reading payloads.

    After three identical member spans, the next headers are fetched together.
    A prefetched block is kept only when it is a ustar file header and the
    spans chain. Anything else is re-parsed sequentially, so a PAX size still
    overrides a zero ustar size field.
    """
    if not backends:
        raise ValueError("extend_index needs at least one backend")
    if batch < 1:
        raise ValueError("batch must be positive")
    if start_offset < 0:
        raise ValueError("start_offset must be non-negative")
    parent = os.path.dirname(out_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    total = archive_size(part_sizes)
    primary = backends[0]
    stream = VirtualSplitStream(primary, part_sizes)
    offset = start_offset
    written = 0
    discarded = 0
    complete = False
    stable_span: Optional[int] = None
    stable_count = 0
    workers = min(batch, len(backends))
    pool = ThreadPoolExecutor(max_workers=workers)

    def emit(entry: dict) -> None:
        nonlocal written
        append_index_line(handle, entry)
        handle.flush()
        written += 1
        if on_entry is not None:
            on_entry(entry)

    def pull_one() -> bool:
        """Parse one logical member at ``offset``. Returns False at end of archive."""
        nonlocal offset, stable_span, stable_count, complete
        if offset >= total or total - offset < BLOCK:
            complete = True
            return False
        found = walk_tar_headers(stream, start_offset=offset, max_entries=1)
        if not found:
            complete = True
            offset = stream.tell()
            return False
        entry = found[0]
        end = int(entry["data_offset"]) + _pad_size(int(entry["size"]))
        span = end - int(entry["global_offset"])
        emit(entry)
        if span == stable_span:
            stable_count += 1
        else:
            stable_span = span
            stable_count = 1
        offset = end
        return True

    try:
        with open(out_path, "a", encoding="utf-8", newline="\n") as handle:
            while True:
                if max_entries is not None and written >= max_entries:
                    break
                if should_stop is not None and should_stop():
                    break
                if offset >= total or total - offset < BLOCK:
                    complete = True
                    break
                use_batch = (
                    stable_count >= 3
                    and stable_span is not None
                    and stable_span >= BLOCK
                    and workers > 1
                )
                if not use_batch:
                    if not pull_one():
                        break
                    continue
                room_entries = workers
                if max_entries is not None:
                    room_entries = min(room_entries, max_entries - written)
                offsets: list[int] = []
                pos = offset
                for _ in range(room_entries):
                    if pos < 0 or pos + BLOCK > total:
                        break
                    offsets.append(pos)
                    pos += stable_span
                if len(offsets) < 2:
                    if not pull_one():
                        break
                    continue
                futures = [
                    pool.submit(_read_at, backends[i], part_sizes, item, BLOCK)
                    for i, item in enumerate(offsets)
                ]
                try:
                    blocks = [item.result() for item in futures]
                except RuntimeError:
                    discarded += len(offsets)
                    break
                parsed = [
                    _speculative_file(block, item, part_sizes)
                    for block, item in zip(blocks, offsets)
                ]
                if parsed[0] is None:
                    complete = True
                    discarded += len(parsed) - 1
                    break
                if parsed[0] is False:
                    discarded += len(parsed)
                    if not pull_one():
                        break
                    continue
                accepted = 0
                for index, entry in enumerate(parsed):
                    if entry is None:
                        complete = True
                        discarded += len(parsed) - index - 1
                        accepted = -1
                        break
                    if entry is False:
                        discarded += len(parsed) - index
                        break
                    end = int(entry["data_offset"]) + _pad_size(int(entry["size"]))
                    chained = index + 1 == len(offsets) or end == offsets[index + 1]
                    emit(entry)
                    offset = end
                    accepted += 1
                    if not chained:
                        stable_span = end - offsets[index]
                        stable_count = 1
                        discarded += len(parsed) - index - 1
                        accepted = -1
                        break
                if complete:
                    break
                if accepted == -1:
                    continue
                if accepted == 0:
                    if not pull_one():
                        break
                    continue
                stable_count += accepted
    finally:
        pool.shutdown(wait=True)
        for backend in backends:
            closer = getattr(backend, "close", None)
            if closer is not None:
                closer()
    return {
        "entries": written,
        "next_offset": offset,
        "complete": complete,
        "speculative_discarded": discarded,
    }


def load_index(path: str) -> dict[str, dict]:
    """Load an NDJSON index into a name → record map (last name wins)."""
    found: dict[str, dict] = {}
    with _open_text_maybe_gzip(path, "r") as handle:
        for line_no, line in enumerate(handle, 1):
            text = line.strip()
            if not text:
                continue
            try:
                record = json.loads(text)
            except json.JSONDecodeError as exc:
                raise RuntimeError("index %s line %d is not JSON" % (path, line_no)) from exc
            name = record.get("name")
            if not isinstance(name, str) or not name:
                raise RuntimeError("index %s line %d has no name" % (path, line_no))
            found[name] = record
    return found


def query_index(path: str, name: str) -> dict:
    records = load_index(path)
    record = records.get(name)
    if record is None:
        raise RuntimeError("index has no member %s" % name)
    return record


def safe_member_path(root: str, name: str) -> str:
    if not name or name.startswith("/") or "\\" in name:
        raise RuntimeError("unsafe tar member name %r" % (name,))
    parts = name.split("/")
    if any(part in ("", ".", "..") for part in parts):
        raise RuntimeError("unsafe tar member name %r" % (name,))
    dest = os.path.normpath(os.path.join(root, *parts))
    root_norm = os.path.normpath(root)
    if dest != root_norm and not dest.startswith(root_norm + os.sep):
        raise RuntimeError("member path escapes the output root")
    return dest


def parse_sha256sums(text: str) -> dict[str, str]:
    """Parse a ``sha256sum`` list (64 hex, two spaces, path)."""
    found: dict[str, str] = {}
    for line_no, line in enumerate(text.splitlines(), 1):
        if line == "":
            continue
        if len(line) < 66 or line[64:66] != "  ":
            raise RuntimeError("SHA256SUMS line %d is not '<64 hex>  <path>'" % line_no)
        digest = line[:64]
        name = line[66:]
        if len(digest) != 64 or any(ch not in "0123456789abcdef" for ch in digest):
            raise RuntimeError("SHA256SUMS line %d has a bad digest" % line_no)
        found[name] = digest
    return found


def _descr_width(descr) -> Optional[int]:
    if not isinstance(descr, str) or len(descr) < 3:
        return None
    if descr[0] not in "<>=|":
        return None
    kind = descr[1]
    number = descr[2:]
    if not number.isdigit():
        return None
    count = int(number)
    if kind in ("U",):
        return count * 4
    if kind == "S":
        return count
    return count


def parse_npy_header(prefix: bytes) -> dict:
    if not prefix.startswith(b"\x93NUMPY"):
        raise ValueError("not an npy payload")
    if len(prefix) < 10:
        raise ValueError("npy header is truncated")
    major = prefix[6]
    minor = prefix[7]
    if major == 1:
        if len(prefix) < 10:
            raise ValueError("npy v1 header is truncated")
        header_len = struct.unpack("<H", prefix[8:10])[0]
        header_start = 10
    elif major in (2, 3):
        if len(prefix) < 12:
            raise ValueError("npy v2 header is truncated")
        header_len = struct.unpack("<I", prefix[8:12])[0]
        header_start = 12
    else:
        raise ValueError("unsupported npy version %d" % major)
    header_end = header_start + header_len
    if len(prefix) < header_end:
        raise ValueError("npy header dict is truncated")
    header = prefix[header_start:header_end].decode("latin1").strip()
    meta = ast.literal_eval(header)
    if not isinstance(meta, dict):
        raise ValueError("npy header is not a dict")
    descr = meta.get("descr")
    shape = meta.get("shape")
    width = _descr_width(descr) if isinstance(descr, str) else None
    nbytes = None
    if width is not None and isinstance(shape, tuple) and all(isinstance(n, int) for n in shape):
        count = 1
        for dim in shape:
            count *= dim
        nbytes = width * count
    return {
        "version": [major, minor],
        "descr": descr,
        "fortran_order": bool(meta.get("fortran_order")),
        "shape": list(shape) if isinstance(shape, tuple) else shape,
        "itemsize": width,
        "nbytes": nbytes,
    }


def describe_file(path: str) -> dict:
    """Describe a downloaded member without NumPy: JSON, npy, or npz/zip."""
    size = os.path.getsize(path)
    with open(path, "rb") as handle:
        head = handle.read(16)
    info: dict = {"bytes": size, "sha256": _sha256_file(path)}
    if head.startswith(b"\x93NUMPY"):
        with open(path, "rb") as handle:
            prefix = handle.read(65536)
        info["kind"] = "npy"
        info["npy"] = parse_npy_header(prefix)
        return info
    if head.startswith(b"PK\x03\x04") or head.startswith(b"PK\x05\x06"):
        info["kind"] = "npz"
        members = []
        with zipfile.ZipFile(path, "r") as archive:
            for item in archive.infolist():
                member = {
                    "name": item.filename,
                    "compress_type": item.compress_type,
                    "compress_size": item.compress_size,
                    "file_size": item.file_size,
                }
                if item.filename.endswith(".npy") and item.file_size >= 10:
                    with archive.open(item, "r") as payload:
                        prefix = payload.read(min(65536, item.file_size))
                    try:
                        member["npy"] = parse_npy_header(prefix)
                    except ValueError as exc:
                        member["npy_error"] = str(exc)
                members.append(member)
        info["zip_members"] = members
        return info
    stripped = head.lstrip()
    if size <= 5_000_000 and stripped[:1] in (b"{", b"["):
        with open(path, "r", encoding="utf-8") as handle:
            doc = json.load(handle)
        info["kind"] = "json"
        if isinstance(doc, dict):
            info["json_keys"] = list(doc.keys())
        elif isinstance(doc, list):
            info["json_length"] = len(doc)
        else:
            info["json_type"] = type(doc).__name__
        if size <= 100_000:
            info["json"] = doc
        return info
    info["kind"] = "bytes"
    info["head_hex"] = head.hex()
    return info


def _sha256_file(path: str) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        while True:
            chunk = handle.read(1 << 20)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def _write_parts(directory: str, blob: bytes, part_size: int) -> tuple[list[str], tuple[int, ...]]:
    if part_size <= 0:
        raise ValueError("part_size must be positive")
    paths = []
    sizes = []
    index = 0
    for start in range(0, len(blob), part_size):
        chunk = blob[start : start + part_size]
        path = os.path.join(directory, "part%02d" % index)
        with open(path, "wb") as handle:
            handle.write(chunk)
        paths.append(path)
        sizes.append(len(chunk))
        index += 1
    if not paths:
        path = os.path.join(directory, "part00")
        with open(path, "wb") as handle:
            handle.write(b"")
        paths.append(path)
        sizes.append(0)
    return paths, tuple(sizes)


def _tar_bytes(members: list[tuple[str, bytes]], fmt: int) -> bytes:
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=fmt) as archive:
        for name, payload in members:
            info = tarfile.TarInfo(name=name)
            info.size = len(payload)
            info.mtime = 1700000000
            info.mode = 0o644
            info.type = tarfile.REGTYPE
            archive.addfile(info, io.BytesIO(payload))
    return buffer.getvalue()


def run_selftest() -> int:
    """Offline tests: header walk, PAX, GNU long name, split boundaries, HTTP 206."""
    with tempfile.TemporaryDirectory(prefix="ns-cert-stream-") as tmp:
        _test_numbers_and_checksum()
        _test_walk_skips_payload(tmp)
        _test_pax_and_gnu(tmp)
        _test_pax_size_overrides_zero_ustar(tmp)
        _test_stride_extend(tmp)
        _test_cross_part_extract(tmp)
        _test_index_roundtrip(tmp)
        _test_http_backend(tmp)
        _test_budget_refuses()
        _test_npy_and_sha256sums()
    sys.stdout.write("selftest ok\n")
    return 0


def _test_numbers_and_checksum() -> None:
    require(parse_tar_number(b"00000000012\x00") == 10, "octal parse failed")
    require(parse_tar_number(b"          0") == 0, "blank-padded octal failed")
    encoded = bytes([0x80]) + (2 ** 40).to_bytes(11, "big")
    require(parse_tar_number(encoded) == 2 ** 40, "base-256 parse failed")
    block = bytearray(BLOCK)
    block[148:156] = b"        "
    block[0:5] = b"hello"
    checksum = tar_checksum(bytes(block))
    text = ("%06o\x00 " % checksum).encode("ascii")
    require(len(text) == 8, "checksum field width")
    block[148:156] = text
    require(header_checksum_ok(bytes(block)), "checksum roundtrip failed")
    block[0] ^= 0x01
    require(not header_checksum_ok(bytes(block)), "corrupt header still checked out")


def _test_walk_skips_payload(tmp: str) -> None:
    payload = b"A" * 100_000
    blob = _tar_bytes([("dir/file.bin", payload)], tarfile.USTAR_FORMAT)
    paths, sizes = _write_parts(tmp, blob, part_size=10_000)
    backend = LocalFileBackend(paths, sizes)
    stream = VirtualSplitStream(backend, sizes)
    entries = walk_tar_headers(stream)
    require(len(entries) == 1, "expected one member, got %d" % len(entries))
    require(entries[0]["name"] == "dir/file.bin", "member name mismatch")
    require(entries[0]["size"] == 100_000, "member size mismatch")
    # Header plus the terminating zero block. The 100_000 payload stays unread.
    require(
        backend.bytes_read == BLOCK * 2,
        "walk downloaded the payload (%d bytes)" % backend.bytes_read,
    )
    out = os.path.join(tmp, "file.bin")
    digest = extract_member(stream, entries[0], out, verify_sha256=True)
    require(digest == hashlib.sha256(payload).hexdigest(), "extract digest mismatch")
    with open(out, "rb") as handle:
        require(handle.read() == payload, "extract bytes mismatch")


def _test_pax_and_gnu(tmp: str) -> None:
    long_name = "certificate/count/ports/" + ("sub/" * 20) + "cell.npz"
    body = b"xyz"
    pax_blob = _tar_bytes([(long_name, body)], tarfile.PAX_FORMAT)
    gnu_blob = _tar_bytes([(long_name, body)], tarfile.GNU_FORMAT)
    for label, blob in (("pax", pax_blob), ("gnu", gnu_blob)):
        sub = os.path.join(tmp, label)
        os.makedirs(sub, exist_ok=True)
        paths, sizes = _write_parts(sub, blob, part_size=len(blob))
        backend = LocalFileBackend(paths, sizes)
        entries = walk_tar_headers(VirtualSplitStream(backend, sizes))
        require(len(entries) == 1, "%s produced %d entries" % (label, len(entries)))
        require(entries[0]["name"] == long_name, "%s name not preserved" % label)
        require(entries[0]["size"] == 3, "%s size mismatch" % label)
        require("././@LongLink" not in entries[0]["name"], "longlink leaked into the index")


def _restamp(block: bytearray) -> bytes:
    block[148:156] = b"        "
    checksum = tar_checksum(bytes(block))
    block[148:156] = ("%06o\x00 " % checksum).encode("ascii")
    if not header_checksum_ok(bytes(block)):
        raise RuntimeError("restamped tar header failed its checksum")
    return bytes(block)


def _pax_over_zero_ustar(name: str, payload: bytes) -> bytes:
    """Build a member whose ustar size is 0 and whose PAX record holds the size.

    This is the ``hold_splines.npz`` layout (ustar size 0, PAX size 8709620354).
    """
    base = _tar_bytes([(name, payload)], tarfile.USTAR_FORMAT)
    file_header = bytearray(base[:BLOCK])
    file_header[124:136] = b"\x00" * 12
    file_header = bytearray(_restamp(file_header))
    body = ("size=%d\n" % len(payload)).encode("ascii")
    record = b""
    for digits in range(1, 8):
        record = ("%d %s" % (digits + 1 + len(body), body.decode("ascii"))).encode("ascii")
        if len(record) == digits + 1 + len(body):
            break
    else:
        raise RuntimeError("could not encode a pax size record")
    pax_header = bytearray(base[:BLOCK])
    pax_name = b"././@PaxHeader"
    pax_header[0:100] = pax_name + b"\x00" * (100 - len(pax_name))
    pax_header[124:136] = ("%011o\x00" % len(record)).encode("ascii")
    pax_header[156:157] = b"x"
    pax_header = bytearray(_restamp(pax_header))
    pad = b"\x00" * (_pad_size(len(record)) - len(record))
    return bytes(pax_header) + record + pad + bytes(file_header) + base[BLOCK:]


def _test_pax_size_overrides_zero_ustar(tmp: str) -> None:
    payload = b"P" * 1000
    blob = _pax_over_zero_ustar("count/hold_splines.npz", payload)
    sub = os.path.join(tmp, "pax-zero")
    os.makedirs(sub, exist_ok=True)
    paths, sizes = _write_parts(sub, blob, part_size=len(blob))
    backend = LocalFileBackend(paths, sizes)
    stream = VirtualSplitStream(backend, sizes)
    entries = walk_tar_headers(stream)
    require(len(entries) == 1, "pax override produced %d entries" % len(entries))
    require(entries[0]["size"] == 1000, "pax size was not applied")
    require(entries[0]["header_size_field"] == 0, "ustar size field was not zero")
    out = os.path.join(sub, "hold_splines.npz")
    digest = extract_member(stream, entries[0], out, verify_sha256=True)
    require(digest == hashlib.sha256(payload).hexdigest(), "pax extract digest mismatch")
    with open(out, "rb") as handle:
        body = handle.read()
    require(body == payload, "pax extract wrote %d bytes" % len(body))
    bare = dict(entries[0])
    del bare["header_size_field"]
    try:
        extract_member(stream, bare, os.path.join(sub, "again.bin"), verify_sha256=True)
    except RuntimeError as exc:
        require("header size field" in str(exc), "missing header_size_field error: %s" % exc)
    else:
        raise RuntimeError("extract trusted a PAX size that was not in the ustar field")


def _test_stride_extend(tmp: str) -> None:
    members = [("cell/%02d.bin" % index, b"Q" * 1000) for index in range(24)]
    members.append(("cell/tail.bin", b"Z" * 20))
    blob = _tar_bytes(members, tarfile.USTAR_FORMAT)
    sub = os.path.join(tmp, "stride")
    os.makedirs(sub, exist_ok=True)
    paths, sizes = _write_parts(sub, blob, part_size=4096)
    backends = [LocalFileBackend(paths, sizes) for _ in range(4)]
    out = os.path.join(sub, "index.ndjson")
    result = extend_index(backends, out, start_offset=0, part_sizes=sizes, batch=4)
    require(result["complete"], "stride extend did not reach the zero block")
    require(result["entries"] == 25, "stride extend wrote %d" % result["entries"])
    loaded = load_index(out)
    require(loaded["cell/tail.bin"]["size"] == 20, "tail size")
    require(loaded["cell/00.bin"]["size"] == 1000, "first size")
    read = sum(item.bytes_read for item in backends)
    require(read < 40 * BLOCK, "stride extend read payloads (%d bytes)" % read)


def _test_cross_part_extract(tmp: str) -> None:
    first = b"0123456789" * 50
    second = b"abcdef" * 80
    blob = _tar_bytes([("a.dat", first), ("b.dat", second)], tarfile.USTAR_FORMAT)
    sub = os.path.join(tmp, "split")
    os.makedirs(sub, exist_ok=True)
    paths, sizes = _write_parts(sub, blob, part_size=400)
    require(len(sizes) > 2, "fixture did not cross a part boundary")
    backend = LocalFileBackend(paths, sizes)
    stream = VirtualSplitStream(backend, sizes)
    # A header that begins near the end of a part must still checksum.
    entries = walk_tar_headers(stream)
    require([item["name"] for item in entries] == ["a.dat", "b.dat"], "split names")
    for item, payload in zip(entries, (first, second)):
        out = os.path.join(sub, item["name"])
        digest = extract_member(stream, item, out, verify_sha256=True)
        require(digest == hashlib.sha256(payload).hexdigest(), "cross-part digest")
    # Resume: the second walk starts at the second member.
    second_offset = entries[1]["global_offset"]
    again = walk_tar_headers(stream, start_offset=second_offset)
    require(len(again) == 1 and again[0]["name"] == "b.dat", "resume walk failed")


def _test_index_roundtrip(tmp: str) -> None:
    blob = _tar_bytes([("one.txt", b"one"), ("two.txt", b"two-two")], tarfile.USTAR_FORMAT)
    sub = os.path.join(tmp, "index")
    os.makedirs(sub, exist_ok=True)
    paths, sizes = _write_parts(sub, blob, part_size=512)
    stream = VirtualSplitStream(LocalFileBackend(paths, sizes), sizes)
    plain = os.path.join(sub, "index.ndjson")
    packed = os.path.join(sub, "index.ndjson.gz")
    require(build_index(stream, plain) == 2, "plain index count")
    require(build_index(stream, packed) == 2, "gzip index count")
    record = query_index(packed, "two.txt")
    require(record["size"] == 7, "query size")
    try:
        query_index(plain, "missing.txt")
    except RuntimeError as exc:
        require("missing.txt" in str(exc), "query error omitted the name")
    else:
        raise RuntimeError("query of a missing name did not fail")


def _test_budget_refuses() -> None:
    budget = ByteBudget(cap=10, used=8)
    try:
        budget.ensure(3)
    except RuntimeError as exc:
        require("would be exceeded" in str(exc), "budget error text")
    else:
        raise RuntimeError("budget.ensure allowed a request past the cap")
    require(budget.used == 8, "failed ensure mutated the counter")
    budget.commit(2)
    require(budget.used == 10, "commit did not record bytes")


def _test_npy_and_sha256sums() -> None:
    header = "{'descr': '<f8', 'fortran_order': False, 'shape': (2, 3), }"
    encoded = header.encode("latin1")
    pad = (16 - ((10 + len(encoded)) % 16)) % 16
    prefix = b"\x93NUMPY" + bytes((1, 0)) + struct.pack("<H", len(encoded) + pad)
    prefix += encoded + (b" " * pad)
    meta = parse_npy_header(prefix + b"\x00" * 48)
    require(meta["descr"] == "<f8", "npy descr")
    require(meta["shape"] == [2, 3], "npy shape")
    require(meta["nbytes"] == 48, "npy nbytes")
    listing = parse_sha256sums(
        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  count/a.json\n"
    )
    require(listing["count/a.json"].startswith("0123"), "sha256sums parse")
    try:
        parse_sha256sums("zz\n")
    except RuntimeError:
        pass
    else:
        raise RuntimeError("bad SHA256SUMS line was accepted")


def _recv_headers(conn: socket.socket) -> tuple[str, dict[str, str]]:
    data = b""
    while b"\r\n\r\n" not in data:
        chunk = conn.recv(4096)
        if not chunk:
            raise RuntimeError("client closed before headers")
        data += chunk
        if len(data) > 65536:
            raise RuntimeError("request headers too large")
    head = data.split(b"\r\n\r\n", 1)[0].decode("iso-8859-1")
    lines = head.split("\r\n")
    request = lines[0]
    headers: dict[str, str] = {}
    for line in lines[1:]:
        key, sep, value = line.partition(":")
        if sep == ":":
            headers[key.strip().lower()] = value.strip()
    return request, headers


def _test_http_backend(tmp: str) -> None:
    payload = b"abcdefghijklmnopqrstuvwxyz012345"
    require(len(payload) == 32, "http fixture size")
    server = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    server.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    server.bind(("127.0.0.1", 0))
    server.listen(8)
    server.settimeout(0.5)
    host, port = server.getsockname()
    stop = {"flag": False}
    seen_full = {"hit": False}

    def serve() -> None:
        while not stop["flag"]:
            try:
                conn, _addr = server.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            try:
                conn.settimeout(2)
                request, headers = _recv_headers(conn)
                path = request.split(" ")[1]
                if path.startswith("/resolve/"):
                    body = b"go"
                    location = "http://%s:%d/cdn/object" % (host, port)
                    raw = (
                        "HTTP/1.1 302 Found\r\nLocation: %s\r\nContent-Length: %d\r\n"
                        "Connection: close\r\n\r\n" % (location, len(body))
                    ).encode("ascii") + body
                    conn.sendall(raw)
                elif path.startswith("/cdn/full"):
                    seen_full["hit"] = True
                    raw = (
                        "HTTP/1.1 200 OK\r\nContent-Length: 1000000\r\nConnection: close\r\n\r\n"
                    ).encode("ascii")
                    conn.sendall(raw)
                else:
                    ranger = headers.get("range", "")
                    require(ranger.startswith("bytes="), "client omitted Range")
                    span = ranger[6:]
                    start_text, _, end_text = span.partition("-")
                    start_i = int(start_text)
                    end_i = int(end_text)
                    body = payload[start_i : end_i + 1]
                    raw = (
                        "HTTP/1.1 206 Partial Content\r\n"
                        "Content-Length: %d\r\n"
                        "Content-Range: bytes %d-%d/%d\r\n"
                        "Accept-Ranges: bytes\r\n"
                        "Connection: close\r\n\r\n" % (len(body), start_i, end_i, len(payload))
                    ).encode("ascii") + body
                    conn.sendall(raw)
            except Exception:
                pass
            finally:
                try:
                    conn.close()
                except OSError:
                    pass

    import threading

    thread = threading.Thread(target=serve, daemon=True)
    thread.start()
    try:
        budget = ByteBudget(cap=10_000)
        backend = HttpRangeBackend(
            budget=budget,
            part_names=("object",),
            part_sizes=(len(payload),),
            repo_url="http://%s:%d" % (host, port),
            timeout=2,
            max_retries=3,
        )
        data = backend.read(0, 0, 4)
        require(data == payload[:4], "http range body mismatch: %r" % (data,))
        rest = backend.read(0, 4, 28)
        require(rest == payload[4:], "second range mismatch")
        require(backend.resolves >= 1, "redirect was not followed")
        # Cached CDN URL: a later read must not resolve again.
        resolves = backend.resolves
        backend.read(0, 0, 1)
        require(backend.resolves == resolves, "redirect was not cached")
        backend.close()

        refuse = HttpRangeBackend(
            budget=ByteBudget(cap=1000),
            part_names=("full",),
            part_sizes=(1000000,),
            repo_url="http://%s:%d/cdn" % (host, port),
            timeout=1,
            max_retries=1,
        )
        # repo/resolve/main/full is not how this server is shaped; call the
        # 200 path by pointing the cached URL directly.
        refuse._cdn[0] = "http://%s:%d/cdn/full" % (host, port)
        try:
            refuse.read(0, 0, 10)
        except RuntimeError as exc:
            require("200" in str(exc), "200 refusal text: %s" % exc)
        else:
            raise RuntimeError("HTTP 200 range bypass was accepted")
        refuse.close()
        require(seen_full["hit"], "200 fixture was not requested")
    finally:
        stop["flag"] = True
        try:
            server.close()
        except OSError:
            pass
        thread.join(timeout=3)


def _cell_geometry(cells_doc: dict) -> dict:
    """Check that ``id = (level, i, j)`` matches ``box`` on the ``H0`` square."""
    h0_raw = cells_doc.get("H0")
    require(h0_raw is not None, "cells.json has no H0")
    h0 = float.fromhex(h0_raw) if isinstance(h0_raw, str) else float(h0_raw)
    cells = cells_doc.get("cells")
    require(isinstance(cells, list) and cells, "cells.json has no cells list")
    checked = 0
    mismatches = 0
    for entry in cells:
        ident = entry.get("id")
        box = entry.get("box")
        if not (isinstance(ident, list) and len(ident) == 3 and isinstance(box, list) and len(box) == 4):
            continue
        level, i_index, j_index = (int(ident[0]), int(ident[1]), int(ident[2]))
        if level < 0 or level > 40:
            continue
        step = h0 / (2 ** level)
        expected = [i_index * step, (i_index + 1) * step, j_index * step, (j_index + 1) * step]
        got = [float.fromhex(value) if isinstance(value, str) else float(value) for value in box]
        if any(abs(a - b) > 1e-6 * max(1.0, abs(b)) for a, b in zip(got, expected)):
            mismatches += 1
        checked += 1
    return {
        "H0": h0,
        "cells_checked": checked,
        "box_mismatches": mismatches,
        "formula": "[i*H0/2^L, (i+1)*H0/2^L, j*H0/2^L, (j+1)*H0/2^L]",
    }


def _port_class(name: str, h0: float, radius: float) -> Optional[dict]:
    base = name.rsplit("/", 1)[-1]
    if not base.endswith(".npz"):
        return None
    parts = base[:-4].split("_")
    if len(parts) != 3:
        return None
    if not all(part.lstrip("-").isdigit() for part in parts):
        return None
    level, i_index, j_index = (int(parts[0]), int(parts[1]), int(parts[2]))
    if level < 0 or level > 40:
        return None
    step = h0 / (2 ** level)
    x0 = i_index * step
    y0 = j_index * step
    x1 = x0 + step
    y1 = y0 + step
    if x0 < 0 or y0 < 0:
        return None
    rmin = (x0 * x0 + y0 * y0) ** 0.5
    rmax = (x1 * x1 + y1 * y1) ** 0.5
    if rmax <= radius:
        kind = "interior"
    elif rmin > radius:
        kind = "exterior"
    else:
        kind = "straddle"
    return {
        "level": level,
        "i": i_index,
        "j": j_index,
        "step": step,
        "rmin": rmin,
        "rmax": rmax,
        "class": kind,
    }


def _rel_to(root: str, path: str) -> str:
    root_norm = os.path.normpath(root)
    path_norm = os.path.normpath(path)
    if path_norm == root_norm or path_norm.startswith(root_norm + os.sep):
        return os.path.relpath(path_norm, root_norm)
    return path_norm


def _load_probe_entries(ndjson_path: str, next_offset: Optional[int]) -> list[dict]:
    if not os.path.exists(ndjson_path):
        return []
    entries = []
    with open(ndjson_path, "r", encoding="utf-8") as handle:
        for line in handle:
            text = line.strip()
            if not text:
                continue
            try:
                record = json.loads(text)
            except json.JSONDecodeError:
                break
            if next_offset is not None:
                end = int(record["data_offset"]) + _pad_size(int(record["size"]))
                if end > next_offset:
                    break
            entries.append(record)
    return entries


def _atomic_json(path: str, payload: dict) -> None:
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as handle:
        json.dump(payload, handle, indent=2, sort_keys=True)
        handle.write("\n")
    os.replace(tmp, path)


def run_probe(out_dir: str, budget_cap: int, max_entries: int, sample_reserve: int) -> dict:
    """Live header walk plus a small real-file sample. Stops before ``budget_cap``."""
    os.makedirs(out_dir, exist_ok=True)
    ledger_path = os.path.join(out_dir, "byte_ledger.json")
    index_path = os.path.join(out_dir, "header_index.ndjson")
    state_path = os.path.join(out_dir, "probe_state.json")
    status_path = os.path.join(out_dir, "probe_status.txt")
    sample_root = os.path.join(out_dir, "samples")
    os.makedirs(sample_root, exist_ok=True)

    state = {}
    if os.path.exists(state_path):
        with open(state_path, "r", encoding="utf-8") as handle:
            state = json.load(handle)
    next_offset = int(state.get("next_offset", 0))
    entries = _load_probe_entries(index_path, next_offset)
    if entries:
        last = entries[-1]
        index_end = int(last["data_offset"]) + _pad_size(int(last["size"]))
        # A crash can flush probe_state ahead of the last complete index line.
        if next_offset > index_end:
            next_offset = index_end
    # Rewrite the index so a torn tail cannot be appended to.
    with open(index_path, "w", encoding="utf-8") as handle:
        for entry in entries:
            append_index_line(handle, entry)

    budget = ByteBudget.load(ledger_path, cap=budget_cap)
    backend = HttpRangeBackend(budget=budget)
    stream = VirtualSplitStream(backend, PART_SIZES)

    geometry: dict = state.get("geometry") or {}
    picked: dict[str, dict] = state.get("picked") or {}
    best: dict[str, dict] = state.get("best") or {}
    counts = state.get("counts") or {
        "interior": 0,
        "exterior": 0,
        "straddle": 0,
        "ports": 0,
        "holds": 0,
        "models": 0,
        "other_files": 0,
        "directories": 0,
    }
    part_totals: dict[str, int] = {}

    def sample_bytes() -> int:
        return sum(int(item["size"]) for item in picked.values())

    def header_room() -> int:
        keep = sample_reserve - sample_bytes()
        if keep < 0:
            keep = 0
        return budget.cap - budget.used - keep

    def remember_best(kind: str, entry: dict, extra: dict) -> None:
        current = best.get(kind)
        if current is None or int(entry["size"]) < int(current["size"]):
            stored = index_record(entry)
            stored["header_size_field"] = entry["header_size_field"]
            stored["class_detail"] = {
                "class": extra["class"],
                "level": extra["level"],
                "i": extra["i"],
                "j": extra["j"],
                "rmin": extra["rmin"],
                "rmax": extra["rmax"],
            }
            best[kind] = stored

    def download(entry: dict, label: str) -> None:
        if label in picked:
            return
        dest = safe_member_path(sample_root, entry["name"])
        digest = extract_member(stream, entry, dest, verify_sha256=True)
        picked[label] = {
            "name": entry["name"],
            "size": int(entry["size"]),
            "sha256": digest,
            "path": _rel_to(out_dir, dest),
            "global_offset": int(entry["global_offset"]),
            "data_offset": int(entry["data_offset"]),
            "part_start": int(entry["part_start"]),
            "part_offset": int(entry["part_offset"]),
            "typeflag": entry["typeflag"],
            "mtime": entry["mtime"],
        }

    def consider(entry: dict) -> None:
        name = entry["name"]
        if entry["typeflag"] == "5" or name.endswith("/"):
            counts["directories"] += 1
            return
        disk = state.get("disk_radius")
        if (
            "/ports/" in name
            and name.endswith(".npz")
            and disk
            and geometry.get("H0") is not None
            and geometry.get("box_mismatches") == 0
        ):
            detail = _port_class(name, float(geometry["H0"]), float(disk))
            if detail is not None:
                counts["ports"] += 1
                counts[detail["class"]] += 1
                if detail["class"] in ("interior", "exterior"):
                    remember_best(detail["class"], entry, detail)
                return
        if "/holds/" in name and name.endswith(".npz"):
            counts["holds"] += 1
            remember_best("hold", entry, {"class": "hold", "level": -1, "i": 0, "j": 0, "rmin": 0, "rmax": 0})
            return
        if "/models/" in name and name.endswith(".npz"):
            counts["models"] += 1
            remember_best("model", entry, {"class": "model", "level": -1, "i": 0, "j": 0, "rmin": 0, "rmax": 0})
            return
        counts["other_files"] += 1
        base_name = name.rsplit("/", 1)[-1]
        numeric_label = {
            "errors_folded.npz": "errors_folded",
            "hold_splines.npz": "hold_splines",
            "weights.npz": "weights",
            "plane_credit.npz": "plane_credit",
        }.get(base_name)
        if numeric_label and int(entry["size"]) <= 8_000_000:
            remember_best(
                numeric_label,
                entry,
                {"class": numeric_label, "level": -1, "i": 0, "j": 0, "rmin": 0.0, "rmax": 0.0},
            )
        wanted = {
            "block_options.json": "block_options",
            "final_parameters.json": "final_parameters",
            "elimination_order.json": "elimination_order",
            "cells.json": "cells",
        }
        base = name.rsplit("/", 1)[-1]
        label = wanted.get(base)
        if label and int(entry["size"]) <= 2_000_000 and label not in picked:
            if budget.used + int(entry["size"]) + BLOCK <= budget.cap:
                download(entry, label)
                if label == "cells":
                    with open(safe_member_path(sample_root, name), "r", encoding="utf-8") as handle:
                        doc = json.load(handle)
                    geometry.clear()
                    geometry.update(_cell_geometry(doc))
                    if geometry.get("box_mismatches") == 0 and geometry.get("cells_checked", 0) > 0:
                        # Support radius of the forcing, held as 165 on this mesh.
                        # final_parameters["radii"] is a different list (tangent radii).
                        state["disk_radius"] = 165.0

    def should_stop() -> bool:
        if header_room() < BLOCK:
            return True
        if len(entries) >= max_entries:
            return True
        if best.get("interior") and best.get("exterior"):
            interior_size = int(best["interior"]["size"])
            exterior_size = int(best["exterior"]["size"])
            if interior_size <= 4_000_000 and exterior_size <= 4_000_000 and counts["exterior"] >= 1:
                return True
            if counts["exterior"] >= 40:
                return True
        return False

    index_handle = open(index_path, "a", encoding="utf-8", newline="\n")
    try:
        def on_entry(entry: dict) -> None:
            append_index_line(index_handle, entry)
            index_handle.flush()
            entries.append(entry)
            part_totals[str(entry["part_start"])] = part_totals.get(str(entry["part_start"]), 0) + 1
            resume_at = int(entry["data_offset"]) + _pad_size(int(entry["size"]))
            consider(entry)
            if len(entries) % 25 == 0 or len(entries) < 30:
                _write_status(status_path, len(entries), resume_at, budget.used, counts)
                sys.stderr.write(
                    "walk entries=%d next=%d budget=%d ports=%d interior=%d exterior=%d\n"
                    % (
                        len(entries),
                        resume_at,
                        budget.used,
                        counts["ports"],
                        counts["interior"],
                        counts["exterior"],
                    )
                )
                _atomic_json(
                    state_path,
                    {
                        "next_offset": resume_at,
                        "geometry": geometry,
                        "disk_radius": state.get("disk_radius"),
                        "picked": picked,
                        "best": best,
                        "counts": counts,
                    },
                )

        # Confirm part 0's Content-Range total on the first header, unless resuming.
        if next_offset == 0 and not entries:
            probe = backend.read(0, 0, BLOCK)
            require(len(probe) == BLOCK, "opening range was short")
            # The byte was charged. Re-parse it locally so the walk does not
            # download the same header again: seed the stream only by seeking
            # to 0 and letting walk read through the backend. That would
            # re-download. Instead parse this block as the first header here
            # when it is a real header, then continue at the following offset.
            if probe != b"\x00" * BLOCK and header_checksum_ok(probe):
                typeflag = probe[156:157]
                if typeflag not in _SPECIAL:
                    entry = _member_from_header(probe, 0, PART_SIZES, {}, None)
                    on_entry(entry)
                    next_offset = entry["data_offset"] + _pad_size(entry["size"])
            stream.seek(next_offset)

        walk_tar_headers(
            stream,
            start_offset=next_offset,
            max_entries=max(0, max_entries - len(entries)),
            on_entry=on_entry,
            should_stop=should_stop,
        )
        resume_offset = stream.tell()
        _atomic_json(
            state_path,
            {
                "next_offset": resume_offset,
                "geometry": geometry,
                "disk_radius": state.get("disk_radius"),
                "picked": picked,
                "best": best,
                "counts": counts,
                "walk_complete": True,
            },
        )
    finally:
        index_handle.close()

    radius = state.get("disk_radius")
    # Ports first so a smaller numeric file cannot crowd out an interior/exterior pair.
    try:
        for label in (
            "interior",
            "exterior",
            "hold",
            "model",
            "errors_folded",
            "hold_splines",
            "plane_credit",
            "weights",
        ):
            candidate = best.get(label)
            if candidate is None or label in picked:
                continue
            if sample_bytes() + int(candidate["size"]) > sample_reserve:
                continue
            if budget.used + int(candidate["size"]) + BLOCK > budget.cap:
                continue
            download(candidate, label)
    finally:
        stream.close()

    described = {}
    for label, item in picked.items():
        described[label] = describe_file(os.path.join(out_dir, item["path"]))

    # Official digest check when the tar's own SHA256SUMS was not required to
    # be downloaded. Compare against a digest carried in the entry only.
    report = {
        "dataset": DATASET_REPO,
        "parts": [
            {"name": name, "size": size}
            for name, size in zip(PART_NAMES, PART_SIZES)
        ],
        "archive_bytes": archive_size(),
        "client": "stdlib http.client HTTP/1.1 Range",
        "range_status": 206,
        "byte_budget_cap": budget.cap,
        "byte_budget_used": budget.used,
        "sample_reserve": sample_reserve,
        "sample_bytes": sample_bytes(),
        "headers_walked": len(entries),
        "next_offset": resume_offset,
        "counts": counts,
        "geometry": geometry,
        "disk_radius": radius,
        "disk_radius_meaning": "forcing support |y|=165 on the cells.json grid, after the (level,i,j) box formula checked",
        "first_members": [index_record(entry) for entry in entries[:40]],
        "samples": picked,
        "formats": described,
        "best_unfetched": {
            label: {"name": item["name"], "size": item["size"]}
            for label, item in best.items()
            if label not in picked
        },
        "index": _rel_to(out_dir, index_path),
    }
    _atomic_json(os.path.join(out_dir, "live_probe_report.json"), report)
    _write_status(status_path, len(entries), int(report["next_offset"]), budget.used, counts)
    return report


def _write_status(path: str, entries: int, offset: int, used: int, counts: dict) -> None:
    line = "entries=%d offset=%d budget_used=%d ports=%d interior=%d exterior=%d\n" % (
        entries,
        offset,
        used,
        int(counts.get("ports", 0)),
        int(counts.get("interior", 0)),
        int(counts.get("exterior", 0)),
    )
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(line)


def _cmd_extend_index(args) -> int:
    budget = ByteBudget.load(args.ledger, cap=args.budget) if args.ledger else ByteBudget(cap=args.budget)
    backends = [
        HttpRangeBackend(budget=budget, timeout=args.timeout)
        for _ in range(args.workers)
    ]
    seen = {"n": 0}

    def _progress(entry: dict) -> None:
        seen["n"] += 1
        if seen["n"] % 200 != 0:
            return
        end = int(entry["data_offset"]) + _pad_size(int(entry["size"]))
        sys.stderr.write(
            "extend entries=%d next=%d budget=%d name=%s\n"
            % (seen["n"], end, budget.used, entry["name"])
        )
        sys.stderr.flush()

    try:
        result = extend_index(
            backends,
            args.out,
            start_offset=args.start_offset,
            max_entries=args.max_entries,
            batch=args.workers,
            on_entry=_progress,
            should_stop=lambda: budget.used + BLOCK > budget.cap,
        )
    finally:
        budget.flush()
    sys.stdout.write(
        "entries %d\nnext_offset %d\ncomplete %s\ndiscarded %d\nbudget_used %d\n"
        % (
            result["entries"],
            result["next_offset"],
            "yes" if result["complete"] else "no",
            result["speculative_discarded"],
            budget.used,
        )
    )
    return 0


def _cmd_build_index(args) -> int:
    budget = ByteBudget(cap=args.budget)
    if args.local_part:
        sizes = []
        for path in args.local_part:
            sizes.append(os.path.getsize(path))
        backend = LocalFileBackend(list(args.local_part), tuple(sizes))
        stream = VirtualSplitStream(backend, tuple(sizes))
    else:
        backend = HttpRangeBackend(budget=budget)
        stream = VirtualSplitStream(backend, PART_SIZES)
    try:
        count = build_index(
            stream,
            args.out,
            start_offset=args.start_offset,
            max_entries=args.max_entries,
        )
    finally:
        stream.close()
    sys.stdout.write("entries %d\nbudget_used %d\n" % (count, budget.used))
    return 0


def _cmd_query_index(args) -> int:
    record = query_index(args.index, args.name)
    sys.stdout.write(json.dumps(record, indent=2, sort_keys=True))
    sys.stdout.write("\n")
    return 0


def _cmd_extract(args) -> int:
    if args.index and args.name:
        entry = query_index(args.index, args.name)
    else:
        require(args.name and args.global_offset is not None and args.size is not None,
                "extract needs --index and --name, or --name --global-offset --size")
        part_start, part_offset = locate(args.global_offset, PART_SIZES)
        entry = {
            "name": args.name,
            "global_offset": args.global_offset,
            "data_offset": args.global_offset + BLOCK,
            "size": args.size,
            "header_size_field": args.size,
            "part_start": part_start,
            "part_offset": part_offset,
            "typeflag": "0",
            "mtime": 0,
        }
    budget = ByteBudget(cap=args.budget)
    if args.local_part:
        sizes = tuple(os.path.getsize(path) for path in args.local_part)
        backend = LocalFileBackend(list(args.local_part), sizes)
        stream = VirtualSplitStream(backend, sizes)
    else:
        backend = HttpRangeBackend(budget=budget)
        stream = VirtualSplitStream(backend, PART_SIZES)
    try:
        digest = extract_member(
            stream,
            entry,
            args.out,
            verify_sha256=not args.no_sha256,
            expected_sha256=args.expected_sha256,
        )
    finally:
        stream.close()
    sys.stdout.write("%s  %s\n" % (digest, args.out))
    return 0


def _cmd_probe(args) -> int:
    report = run_probe(
        out_dir=args.out_dir,
        budget_cap=args.budget,
        max_entries=args.max_entries,
        sample_reserve=args.sample_reserve,
    )
    sys.stdout.write(
        "probe entries=%d budget_used=%d samples=%d\n"
        % (report["headers_walked"], report["byte_budget_used"], len(report["samples"]))
    )
    return 0


def main(argv: Optional[list[str]] = None) -> int:
    if argv is None:
        argv = sys.argv[1:]
    if not argv or argv == ["selftest"]:
        return run_selftest()
    parser = argparse.ArgumentParser(prog="ns_cert_stream")
    sub = parser.add_subparsers(dest="cmd", required=True)

    extend = sub.add_parser("extend_index")
    extend.add_argument("--out", required=True)
    extend.add_argument("--start-offset", type=int, required=True)
    extend.add_argument("--max-entries", type=int, default=None)
    extend.add_argument("--budget", type=int, default=DEFAULT_PROBE_BUDGET)
    extend.add_argument("--ledger", default=None)
    extend.add_argument("--workers", type=int, default=12)
    extend.add_argument("--timeout", type=float, default=60.0)
    extend.set_defaults(func=_cmd_extend_index)

    build = sub.add_parser("build_index")
    build.add_argument("--out", required=True)
    build.add_argument("--start-offset", type=int, default=0)
    build.add_argument("--max-entries", type=int, default=None)
    build.add_argument("--budget", type=int, default=DEFAULT_PROBE_BUDGET)
    build.add_argument("--local-part", action="append", default=[])
    build.set_defaults(func=_cmd_build_index)

    query = sub.add_parser("query_index")
    query.add_argument("--index", required=True)
    query.add_argument("--name", required=True)
    query.set_defaults(func=_cmd_query_index)

    extract = sub.add_parser("extract")
    extract.add_argument("--index", default=None)
    extract.add_argument("--name", default=None)
    extract.add_argument("--global-offset", type=int, default=None)
    extract.add_argument("--size", type=int, default=None)
    extract.add_argument("--out", required=True)
    extract.add_argument("--budget", type=int, default=DEFAULT_PROBE_BUDGET)
    extract.add_argument("--expected-sha256", default=None)
    extract.add_argument("--no-sha256", action="store_true")
    extract.add_argument("--local-part", action="append", default=[])
    extract.set_defaults(func=_cmd_extract)

    probe = sub.add_parser("probe")
    probe.add_argument("--out-dir", required=True)
    probe.add_argument("--budget", type=int, default=DEFAULT_PROBE_BUDGET)
    probe.add_argument("--max-entries", type=int, default=36000)
    probe.add_argument("--sample-reserve", type=int, default=DEFAULT_SAMPLE_RESERVE)
    probe.set_defaults(func=_cmd_probe)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
