"""
Shared Fail-Closed Safe I/O and Exact-Arithmetic Guards.

Zero-dependency Python 3 stdlib. Zero bare asserts, zero float literals,
ancestor-to-leaf O_NOFOLLOW | O_DIRECTORY traversal + fstat regular-file verification,
atomic temp+fsync+os.replace LF writes, and strict JSON duplicate-key/float rejection.
"""
from __future__ import annotations

import errno
import hashlib
import json
import os
from pathlib import Path
import stat
from typing import Any


MAX_SAFE_FILE_BYTES = 8 * 1024 * 1024
_DIR_OPEN_FLAGS = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
_FILE_READ_FLAGS = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
_TMP_WRITE_FLAGS = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)


class ExactMathError(ValueError):
    """Fail-closed validation or mathematical check error (never stripped by -O)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    """Explicit non-assert runtime guard."""
    if not cond:
        raise ExactMathError(code, message)


def check_safe_path(path: Path) -> None:
    """Reject non-Path, NUL bytes, lone surrogates, and '..' traversal components."""
    require_ok(isinstance(path, Path), "INVALID_PATH_TYPE", "path must be pathlib.Path")
    raw_str = os.fspath(path)
    require_ok(len(raw_str) > 0, "INVALID_PATH_EMPTY", "path cannot be empty")
    require_ok("\x00" not in raw_str, "INVALID_PATH_NUL", "NUL byte in path")
    require_ok(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in raw_str),
        "INVALID_PATH_SURROGATE",
        "lone surrogate in path",
    )
    require_ok(".." not in path.parts, "INVALID_PATH_PARENT_REF", "parent traversal '..' forbidden in safe path")


def _absolute_parts_no_resolve(dir_path: Path) -> tuple[str, ...]:
    check_safe_path(dir_path)
    if dir_path.is_absolute():
        return dir_path.parts
    try:
        dot_st = os.stat(".")
        phys_cwd = Path(os.getcwd())
    except OSError as exc:
        raise ExactMathError("INVALID_CWD", f"working directory unavailable: {exc}") from exc
    require_ok(".." not in phys_cwd.parts, "INVALID_CWD", "cwd cannot contain '..'")
    cwd = phys_cwd
    raw_pwd = os.environ.get("PWD")
    if (
        isinstance(raw_pwd, str)
        and raw_pwd.startswith("/")
        and "\x00" not in raw_pwd
        and not any(0xD800 <= ord(ch) <= 0xDFFF for ch in raw_pwd)
    ):
        pwd_path = Path(raw_pwd)
        if ".." not in pwd_path.parts:
            try:
                pwd_st = os.stat(pwd_path)
                if (pwd_st.st_dev, pwd_st.st_ino) == (dot_st.st_dev, dot_st.st_ino):
                    cwd = pwd_path
            except OSError:
                # Ignore missing/stale $PWD and fall back to verified physical cwd.
                pass
    rel_parts = tuple(p for p in dir_path.parts if p not in ("", "."))
    return cwd.parts + rel_parts


def open_dir_nofollow(dir_path: Path) -> int:
    """
    Open `dir_path` by walking every component from `/` with O_DIRECTORY | O_NOFOLLOW.
    Rejects any symlink anywhere in the ancestor chain without TOCTOU path resolution.
    """
    parts = _absolute_parts_no_resolve(dir_path)
    require_ok(len(parts) >= 1 and parts[0] == "/", "INVALID_PATH_ROOT", f"expected rooted path: {dir_path}")
    eloop = getattr(errno, "ELOOP", 40)
    cur_fd = -1
    try:
        cur_fd = os.open("/", _DIR_OPEN_FLAGS)
        for part in parts[1:]:
            if part in ("", "."):
                continue
            try:
                nxt_fd = os.open(part, _DIR_OPEN_FLAGS, dir_fd=cur_fd)
            except OSError as exc:
                if getattr(exc, "errno", None) == eloop:
                    raise ExactMathError("SYMLINK_FORBIDDEN", f"ancestor symlink rejected: {part}") from exc
                try:
                    if stat.S_ISLNK(os.lstat(part, dir_fd=cur_fd).st_mode):
                        raise ExactMathError("SYMLINK_FORBIDDEN", f"ancestor symlink rejected: {part}") from exc
                except OSError:
                    pass
                raise ExactMathError("DIR_OPEN_ERROR", f"cannot open directory {part}: {exc}") from exc
            os.close(cur_fd)
            cur_fd = nxt_fd
        st = os.fstat(cur_fd)
        require_ok(stat.S_ISDIR(st.st_mode), "DIR_NOT_DIRECTORY", f"not a directory: {dir_path.name}")
        out_fd = cur_fd
        cur_fd = -1
        return out_fd
    finally:
        if cur_fd >= 0:
            os.close(cur_fd)


def check_dir_nofollow(dir_path: Path) -> None:
    """Verify `dir_path` and every ancestor component are real non-symlink directories."""
    fd = open_dir_nofollow(dir_path)
    os.close(fd)


def read_regular_utf8_nofollow(
    path: Path,
    *,
    max_bytes: int = MAX_SAFE_FILE_BYTES,
    allow_crlf: bool = False,
) -> tuple[str, str]:
    """Read regular UTF-8 file using ancestor O_DIRECTORY|O_NOFOLLOW walk + leaf O_NOFOLLOW + fstat."""
    check_safe_path(path)
    require_ok(bool(path.name) and path.name not in (".", "/"), "INVALID_FILE_NAME", f"invalid file path: {path}")
    eloop = getattr(errno, "ELOOP", 40)
    parent_fd = open_dir_nofollow(path.parent)
    fd = -1
    try:
        try:
            fd = os.open(path.name, _FILE_READ_FLAGS, dir_fd=parent_fd)
        except OSError as exc:
            if getattr(exc, "errno", None) == eloop:
                raise ExactMathError("SYMLINK_FORBIDDEN", f"symlink rejected: {path.name}") from exc
            raise ExactMathError("FILE_OPEN_ERROR", f"cannot open {path.name}: {exc}") from exc
    finally:
        os.close(parent_fd)

    chunks: list[bytes] = []
    total = 0
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "FILE_NOT_REGULAR", f"not a regular file: {path.name}")
        require_ok(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"file exceeds {max_bytes} B: {path.name}")
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"file exceeds {max_bytes} B: {path.name}")
            chunks.append(buf)
    finally:
        os.close(fd)

    raw = b"".join(chunks)
    if not allow_crlf:
        require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR/CRLF forbidden in {path.name}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ExactMathError("INVALID_UTF8", f"invalid UTF-8 in {path.name}: {exc}") from exc
    require_ok(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in text),
        "INVALID_UTF8",
        f"lone surrogate in {path.name}",
    )
    return text, hashlib.sha256(raw).hexdigest()


def _check_no_surrogates_tree(obj: Any) -> None:
    stack: list[tuple[Any, int]] = [(obj, 0)]
    while stack:
        item, depth = stack.pop()
        require_ok(depth <= 256, "JSON_DEPTH_EXCEEDED", "JSON nesting depth exceeded")
        if isinstance(item, str):
            require_ok(
                not any(0xD800 <= ord(ch) <= 0xDFFF for ch in item),
                "JSON_LONE_SURROGATE",
                "lone surrogate in JSON string",
            )
        elif isinstance(item, dict):
            for k, v in item.items():
                stack.append((k, depth + 1))
                stack.append((v, depth + 1))
        elif isinstance(item, list):
            for v in item:
                stack.append((v, depth + 1))


def parse_strict_json_nofollow(
    path: Path,
    *,
    allow_float: bool = False,
    allow_crlf: bool = False,
) -> dict[str, Any]:
    """Load strict JSON object rejecting duplicate keys, NaN/Inf, and floats when disallowed."""
    text, _ = read_regular_utf8_nofollow(path, allow_crlf=allow_crlf)
    require_ok(len(text.strip()) > 0, "EMPTY_JSON", f"empty JSON file: {path.name}")

    def _reject_const(tok: str) -> Any:
        raise ExactMathError("JSON_CONSTANT_FORBIDDEN", f"non-JSON constant forbidden: {tok!r}")

    def _reject_float(tok: str) -> Any:
        raise ExactMathError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {tok!r}")

    def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ExactMathError("JSON_DUPLICATE_KEY", f"duplicate key in {path.name}: {k!r}")
            out[k] = v
        return out

    kwargs: dict[str, Any] = {
        "parse_constant": _reject_const,
        "object_pairs_hook": _no_dup_pairs,
    }
    if not allow_float:
        kwargs["parse_float"] = _reject_float

    try:
        data = json.loads(text, **kwargs)
    except ExactMathError:
        raise
    except Exception as exc:
        raise ExactMathError("JSON_SYNTAX_ERROR", f"JSON parse failure in {path.name}: {exc}") from exc
    _check_no_surrogates_tree(data)
    require_ok(isinstance(data, dict), "JSON_ROOT_NOT_OBJECT", f"root must be JSON object: {path.name}")
    return data


def write_lf_text(path: Path, text: str, *, max_bytes: int = MAX_SAFE_FILE_BYTES) -> None:
    """
    Write UTF-8 LF-only file atomically within target directory via ancestor O_NOFOLLOW walk,
    target regular-file/symlink check, surrogate & size guards, O_CREAT|O_EXCL|O_NOFOLLOW temp
    file + fsync + dir_fd os.replace.
    """
    check_safe_path(path)
    require_ok(bool(path.name) and path.name not in (".", "/"), "INVALID_FILE_NAME", f"invalid file path: {path}")
    require_ok(isinstance(text, str), "INVALID_TEXT_TYPE", "text must be str")
    require_ok(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in text),
        "INVALID_UTF8",
        f"lone surrogate in output text for {path.name}",
    )
    norm = text.replace("\r\n", "\n").replace("\r", "\n")
    raw = norm.encode("utf-8")
    require_ok(len(raw) <= max_bytes, "FILE_TOO_LARGE", f"output exceeds {max_bytes} B: {path.name}")

    parent_fd = open_dir_nofollow(path.parent)
    tmp_name: str | None = None
    tmp_fd = -1
    try:
        try:
            st = os.lstat(path.name, dir_fd=parent_fd)
            require_ok(not stat.S_ISLNK(st.st_mode), "SYMLINK_FORBIDDEN", f"refusing to overwrite symlink: {path.name}")
            require_ok(stat.S_ISREG(st.st_mode), "FILE_NOT_REGULAR", f"target is not a regular file: {path.name}")
        except FileNotFoundError:
            pass

        pid = os.getpid()
        eexist = getattr(errno, "EEXIST", 17)
        for attempt in range(1024):
            cand = f".{path.name}.{pid}.{attempt}.tmp"
            try:
                tmp_fd = os.open(cand, _TMP_WRITE_FLAGS, 0o644, dir_fd=parent_fd)
                tmp_name = cand
                break
            except OSError as exc:
                if getattr(exc, "errno", None) == eexist:
                    continue
                raise ExactMathError("WRITE_TMP_OPEN_ERROR", f"cannot create temp file for {path.name}: {exc}") from exc
        require_ok(tmp_name is not None and tmp_fd >= 0, "WRITE_TMP_EXHAUSTED", f"could not allocate temp file for {path.name}")

        view = memoryview(raw)
        written = 0
        while written < len(raw):
            n_out = os.write(tmp_fd, view[written:])
            require_ok(n_out > 0, "WRITE_SHORT", f"short write to {path.name}")
            written += n_out
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1

        os.replace(tmp_name, path.name, src_dir_fd=parent_fd, dst_dir_fd=parent_fd)
        tmp_name = None
        try:
            os.fsync(parent_fd)
        except OSError as exc:
            ignored_fsync = {
                getattr(errno, "EINVAL", 22),
                getattr(errno, "EROFS", 30),
                getattr(errno, "ENOTSUP", 95),
                getattr(errno, "EOPNOTSUPP", 95),
            }
            if getattr(exc, "errno", None) not in ignored_fsync:
                raise ExactMathError("DIR_FSYNC_ERROR", f"parent directory fsync failed for {path.name}: {exc}") from exc
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=parent_fd)
            except OSError:
                pass
        os.close(parent_fd)
