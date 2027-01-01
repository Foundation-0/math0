#!/usr/bin/env python3
"""Zero-bloat streaming shard indexer and lossless frame codec CLI.

Provides offline byte-range lookup across the recorded 7,643-member header
index of alpha1.tar (tristanbuckmaster/navier-stokes-certificate), lossless
frame-chunked encoding/decoding with per-frame SHA-256 and Merkle-root
verification, and a deterministic offline self-test with synthetic multi-class
tar benchmarks and fail-closed tamper checks.
"""

from __future__ import annotations

import argparse
import bz2
import gzip
import hashlib
import io
import json
import lzma
import math
import os
import struct
import sys
import tarfile
import tempfile
import zlib
from pathlib import Path


ROOT = Path(__file__).resolve().parent
DEFAULT_INDEX = ROOT / "header_index.ndjson.gz"
DEFAULT_SUMMARY = ROOT / "header_census_summary.json"
DEFAULT_E2E = ROOT / "e2e_report.json"

DATASET_BASE = (
    "https://huggingface.co/datasets/tristanbuckmaster/"
    "navier-stokes-certificate/resolve/main/alpha1.tar.part"
)
PART_SIZES = (
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    192_896_250_880,
)
TOTAL_ARCHIVE_BYTES = sum(PART_SIZES)
HOLD_SPLINES_NAME = "alpha1/count/hold_splines.npz"
HOLD_SPLINES_OFFSET = 30_943_744
HOLD_SPLINES_SIZE = 8_709_620_354
MAGIC = b"NSZ1"
DEFAULT_FRAME_BYTES = 65_536
MAX_FRAME_BYTES = 64 * 1024 * 1024
MAX_MANIFEST_BYTES = 64 * 1024 * 1024
MAX_COMP_FRAME_BYTES = MAX_FRAME_BYTES + MAX_FRAME_BYTES // 10 + 1024 * 1024


class CodecError(RuntimeError):
    """Fail-closed codec or manifest verification error."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CodecError(message)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def merkle_root(digests: list[str]) -> str:
    if not digests:
        return sha256_bytes(b"")
    layer = [bytes.fromhex(item) for item in digests]
    while len(layer) > 1:
        nxt = []
        for idx in range(0, len(layer), 2):
            left = layer[idx]
            right = layer[idx + 1] if idx + 1 < len(layer) else left
            nxt.append(hashlib.sha256(left + right).digest())
        layer = nxt
    return layer[0].hex()


def global_range_to_parts(offset: int, length: int) -> list[dict]:
    require(offset >= 0 and length >= 0, "negative byte range")
    require(offset + length <= TOTAL_ARCHIVE_BYTES, "byte range exceeds archive size")
    if length == 0:
        return []
    spans = []
    remaining = length
    cursor = offset
    part_base = 0
    for idx, part_len in enumerate(PART_SIZES):
        part_end = part_base + part_len
        if cursor < part_end and remaining > 0:
            local_start = cursor - part_base
            take = min(remaining, part_end - cursor)
            local_end = local_start + take - 1
            spans.append({
                "part": idx,
                "url": "%s%02d" % (DATASET_BASE, idx),
                "range_header": "bytes=%d-%d" % (local_start, local_end),
                "local_start": local_start,
                "local_end": local_end,
                "bytes": take,
            })
            cursor += take
            remaining -= take
        part_base = part_end
    require(remaining == 0, "unconsumed bytes in range mapping")
    return spans


def load_header_index(index_path: Path) -> list[dict]:
    require(index_path.is_file(), "header index file is missing: " + str(index_path))
    rows = []
    opener = gzip.open if index_path.suffix == ".gz" else open
    with opener(index_path, "rt", encoding="utf-8") as handle:
        for line in handle:
            text = line.strip()
            if text:
                rows.append(json.loads(text))
    return rows


def compress_frame(data: bytes, codec: str) -> bytes:
    if codec == "zlib":
        return zlib.compress(data, level=9)
    if codec == "bz2":
        return bz2.compress(data, compresslevel=9)
    if codec == "lzma":
        return lzma.compress(data, preset=6)
    raise CodecError("unsupported codec: " + codec)


def decompress_frame(data: bytes, codec: str, expected_size: int) -> bytes:
    require(1 <= expected_size <= MAX_FRAME_BYTES, "decoded frame limit")
    try:
        if codec == "zlib":
            decoder = zlib.decompressobj()
        elif codec == "bz2":
            decoder = bz2.BZ2Decompressor()
        elif codec == "lzma":
            decoder = lzma.LZMADecompressor(memlimit=256 * 1024 * 1024)
        else:
            raise CodecError("unsupported codec: " + codec)
        plain = decoder.decompress(data, expected_size + 1)
        require(len(plain) == expected_size, "decoded frame size mismatch")
        require(decoder.eof and not decoder.unused_data, "incomplete or trailing compressed stream")
        return plain
    except (ValueError, OSError, EOFError, zlib.error, lzma.LZMAError) as exc:
        raise CodecError("frame decompression failed: " + str(exc)) from exc


def reject_alias(input_path: Path, output_path: Path) -> None:
    require(input_path.resolve() != output_path.resolve(), "input and output alias")
    if output_path.exists():
        require(not os.path.samefile(input_path, output_path), "input and output alias")


def temporary_output(output_path: Path):
    return tempfile.NamedTemporaryFile(mode="wb", dir=output_path.parent,
                                       prefix=".nsz-", delete=False)


def encode_file(
    input_path: Path,
    output_path: Path,
    codec: str = "lzma",
    frame_bytes: int = DEFAULT_FRAME_BYTES,
) -> dict:
    require(codec in ("zlib", "bz2", "lzma"), "unsupported codec: " + codec)
    require(1 <= frame_bytes <= MAX_FRAME_BYTES, "frame_bytes out of bounds")
    require(input_path.is_file(), "input file not found: " + str(input_path))

    reject_alias(input_path, output_path)
    whole_hasher = hashlib.sha256()
    frame_hashes = []
    raw_sizes = []
    comp_frames = []
    raw_total = 0

    with input_path.open("rb") as src:
        while True:
            chunk = src.read(frame_bytes)
            if not chunk:
                break
            raw_total += len(chunk)
            whole_hasher.update(chunk)
            frame_hashes.append(sha256_bytes(chunk))
            raw_sizes.append(len(chunk))
            comp_frames.append(compress_frame(chunk, codec))

    manifest = {
        "schema": "nsz.frame.manifest.v1",
        "codec": codec,
        "frame_bytes": frame_bytes,
        "frames": len(comp_frames),
        "raw_bytes": raw_total,
        "compressed_payload_bytes": sum(len(item) for item in comp_frames),
        "raw_sha256": whole_hasher.hexdigest(),
        "merkle_root": merkle_root(frame_hashes),
        "frame_raw_sizes": raw_sizes,
        "frame_comp_sizes": [len(item) for item in comp_frames],
        "frame_comp_sha256": [sha256_bytes(item) for item in comp_frames],
        "frame_sha256": frame_hashes,
    }
    manifest_bytes = json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("utf-8")
    require(len(manifest_bytes) <= MAX_MANIFEST_BYTES, "manifest too large")
    temp_path = None
    try:
        with temporary_output(output_path) as dst:
            temp_path = Path(dst.name)
            dst.write(MAGIC)
            dst.write(struct.pack("<I", len(manifest_bytes)))
            dst.write(manifest_bytes)
            for frame in comp_frames:
                require(len(frame) <= MAX_COMP_FRAME_BYTES, "compressed frame too large")
                dst.write(frame)
        total_out = temp_path.stat().st_size
        reject_alias(input_path, output_path)
        os.replace(temp_path, output_path)
    finally:
        if temp_path is not None:
            temp_path.unlink(missing_ok=True)
    manifest["container_bytes"] = total_out
    manifest["ratio_hundredths"] = (
        (raw_total * 100 + total_out // 2) // total_out if total_out > 0 else 0
    )
    return manifest


def decode_or_verify(input_path: Path, output_path: Path | None = None,
                     expected_sha256: str | None = None) -> dict:
    require(input_path.is_file(), "container file not found: " + str(input_path))
    if output_path is not None:
        reject_alias(input_path, output_path)
    if expected_sha256 is not None:
        require(len(expected_sha256) == 64 and all(c in "0123456789abcdefABCDEF"
                for c in expected_sha256), "invalid expected sha256")
        expected_sha256 = expected_sha256.lower()
    temp_path = None
    out_handle = None
    try:
        with input_path.open("rb") as src:
            require(src.read(4) == MAGIC, "invalid container magic")
            length_bytes = src.read(4)
            require(len(length_bytes) == 4, "truncated manifest length")
            manifest_len = struct.unpack("<I", length_bytes)[0]
            require(1 <= manifest_len <= MAX_MANIFEST_BYTES, "manifest length out of bounds")
            manifest_raw = src.read(manifest_len)
            require(len(manifest_raw) == manifest_len, "truncated manifest body")
            manifest = json.loads(manifest_raw.decode("utf-8"))
            require(manifest.get("schema") == "nsz.frame.manifest.v1", "unsupported manifest schema")
            codec = manifest["codec"]
            require(codec in ("zlib", "bz2", "lzma"), "unsupported codec")
            frame_count = manifest["frames"]
            raw_sizes = manifest["frame_raw_sizes"]
            comp_sizes = manifest["frame_comp_sizes"]
            comp_hashes = manifest["frame_comp_sha256"]
            frame_hashes = manifest["frame_sha256"]
            require(type(frame_count) is int and frame_count >= 0, "invalid frame count")
            require(
                len(raw_sizes) == frame_count
                and len(comp_sizes) == frame_count
                and len(comp_hashes) == frame_count
                and len(frame_hashes) == frame_count,
                "manifest frame arrays length mismatch",
            )
            frame_bytes = manifest["frame_bytes"]
            require(type(frame_bytes) is int and 1 <= frame_bytes <= MAX_FRAME_BYTES,
                    "frame_bytes out of bounds")
            require(all(type(n) is int and 1 <= n <= frame_bytes for n in raw_sizes),
                    "raw frame sizes out of bounds")
            require(all(type(n) is int and 1 <= n <= MAX_COMP_FRAME_BYTES for n in comp_sizes),
                    "compressed frame sizes out of bounds")
            require(sum(comp_sizes) == manifest["compressed_payload_bytes"],
                    "compressed payload size mismatch")
            require(sum(raw_sizes) == manifest["raw_bytes"], "raw payload size mismatch")
            require(merkle_root(frame_hashes) == manifest["merkle_root"], "merkle root mismatch")

            whole_hasher = hashlib.sha256()
            raw_total = 0
            if output_path is not None:
                out_handle = temporary_output(output_path)
                temp_path = Path(out_handle.name)
            for idx in range(frame_count):
                comp = src.read(comp_sizes[idx])
                require(len(comp) == comp_sizes[idx], "truncated frame payload")
                require(sha256_bytes(comp) == comp_hashes[idx], "compressed frame sha256 mismatch")
                plain = decompress_frame(comp, codec, raw_sizes[idx])
                require(sha256_bytes(plain) == frame_hashes[idx], "decoded frame sha256 mismatch")
                whole_hasher.update(plain)
                raw_total += len(plain)
                if out_handle is not None:
                    out_handle.write(plain)
            require(src.read(1) == b"", "unexpected trailing bytes after final frame")
        require(raw_total == manifest["raw_bytes"], "decoded total byte count mismatch")
        actual_sha256 = whole_hasher.hexdigest()
        require(actual_sha256 == manifest["raw_sha256"], "decoded whole-stream sha256 mismatch")
        if expected_sha256 is not None:
            require(actual_sha256 == expected_sha256, "external expected sha256 mismatch")
        if out_handle is not None:
            out_handle.close()
            reject_alias(input_path, output_path)
            os.replace(temp_path, output_path)
        return manifest
    finally:
        if out_handle is not None:
            out_handle.close()
        if temp_path is not None:
            temp_path.unlink(missing_ok=True)


def classify_member(name: str) -> str:
    if name == HOLD_SPLINES_NAME:
        return "hold_splines"
    if name.startswith("alpha1/count/holds/"):
        return "holds"
    if name.startswith("alpha1/count/models/"):
        return "models"
    if name.startswith("alpha1/count/ports/"):
        return "ports"
    return "other"


def verify_recorded_index(index_path: Path, summary_path: Path) -> dict:
    rows = load_header_index(index_path)
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    require(len(rows) == int(summary["index_entries"]), "index entry count mismatch")
    seen = set()
    prev_off = -1
    cat_files = {"other": 0, "hold_splines": 0, "holds": 0, "models": 0, "ports": 0}
    cat_bytes = {"other": 0, "hold_splines": 0, "holds": 0, "models": 0, "ports": 0}
    hold_row = None
    port_row = None
    for row in rows:
        name = row["name"]
        require(name not in seen, "duplicate member in header index: " + name)
        seen.add(name)
        off = int(row["global_offset"])
        size = int(row["size"])
        require(off > prev_off, "non-monotonic global offset")
        prev_off = off
        cat = classify_member(name)
        cat_files[cat] += 1
        cat_bytes[cat] += size
        if name == HOLD_SPLINES_NAME:
            hold_row = row
        if name == "alpha1/count/ports/000/14_0_10.npz":
            port_row = row

    require(hold_row is not None, "hold_splines entry missing from index")
    require(int(hold_row["global_offset"]) == HOLD_SPLINES_OFFSET, "hold_splines offset mismatch")
    require(int(hold_row["size"]) == HOLD_SPLINES_SIZE, "hold_splines size mismatch")
    require(int(hold_row["header_size_field"]) == 0, "hold_splines ustar size field should be 0")
    require(port_row is not None, "reference interior port entry missing from index")
    require(int(port_row["size"]) == 1_803_648, "reference interior port size mismatch")

    for cat, expected in summary["categories"].items():
        require(cat_files[cat] == int(expected["files"]), "category file count mismatch: " + cat)
        require(cat_bytes[cat] == int(expected["bytes"]), "category byte sum mismatch: " + cat)

    port_spans = global_range_to_parts(int(port_row["data_offset"]), int(port_row["size"]))
    require(len(port_spans) == 1 and port_spans[0]["part"] == 0, "reference port span")
    cross_spans = global_range_to_parts(194_999_999_000, 2_000)
    require(
        len(cross_spans) == 2
        and cross_spans[0]["part"] == 0
        and cross_spans[0]["bytes"] == 1_000
        and cross_spans[1]["part"] == 1
        and cross_spans[1]["bytes"] == 1_000,
        "cross-part range split failed",
    )
    return {
        "entries": len(rows),
        "payload_bytes": sum(cat_bytes.values()),
        "port_files": cat_files["ports"],
        "port_bytes": cat_bytes["ports"],
    }


def verify_recorded_e2e(e2e_path: Path) -> dict:
    data = json.loads(e2e_path.read_text(encoding="utf-8"))
    require(data.get("result") == "PASS", "recorded e2e report did not pass")
    members = data.get("real_members", [])
    require(len(members) == 13, "expected 13 real members in e2e report")
    port = next((m for m in members if m["name"] == "alpha1/count/ports/000/14_0_10.npz"), None)
    require(port is not None and int(port["size"]) == 1_803_648, "e2e reference port missing")
    codecs = data.get("codecs", [])
    require(len(codecs) == 2, "expected 2 codecs in e2e report")
    roots = {entry["merkle_root"] for entry in codecs}
    tars = {entry["tar_sha256"] for entry in codecs}
    require(len(roots) == 1 and len(tars) == 1, "e2e codec tar/merkle mismatch")
    return {
        "real_members": len(members),
        "tar_bytes": int(codecs[0]["tar_bytes"]),
        "tar_sha256": codecs[0]["tar_sha256"],
        "merkle_root": codecs[0]["merkle_root"],
    }


def build_synthetic_shard_tar(dest: Path) -> tuple[int, str]:
    """Build a deterministic multi-class tar matching certificate payload types."""
    bool_mask = bytes([0] * 120_000 + [1, 0, 0, 0] * 250 + [0] * 10_000)
    hold_buf = bytearray()
    for idx in range(16_384):
        val = 0.0 if (idx % 5) else math.sin(idx * 0.01)
        hold_buf.extend(struct.pack("<ff", val, 0.0))
    cell_json = json.dumps(
        [{"level": 14, "i": idx, "j": (idx * 3) % 31, "ports": 21 + (idx % 17)} for idx in range(512)],
        sort_keys=True,
    ).encode("utf-8")
    port_buf = bytearray()
    state = 0x123456789ABCDEF0
    for _ in range(16_384):
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        mant = (state >> 11) / float(1 << 53)
        port_buf.extend(struct.pack("<d", mant - 0.5))

    payloads = (
        ("alpha1/synthetic/bool_mask.bin", bool_mask),
        ("alpha1/synthetic/sparse_hold_c64.bin", bytes(hold_buf)),
        ("alpha1/synthetic/cells_meta.json", cell_json),
        ("alpha1/synthetic/dense_port_f64.bin", bytes(port_buf)),
    )
    with tarfile.open(dest, "w", format=tarfile.PAX_FORMAT) as archive:
        for name, data in payloads:
            info = tarfile.TarInfo(name=name)
            info.size = len(data)
            info.mtime = 1798329600
            info.uid = 0
            info.gid = 0
            info.uname = ""
            info.gname = ""
            archive.addfile(info, io.BytesIO(data))
    raw = dest.read_bytes()
    return len(raw), sha256_bytes(raw)


def codec_regressions(tmp: Path) -> None:
    data = b"A" * 1024 + b"B" * 1024
    source = tmp / "regression-source"
    source.write_bytes(data)
    for codec in ("zlib", "bz2", "lzma"):
        container = tmp / ("regression-" + codec + ".nsz")
        encode_file(source, container, codec, 1024)
        original = container.read_bytes()
        def must_reject(action):
            try:
                action()
            except CodecError:
                return
            raise CodecError("expected rejection")
        must_reject(lambda: encode_file(source, source, codec))
        must_reject(lambda: decode_or_verify(container, container))
        require(container.read_bytes() == original and source.read_bytes() == data,
                "same-path operation damaged input")
        alias = tmp / ("regression-alias-" + codec)
        os.link(container, alias)
        must_reject(lambda: decode_or_verify(container, alias))
        require(alias.read_bytes() == original, "alias damaged")
        alias.unlink()
        bad = tmp / "regression-bad.nsz"
        bad.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
        dest = tmp / "regression-dest"
        dest.write_bytes(b"prior destination")
        must_reject(lambda: decode_or_verify(bad, dest))
        require(dest.read_bytes() == b"prior destination", "failed decode modified destination")
        dest.unlink()
        must_reject(lambda: decode_or_verify(bad, dest))
        require(not dest.exists(), "failed decode created destination")
        must_reject(lambda: decode_or_verify(container, dest, "0" * 64))
        require(not dest.exists(), "digest mismatch created destination")
        decode_or_verify(container, dest, sha256_bytes(data))
        require(dest.read_bytes() == data, "verified replacement failed")
        dest.unlink()
        must_reject(lambda: decompress_frame(compress_frame(data, codec), codec, 1))
        must_reject(lambda: decompress_frame(compress_frame(data, codec) + b"x", codec, len(data)))
        bad.write_bytes(MAGIC + struct.pack("<I", MAX_MANIFEST_BYTES + 1))
        must_reject(lambda: decode_or_verify(bad, dest))
        require(not list(tmp.glob(".nsz-*")), "temporary output leak")

def run_selftest() -> int:
    idx_info = verify_recorded_index(DEFAULT_INDEX, DEFAULT_SUMMARY)

    lines = [
        "index_entries %d" % idx_info["entries"],
        "index_payload_bytes %d" % idx_info["payload_bytes"],
        "index_interior_ports %d %d" % (idx_info["port_files"], idx_info["port_bytes"]),
    ]

    with tempfile.TemporaryDirectory() as tmp_name:
        tmp = Path(tmp_name)
        codec_regressions(tmp)
        tar_path = tmp / "synthetic_shard.tar"
        raw_bytes, raw_sha = build_synthetic_shard_tar(tar_path)
        lines.append("synthetic_tar_bytes %d sha256=%s" % (raw_bytes, raw_sha[:16]))

        for codec in ("zlib", "bz2", "lzma"):
            nsz_path = tmp / ("shard_" + codec + ".nsz")
            out_path = tmp / ("rebuilt_" + codec + ".tar")
            enc = encode_file(tar_path, nsz_path, codec=codec, frame_bytes=65_536)
            ver = decode_or_verify(nsz_path, output_path=None)
            dec = decode_or_verify(nsz_path, output_path=out_path)
            require(ver["merkle_root"] == enc["merkle_root"], "verify merkle mismatch")
            require(dec["raw_sha256"] == raw_sha, "decode sha256 mismatch")
            require(sha256_bytes(out_path.read_bytes()) == raw_sha, "rebuilt bytes mismatch")
            ratio = raw_bytes / float(enc["container_bytes"])
            lines.append(
                "codec %s raw=%d nsz=%d ratio=%.4f frames=%d merkle=%s"
                % (codec, raw_bytes, enc["container_bytes"], ratio, enc["frames"], enc["merkle_root"][:16])
            )

            # Tamper check: flip one byte in the last compressed frame and require failure.
            tampered = bytearray(nsz_path.read_bytes())
            tampered[-1] ^= 0x01
            bad_path = tmp / ("tampered_" + codec + ".nsz")
            bad_path.write_bytes(bytes(tampered))
            rejected = False
            try:
                decode_or_verify(bad_path, output_path=None)
            except CodecError:
                rejected = True
            require(rejected, "tampered frame was accepted for " + codec)

    lines.append("atomic_output_and_frame_limits_all_codecs 1")
    lines.append("tamper_rejection_all_codecs 1")
    lines.append("cross_part_range_split 1")
    lines.append("NS_CERT_CODEC_CLI_PASS")
    sys.stdout.write("\n".join(lines) + "\n")
    return 0


def cmd_lookup(args: argparse.Namespace) -> int:
    rows = load_header_index(Path(args.index))
    matches = []
    for row in rows:
        name = row["name"]
        if args.member and name == args.member:
            matches.append(row)
        elif args.prefix and name.startswith(args.prefix):
            matches.append(row)
        if len(matches) >= args.limit:
            break
    out = []
    for row in matches:
        out.append({
            "name": row["name"],
            "global_offset": row["global_offset"],
            "data_offset": row["data_offset"],
            "size": row["size"],
            "spans": global_range_to_parts(int(row["data_offset"]), int(row["size"])),
        })
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Streaming shard index and lossless .nsz codec CLI.")
    sub = parser.add_subparsers(dest="command")

    sub.add_parser("selftest", help="Run offline index consistency, synthetic codec round-trip, and tamper checks.")

    p_lookup = sub.add_parser("lookup", help="Resolve member byte ranges against Hugging Face parts.")
    p_lookup.add_argument("--index", default=str(DEFAULT_INDEX))
    p_lookup.add_argument("--member", default="")
    p_lookup.add_argument("--prefix", default="")
    p_lookup.add_argument("--limit", type=int, default=10)

    p_enc = sub.add_parser("encode", help="Encode a file into frame-chunked .nsz format.")
    p_enc.add_argument("--input", required=True)
    p_enc.add_argument("--output", required=True)
    p_enc.add_argument("--codec", choices=("zlib", "bz2", "lzma"), default="lzma")
    p_enc.add_argument("--frame-bytes", type=int, default=DEFAULT_FRAME_BYTES)

    p_dec = sub.add_parser("decode", help="Decode and bit-exact verify a .nsz container.")
    p_dec.add_argument("--input", required=True)
    p_dec.add_argument("--output", required=True)
    p_dec.add_argument("--expected-sha256", help="Trusted external SHA-256 of decoded bytes")

    p_ver = sub.add_parser("verify", help="Verify frame SHA-256, Merkle root, and stream SHA-256.")
    p_ver.add_argument("--input", required=True)
    p_ver.add_argument("--expected-sha256", help="Trusted external SHA-256 of decoded bytes")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    cmd = args.command or "selftest"
    if cmd == "selftest":
        return run_selftest()
    if cmd == "lookup":
        return cmd_lookup(args)
    if cmd == "encode":
        manifest = encode_file(Path(args.input), Path(args.output), args.codec, args.frame_bytes)
        sys.stdout.write(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        return 0
    if cmd == "decode":
        manifest = decode_or_verify(Path(args.input), Path(args.output), args.expected_sha256)
        sys.stdout.write(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        return 0
    if cmd == "verify":
        manifest = decode_or_verify(Path(args.input), None, args.expected_sha256)
        sys.stdout.write(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        return 0
    raise CodecError("unknown command: " + str(cmd))


if __name__ == "__main__":
    raise SystemExit(main())
