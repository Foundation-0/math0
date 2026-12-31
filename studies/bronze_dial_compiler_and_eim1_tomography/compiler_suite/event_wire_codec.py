#!/usr/bin/env python3
"""Step 6: adaptive wire codec for 20-channel event traces (rows of byte-sized cells).

Frame: magic 'BD', mode, channels, row count (u32), body, CRC32. 12 bytes of overhead.
  mode 1 MASK  one 20-bit channel mask per row, bit-packed LSB first, then the non-zero cells in row order. No decompression step;
               masks sit at a fixed bit offset, so activity queries read the wire directly.
  mode 2 ZLIB  zlib level 9 of the raw cells. Smallest here, but needs an inflate step before any query.
  mode 0 RAW   fallback, so a frame never grows by more than 12 bytes.

  event_wire_codec.py encode TRACE.txt OUT.bin [--policy query|bytes]      event_wire_codec.py info FILE.bin      ... selftest
"""
import argparse, os, re, struct, sys, zlib
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from suite_common import LCG, Checks, SpecError, cdiv, need, refuses

CH = 20
HEAD = struct.Struct("<2sBBI")
CRC = struct.Struct("<I")
RAW, MASK, ZLIB = 0, 1, 2
MODE_NAMES = ("RAW", "MASK", "ZLIB")


def mask_body(cells):
    """cells: uint8 array (rows, CH). Bit-parallel: no loop over cells."""
    return np.packbits((cells != 0).ravel(), bitorder="little").tobytes() + cells[cells != 0].tobytes()


def as_cells(rows):
    try:
        x = np.array(rows, dtype=np.int64).reshape(-1, CH) if len(rows) == 0 else np.array(rows, dtype=np.int64)
    except (ValueError, TypeError, OverflowError):
        raise SpecError("rows must be equal-length lists of integers") from None
    need(x.ndim == 2 and x.shape[1] == CH and (x >= 0).all() and (x < 256).all(), f"rows must be {CH} cells in 0..255")
    return x.astype(np.uint8)


def frame(mode, n, body):
    blob = HEAD.pack(b"BD", mode, CH, n) + body
    return blob + CRC.pack(zlib.crc32(blob))


def encode(rows, policy="query"):
    """policy query: MASK unless RAW is smaller. policy bytes: whichever of the three is smallest (ties go to the simpler one)."""
    need(policy in ("query", "bytes"), "policy must be query or bytes")
    x = as_cells(rows)
    body = [(RAW, x.tobytes()), (MASK, mask_body(x))]
    if policy == "bytes":
        body.append((ZLIB, zlib.compress(x.tobytes(), 9)))
    mode, best = min(body, key=lambda z: len(z[1]))
    return frame(mode, len(x), best)


def choose_policy(raw_bytes, mask_bytes, zlib_bytes, link_ns_per_byte, inflate_ns_per_raw_byte):
    """Latency rule with caller-measured costs: compress iff the link time saved exceeds the inflate time added."""
    return "bytes" if (mask_bytes - zlib_bytes) * link_ns_per_byte > raw_bytes * inflate_ns_per_raw_byte else "query"


def open_frame(blob):
    """Check the frame and return (mode, rows, body)."""
    need(len(blob) >= HEAD.size + CRC.size, "truncated header")
    need(zlib.crc32(blob[:-4]) == CRC.unpack(blob[-4:])[0], "CRC mismatch")
    magic, mode, ch, n = HEAD.unpack_from(blob)
    need(magic == b"BD" and mode in (RAW, MASK, ZLIB) and ch == CH, "unknown format")
    return mode, n, blob[HEAD.size:-4]


def masks_of(n, body):
    """The (n, CH) activity matrix of a MASK body, straight from the wire bytes."""
    k = cdiv(n * CH, 8)
    need(len(body) >= k, "mask plane truncated")
    bits = np.unpackbits(np.frombuffer(body, np.uint8, k), bitorder="little")
    need(not bits[n * CH:].any(), "padding bits must be zero")
    return bits[:n * CH].reshape(n, CH).astype(bool)


def decode(blob):
    mode, n, body = open_frame(blob)
    if mode == MASK:
        live = masks_of(n, body)
        cells = np.frombuffer(body, np.uint8)[cdiv(n * CH, 8):]
        need(len(cells) == live.sum() and cells.all(), "non-canonical body")
        out = np.zeros((n, CH), np.uint8)
        out[live] = cells
        return out.tolist()
    if mode == ZLIB:                                         # output is bounded by the declared size: no decompression bombs
        z = zlib.decompressobj()
        try:
            body = z.decompress(body, n * CH + 1)
        except zlib.error as e:
            raise SpecError(f"bad zlib body: {e}") from None
        need(z.eof and not z.unused_data and not z.unconsumed_tail, "zlib length mismatch")
    need(len(body) == n * CH, "raw length mismatch")
    return np.frombuffer(body, np.uint8).reshape(n, CH).tolist()


def decode_mask_scalar(blob):
    """Independent table-free decoder for MASK frames, written the way firmware would do it. Cross-checks decode()."""
    _, n, body = open_frame(blob)
    at, out = cdiv(n * CH, 8), []
    for r in range(n):
        o = r * CH
        m = int.from_bytes(body[o // 8:o // 8 + 3], "little") >> o % 8 & (1 << CH) - 1
        row = [0] * CH
        while m:
            row[(m & -m).bit_length() - 1] = body[at]
            m &= m - 1
            at += 1
        out.append(row)
    return out


def load_trace(path):
    with open(path, encoding="utf8") as f:
        return [[ord(c) - 0x2800 for c in m] for m in re.findall("^([\u2800-\u28ff]{20})", f.read(), re.M)]


def selftest(register=None):
    ck = Checks("STEP 6 event_wire_codec: sizes and round trips, decode speed not timed")
    if register is None:
        rows = [[(row % 3) + 1 if col in (0, 7, 19) else 0 for col in range(CH)] for row in range(129)]
        active_cells = 387
        print("Using a synthetic register. Pass selftest --register FILE for the archive size checks.")
    else:
        rows = load_trace(register)
        active_cells = 696
    raw = bytes(x for r in rows for x in r)
    a, b = encode(rows, "query"), encode(rows, "bytes")
    mask_bytes = cdiv(len(rows) * CH, 8)
    ck("W1 register shape", (len(rows), len(raw)) == (129, 2580))
    ck("W2 MASK framing and occupancy",
       (a[2], len(a), mask_bytes) == (MASK, 12 + 323 + active_cells, 323))
    ck("W3 ZLIB is smaller than MASK and has the expected framing",
       b[2] == ZLIB and b[8:-4] == zlib.compress(raw, 9) and len(b) < len(a)
       and (register is None or len(b) == 930))
    ck("W4 both round-trip bit exactly, and the scalar decoder agrees", decode(a) == decode(b) == decode_mask_scalar(a) == rows and encode(decode(a)) == a and encode(decode(b), "bytes") == b)
    live = masks_of(*open_frame(a)[1:])
    ck("W5 activity is read from the wire without decoding cells", live.sum(0).tolist() == [sum(r[c] > 0 for r in rows) for c in range(CH)], f"active cells per channel {live.sum(0).tolist()}")
    g, ok, worst, modes = LCG(4), True, 0, Counter()
    for t in range(400):
        z = [[1 + g(255) if g(100) < t % 101 else 0 for _ in range(CH)] for _ in range(g(12))]
        for pol in ("query", "bytes"):
            e = encode(z, pol)
            ok &= decode(e) == z
            worst = max(worst, len(e) - CH * len(z))
            modes[pol, MODE_NAMES[e[2]]] += 1
    ck("W6 random traces at every density round-trip; growth is at most the 12-byte frame", ok and worst == 12)
    ck("W7 the policy really switches modes", modes["query", "MASK"] and modes["query", "RAW"] and modes["bytes", "MASK"] and modes["bytes", "RAW"] and encode([[7] * CH] * 50, "bytes")[2] == ZLIB)
    bad = 0
    for blob in (a, b):
        bad += sum(refuses(decode, blob[:i] + bytes([blob[i] ^ 1 << k]) + blob[i + 1:]) for i in range(len(blob)) for k in range(8))
        bad += sum(refuses(decode, blob[:i]) for i in range(len(blob)))
    ck("W8 every single-bit flip and truncation is refused, both modes", bad == 9 * (len(a) + len(b)), f"{bad} damaged frames")
    m = mask_body(as_cells([[0] * CH, [7] + [0] * 19]))
    bomb = zlib.compress(bytes(10_000_000), 9)
    ck("W9 non-canonical bodies and a decompression bomb with valid CRCs are refused", decode(frame(MASK, 2, m)) == [[0] * CH, [7] + [0] * 19] and refuses(decode, frame(MASK, 2, m[:-1] + b"\0")) and
       refuses(decode, frame(MASK, 2, m + b"\1")) and refuses(decode, frame(ZLIB, 2, bomb)) and refuses(decode, frame(ZLIB, 1, zlib.compress(bytes(CH)) + b"x")) and
       refuses(encode, [[0] * 19]) and refuses(encode, [[256] + [0] * 19]) and refuses(encode, [[0] * 20, [0] * 19]) and refuses(encode, rows, "best"))
    ck("W10 latency rule: a slow link picks zlib, a fast link picks the mask", (choose_policy(2580, 1031, 930, 100, 1), choose_policy(2580, 1031, 930, 1, 1)) == ("bytes", "query"),
       f"break-even here: link ns/byte = {2580 / 101:.1f} x inflate ns per raw byte")
    return ck.done()


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("encode")
    e.add_argument("trace")
    e.add_argument("out")
    e.add_argument("--policy", default="query", choices=("query", "bytes"))
    sub.add_parser("info").add_argument("file")
    sub.add_parser("selftest").add_argument("--register", help="Use the original 129-row register")
    z = ap.parse_args(argv)
    try:
        if z.cmd == "selftest":
            return selftest(z.register)
        if z.cmd == "encode":
            rows = load_trace(z.trace)
            blob = encode(rows, z.policy)
            with open(z.out, "wb") as f:
                f.write(blob)
        else:
            with open(z.file, "rb") as f:
                blob = f.read()
            rows = decode(blob)
        print(f"{MODE_NAMES[blob[2]]} rows={len(rows)} raw={len(rows) * CH} framed={len(blob)}")
    except (SpecError, OSError) as err:
        print("REJECTED:", err, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
