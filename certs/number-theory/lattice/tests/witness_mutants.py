"""Exercise the actual parsers and proof checkers on a common byte corpus."""

import hashlib
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lattice_certs.certificate import decode, encode, make_witness, summary, verify
from tests import test_gap, test_invariants, test_lattices


def edits(raw):
    """Each yielded payload is a distinct change to the valid evidence."""
    rows = decode(raw)

    def change(i, j, value):
        row = rows[i].copy()
        row[j] = value
        return replace(i, row)

    def replace(i, row):
        return encode(rows[:i] + [row] + rows[i+1:])

    for i, word in enumerate(rows[0]):
        yield "parity", change(0, i, word ^ (1 << 23))
        yield "rank", change(0, i, rows[0][i-1])
    for i in range(24):
        # 4 e_i / sqrt(8) would be a root if the sum constraint were dropped.
        root = [0] * 24
        root[i] = 4
        yield "root", replace(1, root)
    for word in rows[0]:
        v = [2 * ((word >> i) & 1) for i in range(24)]
        i = v.index(2)
        v[i] = -2
        yield "sum", replace(1, v)
        # Swap a support position with a zero. Distance eight forbids this word.
        j = v.index(0)
        v[i], v[j] = 0, 2
        yield "residue", replace(1, v)
    yield "zero", replace(1, [0] * 24)
    yield "mixed", change(1, 0, 3)
    for j, value in enumerate(rows[2]):
        for x in (value + 1, 0):
            yield "det", change(2, j, x)
    for i in range(3, 8):
        for j, value in enumerate(rows[i]):
            for delta in (-1, 1):
                yield "series", change(i, j, value + delta)
    for i in (8, 9):
        for j in range(0, len(rows[i]), 2):
            a, b = rows[i][j:j+2]
            # c_1 + 1 increases f(1/2) by alpha, keeping c_0 and positivity.
            yield ("positive" if j == 2 else "shift"), change(i, j, a + b)
            yield "negative", change(i, j, -a)
            row = rows[i].copy()
            row[j:j+2] = 2*a, 2*b
            yield "unreduced", replace(i, row)
            yield "zero_denominator", change(i, j+1, 0)


def malformed(raw):
    seen = set()
    rows = decode(raw)
    for i, row in enumerate(rows):
        for j in range(len(row)):
            # Deleting adjacent equal fields may give the same byte string.
            seen.add(encode(rows[:i] + [row[:j] + row[j+1:]] + rows[i+1:]))
        seen.add(encode(rows[:i] + rows[i+1:]))
    for payload in sorted(seen):
        yield "deletion", payload
    for payload in (b"", b" ", b"\n", raw[:-1], raw + b"\n", raw + b"x",
                    raw + b"\0", raw + raw, b"0" + raw, b"+" + raw, raw * 6,
                    raw.replace(b"\n", b"\r\n"), raw.replace(b" ", b"  ", 1)):
        yield "encoding", payload
    for token in (b"-0", b"1.0", b"true", b"null", b"1e0", b"1/1", b"\t1",
                  b"00001", "١".encode(), b"\xff", b"10000000000"):
        yield "encoding", raw.replace(b" 1 ", b" " + token + b" ", 1)


# Test the intended failing condition. Generic exceptions, signals, crashes,
# sanitizer reports, or failure at a different stage do not count as kills.
REASONS = {
    "parity": ("Golay parity", "bit_weight(row) % 2"),
    "rank": ("cyclic Golay", "row"),
    "root": ("coordinate sum", "squares =="),
    "sum": ("coordinate sum", "sum - 4"),
    "residue": ("outside Golay", "in_golay(word)"),
    "zero": ("contact norm", "squares =="),
    "mixed": ("mixed Leech", "residue % 2"),
    "det": ("Gram determinant", "witnesses["),
    "series": ("series", "series["),
    "positive": ("positive at a contact", "poly[j] * product"),
    "negative": ("positivity", "0 <= a"),
    "unreduced": ("unreduced", "gcd64"),
    "zero_denominator": ("unreduced", "0 < b"),
}


def rejected(binary, kind, raw):
    try:
        verify(raw)
    except ValueError as error:
        reason = str(error)
    else:
        raise RuntimeError(f"Python accepted {kind} mutation")
    proc = subprocess.run([binary, "-"], input=raw, capture_output=True, check=False)
    diagnostic = proc.stderr.decode("ascii")
    if (proc.returncode != 1 or proc.stdout or not diagnostic.startswith("reject: ")
            or diagnostic.count("\n") != 1):
        raise RuntimeError(f"C failed to reject {kind} cleanly: {proc}")
    if kind in REASONS:
        py, c = REASONS[kind]
        if py not in reason or c not in diagnostic:
            raise RuntimeError(f"wrong refusal for {kind}: {reason}, {diagnostic}")


def run(binary):
    test_gap.run_tests()
    test_invariants.run_tests()
    test_lattices.run_tests()
    raw = (ROOT / "certificates/witness.txt").read_bytes()
    if make_witness() != raw:
        raise RuntimeError("stale witness")
    # Positive control with a different contact rules out a byte whitelist.
    rows = decode(raw)
    rows[1] = [-3] + [1] * 23
    alternate = encode(rows)
    good = subprocess.run([binary, "-"], input=alternate, capture_output=True, check=True)
    if good.stderr or good.stdout != (summary(verify(alternate)) + "\n").encode():
        raise RuntimeError("alternative witness disagreement")
    seen = {raw}
    for group, cases in (("numeric", edits(raw)), ("format", malformed(raw))):
        counts = Counter()
        digest = hashlib.sha256()
        for kind, payload in cases:
            if payload in seen:
                raise RuntimeError(f"duplicate {kind}")
            seen.add(payload)
            rejected(binary, kind, payload)
            counts[kind] += 1
            digest.update(hashlib.sha256(payload).digest())
        if group == "numeric" and counts.total() < 120:
            raise RuntimeError("insufficient arithmetic mutations")
        print(group, counts.total(), digest.hexdigest(), dict(sorted(counts.items())))


if __name__ == "__main__":
    run(sys.argv[1])
