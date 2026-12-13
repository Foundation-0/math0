"""Cross-check valid controls, one-field mathematical lies and malformed streams."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import islice, zip_longest
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from symplectic.verify import verify

KINDS = "SWQFY"
TARGET = 200


def stream(*rows):
    return (f"SC1 {len(rows)}\n" + "".join(row + "\n" for row in rows)).encode("ascii")


def controls():
    for row in (ROOT / "certificates/examples.sc").read_text("ascii").splitlines()[1:]:
        f = row.split()
        if f[0] == "F":
            # Long trajectories are replayed in the unmodified suite. Here
            # verify the map and invariant alone before mutating their claims.
            steps = 8 + 9 * int(f[3]) ** 2
            if int(f[steps]) > 32:
                row = " ".join(f[:steps] + ["0"])
        yield row


def edits(f):
    """Yield claim offsets and replacements, keeping record shape and inputs."""
    kind = f[0]
    flags = set()
    priority = set()
    if kind == "Y":
        fields = list(range(4, len(f)))
    elif kind == "F":
        n = int(f[3])
        start = 5 + n*n
        steps = start + 8*n*n + 3
        fields = list(range(start, steps))
        flags.add(start + 4*n*n + 2)
        if int(f[steps]):
            fields.extend(range(steps + 1 + 2*n, len(f)))
            priority.add(len(f) - 1)  # final energy
    else:
        d = int(f[2])
        start = 3 + d*d
        if kind == "S":
            fields = list(range(start + 2*d, len(f)))
        elif kind == "W":
            fields = list(range(start, start + d + 1))
            count = start + d + 1
            proof = count + 1 + 2 * int(f[count])
            if int(f[proof]):
                fields.extend(range(len(f) - d//2, len(f)))
        elif kind == "Q":
            start += 2
            fields = list(range(start, start + d + 3))
            flags.update(fields[-2:])
            if d == 4 and int(f[fields[-1]]):
                pt = fields[-1] + 1
                fields.extend(range(pt, pt + d + 3))
                flags.update(fields[-2:])
                priority.add(fields[-2])  # sub-threshold root count after reflection
                if not int(f[fields[-1]]):
                    fields.append(len(f) - 1)  # exact witness value
                    priority.add(fields[-1])
        else:
            raise ValueError("unknown record kind")
    # Stable permutation avoids bias toward leading coefficients and entries.
    def rank(i):
        return i not in priority, sha256(f"{f[1]} {i}".encode()).digest()

    for index in sorted(fields, key=rank):
        x = Fraction(f[index])
        new = int(not x) if index in flags else x + (1 if x >= 0 else -1)
        yield index, str(new)


def interleave(groups):
    for batch in zip_longest(*groups):
        yield from (item for item in batch if item is not None)


def alterations(row):
    f = row.split()
    for index, replacement in edits(f):
        g = f.copy()
        g[index] = replacement
        if sum(x != y for x, y in zip(f, g)) != 1:
            raise RuntimeError("mutation did not change exactly one field")
        yield stream(" ".join(g))


def semantic_cases(rows):
    by_kind = [interleave([alterations(row) for row in rows if row[0] == kind])
               for kind in KINDS]
    return list(islice(interleave(by_kind), TARGET))


# These controls isolate structural checks even when representative scalar
# claims and the determinant remain correct.
IDENTITY = "1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1"
GROUP = f"S id 4 {IDENTITY} 1 0 0 0 0 1 0 0 1 0 1 1"
ROOTS = ("W roots 4 1 0 0 0 0 2 0 0 0 0 1 0 0 0 0 2 1 0 -5 0 4 2 "
         f"0 3/2 3/2 5/2 1 {IDENTITY} 1 2")
PIVOT = ("Q pivot 4 1 0 0 0 0 1 0 0 0 0 1/4 1/10 0 0 1/10 1 "
         "0 0 1 0 -5/4 0 6/25 1 0")
SQUEEZE = ("Q pair 4 5/6 2/3 0 0 2/3 5/6 0 0 0 0 5/6 -2/3 0 0 -2/3 5/6 "
           "2 1 1 0 -1/2 0 1/16 0 1 1 0 -41/18 0 1/16 1 0 "
           "1 0 -1 0 0 1 0 -1 -4/3")
EULER = "F drift 0 1 1 1 1 1 -1 1 2 2 0 1 0 0 1 1 1 0 1 -1 1/2 1"
FIXED = [GROUP, ROOTS, PIVOT, SQUEEZE, EULER]


def adversaries():
    one = stream(GROUP)
    yield from (b"", b"\n", b"SC1 0\n", one[:-1], one + b"\n", one + b"junk",
                one.replace(b"\n", b"\r\n"), one.replace(b" ", b"\t", 1),
                one.replace(b" ", b"  ", 1), one.replace(b"id", b"i\x00d"),
                one.replace(b"id", b"\xff"), stream(GROUP, GROUP),
                stream(GROUP, PIVOT + " 0"), stream(GROUP, ROOTS.rsplit(" ", 1)[0]))
    for header in ("SC0 1", "SC1 1 1", "SC1 01", "SC1 2", "SC1 257", "SC1 -1", " SC1 1"):
        yield one.replace(b"SC1 1", header.encode())
    for label in ("", "ID", "_a", "2", "a-b", "a"*41, "x"*16384):
        yield stream(GROUP.replace("id", label))
    big = 1 << 127
    for scalar in ("+1", "-0", "01", "1.", "1e0", "1/0", "1/1", "2/2", "0/2",
                   "1/-2", "1/02", "1//2", "1/", str(big), str(-big), f"1/{big}"):
        yield stream(GROUP.replace("4 1", "4 " + scalar, 1))
    for dim in ("0", "3", "10", "3/2"):
        yield stream(GROUP.replace("id 4", "id " + dim))
    for row in FIXED:
        yield stream(row.rsplit(" ", 1)[0])
    yield stream("X" + GROUP[1:])
    yield stream(GROUP + " ")
    # Rotate only q. Sample pairings and squared areas agree, det = 1, J fails.
    yield stream(GROUP.replace(IDENTITY, "0 1 0 0 -1 0 0 0 0 0 1 0 0 0 0 1"))
    # Individual scalars fit. The product in the pullback exceeds signed 128 bits.
    huge = 1 << 100
    yield stream(GROUP.replace(IDENTITY, f"{huge} 0 0 0 0 1 0 0 0 0 {huge} 0 0 0 0 1"))
    for interval in ("-1 3/2 3/2 5/2", "0 1 3/2 5/2", "0 3/2 3/2 2",
                     "0 3/2 5/4 5/2", "0 1/2 3/2 5/2", "0 3 3 4"):
        yield stream(ROOTS.replace("0 3/2 3/2 5/2", interval))
    yield stream(ROOTS.replace(IDENTITY, "0 1 0 0 1 0 0 0 0 0 0 1 0 0 1 0"))
    # Residual Hermitian pivot zero with a nonzero column. Forged PSD decision.
    yield stream(PIVOT[:-3] + "0 1")
    yield stream(PIVOT.replace("1/4 1/10", "1/4 0"))
    yield stream(PIVOT.replace("1/4", "0"))
    for ab in ("1 1", "-2 1", "2 -1", "1/2 1/4"):
        yield stream(SQUEEZE.replace("2 1 1 0 -1/2", ab + " 1 0 -1/2"))
    head = SQUEEZE.rsplit(" ", 9)[0]
    yield stream(head)
    yield stream(head + " 0 0 0 0 0 0 0 0 0")
    yield stream(head + " 1 0 -1 0 0 -1 0 1 8/3")
    for suffix in ("100001", "-1", "0 0", "1 0 0 0 0 0 0", "1 1 0 -1 1 1/2 1"):
        yield stream(EULER.rsplit(" ", 7)[0] + " " + suffix)


def check(data, binaries, accept):
    try:
        result = verify(data)
    except (ValueError, ArithmeticError):
        if accept:
            raise
    else:
        if not accept:
            raise RuntimeError(f"Python accepted {data[:256]!r}")
        expected = b"".join(b"OK " + b" ".join(line.split()[:2]) + b"\n"
                            for line in data.splitlines()[1:])
        if result != expected:
            raise RuntimeError("incorrect control output")
    for binary in binaries:
        proc = subprocess.run([binary], input=data, capture_output=True, timeout=15)
        if accept:
            ok = proc.returncode == 0 and proc.stdout == expected and not proc.stderr
        else:
            ok = (proc.returncode == 1 and not proc.stdout and
                  re.fullmatch(rb"line [0-9]+: [^\n]+\n", proc.stderr))
        if not ok:
            raise RuntimeError(f"{binary} exit {proc.returncode} on {data[:256]!r}, "
                               f"stdout={proc.stdout!r} stderr={proc.stderr!r}")


def main(binaries):
    if len(binaries) != 2:
        raise SystemExit("usage: tamper.py optimized-binary sanitized-binary")
    rows = list(controls())
    for row in rows + FIXED:
        check(stream(row), binaries, True)
    check(stream(*FIXED), binaries, True)
    lies = semantic_cases(rows)
    malformed = list(adversaries())
    counts = Counter(data.split()[2].decode() for data in lies)
    cases = lies + malformed
    if (len(lies) != TARGET or set(counts) != set(KINDS) or len(malformed) < 40
            or len(set(cases)) != len(cases)):
        raise RuntimeError("insufficient or duplicate test cases")
    digest = sha256()
    for data in cases:
        check(data, binaries, False)
        digest.update(len(data).to_bytes(4, "big"))
        digest.update(data)
    print(f"controls={len(rows)+len(FIXED)+1} semantic={len(lies)}/{len(lies)}",
          *(f"{kind}={counts[kind]}" for kind in KINDS),
          f"structural={len(malformed)}/{len(malformed)} engines=3 sha256={digest.hexdigest()}")


if __name__ == "__main__":
    main(sys.argv[1:])
