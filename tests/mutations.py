"""Send the same independent claims to each public batch checker."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))
from hinge import hinge_cases
from operators import square_cases


def fixture():
    rows = {}
    for line in (ROOT / "examples/catalogue.txt").read_text().splitlines():
        name, *entries = line.split()
        if name in rows:
            raise ValueError("duplicate fixture key")
        rows[name] = tuple(map(int, entries))
    return rows


def cases():
    records = fixture()
    for k in range(8):
        yield True, "rank", (7, *(min(s.bit_count(), k) for s in range(128)))
    for _, _, r in square_cases():
        yield False, "rank", (7, *r)

    for key, info in records.items():
        if not key.startswith("matroid."):
            continue
        n, name = info[0], key.split(".")[1]
        ranks = records["rank." + name]
        prefix = (n, *ranks)
        yield True, "rank", prefix
        poly = records["tutte." + name]
        yield True, "tutte", prefix + poly
        # Change a positive coefficient while preserving term order and support.
        yield False, "tutte", prefix + poly[:-1] + (poly[-1]+1,)
        if any(x > 1 for x in poly[3::3]):
            # Preserve T(1,1), so total basis count will not detect this edit.
            changed = list(poly)
            source = next(i for i in range(3, len(poly), 3) if poly[i] > 1)
            changed[source] -= 1
            changed[3 if source != 3 else 6] += 1
            yield False, "tutte", prefix + tuple(changed)

        if "matrix." + name in records:
            h, cols, *matrix = records["matrix." + name]
            if cols != n or ranks[-2] != ranks[-1]:
                raise ValueError("expected a non-coloop in column zero")
            for p, yes in zip((2, 3, 5, 7, 0), records["fields." + name]):
                if not yes:
                    continue
                header = prefix + (p, h)
                yield True, "matrix", header + tuple(matrix)
                # A loop or a parallel copy in column zero leaves the full
                # rank unchanged. Singleton and pair ranks expose these edits.
                partner = next(j for j in range(1, n) if ranks[1 | (1 << j)] == 2)
                for copy in (False, True):
                    bad = list(matrix)
                    bad[::n] = matrix[partner::n] if copy else [0]*h
                    yield False, "matrix", header + tuple(bad)
            if "tu." + name in records:
                yield True, "tu", (h, n, *matrix)
                for i, x in enumerate(matrix):
                    # Each nonsingleton column entry here belongs to a cycle.
                    if x and sum(map(abs, matrix[i % n::n])) > 1:
                        wrong = list(matrix)
                        wrong[i] = -x
                        yield False, "tu", (h, n, *wrong)
        if "u24." + name in records:
            c, d, *small = records["u24." + name]
            yield True, "minor", (*prefix, c, d, *small)
            # Still a matroid of rank two, with the first two points parallel.
            small[3] = 1
            yield False, "minor", (*prefix, c, d, *small)

    for good, coords in hinge_cases():
        yield good, "hinge", coords


def run(command, payload, expected, keys):
    result = subprocess.run([*command, "check"], input=payload, capture_output=True)
    if result.stderr or result.returncode != (1 if b"REJECT" in expected else 0):
        raise ValueError((command, result.returncode, result.stderr))
    if result.stdout != expected:
        for i, (got, want) in enumerate(zip(result.stdout.splitlines(), expected.splitlines())):
            if got != want:
                raise ValueError((command, i, keys[i][:120], got, want))
        raise ValueError(f"{command} incomplete verdict stream")


def test():
    seen = {}
    killed = Counter()
    for good, kind, fields in cases():
        row = (kind + " " + " ".join(map(str, fields)) + "\n").encode()
        if row in seen:
            raise ValueError(f"duplicate case {kind}")
        seen[row] = good
        if not good:
            killed[kind] += 1
    if sum(killed.values()) < 120:
        raise ValueError("insufficient mutants")
    valid = b"rank 0 0\n"
    malformed = [
        b"\n", b"rank 0\n", b"rank 0 -0\n", b"rank 0 00\n", b"rank 0 +0\n",
        b"rank 0  0\n", b"rank 0 0 \n", b"rank 0 0\r\n", b"rank 0 0\0\n",
        b"rank 0 0\xff\n", b"rank  0\n", b"rank 15 0\n", b"rank 2 0 1 1 99999999\n",
        b"rank 1 0 1 2\n", b"minor 1 0 1 1 1 0\n", b"tu 2 -1\n", b"other 1 0 0\n",
        b"matrix 1 0 1 4 1 1\n", b"matrix 1 0 1 7 1 -65\n", b"matrix 0 0 0 1\n",
        b"x"*131072+b"\n", b"rank 0 0",
    ]
    data = b"".join(seen)
    oracle = b"".join(b"ACCEPT\n" if ok else b"REJECT\n" for ok in seen.values())
    programs = [[sys.executable, "-I", "-B", *flags, ROOT / "cert.py"]
                for flags in ([], ["-O"], ["-W", "error"])]
    programs += [[ROOT / "build" / s] for s in ("matroid_cert", "sanitized")]
    for program in programs:
        run(program, data, oracle, list(seen))
        run(program, valid, b"ACCEPT\n", [valid])
        run(program, b"".join(malformed), b"REJECT\n"*len(malformed), malformed)
    print("corruptions by domain", dict(sorted(killed.items())))
    print(f"{sum(killed.values())}/{sum(killed.values())} rejected, "
          f"{sum(seen.values())} controls accepted, {len(malformed)} malformed rejected per run")
    print("verdict SHA-256", sha256(oracle).hexdigest())


if __name__ == "__main__":
    test()
