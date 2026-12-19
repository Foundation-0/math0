"""R4 audit of both exact oracles, including negative controls and the OEIS b-file."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

OEIS = Path(__file__).resolve().parent.parent / "data" / "b256519.txt"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def numbers(path):
    with open(path, encoding="ascii") as file:
        return [tuple(map(int, line.split())) for line in file if line.strip()]


def check_legacy(pairs):
    oeis = numbers(OEIS)
    require(oeis == list(enumerate([u for u, _ in pairs if u < 10**10], 1)), "OEIS")
    print("matched OEIS A256519", len(oeis))


def controls(direct, oracle_a, oracle_b):
    valid = b"25 4\n121 5\n169 12\n"
    def run(s):
        return subprocess.run(["timeout", "-k", "5", "30", direct], input=s,
                              capture_output=True, check=False)
    pos = run(valid)
    require(pos.returncode == 0 and pos.stdout == valid, "positive control")
    print("PASS positive sample")
    tests = [
        ("prime p = 5", b"5 4\n"),
        ("prime p = 23", b"23 22\n"),
        ("prime interior hit", b"103 6\n"),
        ("small composite", b"4 1\n"),
        ("even composite", b"26 1\n"),
        ("power does not lift", b"49 6\n"),
        ("too high valuation", b"125 4\n"),
        ("wrong power", b"121 6\n"),
        ("overlapping factor", b"77 6\n"),
        ("forged cofactor", b"723 6\n"),
        ("too early witness", b"721 5\n"),
        ("too late witness", b"721 7\n"),
        ("fake common index", b"143 10\n"),
        ("additional witness", b"721 6\n721 7\n"),
        ("index zero", b"25 0\n"),
        ("composite boundary", b"25 5\n"),
        ("index above cutoff", b"25 1000000\n"),
        ("zero", b"0 1\n"),
        ("one", b"1 1\n"),
        ("equal to X", b"1000000000000 1\n"),
        ("above X", b"1000000000001 1\n"),
        ("overflow", b"18446744073709551641 4\n"),
        ("negative", b"-25 4\n"),
        ("empty", b""),
        ("trailing column", b"25 4 2\n"),
        ("blank row", b"25 4\n\n"),
        ("missing newline", b"25 4"),
        ("leading zero u", b"025 4\n"),
        ("leading zero n", b"25 04\n"),
        ("extra separator", b"25  4\n"),
        ("duplicate pair", b"25 4\n25 4\n"),
        ("unsorted rows", b"121 5\n25 4\n"),
        ("hex notation", b"0x19 4\n"),
        ("non-integer", b"25 4e0\n"),
    ]
    tally = 0
    for name, damaged in tests:
        result = run(damaged)
        require(result.returncode == 1 and result.stdout == b"", name)
        tally += 1
        print(f"PASS neg {tally:02d} direct rejection", name)
    # Row checks do not certify completeness. Test missing blocks against
    # the generated sets themselves, even when all remaining rows are valid.
    lines = oracle_a.splitlines(keepends=True)
    for where, k in (("first",0), ("middle",len(lines)//2), ("last",len(lines)-1),
                     ("last 39",len(lines)-39), ("last 1000",len(lines)-1000)):
        damaged = b"".join(lines[:k] + ([] if where.startswith("last") else lines[k+1:]))
        require(damaged != oracle_a and damaged != oracle_b, where)
        tally += 1
        print(f"PASS neg {tally:02d} dual reference rejection, delete", where)
    print(f"NEGATIVE_CONTROLS={tally}/{tally}")


if __name__ == "__main__":
    a = Path(sys.argv[1]).read_bytes()
    b = Path(sys.argv[2]).read_bytes()
    require(a == b, "oracle disagreement")
    pairs = numbers(sys.argv[1])
    hits = numbers(sys.argv[3])
    require(pairs == sorted(set(pairs)) and len(pairs) > 1000, "order")
    print("MATCH", sha256(a).hexdigest(), "pairs", len(pairs))
    counts = Counter(u for u,n in pairs)
    print("distinct u", len(counts), "maximum witnesses", max(counts.values()))
    print("distinct n", len({n for u,n in pairs}), "sum n", sum(n for u,n in pairs))
    print("prime records", len(hits), "lifted", [r for r in hits if r[2]>1])
    for k in range(1,13):
        print(f"A(10^{k})", sum(u < 10**k for u in counts))
    check_legacy(pairs)
    controls(sys.argv[4], a, b)
