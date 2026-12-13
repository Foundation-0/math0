"""Run the same independently corrupted witnesses through three live checkers."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from spectral_flow.certificate import verify
from spectral_flow.core import Invalid, require


def edit(text, changes):
    """Replace (row, column) entries. Keep all other fields intact."""
    lines = text.splitlines()
    for i, j, value in changes:
        row = lines[i].split()
        row[j] = str(value)
        lines[i] = " ".join(row)
    return "\n".join(lines) + "\n"


def perturb(text, i, j, delta=1):
    value = Fraction(text.splitlines()[i].split()[j])
    return edit(text, [(i, j, value + delta)])


def corrupt(data):
    # Change every type of LP field. Perturbations on pi include a negative
    # mass, a positive entry changed to zero, and mass on an unused pair.
    for name in ("k3", "q3", "barbell3", "double_star", "petersen", "heawood"):
        text = data[name]
        rows = text.splitlines()
        _, n, m, _ = map(int, rows[0].split())
        for j in range(4):
            yield "edge", perturb(text, 3, j)
        for i in (4, 5):
            for j in (0, 1):
                yield "cost", perturb(text, i, j)
            for j in (2, 3, 2 + n - 1):
                yield "potential", perturb(text, i, j, 4)
            row = rows[i].split()
            start = 2 + n
            for flag in (True, False):
                j = next(j for j in range(start, len(row)) if bool(Fraction(row[j])) == flag)
                yield "mass", edit(text, [(i, j, 0 if flag else 1)])
            yield "mass", edit(text, [(i, start, -1)])

    # Stronger controls keep the marginals or the dual constraints intact.
    k = data["k3"]
    yield "duality", edit(k, [(4, j, x) for j, x in enumerate((0, "1/2", "1/2", 0), 5)])
    yield "duality", edit(k, [(4, 2, 0)])
    # A 2x2 cycle of signed mass preserves both marginals.
    yield "duality", edit(k, [(4, j, x) for j, x in enumerate((1, "-1/2", "-1/2", 1), 5)])

    for name in ("c6", "k4", "barbell4", "q3"):
        text = data[name]
        _, n, m, _ = map(int, text.splitlines()[0].split())
        i = 3 + 3*m
        for j in range(6):
            yield "cut", perturb(text, i, j)
            yield "sturm", perturb(text, i+3, j)
        for j in (0, 1, n//2, n):
            yield "determinant", perturb(text, i+1, j)
        for j in range(2):
            yield "isolation", perturb(text, i+2, j, Fraction(1, 2))

    # C6 admits the singleton cut with h=1, but a shorter ratio exists.
    c = data["c6"]
    i = 3 + 3*6
    yield "suboptimal", edit(c, [(i, j, x) for j, x in ((0, 1), (1, 2), (2, 2), (5, 1))])
    # 3/2 is a real eigenvalue. Forge consistent variations at its endpoints.
    yield "wrong-root", edit(c, [(i+2, 0, "3/2"), (i+2, 1, "3/2"),
                                 (i+3, 1, 1), (i+3, 2, 1)])

    for name in ("tetra", "torus", "rp2"):
        text = data[name]
        m = int(text.splitlines()[0].split()[2])
        i = 7 + 3*m
        for j, width in enumerate((4, 3, 3, 1)):
            for col in range(width):
                yield "topology", perturb(text, i+j, col)
        for degree in range(3):
            offset = i+4+4*degree
            yield "laplacian", perturb(text, offset, 0)
            for j in range(1, 4):
                yield "projector", perturb(text, offset+j, 1)

    # Equal-rank exact and coexact summands on the tetrahedron. Their swap
    # preserves ranks, idempotence, pairwise products and the total identity.
    rows = data["tetra"].splitlines()
    i = 7 + 3*6 + 9
    rows[i], rows[i+1] = rows[i+1], rows[i]
    yield "wrong-image", "\n".join(rows) + "\n"
    rp = data["rp2"]
    for i in (-3, -2, -1):
        for j in range(3):
            value = int(rp.splitlines()[i].split()[j])
            yield "torsion", edit(rp, [(i, j, int(value == 0))])
    yield "pairing", edit(rp, [(-1, j, 0) for j in range(15)])

    for name in ("weighted_square", "weighted_solid"):
        text = data[name]
        for i in (1, 2, 3):
            yield "incidence", perturb(text, i, 0)
        for i in range(4, 16, 3):
            yield "gram", perturb(text, i, 1)
            for j in (i+1, i+2):
                yield "radical", perturb(text, j, 1)
                yield "radical", perturb(text, j, 2)


def malformed(data):
    k = data["k3"]
    for token in ("00", "-0", "1/0", "+1", "01", "1/1", "2/4", "1/-2", "1//2",
                  "1e0", "1.0", "1\x00", "9"*80):
        yield edit(k, [(4, 0, token)])
    # Required fields cannot be omitted even on the smallest example.
    tokens = data["q1"].split()
    for i in range(len(tokens)):
        yield " ".join(tokens[:i] + tokens[i+1:])
    # An invalid result must stay invalid after an alternate spelling.
    for bad in ("1/3", "2/6", "01/3", "+1/3", "true", "false", "0", "0/1"):
        yield edit(k, [(4, 0, bad)])
    yield k + "0\n"
    yield ""
    yield k[:len(k)//2]
    yield k + " "*(1 << 20)
    for j, value in ((0, 0), (1, 17), (2, -1), (3, 561)):
        yield edit(k, [(0, j, value)])
    yield edit(k, [(1, 2, -1)])
    yield edit(k, [(2, 1, 0)])
    yield edit(k, [(1, 3, 1)])
    yield edit(k, [(5, 1, 10**30)])
    yield edit(k, [(4, 2, "1/" + str(10**30)), (4, 4, "1/" + str(10**30-1))])


def alternatives(data):
    # Alternate optimal dual, simultaneous reversal of the torsion chains,
    # and a noncanonical layout must all pass mathematical verification.
    yield edit(data["k3"], [(4, 4, "-1/2")])
    lines = data["rp2"].splitlines()
    for i in (-3, -2):
        lines[i] = " ".join(str(-int(x)) for x in lines[i].split())
    yield "\n".join(lines) + "\n"
    yield "\t\r\n".join(data["q2"].split())


def check(text, valid, label):
    try:
        result = verify(text)
    except Invalid:
        require(not valid, f"Python rejected {label}")
    else:
        require(valid, f"Python accepted {label}")
    for exe in ("spectral_flow_cert", "spectral_flow_san"):
        proc = subprocess.run([ROOT / "build" / exe, "-"], input=text.encode("ascii"),
                              capture_output=True, timeout=15)
        if valid:
            ok = proc.returncode == 0 and proc.stdout == (result+"\n").encode() and not proc.stderr
        else:
            ok = (proc.returncode == 1 and not proc.stdout and
                  proc.stderr.startswith(b"invalid: ") and proc.stderr.count(b"\n") == 1)
        require(ok, f"{exe} unexpected outcome on {label} ({proc.returncode}) {proc.stderr!r}")


def main():
    data = {p.stem: p.read_bytes().decode("ascii") for p in (ROOT / "certs").glob("*.cert")}
    for i, text in enumerate(alternatives(data)):
        check(text, True, f"valid alternative {i}")
    counts = Counter()
    seen = set()
    for category, text in corrupt(data):
        key = sha256(text.encode("ascii")).digest()
        require(key not in seen, f"duplicate {category} mutation")
        seen.add(key)
        counts[category] += 1
        check(text, False, f"{category} #{counts[category]}")
    require(len(seen) >= 120, "insufficient mutations")
    for bad, text in enumerate(malformed(data), 1):
        check(text, False, f"input guard {bad}")
    print(" ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    print(f"Python, optimized C and sanitized C each rejected {len(seen)}/{len(seen)} "
          f"witness mutations and {bad} bad inputs, accepted 3 valid alternatives")


if __name__ == "__main__":
    main()
