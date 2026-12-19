"""Independent checks of the entire C output stream against the JSONL data."""

from fractions import Fraction as F
from functools import cache
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
METHODS = {m["name"]: m for m in map(json.loads, (ROOT / "data/methods.jsonl").read_bytes().splitlines())}
BATCH = ("forward_euler", "backward_euler", "implicit_midpoint", "trapezoidal",
         "radau_iia2", "gauss2", "rk4", "damaged")
AXIS = (("backward_euler", 4), ("implicit_midpoint", 8), ("radau_iia2", 96), ("gauss2", 192))


def norm(coeffs, x, y):
    a, b = F(0), F(0)
    for c in reversed(coeffs):
        a, b = a*x - b*y + F(c), a*y + b*x
    return a*a + b*b


@cache
def margins(x, y):
    x, y = F(x, 4), F(y, 4)
    values = []
    for name, m in AXIS:
        row = METHODS[name]
        values.append(m*m * (norm(row["Q"], 0, y) - norm(row["P"], 0, y)))
    for name, m in (("forward_euler", 4), ("rk4", 6144)):
        values.append(m*m * (1 - norm(METHODS[name]["P"], x, y)))
    return values


@cache
def matrix(i):
    name = BATCH[i // 16]
    row = METHODS["gauss2" if name == "damaged" else name]
    A, b = row["A"], row["b"]
    n = len(b)
    j, k = i % n, (i // n) % n

    def coeff(r, s):
        if name == "damaged" and (r, s) == (0, 1):
            return F(1, 4), F(-1, 12)
        v = A[r][s]
        return tuple(map(F, v)) if isinstance(v, list) else (F(v), F(0))

    u, v = F(b[j]), F(b[k])
    a, r = coeff(j, k)
    c, s = coeff(k, j)
    inputs = [12 * z for z in (u, v, a, c, r, s)]
    return inputs, 144*(u*a + v*c - u*v), 144*(u*r + v*s)


def check(i, row):
    x, y, t, d, q, p = row[:6]
    qn, pn, den, before, after, m0, m1, flags = row[18:]
    if max(abs(x), abs(y)) > 16 or abs(t) > 1024 or not 1 <= d <= 1024 or max(abs(q), abs(p)) > 128:
        return False
    expected = margins(x, y)
    inputs, real, radical = matrix(i % 128)
    if row[6:12] != inputs or row[12:18] != expected or (m0, m1) != (real, radical):
        return False
    # Verify the two defining implicit equations, without forming the Cayley update.
    if den != 4*d*d + t*t or 2*d*(qn - den*q) != t*(pn + den*p):
        return False
    if 2*d*(pn - den*p) != -t*(qn + den*q):
        return False
    if before != (p*p + q*q)*den**2 or before != after or after != qn*qn + pn*pn:
        return False
    mask = sum(1 << j for j, margin in enumerate(expected) if margin >= 0)
    return flags == mask + 64 + 128*(real == radical == 0)


def main():
    program = sys.argv[1] if len(sys.argv) == 2 else str(ROOT / "build" / "verify")
    count = 0
    with subprocess.Popen([program, "--dump-all"], stdout=subprocess.PIPE) as process:
        for i, line in enumerate(process.stdout):
            row = list(map(int, line.split()))
            if not check(i, row):
                raise ValueError(f"native output mismatch at row {i}")
            count += 1
        status = process.wait()
    if status or count != 32771 or margins.cache_info().currsize != 33**2:
        raise ValueError("incomplete native stream or complex grid")
    print(f"native cross-check PASS rows={count} complex_grid={33**2} fields=14")


if __name__ == "__main__":
    main()
