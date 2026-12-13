"""Replay the floating-point witnesses with integers and exact rationals.

Only zero and normal finite results occur. Reject values outside this domain.
All decisions, including square-root rounding and defect bounds, are exact.
"""

import hashlib
import json
from copy import deepcopy
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

PATH = Path(__file__).resolve().parent / "data" / "obstructions.jsonl"


class Rejected(ValueError):
    """A rounded witness differs from its exact replay."""


def require(ok, reason):
    if not ok:
        raise Rejected(reason)


def power(e):
    return F(2)**e


def exponent(x):
    """Floor of log2(x) for positive x."""
    candidate = x.numerator.bit_length() - x.denominator.bit_length()
    return candidate - (x < power(candidate))


def nearest(x, p, root=False):
    """Round x (or sqrt(x)) to nearest, with ties to even."""
    if not x:
        return F(0)
    require(not root or x > 0, "negative radicand")
    e = exponent(abs(x)) // (2 if root else 1)
    limit = {24: 127, 53: 1023}[p]
    require(1-limit <= e <= limit, "out of normal range")
    step = power(e+1-p)
    if root:
        # Locate the lower neighbour and square the EXACT midpoint.
        t = x/(step*step)
        low = isqrt(t.numerator // t.denominator)
        delta = 4*t - (2*low+1)**2
    else:
        t = abs(x)/step
        low = t.numerator // t.denominator
        delta = 2*t - (2*low+1)
    high = delta > 0 or (delta == 0 and low % 2 == 1)
    mantissa = low + high
    require(e < limit or mantissa < 2**p, "rounding overflow")
    return (-mantissa if x < 0 else mantissa)*step


def as_hex(x):
    if not x:
        return "0x0.0p+0"
    e = exponent(abs(x))
    frac = abs(x)*power(52-e) - 2**52
    require(frac.denominator == 1, "nonrepresentable mantissa")
    return f"{'-' if x < 0 else ''}0x1.{int(frac):013x}p{e:+d}"


def test_rounding(p):
    u = power(-p)
    for mid, expected in ((1+u, 1), (1+3*u, 1+4*u), (2-u, 2)):
        require(nearest(mid, p) == expected and nearest(-mid, p) == -expected,
                "tie direction")
        require(nearest(mid**2, p, True) == expected, "square-root tie")
    require(nearest(1+u+u*u, p) == 1+2*u and nearest(1+u-u*u, p) == 1,
            "two sides of a midpoint")


class Replay:
    def __init__(self, p):
        self.p = p
        self.digest = hashlib.sha256()
        self.count = 0

    def rn(self, x, root=False):
        result = nearest(x, self.p, root)
        self.digest.update((as_hex(result) + "\n").encode("ascii"))
        self.count += 1
        return result

    def inner(self, a, b):
        acc = F(0)
        for x, y in zip(a, b, strict=True):
            acc = self.rn(acc + self.rn(x*y))
        return acc

    def cholesky(self, g):
        # Build columns of L from the corresponding Schur complements.
        pivots, columns = [], []
        for j in range(3):
            col = [F(0)]*j
            for i in range(j, 3):
                value = g[j][i]
                for prev in columns:
                    value = self.rn(value - self.rn(prev[j]*prev[i]))
                if i != j:
                    col.append(self.rn(value / col[j]))
                else:
                    pivots.append(value)
                    if value <= 0:
                        return pivots
                    col.append(self.rn(value, root=True))
            columns.append(col)
        return pivots

    def gs(self, a, method):
        basis = []
        for original in a:
            v = original.copy()
            for _ in range(1 + (method == "cgs2")):
                ref = v if method == "mgs" else v.copy()
                for col in basis:
                    coeff = self.inner(ref, col)
                    for i, z in enumerate(col):
                        v[i] = self.rn(v[i] - self.rn(z*coeff))
            radius = self.rn(self.inner(v, v), root=True)
            require(radius > 0, "dependent column")
            basis.append([self.rn(y / radius) for y in v])
        return basis

    def apply(self, vectors, j, normal, weight):
        for vec in vectors:
            t = self.rn(self.inner(vec[j:], normal)*weight)
            for i, z in enumerate(normal, j):
                vec[i] = self.rn(vec[i] - self.rn(z*t))

    def orthogonal(self, a):
        pending = deepcopy(a)
        sequence = []
        for j in range(3):
            tail = pending.pop(0)[j:]
            norm = self.rn(self.inner(tail, tail), root=True)
            tail[0] = self.rn(tail[0] - norm if tail[0] < 0 else tail[0] + norm)
            step = j, tail, self.rn(2/self.inner(tail, tail))
            sequence.append(step)
            self.apply(pending, *step)
        result = [[F(i == j) for i in range(len(a[0]))] for j in range(3)]
        while sequence:
            self.apply(result, *sequence.pop())
        return result


def errors(q):
    """Entrywise absolute deviations of the exact Gram matrix from I."""
    return [[abs(sum(x*y for x, y in zip(v, w, strict=True)) - (i == j))
             for j, w in enumerate(q)] for i, v in enumerate(q)]


def inspect(c, bits, kind, k):
    p = {32: 24, 64: 53}[bits]
    u, d = power(-p), power(-k)
    require(type(c["bits"]) is int and type(c["k"]) is int and
            (c["bits"], c["kind"], c["k"]) == (bits, kind, k), "case index")
    require(set(c) == set("a bits cgs cgs2 gram householder k kind mgs pivots trace".split()),
            "case fields")
    if kind == "lauchli":
        a = [[F(1)] + [d*(i == j) for i in range(3)] for j in range(3)]
    else:
        a = [[F(1), F(2), F(0)], [F(2), 4+d, F(0)], [F(0), F(0), F(1)]]
    require(all(nearest(x, p) == x for col in a for x in col), "exact input")

    def compare(key, cols):
        require(c[key] == [[as_hex(x) for x in col] for col in cols], key)

    compare("a", a)
    fp = Replay(p)
    g = [[fp.inner(x, y) for y in a] for x in a]
    compare("gram", g)
    pivots = fp.cholesky(g)
    require(c["pivots"] == list(map(as_hex, pivots)), "Cholesky")
    results = {"householder": fp.orthogonal(a)}
    for key in ("cgs", "mgs", "cgs2"):
        results[key] = fp.gs(a, key)
    for key, cols in results.items():
        compare(key, cols)
    require(c["trace"] == fp.digest.hexdigest(), "rounding trace")
    defects = {key: errors(q) for key, q in results.items()}
    worst = {key: max(map(max, values)) for key, values in defects.items()}
    require(worst["cgs2"] < 2*u and worst["householder"] < 8*u, "stable Q")
    if kind == "lauchli":
        require(0 < d*d < u and nearest(1+d*d, p) == 1, "half-ulp threshold")
        require(g == [[1]*3]*3 and pivots == [1, 0], "rank-one collapse")
        require(abs(defects["cgs"][1][2] - F(1, 2)) < 2*u, "CGS failure")
        require(defects["mgs"][1][2] < 2*u and d/2 < worst["mgs"] < d,
                "MGS partial recovery")
    else:
        # Eigenvalues of the leading block are L and d/L, with 5 <= L <= 5+d.
        loss = defects["mgs"][0][1]
        require(loss == worst["mgs"] and (5+d)**2*u/(8*d) < loss < 25*u/d,
                "condition-dependent loss")
    return fp.count, worst, defects["cgs"][1][2], defects["mgs"][1][2]


def mutations(c, key, all_fields):
    count = 0
    for name in (c if all_fields else ("trace",)):
        bad = deepcopy(c)
        if name == "trace":
            bad[name] = ("0" if bad[name][0] != "0" else "1") + bad[name][1:]
        elif name in ("bits", "k"):
            bad[name] += 1
        elif name == "kind":
            bad[name] = "other"
        else:
            entry = bad[name] if name == "pivots" else bad[name][0]
            entry[0] = "0x0.0p+0" if entry[0] != "0x0.0p+0" else "0x1.0000000000000p+0"
        try:
            inspect(bad, *key)
        except Rejected:
            count += 1
        else:
            raise RuntimeError(f"accepted {name} corruption for {key}")
    return count


def main():
    records = PATH.read_text(encoding="ascii").splitlines()
    keys = []
    for bits, p, e in ((32, 24, 13), (64, 53, 27)):
        test_rounding(p)
        keys.append((bits, "lauchli", e))
        keys.extend((bits, "pair", k) for k in range(4, p-6))
    require(len(records) == len(keys), "case count")
    ops = rejected = 0
    for line, key in zip(records, keys):
        c = json.loads(line)
        require(json.dumps(c, sort_keys=True, separators=(",", ":")) == line, "canonical JSON")
        n, worst, c23, m23 = inspect(c, *key)
        ops += n
        bits, kind, k = key
        endpoint = kind == "lauchli" or k == (17 if bits == 32 else 46)
        rejected += mutations(c, key, endpoint)
        if endpoint:
            # Convert only for display.
            msg = " ".join(f"{name}={float(val):.9g}" for name, val in worst.items())
            if kind == "lauchli":
                msg += f" CGS23={float(c23):.9g} MGS23={float(m23):.9g}"
            print(f"binary{bits} {kind} k={k} {msg}")
    print(f"IEEE PASS cases={len(keys)} rounded_ops={ops} mutations_rejected={rejected}")


if __name__ == "__main__":
    main()
