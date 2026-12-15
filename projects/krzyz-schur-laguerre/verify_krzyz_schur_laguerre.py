#!/usr/bin/env python3
"""Exact rational reconstruction and independent verification of every interval."""
import json
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial as fac
from pathlib import Path

ROOT = Path(__file__).resolve().parent
E = sum(F(1, fac(i)) for i in range(11)) + F(1, 10 * fac(10))
MINIMAL = [4, 6, 8, 9, 11]
RATIOS = [84, 76, 69, 65, 62]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def atom(n):
    if n == 0:
        return [F(1)]
    return [F(0)] + [F((-2)**i * comb(n-1, i-1), fac(i)) for i in range(1, n+1)]


def value(row, t):
    return sum(a * t**i for i, a in enumerate(row))


def polynomial(n, m, r, sign):
    # 100 m! den(E) times (2r/100 T_m + sign E A_n)
    a = atom(n) + [0] * (m-n)
    return [2*r*E.denominator*(fac(m)//fac(i)) +
            sign*100*E.numerator*int(fac(m)*c) for i, c in enumerate(a)]


def transformed(row, lo, hi):
    # Substitute p = hi[0] x + lo[0] y, q = hi[1] x + lo[1] y.
    m = len(row)-1
    out = [0]*(m+1)
    for i, c in enumerate(row):
        for j in range(i+1):
            a = c*comb(i, j)*hi[0]**j*lo[0]**(i-j)
            for k in range(m-i+1):
                out[j+k] += a*comb(m-i, k)*hi[1]**k*lo[1]**(m-i-k)
    return out


def intervals(row, lo=(0, 1), hi=(1, 0), path=""):
    require(hi[0]*lo[1]-hi[1]*lo[0] == 1, path)
    coeff = transformed(row, lo, hi)
    if min(coeff) > 0:
        return [dict(path=path, lo=lo, hi=hi, coefficients=coeff)]
    if len(path) >= 35 or min(coeff[0], coeff[-1]) <= 0:
        raise ArithmeticError(path)
    mid = (lo[0]+hi[0], lo[1]+hi[1])
    return intervals(row, lo, mid, path+"L") + intervals(row, mid, hi, path+"R")


def certify(n, m, r):
    return {str(s): intervals(polynomial(n, m, r, s)) for s in (1, -1)}


def witness(n, m, r, t):
    s = -1 if value(atom(n), t) > 0 else 1
    v = value(polynomial(n, m, r, s), t)
    require(v < 0, (n, m, r, t))
    return dict(t=t, sign=s, cleared_value=v)


def cases():
    for n, m, r, w, z in zip(range(2, 7), MINIMAL, RATIOS, [3, 5, 7, 8, 10], [3, 4, 6, 7, 9]):
        for k in range(m+1, 41):
            try:
                peak = certify(n, k, r)
                break
            except ArithmeticError:
                continue
        else:
            raise ValueError(n)
        yield dict(n=n, minimum=m, peak_degree=k, percent=r,
                   failure=witness(n, m-1, 100, w), peak_failure=witness(n, m, r, z),
                   unit=certify(n, m, 100), peak=peak)


def determinant(c):
    total = 0
    for perm in permutations(range(len(c))):
        term = F(1)
        for i, j in enumerate(perm):
            term *= c[abs(i-j)] * (-1)**sum(k > j for k in perm[:i])
        total += term
    return total


def schur_checks():
    grid = [F(k, 4) for k in range(-4, 5)]
    for a, b, c in product(grid, repeat=3):
        x, y, z = 1-a*a, 1-b*b, 1-c*c
        g = a*a+x*b
        h = a**3+2*a*x*b-a*x*b*b+x*y*c
        for n, factored in enumerate((x, x*x*y, x**3*y*y*z), 2):
            require(determinant([1, a, g, h][:n]) == factored, (n, a, b, c))
        third = -2*(h-2*a*g+F(2, 3)*a**3)
        require(abs(third) <= 2, (a, b, c))
        if a == b == 0:
            require(third == -2*c, c)
    for t in (F(1, 4), F(1), F(3, 2), F(2), F(5, 2), F(7)):
        bound = 2*t*max(1, t-1)
        for a, b in product(grid, repeat=2):
            v = 2*t*(t*a*a-(a*a+(1-a*a)*b))
            require(v == 2*t*((t-1)*a*a-(1-a*a)*b) and abs(v) <= bound, (t, a, b))
            if (t <= 2 and a == 0 and abs(b) == 1) or (t >= 2 and abs(a) == 1):
                require(abs(v) == bound, (t, a, b))


def identities():
    require(E == F(4697191, 1728000), E)
    for n in range(2, 9):
        prev = atom(n-1) + [0]
        earlier = atom(n-2) + [0, 0]
        for i, a in enumerate(atom(n)):
            rhs = (2*n-2)*prev[i] - (n-2)*earlier[i]
            if i:
                rhs -= 2*prev[i-1]
            require(n*a == rhs, (n, i))
    a = atom(2)
    crit = [(i+1)*v-w for i, (v, w) in enumerate(zip(a[1:]+[0], a))]
    require(crit == [-2, 6, -2], crit)
    require(value(crit, F(2618, 1000)) > 0 > value(crit, F(2619, 1000)), crit)


def lean_row(cs):
    return ("".join(f".more ({i}) (" for i in cs[:-1]) +
            f".last ({cs[-1]})" + ")"*(len(cs)-1))


def lean_tree(paths, path=""):
    if path in paths:
        return ".leaf"
    require(any(p.startswith(path) for p in paths), path)
    left = lean_tree(paths, path+"L")
    right = lean_tree(paths, path+"R")
    return f"(.fork {left} {right})"


def replay(records):
    source = (ROOT / "lean" / "KrzyzSchurLaguerreEnvelope.lean").read_text(encoding="utf-8")
    for n in range(9):
        row = lean_row([int(fac(n)*a) for a in atom(n)])
        require(f"def A{n} : Row D{n} := {row}\n" in source, n)
    for case in records:
        n, m, k = case["n"], case["minimum"], case["peak_degree"]
        for j in (m-1, m, k):
            row = lean_row([fac(j)//fac(i) for i in range(j+1)])
            require(f"def T{j} : Row D{j} := {row}\n" in source, j)
            pad = "Y ("*(j-n) + f"A{n}" + ")"*(j-n)
            body = f"P r s T{j} (scale {fac(j)//fac(n)} ({pad}))"
            require(f"def P{n}_{j} (r s : Int) := {body}\n" in source, body)
        for key, j, r in (("unit", m, 100), ("peak", k, case["percent"])):
            for sign, leaves in case[key].items():
                tree = lean_tree({leaf["path"] for leaf in leaves})
                target = f"(P{n}_{j} {r} ({sign})) :=\n  rational_pos _ {tree} "
                require(target in source, target)


def main():
    identities()
    schur_checks()
    records = list(cases())
    replay(records)
    require(all(a > b for a, b in zip([100]+RATIOS, RATIOS)), RATIOS)
    result = dict(all_checks_passed=True, e_hi=str(E),
                  M_n={str(c["n"]): c["minimum"] for c in records},
                  rho_n_upper={str(c["n"]): str(F(c["percent"], 100)) for c in records},
                  checks=["recurrence", "critical_bracket", "schur_grid",
                          "minimality_witnesses", "peak_counterexamples",
                          "positive_coefficients", "lean_rows_and_trees"],
                  certificates=records)
    dest = ROOT / "KRZYZ_SCHUR_LAGUERRE_CERT.json"
    dest.write_bytes((json.dumps(result, sort_keys=True, indent=2)+"\n").encode("ascii"))
    print("all_checks_passed: true")


if __name__ == "__main__":
    main()
