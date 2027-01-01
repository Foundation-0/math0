"""Exact upper-bound screen. All inputs other than the comparison table are computed."""

import json
import sys
from fractions import Fraction as F
from functools import cache
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TABLE = json.loads((ROOT / "evidence/table.json").read_text())["rows"]


def lp(rows, dim):
    """Maximize sum(x) with x >= 0 and rows (coefficients, RHS). Bland pivots."""
    k = len(rows)
    z = [F(-1)] * dim + [F(0)] * (k + 1)
    tab = [
        [F(a) for a in col] + [F(int(i == j)) for j in range(k)] + [F(b)]
        for i, (col, b) in enumerate(rows)
    ]
    basis = list(range(dim, dim + k))
    if any(row[-1] < 0 for row in tab):
        raise ValueError("infeasible start")
    while True:
        j = next((i for i, a in enumerate(z[:-1]) if a < 0), None)
        if j is None:
            break
        _, _, i = min(
            (row[-1] / row[j], basis[i], i) for i, row in enumerate(tab) if row[j] > 0
        )
        basis[i] = j
        t = tab[i]
        tab[i] = pivot = [a / t[j] for a in t]
        for r in tab + [z]:
            if r is not pivot and r[j]:
                v = r[j]
                for slot, c in enumerate(pivot):
                    if c:
                        r[slot] -= v * c
    x = [F(0)] * (dim + k)
    for i, b in enumerate(basis):
        x[b] = tab[i][-1]
    x = x[:dim]
    y = z[dim:-1]
    if (
        min(x + y) < 0
        or any(sum(a * v for a, v in zip(c, x)) > b for c, b in rows)
        or any(sum(v * r[0][j] for v, r in zip(y, rows)) < 1 for j in range(dim))
        or sum(x) != sum(v * r[1] for v, r in zip(y, rows))
        or sum(x) != z[-1]
    ):
        raise ValueError("primal or dual")
    return 1 + sum(x), x, y


def delsarte(n, w, h):
    # The distance with index i is 2i. Eberlein eigenvalues divided by valencies.
    def q(j, i):
        v = sum(
            (-1) ** u * comb(j, u) * comb(w - j, i - u) * comb(n - w - j, i - u)
            for u in range(min(j, i) + 1)
        )
        return F(v, comb(w, i) * comb(n - w, i))

    return [([-q(j, i) for i in range(h, w + 1)], 1) for j in range(1, w + 1)]


def shell(n, u, v, z, h):
    """Doubly constant weight bound for two disjoint coordinate sets."""
    return two(n, min(u, n - u), v, min(z, v - z), h)


@cache
def two(n, u, v, z, h):
    if u + z < h:
        return 1
    if not u and n:
        return two(0, 0, v, z, h)
    if not z and v:
        return two(n, u, 0, 0, h)
    upper = []
    if u:
        upper.extend(
            (
                n * shell(n - 1, u - 1, v, z, h) // u,
                n * shell(n - 1, u, v, z, h) // (n - u),
            )
        )
    if z:
        upper.extend(
            (
                v * shell(n, u, v - 1, z - 1, h) // z,
                v * shell(n, u, v - 1, z, h) // (v - z),
            )
        )
    M = min(upper)

    def moment(N, U):
        if U == 0:
            return 0
        q, r = divmod(M * U, N)
        return q * ((q - 1) * N + 2 * r)

    while M > 1 and moment(n, u) + moment(v, z) > M * (M - 1) * (u + z - h):
        M -= 1
    return M


def local_rows(n, w, h):
    # Neighbours at distance 2i delete i ones and insert i zeros.
    limit = {i: shell(w, i, n - w, i, h) for i in range(h, w + 1)}
    for i, cap in limit.items():
        yield [int(j == i) for j in limit], cap
        for j in range(i + 1, w + 1):
            if min(i + j, 2 * w - i - j) + min(i + j, 2 * (n - w) - i - j) < 2 * h:
                yield [F(int(k in (i, j)), limit[k]) for k in limit], 1


def scan():
    limits = {}
    tables = {(n, d, w): (lo, hi) for n, d, w, lo, hi in TABLE}
    output = []
    for n in range(1, 81):
        for d in (6, 8, 10, 12):
            h = d // 2
            for w in range(min(n // 2, 12) + 1):

                def get(i, j, d=d):
                    return limits[i, d, min(i - j, j)]

                key = n, d, w
                if w < h:
                    limits[key] = 1
                    continue
                a = get(n - 1, w - 1)
                j1, j0 = n * a // w, n * get(n - 1, w) // (n - w)
                rem = n * a - j1 * w
                loss = 0
                if rem:
                    for t in range(2, w - h + 2):
                        layer = get(n - t, w - t)
                        if (
                            get(n - t + 1, w - t + 1) * (w - t + 1)
                            != (n - t + 1) * layer
                        ):
                            break
                        if prod(range(rem - t + 1, rem)) * layer < prod(
                            range(w - t + 1, w)
                        ):
                            loss = t
                            break
                m = min(j1 - int(loss > 0), j0)
                while m > 1:
                    q, s = divmod(m * w, n)
                    if q * (n * (q - 1) + 2 * s) <= (w - h) * m * (m - 1):
                        break
                    m -= 1
                counted = m
                # Solve both LPs at every observed cell. Include extra smaller slices.
                if (
                    n <= 32
                    or w <= h + 2
                    or (d, w) == (8, 7)
                    or (d, w) == (6, 6)
                    or key in tables
                ):
                    rows = delsarte(n, w, h)
                    rational, _, _ = lp(rows, w - h + 1)
                    m = min(m, int(rational))
                    # Bound all neighbours meeting a fixed row in >= s positions,
                    # counting the common s-subsets with multiplicity.
                    for s in range(1, w - h + 1):
                        rows.append(
                            (
                                [comb(w - i, s) for i in range(h, w + 1)],
                                comb(w, s) * (get(n - s, w - s) - 1),
                            )
                        )
                    # Repeat for coordinates where both rows have a zero.
                    for s in range(1, min(3, n - w - h) + 1):
                        rows.append(
                            (
                                [comb(n - w - i, s) for i in range(h, w + 1)],
                                comb(n - w, s) * (get(n - s, w) - 1),
                            )
                        )
                    rows.extend(local_rows(n, w, h))
                    refined, _, _ = lp(rows, w - h + 1)
                    m = min(m, int(refined))
                limits[key] = m
                if key in tables and tables[key][1] is not None:
                    lo, hi = tables[key]
                    if m < lo:
                        raise ValueError((key, m, lo))
                    output.append(
                        [
                            *key,
                            hi,
                            j1,
                            j0,
                            loss,
                            counted,
                            str(rational),
                            str(refined),
                            m,
                        ]
                    )
                    if m < hi:
                        print(
                            key,
                            hi,
                            "to",
                            m,
                            "Johnson",
                            j1,
                            j0,
                            "loss",
                            loss,
                            "LP",
                            rational,
                            refined,
                        )
    return output


if __name__ == "__main__":
    out = scan()
    print(len(out), "comparisons")
    text = "n,d,w,table_upper,one,zero,deficient_layer,counted,delsarte,augmented,minimum\n"
    text += "".join(",".join(map(str, r)) + "\n" for r in out)
    file = ROOT / "evidence/scan.csv"
    if sys.argv[1:] == ["--write"]:
        file.write_text(text)
    elif sys.argv[1:] or text != file.read_text():
        raise SystemExit("unexpected options or scan mismatch")
