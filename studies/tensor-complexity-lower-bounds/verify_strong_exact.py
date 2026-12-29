#!/usr/bin/env python3
"""Exact rank, all fields. See STRONG.md for the universal linear-algebra steps."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path

PATH = Path(__file__).resolve().parent / "certificates" / "strong.json"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def check_types(node):
    if type(node) is list:
        for item in node:
            check_types(item)
    elif type(node) is dict:
        for item in node.values():
            check_types(item)
    else:
        require(type(node) in (int, str), "unexpected scalar")


def unique(items):
    require(len(dict(items)) == len(items), "duplicate key")
    return dict(items)


def skew(n, a, m):
    """Enumerate (l,rho) and when d=2 also h, under §2 of the proof."""
    d, t = n - 1, a - 1
    b = t * m
    best, stats = n * a * m + 1, Counter()
    # The q needed by any shortest algorithm is at most this schoolbook cap.
    cap = n * a * m - (n + t) * m
    for l in range(d, cap + 1):
        for rho in range(d, min(b, l) + 1):
            if l > d * rho:
                continue
            if d >= 2 and l == d * rho and rho < b:
                stats["direct_sum"] += 1
                continue
            h_low = (d * rho + (d - 2) * l + 1) // 2
            # Only a lower bound for h is needed except at d=2.
            choices = range(h_low, min(b, 2*l) + 1) if d == 2 else [h_low]
            for h in choices:
                if d == 2 and 2*h - l < min(2, b - h):
                    stats["invariant"] += 1
                    continue
                q = max(l, (d*t*m + t*h - l + d*t - 1) // (d*t))
                require(l + d*t*q >= d*t*m + t*h, "skew arithmetic")
                stats["dimension"] += 1
                best = min(best, (n+t)*m + q)
    require(best <= n*a*m, "missing skew cases")
    return best, dict(stats)


def conductor_reason(q, s, r, lower_2qs, z, d, e):
    """p=3. Return the first applicable contradiction from §§3-5."""
    f = q - 1
    if z and z + 2 > f*s:
        return "product_growth"
    if d + z < 3*(3+f)*s - 2*r:
        return "alternating_pair"
    if bool(d) != bool(e):
        return "zero"
    if z > f*(s-1) and r < q*s + 3*(s+2):
        return "surjections"
    if d == 0:
        return ""
    if r - s - lower_2qs < q - 1:
        if e == d:
            return "line"
        if e == d + 1:
            cost = r - 2*s - q*s
            if e >= 3 and cost < 3*q-3:
                return "plane_three"
            if cost < f*((e+1)//2):
                return "plane_rows"
    if z > f*(s-2):
        if z+1 > f*(s-1):
            if e > s-2 or e < 3:
                return "injections"
        elif z+2 > f*(s-1):
            if e > s-1:
                return "one_line"
        elif e > s:
            return "common_null"
    if q == s == 4 and z == 6 and e >= 6 and r < 48:
        return "split_48"
    return ""


def trial(q, s, r, lower_2qs):
    stats = Counter()
    for z in range((q-1)*s + 1):
        # e>=d, (q-1)*e<=r-3s, so this includes every possible pair.
        for d, e in combinations_with_replacement(range((r - 3*s)//(q-1) + 1), 2):
            reason = conductor_reason(q, s, r, lower_2qs, z, d, e)
            if not reason:
                return None
            stats[reason] += 1
    return dict(stats)


def table():
    rank, records = {}, {}
    for a, n, m in combinations_with_replacement(range(1, 7), 3):
        if a == 1:
            rank[a,n,m] = n*m
            continue
        key = f"{a}{n}{m}"
        raw, count = skew(n, a, m)
        sub = max(rank[tuple(sorted((x-1,y,z)))] + z
                  for x,y,z in permutations((a,n,m)))
        r = max(raw, sub)
        excluded = {}
        if a == 3:
            while r <= a*n*m:
                reasons = trial(n, m, r, rank[2,n,m])
                if reasons is None:
                    break
                excluded[str(r)] = reasons
                r += 1
        require(r <= a*n*m, "rank exceeds schoolbook")
        rank[a,n,m] = r
        records[key] = dict(skew=raw, skew_counts=count, substitution=sub,
                            conductor_exclusions=excluded)
    return {f"{a}{n}{m}":r for (a,n,m),r in rank.items() if a>1}, records


def skew_matrix(t):
    # mu_t(C,C')_ij = C_ij + C'_(i+1)j, i=0,...,t-2.
    pairs = list(combinations(range(t), 2))
    def wedge(i,j,u,v):
        return int((i,j)==(u,v)) - int((i,j)==(v,u))
    return [[wedge(i+b,j,u,v) for b in (0,1) for u,v in pairs]
            for i in range(t-1) for j in range(t)]


def blocks():
    # Koszul matrix on a 2 x 2 hyperplane, tensored with I_q in the proof.
    d, x, y = [[1,0],[0,-1]], [[0,1],[0,0]], [[0,0],[1,0]]
    z = [[0,0],[0,0]]
    def neg(a):
        return [[-v for v in row] for row in a]
    a = [[z,d,x],[neg(d),z,y],[neg(x),neg(y),z]]
    return [[a[i//2][j//2][i%2][j%2] for j in range(6)] for i in range(6)]


def split_344():
    # U_ab V_cd W_kg. Coefficient flattening on (c,k,g) vs (a,b,d).
    rows = list(product(range(4), range(4), range(3)))
    cols = list(product(range(3), range(4), range(4)))
    return [[int(a == g and b == c and d == k) for a,b,d in cols] for c,k,g in rows]


def inverse(a):
    n = len(a)
    aug = [list(map(Fraction,row)) + [Fraction(i==j) for j in range(n)]
           for i,row in enumerate(a)]
    det = Fraction(1)
    for i in range(n):
        k = next((j for j in range(i,n) if aug[j][i]), None)
        require(k is not None, "singular")
        if k != i:
            aug[i], aug[k] = aug[k], aug[i]
            det *= -1
        d = aug[i][i]
        det *= d
        aug[i] = [x/d for x in aug[i]]
        for j,row in enumerate(aug):
            if j != i and row[i]:
                aug[j] = [x - row[i]*y for x,y in zip(row,aug[i])]
    inv = [row[n:] for row in aug]
    require(abs(det) == 1 and all(x.denominator == 1 for row in inv for x in row),
            "minor must be unimodular")
    return int(det), [list(map(int,row)) for row in inv]


def encode(a):
    return [[i,j,x] for i,row in enumerate(a) for j,x in enumerate(row) if x]


def minors():
    for t in range(2,6):
        yield "mu"+str(t), skew_matrix(t)
    yield "hyperplane", blocks()
    yield "split344", split_344()


def minor_data():
    out = {}
    for key, a in minors():
        det, inv = inverse(a)
        out[key] = dict(order=len(a), det=det, matrix=encode(a), inverse=encode(inv))
    return out


def check_minors(data):
    require(data == minor_data(), "minor, inverse or determinant mismatch")
    for w in data.values():
        n = w["order"]
        cols = [[] for _ in range(n)]
        for i,j,x in w["inverse"]:
            cols[i].append((j,x))
        result = [[0]*n for _ in range(n)]
        for i,k,x in w["matrix"]:
            for j,y in cols[k]:
                result[i][j] += x*y
        require(encode(result) == [[i,i,1] for i in range(n)], "M times inverse")


def check_upper(upper, rank):
    require(set(upper) == {f"22{m}" for m in range(2,7)}
            | {f"23{m}" for m in range(3,7)}, "upper keys")
    for key, terms in upper.items():
        a,b,c = map(int, key)
        require(len(terms) == rank[key], "upper length")
        t = Counter()
        for x,y,z in terms:
            require((len(x),len(y),len(z))==(a*b,b*c,c*a), "coefficient shape")
            for i,u in enumerate(x):
                if u:
                    for j,v in enumerate(y):
                        if v:
                            for k,w in enumerate(z):
                                if w:
                                    t[i,j,k] += u*v*w
        target = {(i*b+j,j*c+k,k*a+i):1
                  for i,j,k in product(range(a), range(b), range(c))}
        require({k:v for k,v in t.items() if v} == target, "trace coefficients "+key)


def verify(w):
    check_types(w)
    require(set(w) == {"rank","proof","unimodular","upper"}, "certificate shape")
    bounds, traces = table()
    require(w["rank"] == bounds and w["proof"] == traces, "rank/profile mismatch")
    check_upper(w["upper"],bounds)
    check_minors(w["unimodular"])


def main():
    w = json.loads(PATH.read_text(encoding="utf8"), object_pairs_hook=unique)
    verify(w)
    mutations = [
        ("rank","333"),
        ("proof","333","skew"),
        ("proof","344","conductor_exclusions","31","split_48"),
        ("unimodular","mu4","matrix",0,2),
        ("unimodular","hyperplane","inverse",1,2),
        ("unimodular","split344","det"),
        ("upper","222",0,0,0),
        ("upper","235",2,1,2),
    ]
    for path in mutations:
        bad = deepcopy(w)
        ref = bad
        for key in path[:-1]:
            ref = ref[key]
        ref[path[-1]] += 1
        try:
            verify(bad)
        except ValueError:
            continue
        raise RuntimeError(f"mutation accepted at {path}")
    print("PASS all-field rank, 35 formats, 9 matching integral schemes,"
          " 6 unimodular witnesses,",len(mutations),"mutations rejected")


if __name__ == "__main__":
    main()
