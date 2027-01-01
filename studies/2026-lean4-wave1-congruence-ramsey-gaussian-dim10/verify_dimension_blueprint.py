"""Exact arithmetic for the DimensionTen pair blueprint. No Lean execution."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, lcm
from pathlib import Path
import json
import re
import sys


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def source():
    root = Path(__file__).resolve().parent
    helper = root / "DimensionTenPair_Lemmas.lean"
    if helper.is_file():
        rows = helper.read_text(encoding="utf-8").split("def hodgeZ ", 1)[1]
        entries = rows.split(":=", 1)[1].split("theorem hodge_cast", 1)[0]
        check(list(map(int, re.findall(r"-?\d+", entries))) ==
              [SIG[i] * (i + j == 5) for i, j in product(I6, repeat=2)], "hodgeZ")
    path = root / "refs/ComparatorChallenges/DimensionTenPair.lean"
    if not path.exists():
        return
    body = path.read_bytes()
    check(sha256(body).hexdigest() ==
          "0b18f44a8ed5a3f80b005b35c36257f415a3741d8027616a026c1125c3daf269",
          "challenge source changed")
    text = body.decode("utf-8")

    def literals(def_name, end_name):
        s = text.split("def " + def_name + " ", 1)[1].split(":=", 1)[1]
        return list(map(int, re.findall(r"-?\d+", s.split("def " + end_name + " ", 1)[0])))

    check(literals("blocksZ", "blocks") == [z for a in B for row in a for z in row], "blocksZ")
    check(literals("symmetricPairs", "exteriorPairs") == [z for e in S for z in e], "symmetricPairs")
    check(literals("exteriorPairs", "symmetricIsometry") == [z for e in E for z in e], "exteriorPairs")
    check(literals("hodgeComplement", "firstSix") ==
          [SIG[i] * (i + j == 5) for i, j in product(I6, repeat=2)], "hodgeComplement")


B = (
    ((6,0,0,0), (0,6,0,0), (0,0,6,0), (0,0,0,6), (0,0,0,0), (0,0,0,0)),
    ((-12,0,0,0), (0,-6,0,0), (0,0,6,0), (0,0,0,12), (-6,0,6,6), (-6,-6,6,0)),
    ((0,6,-2,0), (6,6,0,2), (-2,0,10,0), (0,2,0,24), (0,0,0,6), (0,-6,6,-6)),
    ((0,0,-4,-3), (0,-2,-3,-4), (-4,-3,11,6), (-3,-4,6,25), (6,6,0,0), (0,-6,6,6)),
)
I4, I6, I10 = range(4), range(6), range(10)
S = list(combinations_with_replacement(I4, 2))
E = list(combinations(I4, 2))
PAIRS = list(combinations(I6, 2))
SIG = (1, -1, 1, 1, -1, 1)


def kraus(a, b):
    def term(i, j, u, v):
        return B[i][a][u] * B[j][b][v] - B[i][a][v] * B[j][b][u]
    return [[term(i, j, u, v) + (term(j, i, u, v) if i != j else 0)
             for i, j in S] for u, v in E]


def transpose(rows):
    return list(zip(*rows, strict=True))


def rank(rows, p):
    a = [[x % p for x in row] for row in rows]
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        inv = pow(a[k][j], -1, p)
        for i in range(k + 1, len(a)):
            if a[i][j]:
                t = a[i][j] * inv
                a[i] = [(x - t * y) % p for x, y in zip(a[i], a[k], strict=True)]
        k += 1
    return k


def check_operators():
    for i, j, u, v in product(I4, repeat=4):
        check(sum(B[i][a][u] * B[j][a][v] - B[i][a][v] * B[j][a][u] for a in I6) == 0,
              "asymmetric pencil block")
    X = {e: kraus(*e) for e in PAIRS}
    for a, b in product(I6, repeat=2):
        check(kraus(a, b) == [[-x for x in row] for row in kraus(b, a)], "order sign")
    for a, b, i, j in product(I6, I6, I10, I10):
        check(sum(M[a][i] * M[b][j] - M[b][i] * M[a][j] for M in X.values()) == 0,
              "transpose symmetry of exterior map")
    pairs = list(product(I10, repeat=2))
    A = {(r, s): [sum(U[k][i] * SIG[k] * V[5-k][j] for k in I6) for i, j in pairs]
         for r, U in X.items() for s, V in X.items()}
    a00 = sum(row[0] ** 2 for row in A.values())
    check(a00 == 6 * 1296**2, "leading Choi entry")
    check(rank(list(A.values()), 5) == 80, "Choi vector span")
    check(rank([row for M in X.values() for row in M], 5) == 10 and
          rank([row for M in X.values() for row in transpose(M)], 5) == 6, "stack ranks")
    return A


def solve(A, C):
    """Compute inverse(A) C over the rationals and reject a missing pivot."""
    n = len(A)
    a = [[Q(x) for x in row + rhs] for row, rhs in zip(A, C, strict=True)]
    for i in range(n):
        k = next((j for j in range(i, n) if a[j][i]), None)
        check(k is not None, "singular interpolation system")
        a[k], a[i] = a[i], a[k]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(n):
            if i != j and a[j][i]:
                t = a[j][i]
                a[j] = [x - t*y for x, y in zip(a[j], a[i], strict=True)]
    return [row[n:] for row in a]


def left(v, M):
    return [sum(x*y for x, y in zip(v, col, strict=True)) for col in transpose(M)]


def discover(A, compact=False):
    """Interpolate ten test coordinates and a degree twenty eliminant."""
    mon = [t for d in range(5) for t in combinations_with_replacement((1, 2, 3), d)]
    ids = [mon.index(tuple(sorted(k for k in s+t if k))) for s, t in product(S, repeat=2)]
    rows = []
    for i, j, k, l in combinations(I6, 4):
        row = [0] * 35
        for idx, w in zip(ids, A[(i, j), (k, l)], strict=True):
            row[idx] += w
        rows.append(row)
    tail = solve([r[20:] for r in rows], [[-x for x in r[:20]] for r in rows])
    identity = [[int(i == j) for j in range(20)] for i in range(20)]
    mult = [(identity + tail)[mon.index((1,) + t)] for t in mon[:20]]
    V = [identity[0]]
    for _ in range(20):
        V.append(left(V[-1], mult))
    inv = solve(V[:20], identity)
    relation = left(V[20], inv)
    scale = lcm(*(x.denominator for x in relation))
    f = [-int(scale*x) for x in relation] + [scale]
    if compact:
        # Column zero of the matrix polynomial (f(T) I - f(M))/(T I - M).
        # Its first ten entries are ordered by symmetric monomials.
        col = [Q(0)] * 20
        table = []
        for c in f[:0:-1]:
            col = left(col, transpose(mult))
            col[0] += c
            table.append(col)
        rows = transpose(table[::-1])
        coords = [rows[mon.index(tuple(x for x in ij if x))] for ij in S]
        check(all(x.denominator == 1 for row in coords for x in row), "integral short rows")
        return f, [[int(x) for x in row] for row in coords]
    # Simultaneous rational interpolation. Seek u of degree 12 with
    # u*y and u*z of degree at most 13 in Q[T]/(f).
    def powers(row):
        out = [row]
        for _ in range(12):
            v = out[-1]
            out.append([x - v[-1]*Q(f[i], f[-1]) for i, x in enumerate([0]+v[:-1])])
        return out
    y, z = powers(inv[2]), powers(inv[3])
    tail = transpose(y)[14:] + transpose(z)[14:]
    sol = solve([list(r[:12]) for r in tail], [[-r[12]] for r in tail])
    u = [r[0] for r in sol] + [Q(1)]
    v, w = left(u, y), left(u, z)
    check(not any(v[14:] + w[14:]), "simultaneous interpolation")
    den = lcm(*(x.denominator for x in u + v + w))
    coords = [[int(den*x) for x in row] for row in (u+[0], [0]+u, v[:14], w[:14])]
    return f, coords


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def check_divisibility(h, f):
    r = list(h)
    for j in reversed(range(len(r) - 20)):
        q, rem = divmod(r[j+20], f[-1])
        check(rem == 0, "integral quotient")
        for k, x in enumerate(f):
            r[j+k] -= q*x
    check(not any(r), "nonzero remainder on a Choi test")


def ordered_tests(R, f, A):
    """Match the ordered Kraus indices, transposed Hodge matrix and formPoly."""
    W = {e: kraus(*e) for e in product(I6, repeat=2)}
    pairs = list(product(I10, repeat=2))
    rr = [mul(R[i], R[j]) for i, j in pairs]
    forms = set()
    nonzero = 0
    for r, s in product(W, repeat=2):
        U, V = W[r], W[s]
        row = tuple(sum(U[5-k][i]*SIG[k]*V[k][j] for k in I6) for i, j in pairs)
        if r in PAIRS and s in PAIRS:
            check(row == tuple(A[r, s]), "ordered form disagrees with reduced form")
        if r == (0, 1) and s == (2, 3):
            check(row[0] == 1296 and Q(row[0], 2) == 648, "fixed nonzero entry")
        nonzero += int(row[0] != 0)
        forms.add(row)
    check(nonzero == 24, "ordered leading entries")
    images = {tuple(left(row, rr)) for row in forms}
    # Reduction modulo f preserves the evaluations at roots. The scaled
    # coordinates no longer satisfy every original polynomial identity
    # before reduction, so these 241 images need their own divisions.
    check(len(forms) == 451 and len(images) == 241 and (0,)*39 in images,
          "ordered forms and reduced images")
    for h in sorted(images):
        check_divisibility(h, f)


def check_tests(A, f, coords):
    """Check all 225 annihilations directly in Z[T] without the discovery assumptions."""
    check(len(f) == 21 and f[-1] > 0 and gcd(*f) == 1, "primitive degree")
    P = [mul(coords[i], coords[j]) for i, j in S]
    pp = [mul(s, t) for s, t in product(P, repeat=2)]
    images = {tuple(left(row, pp)) for row in A.values()}
    check(len(images) == 31 and (0,) * 53 in images, "alternating images")
    for h in sorted(images):
        check_divisibility(h, f)
    # Scale each degree-26 row by the same seven leading factors.
    # Check a fixed minor using subset expansion independent of elimination.
    scaled = []
    for row in P:
        r = row[:]
        for j in reversed(range(7)):
            t = r[j+20]
            r = [f[-1]*x for x in r]
            for k, x in enumerate(f):
                r[j+k] -= t*x
        check(not any(r[20:]), "pseudo-remainder degree")
        scaled.append(r[:20])
    ordered_tests(scaled, f, A)
    # minorZ uses the coefficient index as the row index.
    minor = transpose(scaled)[0:10]
    det = {(): 1}
    for i in range(10):
        for cols in combinations(I10, i+1):
            det[cols] = sum((-1)**(i+k)*minor[i][j]*det[cols[:k]+cols[k+1:]]
                            for k, j in enumerate(cols)) % 13
    check(det[tuple(I10)] == 11, "first ten columns mod 13")

    def rank_at_13(polys):
        rems = [modpoly(h, f, 13) for h in polys]
        return rank([r + [0]*(20-len(r)) for r in rems], 13)
    check(rank_at_13(P) == 10, "coordinate independence")
    check(rank_at_13(pp) == 20, "independent tests")
    return scaled


def modpoly(a, b, p):
    r = [x % p for x in a]
    inv = pow(b[-1], -1, p)
    while r:
        if not r[-1]:
            r.pop()
        elif len(r) < len(b):
            return r
        else:
            t = r[-1] * inv
            for i in range(1, len(b)+1):
                r[-i] = (r[-i] - t*b[-i]) % p
    return r


def frobenius_test(f, p, steps, expected):
    check(all(p % d for d in range(2, p)), "composite modulus")
    check(f[-1] % p != 0, "degree loss")
    g = [(c * pow(f[-1], -1, p)) % p for c in f]

    def degree(h):
        a, b = g, modpoly(h, g, p)
        while b:
            a, b = b, modpoly(a, b, p)
        return len(a) - 1

    check(degree([i*c for i, c in enumerate(g) if i]) == 0, "multiple root")
    for n, d in zip(steps, expected, strict=True):
        acc, base, k = [1], [0, 1], p**n
        while k:
            if k % 2:
                acc = modpoly(mul(acc, base), g, p)
            base = modpoly(mul(base, base), g, p)
            k //= 2
        acc += [0, 0]
        acc[1] -= 1
        check(degree(acc) == d, "Frobenius fixed point count")


def check_compact(A, f):
    elim, rows = discover(A, compact=True)
    check(f == elim and all(len(row) == 20 for row in rows), "short witness degree")
    check(max(map(abs, f+sum(rows, []))) <= 10**35, "short coefficient height")
    ordered_tests(rows, f, A)
    minor = [list(row) for row in transpose(rows)[:10]]
    ident = [[int(i == j) for j in I10] for i in I10]
    inv = [[x.numerator * pow(x.denominator, -1, 13) % 13 for x in row]
           for row in solve(minor, ident)]
    check([[x%13 for x in left(row, inv)] for row in minor] == ident, "inverse certificate")
    # Compute the actual residue by elimination with row exchanges.
    work = [[x % 13 for x in row] for row in minor]
    det = 1
    for j in I10:
        k = next((i for i in range(j,10) if work[i][j]), None)
        check(k is not None, "singular residue")
        if j != k:
            work[k], work[j] = work[j], work[k]
            det = -det
        det *= work[j][j]
        for i in range(j+1,10):
            t = work[i][j]*pow(work[j][j], -1, 13)
            work[i] = [(x-t*y)%13 for x,y in zip(work[i],work[j],strict=True)]
    check(det % 13 == 4, "short determinant")
    helper = Path(__file__).resolve().with_name("DimensionTenPair_Lemmas.lean")
    if helper.is_file():
        src = helper.read_text(encoding="utf-8")
        for name, expected in (("elimCoeffs",f), ("rowCoeffs",rows), ("inverse13",inv)):
            text = src.split("def "+name+" ",1)[1].split(":=",1)[1].split("\n\n",1)[0]
            check(json.loads(text.replace("![","[")) == expected, name+" in Lean")
    radix, window = 10**100, 10**55
    powers = [radix**k for k in range(21)]

    def pack(row):
        return sum(x*powers[k] for k,x in enumerate(row))

    def value(r):
        return [sum(x*y for x,y in zip(line, codes, strict=True)) for line in kraus(*r)]

    codes = list(map(pack, rows))
    W = {e: value(e) for e in product(I6, repeat=2)}
    base = pack(f)
    cache = {}
    for r,s in product(W, repeat=2):
        h = sum(W[r][k]*SIG[k]*W[s][5-k] for k in I6)
        if h not in cache:
            z, rem = divmod(h, base)
            digits = [((z+t//2)//t+window)%(2*window)-window for t in powers[:19]]
            check(not rem and pack(digits) == z, "signed quotient")
            check(max(map(abs, digits)) <= window, "quotient digit bound")
            cache[h] = pack(digits)
        check(h == base*cache[h], "packed product")
    check(len(cache) == 241, "packed forms")
    data = json.dumps({"f": f, "R": rows}, separators=(",", ":"), sort_keys=True) + "\n"
    check(sha256(data.encode("ascii")).hexdigest() ==
          "787edd314b5195b8decd63f700d955b9033e91ea2c886052abb797a53416c6f4",
          "short certificate digest")
    return data


def main():
    source()
    A = check_operators()
    f, coords = discover(A)
    R = check_tests(A, f, coords)
    compact = check_compact(A, f)
    frobenius_test(f, 13, [1, 19], [1, 20])
    frobenius_test(f, 19, [1, 15], [0, 18])
    check(comb(18, 9) == 48620 and comb(20, 10) == 184756, "threshold counts")
    data = json.dumps({"f": f, "R": R}, separators=(",", ":"), sort_keys=True) + "\n"
    check(sha256(data.encode("ascii")).hexdigest() ==
          "405a2b7d2f4382abbe9ab9af6d283e88f08a6e8ca2e54b1693220c3e9a47cb8b",
          "polynomial certificate changed")
    if sys.argv[1:] == ["--compact"]:
        sys.stdout.write(compact)
        return
    if sys.argv[1:] == ["--certificate"]:
        sys.stdout.write(data)
        return
    check(not sys.argv[1:], "use no arguments, --compact or --certificate")
    print("compact PASS  det_mod13=4  right_inverse=100  packed_products=1296  quotients=241")
    print("ordered forms PASS  integer_divisibilities=1296  images=241  product_entry=648")
    print("dimension-ten arithmetic PASS  Choi[00,00]=10077696  span_mod5=80  stacks=10,6")
    print("original tests PASS  integer_divisibilities=225  ranks_mod13=10,20  det_mod13=11  degree=20")
    print("Frobenius fixed counts PASS  p=13:1,20  p=19:0,18  exponents=1,19/1,15")


if __name__ == "__main__":
    main()
