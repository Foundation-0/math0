#!/usr/bin/env python3
# Tropical dominant cancellation over rational Laurent polynomials.
# Zero floats. Zero bare asserts. Pure Fraction / integer arithmetic over Q(t).
import json, hashlib, itertools
from pathlib import Path
from fractions import Fraction


# ---------- Laurent polynomial: dict {int exponent -> Fraction coeff}, max-plus valuation ----------
def P(d=None):
    r = {}
    if d:
        for k, v in d.items():
            if v != 0:
                r[int(k)] = Fraction(v)
    return r


def padd(a, b):
    r = dict(a)
    for k, v in b.items():
        nv = r.get(k, Fraction(0)) + v
        if nv != 0:
            r[k] = nv
        elif k in r:
            del r[k]
    return r


def psub(a, b):
    return padd(a, {k: -v for k, v in b.items()})


def pmul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = ka + kb
            nv = r.get(k, Fraction(0)) + va * vb
            if nv != 0:
                r[k] = nv
            elif k in r:
                del r[k]
    return r


def padd_all(lst):
    r = P()
    for x in lst:
        r = padd(r, x)
    return r


def val(a):  # max-plus valuation: max exponent with nonzero coeff; -inf for zero
    return max(a.keys()) if a else None


def lc(a):  # leading coefficient (at max exponent)
    return a[val(a)] if a else Fraction(0)


def pge0(a):  # >= 0 in ordered field K: zero, or lc > 0
    if not a:
        return True
    return lc(a) > 0


def pgt0(a):
    return bool(a) and lc(a) > 0


def tpow(e, c=Fraction(1)):
    return P({int(e): Fraction(c)})


# ---------- matrices over K ----------
def mat_minor(A, I, J):
    n = len(I)
    if n == 0:
        return P({0: Fraction(1)})
    total = P()
    for perm in itertools.permutations(range(n)):
        # sign of permutation
        p = list(perm)
        s = 1
        for i in range(n):
            for j in range(i + 1, n):
                if p[i] > p[j]:
                    s = -s
        term = P({0: Fraction(s)})
        for i in range(n):
            term = pmul(term, A[I[i]][J[perm[i]]])
        total = padd(total, term)
    return total


def all_minors(A):
    n = len(A)
    out = []
    for k in range(1, n + 1):
        for I in itertools.combinations(range(n), k):
            for J in itertools.combinations(range(n), k):
                out.append((I, J, mat_minor(A, list(I), list(J))))
    return out


def is_TN(A):
    return all(pge0(m) for _, _, m in all_minors(A))


def is_TP(A):
    return all(pgt0(m) for _, _, m in all_minors(A))


# ---------- tropicalization ----------
def trop(A):
    return [[val(e) for e in row] for row in A]


def tadd(x, y):  # max-plus add with -inf (None)
    if x is None or y is None:
        return None
    return x + y


def tge(a, b):  # a >= b in R_max with None = -inf
    if a is None:
        return b is None
    if b is None:
        return True
    return a >= b


def trop_perm(A, I, perm):  # perm: tuple of column indices for rows I
    r = 0
    for i in range(len(I)):
        v = A[I[i]][perm[i]]
        if v is None:
            return None
        r += v
    return r


def c_k_trop(A, k):
    n = len(A)
    best = None
    for I in itertools.combinations(range(n), k):
        for perm in itertools.permutations(I):
            w = trop_perm(A, I, perm)
            if w is not None and (best is None or w > best):
                best = w
    return best


def I_k_dominant(A, k, c):
    n = len(A)
    out = []
    for I in itertools.combinations(range(n), k):
        ws = [trop_perm(A, I, p) for p in itertools.permutations(I)]
        ws = [w for w in ws if w is not None]
        if ws and max(ws) == c:
            out.append(I)
    return out


def monge_ok(A):
    n = len(A)
    for i1, i2 in itertools.combinations(range(n), 2):
        for j1, j2 in itertools.combinations(range(n), 2):
            if not tge(tadd(A[i1][j1], A[i2][j2]), tadd(A[i1][j2], A[i2][j1])):
                return False
    return True


def strict_monge(A):
    n = len(A)
    for i1, i2 in itertools.combinations(range(n), 2):
        for j1, j2 in itertools.combinations(range(n), 2):
            lhs = tadd(A[i1][j1], A[i2][j2])
            rhs = tadd(A[i1][j2], A[i2][j1])
            if lhs is None or rhs is None:
                if not (lhs is None and rhs is None):
                    return False
            elif lhs <= rhs:
                return False
    return True


results = {"checks": [], "theorems": {}}


def check(name, cond):
    if not cond:
        raise ValueError("FAILED: " + name)
    results["checks"].append(name)


# ================= Theorem 1: TN kills cross-minor cancellation =================
def make_LDU(n, avals, b, c):
    # A = L D U with L lower bidiag (1, t^{c_i} at (i+1,i)), U upper (t^{b_i} at (i,i+1)), D diag t^{a_i}
    L = [
        [
            P({0: 1}) if i == j else (tpow(c[i - 1]) if j == i - 1 else P())
            for j in range(n)
        ]
        for i in range(n)
    ]
    U = [
        [P({0: 1}) if i == j else (tpow(b[i]) if j == i + 1 else P()) for j in range(n)]
        for i in range(n)
    ]
    D = [[tpow(avals[i]) if i == j else P() for j in range(n)] for i in range(n)]

    def mm(X, Y):
        return [
            [padd_all([pmul(X[i][k], Y[k][j]) for k in range(n)]) for j in range(n)]
            for i in range(n)
        ]

    return mm(mm(L, D), U)


A3 = make_LDU(3, [3, 1, 0], [1, 1], [1, 1])
check("A3 is TN", is_TN(A3))
check("A3 det > 0", pgt0(mat_minor(A3, [0, 1, 2], [0, 1, 2])))
T3 = trop(A3)
check("A3 tropicalization Monge", monge_ok(T3))

# dominant sets and Delta values for each order
for k in (1, 2, 3):
    c = c_k_trop(T3, k)
    dom = I_k_dominant(T3, k, c)
    Dk = P()
    deltas = {}
    for I in dom:
        m = mat_minor(A3, list(I), list(I))
        v = val(m)
        d = lc(m) if v == c else Fraction(0)
        deltas[str(I)] = {"val": v, "Delta": str(d) if v == c else "0(below)"}
        if v == c:
            Dk = padd(Dk, {c: d})
        check(f"TN: Delta_I >= 0 for I={I} k={k}", d >= 0)
    results["theorems"].setdefault("thm1_TN_deltas", {})[f"n3_k{k}"] = {
        "c_k_trop": c,
        "dominant": [str(I) for I in dom],
        "deltas": deltas,
        "D_k": str(lc(Dk)) if Dk else "0",
    }

# The two dominant principal minors have opposite signs.
At = [[0, 0, 5], [0, 0, 5], [5, 5, 10]]
B = [
    [tpow(0, 2), tpow(0, 1), tpow(5, 1)],
    [tpow(0, 1), tpow(0, 1), tpow(5, 1)],
    [tpow(5, 1), tpow(5, 2), tpow(10, 1)],
]
c2 = c_k_trop(trop(B), 2)
dom2 = I_k_dominant(trop(B), 2, c2)
deltas = {}
Dk = Fraction(0)
for I in dom2:
    m = mat_minor(B, list(I), list(I))
    if val(m) == c2:
        d = lc(m)
        deltas[str(I)] = str(d)
        Dk += d
check(
    "non-TN cross-minor cancellation D_2(c)=0 with nonzero Deltas",
    trop(B) == At
    and monge_ok(At)
    and c2 == 10
    and Dk == 0
    and deltas == {"(0, 2)": "1", "(1, 2)": "-1"},
)
check("B is not TN", not is_TN(B))
results["theorems"]["thm1_nonTN_counterexample"] = {
    "tropical": At,
    "c2": c2,
    "dominant": [str(I) for I in dom2],
    "deltas": deltas,
    "D2": str(Dk),
}

# ================= Theorem 2: LGV / bidiagonal collision =================
# n=2: A = L D U with a+b+c > d' => perm_trop = 2a+b+c, det val = a+d', gap delta
a, b, c, dp = 3, 1, 1, 2  # a+b+c=5 > d'=2
A2 = make_LDU(2, [a, dp], [b], [c])
T2 = trop(A2)
perm_trop = max(T2[0][0] + T2[1][1], T2[0][1] + T2[1][0])
det = mat_minor(A2, [0, 1], [0, 1])
check(
    "n=2 LGV gap: perm_trop > val(det)",
    perm_trop == 2 * a + b + c and val(det) == a + dp and perm_trop > val(det),
)
check("n=2 det positive", pgt0(det))
results["theorems"]["thm2_n2_LGV"] = {
    "perm_trop": perm_trop,
    "val_det": val(det),
    "delta_gap": perm_trop - val(det),
    "det": {str(k): str(v) for k, v in det.items()},
}

# n=2 explicit TP with a+d = b+c and intra-minor cancellation (Delta=0 at dominant level)
# A = [[t^a, t^b],[t^c, t^d]] with a+d = b+c and c11*c22 = c12*c21 -> det leading cancels
aa, bb, cc, dd = 2, 1, 1, 0  # a+d = b+c = 2
# add positive subleading remainder to keep TP: det = t^{a+d} - t^{b+c} = 0 -> add epsilon t^{a+d - delta}
A2c = [
    [tpow(aa, 1), tpow(bb, 1)],
    [tpow(cc, 1), padd(tpow(dd, 1), tpow(dd - 1, Fraction(1, 2)))],
]
det2 = mat_minor(A2c, [0, 1], [0, 1])
check(
    "n=2 cancellation: a+d=b+c and leading coeffs cancel",
    val(det2) == aa + dd - 1 and lc(det2) > 0,
)
check("n=2 TP holds", is_TP(A2c))
results["theorems"]["thm2_n2_cancellation"] = {
    "val_det": val(det2),
    "a+d": aa + dd,
    "b+c": bb + cc,
}

# n=3 and n=4 LGV collision via bidiagonal factorization
for n, av, bv, cv in (
    (3, [4, 2, 0], [1, 1], [1, 1]),
    (4, [5, 3, 1, 0], [1, 1, 1], [1, 1, 1]),
):
    A = make_LDU(n, av, bv, cv)
    T = trop(A)
    check(f"n={n} LDU TN", is_TN(A))
    check(f"n={n} trop Monge", monge_ok(T))
    cn = c_k_trop(T, n)
    dom = I_k_dominant(T, n, cn)
    full = mat_minor(A, list(range(n)), list(range(n)))
    check(f"n={n} LDU det>0", pgt0(full))
    vd = val(full)
    check(
        f"n={n} full: perm_trop >= val(det)",
        cn >= vd and (cn, vd) == {3: (14, 6), 4: (20, 9)}[n],
    )
    results["theorems"].setdefault("thm2_LGV", {})[f"n{n}"] = {
        "perm_trop_full": cn,
        "val_det": vd,
        "gap": cn - vd,
        "det_positive": True,
    }


# ================= Theorem 3: strict Monge => identity strictly dominates =================
def strict_monge_matrix(n):
    # A_ij = i*j strictly Monge? A_{i1 j1}+A_{i2 j2} - (A_{i1 j2}+A_{i2 j1}) = (i2-i1)(j2-j1) > 0
    return [[(i + 1) * (j + 1) for j in range(n)] for i in range(n)]


for n in (2, 3, 4, 5):
    T = strict_monge_matrix(n)
    check(f"n={n} strict Monge", strict_monge(T))
    # lift with positive coeffs
    A = [[tpow(T[i][j], 1) for j in range(n)] for i in range(n)]
    check(f"n={n} lift TP", is_TP(A))
    for k in range(1, n + 1):
        c = c_k_trop(T, k)
        for I in itertools.combinations(range(n), k):
            ident = sum(T[I[i]][I[i]] for i in range(k))
            others = [
                trop_perm(T, I, p)
                for p in itertools.permutations(I)
                if list(p) != list(I)
            ]
            check(
                f"n={n} k={k} I={I} identity strictly dominates",
                all(ident > o for o in others),
            )
            if ident == c:
                m = mat_minor(A, list(I), list(I))
                check(
                    f"n={n} k={k} I={I} val(det)==c and lc>0", val(m) == c and lc(m) > 0
                )
    results["theorems"].setdefault("thm3_strict_monge", {})[f"n{n}"] = (
        "identity strictly dominates all principal minors; Delta_I > 0"
    )


# n=3 boundary: all 16 tight-edge patterns of the 2x2 Monge inequalities
def patterns16():
    ineqs = [((0, 1), (0, 1)), ((0, 1), (1, 2)), ((1, 2), (0, 1)), ((1, 2), (1, 2))]
    reps = {}
    for entries in itertools.product(range(3), repeat=9):
        A = [list(entries[0:3]), list(entries[3:6]), list(entries[6:9])]
        if not monge_ok(A):
            continue
        bits = tuple(
            0 if A[i1][j1] + A[i2][j2] == A[i1][j2] + A[i2][j1] else 1
            for (i1, i2), (j1, j2) in ineqs
        )
        if bits not in reps:
            principal2 = []
            for I in [(0, 1), (0, 2), (1, 2)]:
                ident = A[I[0]][I[0]] + A[I[1]][I[1]]
                other = A[I[0]][I[1]] + A[I[1]][I[0]]
                principal2.append(
                    "identity_strict"
                    if ident > other
                    else ("TIE_cancellable" if ident == other else "anti")
                )
            reps[bits] = {"bits": bits, "A": A, "principal2": principal2}
    rows = [reps[b] for b in sorted(reps)]
    check("all 16 tight-edge patterns realized by Monge matrices", len(rows) == 16)
    return rows


tab = patterns16()
results["theorems"]["thm3_n3_16_patterns"] = tab

# ---------- write deterministic JSON ----------
results["all_checks_passed"] = True
js = json.dumps(results, sort_keys=True, indent=1)
out = Path(__file__).resolve().parent / "TROPICAL_TN_CANCELLATION_CERT.json"
out.write_bytes((js + "\n").encode())
h = hashlib.sha256(out.read_bytes()).hexdigest()
print("ALL CHECKS PASSED:", len(results["checks"]), "checks")
print("SHA256:", h)
