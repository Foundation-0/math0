"""Exact zero-float verification of the Laver A_3 tensor rank bounds.

Self-contained: no imports beyond the standard library, no relative imports,
no bare asserts (safe under `python3 -O`), no floats anywhere. All arithmetic
is exact: Python ints, fractions.Fraction, and modular arithmetic mod p.

What is certified here, exactly:

  UPPER bound  rank(A_3) <= 13 over EVERY field:
    an explicit 13-term rank-1 decomposition with integer coefficients in
    {-1, 0, 1} whose residual against the Laver multiplication tensor is
    identically 0 at all 512 entries, checked both in int and in Fraction
    arithmetic.

  LOWER bound  rank(A_3) >= 13 over every field:
    the four stage claims of the substitution-method lower bound (the same
    claims assembled formally in LaverTensorRank.lean, theorem laver3_lower),
    each certified by exact linear algebra over Q (Fraction) and mod p for
    p in {2, 3, 5, 7}:
      stage1_sep : rank of the 64x4 coefficient matrix is 4
      stage2_eq  : the identity LT(iota x, Phi u, w) = T0 x v w (given
                   u_{4+j} = v_j) holds as a polynomial identity over Z,
                   verified by exact symbolic expansion
      stage3_sep : rank of the 28x3 coefficient matrix is 3
      stage4_sep : the six test equations force z = 0 (two-step exact
                   nullspace/rank computation mirroring the formal proof)
    Exhaustive enumerations over F_2, F_3, F_5, F_7 are also run for
    stage1_sep and stage3_sep as an independent confirmation.

Run modes (R4 parity): the stdout is byte-identical under
  python3 -I -B  /  python3 -I -O -B  /  python3 -I -B -W error
"""

import sys
from fractions import Fraction

N = 8


def fail(msg):
    print("FAIL: " + msg)
    sys.exit(1)


def check(cond, msg):
    if not cond:
        fail(msg)
    print("ok: " + msg)


# --------------------------------------------------------------------------
# 1. The Laver table A_3 from Laver's recursion (pure integer arithmetic)
# --------------------------------------------------------------------------

def laver(n):
    m = 1 << n
    T = [[0] * (m + 1) for _ in range(m + 1)]
    for q in range(1, m + 1):
        T[m][q] = q
    for p in range(m - 1, 0, -1):
        T[p][1] = p + 1
        for q in range(1, m):
            T[p][q + 1] = T[T[p][q]][p + 1]
    return T


L = laver(3)
# 0-indexed labels: lv[p][q] = L[p+1][q+1] - 1
lv = [[L[p + 1][q + 1] - 1 for q in range(N)] for p in range(N)]

ld_ok = True
for a in range(1, N + 1):
    for b in range(1, N + 1):
        for c in range(1, N + 1):
            if L[a][L[b][c]] != L[L[a][b]][L[a][c]]:
                ld_ok = False
check(ld_ok, "A_3 satisfies the left-distributive law (exhaustive 8x8x8, exact int)")

# The lvN table hardcoded in LaverTensorRank.lean (0-indexed labels)
lvN_lean = [
    [1, 3, 5, 7, 1, 3, 5, 7],
    [2, 3, 6, 7, 2, 3, 6, 7],
    [3, 7, 3, 7, 3, 7, 3, 7],
    [4, 5, 6, 7, 4, 5, 6, 7],
    [5, 7, 5, 7, 5, 7, 5, 7],
    [6, 7, 6, 7, 6, 7, 6, 7],
    [7, 7, 7, 7, 7, 7, 7, 7],
    [0, 1, 2, 3, 4, 5, 6, 7],
]
check(lv == lvN_lean, "Laver table A_3 matches the lvN table hardcoded in LaverTensorRank.lean")

# Laver's recursion identities (as proved by `decide` in the Lean file)
rec1 = all(lv[p][0] == (p + 1) % N for p in range(N))
rec2 = all(lv[p][(q + 1) % N] == lv[lv[p][q]][(p + 1) % N]
           for p in range(N) for q in range(N) if q != N - 1)
check(rec1 and rec2, "Laver recursion identities lv p 0 = p+1 and lv p (q+1) = lv (lv p q) (p+1) hold")

# period-4 property of every non-identity row (used by stage2_eq)
per_ok = all(lv[p][(q + 4) % N] == lv[p][q] for p in range(N) if p != N - 1 for q in range(N))
check(per_ok, "every non-identity row has period dividing 4: lv p (q+4) = lv p q")

# The multiplication tensor T[p][q][r] = 1 if lv[p][q] == r else 0
T = [[[1 if lv[p][q] == r else 0 for r in range(N)] for q in range(N)] for p in range(N)]


# --------------------------------------------------------------------------
# 2. UPPER bound: explicit 13-term integer witness, residual identically 0
# --------------------------------------------------------------------------

def lin(idx):
    return [1 if i in idx else 0 for i in range(N)]


def diff(a, b):
    c = [0] * N
    c[a] = 1
    c[b] = -1
    return c


# The 13 rank-1 terms (a, b, c) with integer coefficients in {-1, 0, 1}
D = [
    (lin(range(8)), lin(range(8)), [0, 0, 0, 0, 0, 0, 0, 1]),
    ([0, 0, 0, 0, 0, 0, 0, 1], lin([3]), diff(3, 7)),
    ([0, 0, 0, 0, 0, 0, 0, 1], lin([2]), diff(2, 6)),
    ([0, 0, 0, 0, 0, 0, 0, 1], lin([1]), diff(1, 5)),
    ([0, 0, 0, 0, 0, 0, 0, 1], lin([0]), diff(0, 4)),
    (lin([0, 1]), lin([1, 5]), diff(3, 7)),
    (lin([3, 7]), lin([1, 5]), diff(5, 7)),
    (lin([0, 4]), lin([0, 2, 4, 6]), diff(5, 7)),
    (lin([1, 3, 5, 7]), lin([0, 2, 4, 6]), diff(6, 7)),
    (lin([2]), lin([0, 2, 4, 6]), diff(3, 7)),
    (lin([0]), lin([0, 4]), diff(1, 5)),
    (lin([1]), lin([0, 4]), diff(2, 6)),
    (lin([3, 7]), lin([0, 4]), diff(4, 6)),
]
check(len(D) == 13, "witness has exactly 13 rank-1 terms")

bad = 0
for p in range(N):
    for q in range(N):
        for r in range(N):
            s = sum(a[p] * b[q] * c[r] for a, b, c in D)
            if T[p][q][r] - s != 0:
                bad += 1
check(bad == 0, "UPPER bound: 13-term witness residual == 0 at all 512 entries (exact int arithmetic)")

badf = 0
Df = [([Fraction(x) for x in a], [Fraction(x) for x in b], [Fraction(x) for x in c]) for a, b, c in D]
for p in range(N):
    for q in range(N):
        for r in range(N):
            s = sum(a[p] * b[q] * c[r] for a, b, c in Df)
            if Fraction(T[p][q][r]) - s != 0:
                badf += 1
check(badf == 0, "UPPER bound: same witness residual == 0 at all 512 entries (exact Fraction arithmetic)")
print("certified: rank(A_3 tensor) <= 13 over every field (integer witness)")


# ---------------------------------------------------------------------------
# Exact linear algebra over Q (Fraction) and mod p -- no floats anywhere
# ---------------------------------------------------------------------------

def rank_q(mat):
    """Rank over Q via exact Fraction Gaussian elimination."""
    M = [[Fraction(x) for x in row] for row in mat]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    rk = 0
    for c in range(cols):
        piv = None
        for i in range(rk, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(rows):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def rank_mod(mat, p):
    """Rank over F_p via exact modular Gaussian elimination."""
    M = [[x % p for x in row] for row in mat]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    rk = 0
    for c in range(cols):
        piv = None
        for i in range(rk, rows):
            if M[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(x * inv) % p for x in M[rk]]
        for i in range(rows):
            if i != rk and M[i][c] % p != 0:
                f = M[i][c] % p
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def nullspace_q(mat, ncols):
    """Exact nullspace over Q: returns a list of basis vectors (length ncols)."""
    M = [[Fraction(x) for x in row] for row in mat]
    rows = len(M)
    pivots = []
    rk = 0
    for c in range(ncols):
        piv = None
        for i in range(rk, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][c]
        M[rk] = [x / pv for x in M[rk]]
        for i in range(rows):
            if i != rk and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        pivots.append(c)
        rk += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * ncols
        v[f] = Fraction(1)
        for i, c in enumerate(pivots):
            v[c] = -M[i][f]
        basis.append(v)
    return basis


def nullspace_mod(mat, ncols, p):
    """Exact nullspace over F_p: returns a list of basis vectors (length ncols)."""
    M = [[x % p for x in row] for row in mat]
    rows = len(M)
    pivots = []
    rk = 0
    for c in range(ncols):
        piv = None
        for i in range(rk, rows):
            if M[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(x * inv) % p for x in M[rk]]
        for i in range(rows):
            if i != rk and M[i][c] % p != 0:
                f = M[i][c] % p
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        pivots.append(c)
        rk += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        v = [0] * ncols
        v[f] = 1
        for i, c in enumerate(pivots):
            v[c] = (-M[i][f]) % p
        basis.append(v)
    return basis


FIELDS = [("Q", 0), ("F2", 2), ("F3", 3), ("F5", 5), ("F7", 7)]


def rank_field(mat, p):
    return rank_q(mat) if p == 0 else rank_mod(mat, p)


# --------------------------------------------------------------------------
# 3. LOWER bound, stage 1: stage1_sep
#    v supported on coords 0..3, v != 0  =>  LT(x, Phi(v), w) not identically 0.
#    B_v(x, w) = sum_{p,q} x_p (Phi v)_q w_{lv(p,q)}; with v supported low,
#    (Phi v)_q = -v_q (q < 4) and v_{q-4} (q >= 4).  B_v == 0 iff M v = 0 where
#    M[(p,r)][j] = [lv(p,j+4)==r] - [lv(p,j)==r].  Claim: rank M = 4.
# --------------------------------------------------------------------------

M1 = []
for p in range(N):
    for r in range(N):
        row = []
        for j in range(4):
            row.append((1 if lv[p][(j + 4) % N] == r else 0) - (1 if lv[p][j] == r else 0))
        M1.append(row)

for name, p in FIELDS:
    rk = rank_field(M1, p)
    check(rk == 4, "stage1_sep [%s]: coefficient matrix has rank 4 (exact %s arithmetic)"
          % (name, "Fraction" if p == 0 else "mod-%d" % p))

# independent exhaustive confirmation over the finite fields
for name, p in FIELDS[1:]:
    vals = list(range(p))
    ok = True
    for c0 in vals:
        for c1 in vals:
            for c2 in vals:
                for c3 in vals:
                    if c0 == 0 and c1 == 0 and c2 == 0 and c3 == 0:
                        continue
                    v = [c0, c1, c2, c3, 0, 0, 0, 0]
                    phiv = [(-v[q]) % p if q < 4 else v[q - 4] % p for q in range(N)]
                    ident = True
                    for pp in range(N):
                        for r in range(N):
                            s = 0
                            for q in range(N):
                                if lv[pp][q] == r:
                                    s = (s + phiv[q]) % p
                            if s % p != 0:
                                ident = False
                                break
                        if not ident:
                            break
                    if ident:
                        ok = False
    check(ok, "stage1_sep [%s]: exhaustive enumeration confirms separation" % name)


# --------------------------------------------------------------------------
# 4. LOWER bound, stage 2: stage2_eq as an exact polynomial identity over Z
#    LT(iota x, Phi u, w) = T0 x v w  given  u_{4+j} = v_j.
#    Free variables: x_0..x_6, u_0..u_3, v_0..v_3, w_0..w_7 (u_4..u_7 = v_0..v_3).
#    Both sides are expanded symbolically with integer coefficients and the
#    difference must be the zero polynomial.
# --------------------------------------------------------------------------

# variable indices: 0..6 = x, 7..10 = u_low, 11..14 = v, 15..22 = w
NX, NU, NV, NW = 7, 4, 4, 8
X0, U0, V0, W0 = 0, 7, 11, 15


def add_poly(P, Q, scale=1):
    R = dict(P)
    for m, c in Q.items():
        R[m] = R.get(m, 0) + scale * c
        if R[m] == 0:
            del R[m]
    return R


def mul_var(P, var, scale=1):
    R = {}
    for m, c in P.items():
        m2 = tuple(sorted(m + (var,)))
        R[m2] = R.get(m2, 0) + scale * c
    return R


def var_poly(var):
    return {(var,): 1}


# iota x: drops row 7  =>  (iota x)_p = x_p for p < 7, 0 for p = 7
# Phi u with u_{4+j} = v_j:  (Phi u)_q = v_q - u_q (q < 4), u_{q-4} (q >= 4)
# LT(iota x, Phi u, w) = sum_{p<7} sum_q (iota x)_p (Phi u)_q w_{lv(p,q)}
LHS = {}
for p in range(7):
    for q in range(N):
        r = lv[p][q]
        base = mul_var(var_poly(X0 + p), W0 + r)
        if q < 4:
            # (Phi u)_q = v_q - u_q
            term = add_poly(mul_var(base, V0 + q), mul_var(base, U0 + q), scale=-1)
        else:
            term = mul_var(base, U0 + (q - 4))
        LHS = add_poly(LHS, term)

# T0 x v w = sum_{p<7} sum_{j<4} x_p v_j w_{lv(p,j)}
RHS = {}
for p in range(7):
    for j in range(4):
        r = lv[p][j]
        term = mul_var(mul_var(var_poly(X0 + p), V0 + j), W0 + r)
        RHS = add_poly(RHS, term)

DIFF = add_poly(LHS, RHS, scale=-1)
check(len(DIFF) == 0, "stage2_eq: LT(iota x, Phi u, w) - T0 x v w is the zero polynomial over Z "
      "(exact symbolic expansion, %d monomials cancelled)" % (len(LHS) + len(RHS)))
print("certified: stage2_eq holds as an identity over Z, hence over every field")


# --------------------------------------------------------------------------
# 5. LOWER bound, stage 3: stage3_sep
#    u supported on coords 0..2, u != 0  =>  T0(x, v, Psi(u)) not identically 0.
#    T0(x, v, w) = sum_{p<7, j<4} x_p v_j w_{lv(p,j)}; with w = Psi(u) and u
#    supported low, (Psi u)_r = u_0 (r=1), u_1 (r=2), u_2 (r=4), else 0.
#    Claim: the 28x3 matrix M[(p,j)][i] = [lv(p,j) == psi_index(i)] has rank 3,
#    where psi_index = [1, 2, 4].
# --------------------------------------------------------------------------

PSI_IDX = [1, 2, 4]
M3 = []
for p in range(7):
    for j in range(4):
        r = lv[p][j]
        M3.append([1 if r == PSI_IDX[i] else 0 for i in range(3)])

for name, p in FIELDS:
    rk = rank_field(M3, p)
    check(rk == 3, "stage3_sep [%s]: coefficient matrix has rank 3 (exact %s arithmetic)"
          % (name, "Fraction" if p == 0 else "mod-%d" % p))

# independent exhaustive confirmation over the finite fields
for name, p in FIELDS[1:]:
    vals = list(range(p))
    ok = True
    for c0 in vals:
        for c1 in vals:
            for c2 in vals:
                if c0 == 0 and c1 == 0 and c2 == 0:
                    continue
                u = [c0, c1, c2, 0, 0, 0, 0, 0]
                psiu = [0] * N
                psiu[1] = u[0] % p
                psiu[2] = u[1] % p
                psiu[4] = u[2] % p
                ident = True
                for pp in range(7):
                    for j in range(4):
                        if psiu[lv[pp][j]] % p != 0:
                            ident = False
                            break
                    if not ident:
                        break
                if ident:
                    ok = False
    check(ok, "stage3_sep [%s]: exhaustive enumeration confirms separation" % name)


# --------------------------------------------------------------------------
# 6. LOWER bound, stage 4: stage4_sep (mirrors the formal proof exactly)
#    s with s(x)_{3+i} = x_i, z in K^6, and
#    forall omega, v: T0(kappa z, v, Psi(s omega)) = 0   =>   z = 0.
#    kappa z = [z4, 0, z1, z5, z2, z3, z0];  Psi(s omega) at r:
#      r=0 -> om_0, r=1 -> a(om) (free), r=2 -> b(om) (free), r=3 -> om_1,
#      r=4 -> c(om) (free), r=5 -> om_2, r=6 -> om_3, r=7 -> om_4.
#    Test equations used by the formal proof: omega = e_1..e_4, j in {0, 1}.
#    Step 1 (j = 1): linear in z alone; its nullspace must have z4 = z5 = 0.
#    Step 2 (j = 0, after z4 = z5 = 0): linear in (z0, z1, z2, z3); rank 4.
# --------------------------------------------------------------------------

KAPPA = [4, None, 1, 5, 2, 3, 0]  # kappa z at row p -> z-index (None = constant 0)


def psi_s_omega(r, k):
    """(Psi (s e_k))_r as a linear form: ('z', i) | ('a', k) | ('b', k) | ('c', k)
    | ('om', i) meaning omega_i = delta_{i,k} -> constant contribution."""
    if r == 0:
        return ("om", 0)
    if r == 1:
        return ("a", k)
    if r == 2:
        return ("b", k)
    if r == 3:
        return ("om", 1)
    if r == 4:
        return ("c", k)
    if r == 5:
        return ("om", 2)
    if r == 6:
        return ("om", 3)
    return ("om", 4)


def stage4_equation(j, k):
    """Coefficients of the equation sum_p (kappa z)_p (Psi (s e_k))_{lv(p,j)} = 0.
    Returns (z_coeffs[6], free_terms) where free_terms lists (kind, k, z_index)
    for bilinear terms z_i * free (only z4*a, z5*c occur)."""
    zc = [0] * 6
    bil = []
    for p in range(7):
        zi = KAPPA[p]
        r = lv[p][j]
        kind = psi_s_omega(r, k)
        if zi is None:
            continue  # constant 0 row of kappa
        if kind[0] == "om":
            if kind[1] == k:
                zc[zi] += 1
        else:
            # free coordinate of s times z_{zi}: bilinear term
            bil.append((kind[0], k, zi))
    return zc, bil


# Step 1: j = 1 equations for k = 1..4 are linear in z alone
# (the free coordinates of s do not occur at j = 1: lv(p,1) in {3,5,7} and
# Psi-indices 3,5,7 are pinned by hs).
J1 = []
for k in range(1, 5):
    zc, bil = stage4_equation(1, k)
    if bil:
        fail("stage4 step 1: unexpected bilinear term at j=1, k=%d" % k)
    J1.append(zc)

ns1 = nullspace_q(J1, 6)
step1_ok = all(v[4] == 0 and v[5] == 0 for v in ns1)
for name, p in FIELDS:
    if p == 0:
        ok = step1_ok
    else:
        nsp = nullspace_mod(J1, 6, p)
        ok = all(v[4] % p == 0 and v[5] % p == 0 for v in nsp)
    check(ok, "stage4_sep step 1 [%s]: j=1 equations force z4 = z5 = 0 (exact nullspace)"
          % name)

# the two-step argument is complete only if every bilinear term involves z4 or z5
bil_ok = True
for k in range(1, 5):
    zc, bil = stage4_equation(0, k)
    for kind, kk, zi in bil:
        if zi not in (4, 5):
            bil_ok = False
check(bil_ok, "stage4_sep: every bilinear (free s-coordinate) term involves z4 or z5 only")

# Step 2: j = 0 equations for k = 1..4, after z4 = z5 = 0 (forced by step 1).
# The bilinear terms z4*a_k, z5*c_k vanish; the rest is linear in
# (z0, z1, z2, z3):  z1*delta_{k,1} + z2*delta_{k,2} + z3*delta_{k,3} + z0*delta_{k,4}.
J2 = []
for k in range(1, 5):
    zc, bil = stage4_equation(0, k)
    row = [zc[0], zc[1], zc[2], zc[3]]  # z0, z1, z2, z3 (z4, z5 already 0)
    J2.append(row)

for name, p in FIELDS:
    rk = rank_field(J2, p)
    check(rk == 4, "stage4_sep step 2 [%s]: j=0 equations have rank 4 in (z0,z1,z2,z3) "
          "(exact %s arithmetic)" % (name, "Fraction" if p == 0 else "mod-%d" % p))

print("certified: stage4_sep holds (two-step exact computation mirroring the formal proof)")
print("certified: all four stage claims of the substitution-method lower bound hold "
      "over Q and over F_2, F_3, F_5, F_7 (exact arithmetic)")
print("certified: rank(A_3 tensor) >= 13 lower-bound claims verified exactly; "
      "the assembly is proved formally in LaverTensorRank.lean (laver3_lower)")
print("ALL EXACT CHECKS PASSED: rank(A_3) = 13 (upper bound by integer witness; "
      "lower-bound stage claims exact)")
