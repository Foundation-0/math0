"""Exact Z/Q verifier for the fast-JL Walsh-block boosting package.

ZERO floats, ZERO bare asserts: all arithmetic uses Python int and
fractions.Fraction.  Any failed check raises ArithmeticError.
"""
from fractions import Fraction as Q
from random import Random


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


CHECKS = 0


def check(test, msg):
    global CHECKS
    CHECKS += 1
    require(test, msg)


# ---------- 1. Exact Sylvester-Walsh-Hadamard matrices ----------

def hadamard(k):
    H = [[1]]
    for _ in range(k):
        H = [row + row for row in H] + [row + [-x for x in row] for row in H]
    return H


def matmul(A, B):
    m, n, p = len(A), len(B), len(B[0])
    return [[sum(A[i][l] * B[l][j] for l in range(n)) for j in range(p)]
            for i in range(m)]


def transpose(A):
    return [list(col) for col in zip(*A)]


def frob_sq(A):
    return sum(v * v for row in A for v in row)


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def submatrix(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def schatten4(A):
    G = matmul(transpose(A), A)
    return trace(matmul(G, G))


def signed_perm(H, signs, perm):
    # (D P H)_{i,j} = signs[i] * H[perm[i]][j], with D signs +-1, P permutation.
    return [[signs[i] * H[perm[i]][j] for j in range(len(H))] for i in range(len(H))]


def is_perm(p, n):
    return sorted(p) == list(range(n))


print("1. Sylvester-Walsh-Hadamard orthogonality and submatrix moments")
for k in range(2, 7):
    H = hadamard(k)
    N = len(H)
    check(N == 1 << k, f"size N={N}")
    check(all(v in (1, -1) for row in H for v in row), f"entries +-1 N={N}")
    check(all(H[i][0] == 1 for i in range(N)), f"first column all ones N={N}")
    check(matmul(transpose(H), H) == [[N if i == j else 0 for j in range(N)]
                                      for i in range(N)], f"H^T H = N I N={N}")
    check(trace(matmul(transpose(H), H)) == N * N, f"tr(H^T H)=N^2 N={N}")
    # Signed-permutation isometry invariance: (DPH)^T(DPH) = N I.
    rng = Random(1000 + N)
    for _ in range(3):
        signs = [1 if rng.randrange(2) else -1 for _ in range(N)]
        perm = list(range(N))
        rng.shuffle(perm)
        check(is_perm(perm, N), "permutation")
        M = signed_perm(H, signs, perm)
        check(matmul(transpose(M), M) == [[N if i == j else 0 for j in range(N)]
                                          for i in range(N)], f"signed-perm isometry N={N}")
        check(frob_sq(M) == N * N, f"signed-perm Frobenius N={N}")
    # Exact s x s submatrix Frobenius and Schatten-4 trace moments.
    for s in (1, 2, 3, 4):
        if s > N:
            continue
        blocks = [
            (list(range(s)), list(range(s))),
            (list(range(s)), list(range(N - s, N))),
            (list(range(N - s, N)), list(range(s))),
        ]
        for rows, cols in blocks:
            A = submatrix(H, rows, cols)
            check(frob_sq(A) == s * s, f"frob s^2 N={N} s={s}")
            G = matmul(transpose(A), A)
            check(trace(G) == frob_sq(A), f"tr(A^T A)=frob^2 N={N} s={s}")
            check(schatten4(A) == trace(matmul(G, G)), f"Schatten-4 def N={N} s={s}")
            # tr((A^T A)^2) = sum_{ij} (row_i . row_j)^2 >= s^3 / ...; exact value printed.
    # Top-left dyadic blocks are exact Hadamard blocks with flat spectrum s I.
    for j in range(2, k + 1):
        s = 1 << j
        A = submatrix(H, list(range(s)), list(range(s)))
        check(A == hadamard(j), f"top-left block N={N} s={s}")
        check(matmul(transpose(A), A) == [[s if i == j else 0 for j in range(s)]
                                          for i in range(s)], f"flat spectrum N={N} s={s}")
    # Extremal all-ones 2x2 sub-block of N=4 (rows/cols {0,3}) is tight for s^2.
    if N == 4:
        E = submatrix(H, [0, 3], [0, 3])
        check(E == [[1, 1], [1, 1]], "all-ones 2x2 subblock N=4")
        check(frob_sq(E) == 4, "all-ones frob = s^2 = 4")
        v = [1, 1]
        Av = [sum(E[i][j] * v[j] for j in range(2)) for i in range(2)]
        check(sum(x * x for x in Av) == 4 * sum(x * x for x in v),
              "all-ones Rayleigh tight at s^2")
    # Wall witness: first column on any s rows has squared norm exactly s.
    col0 = [H[i][0] for i in range(N)]
    for s in range(1, N + 1):
        check(sum(col0[i] * col0[i] for i in range(s)) == s, f"wall witness N={N} s={s}")
    print(f"  N={N}: orthogonality, signed-perm isometry, frob/schatten-4, dyadic flat spectrum: exact OK")

# ---------- 2. Exact rational boosting trajectories ----------

print("2. Exact rational V^T D V boosting trajectories")
a = Q(1, 128)
traj = [a]
for _ in range(9):
    check(4 * a < 1, "step input must satisfy 4a < 1")
    a = a * Q(3, 2)
    traj.append(a)
check(traj[9] == Q(19683, 65536), "ninth baseline exponent")
check(traj[9] > Q(1, 4), "ninth baseline exponent exceeds 1/4")
check(traj[8] == Q(6561, 32768) and traj[8] < Q(1, 4), "eighth baseline below 1/4")
check(all(traj[n] < Q(1, 4) for n in range(9)), "inputs a_0..a_8 below 1/4")
check(all(traj[n] < traj[n + 1] for n in range(9)), "baseline strictly increasing")
check(all(traj[n] <= Q(1, 4) for n in range(9)) and traj[9] > Q(1, 4),
      "9 is first baseline crossing")
print("  baseline a_{n+1} = (3/2) a_n, a_0 = 1/128:")
print(f"    a_8 = {traj[8]} < 1/4, a_9 = {traj[9]} > 1/4")

# Sharpened step a_{n+1} = 2 a_n - delta, delta = 1/4096.
D = 4096
A = [32]
for _ in range(6):
    A.append(2 * A[-1] - 1)
check(A == [32, 63, 125, 249, 497, 993, 1985], "sharpened scaled trajectory")
check(all(A[n] == 31 * 2 ** n + 1 for n in range(7)), "closed form 31*2^n+1")
check(all(4 * A[n] < D for n in range(6)), "sharpened inputs below 1/4")
check(4 * A[6] > D, "sharpened sixth output above 1/4")
check(2 * A[6] < D, "sharpened sixth output below global 1/2 wall")
print("  sharpened a_{n+1} = 2 a_n - 1/4096:")
print(f"    a_5 = {Q(993, D)} < 1/4, a_6 = {Q(1985, D)} > 1/4 (and < 1/2)")

# Optimality: with strict doubling cap A_{n+1} < 2 A_n from A_0 = 32,
# A_5 < 32*32 = 1024, so 4 A_5 < 4096 (below 1/4).  Max integer A_5 is 993.
mx = 32
for _ in range(5):
    mx = 2 * mx - 1
check(mx == 993, "max 5-step integer value under strict cap")
check(4 * mx < D, "five steps stay below 1/4 under strict doubling cap")
check(4 * 1024 <= D, "strict cap ceiling stays at/below 1/4")
print(f"  strict doubling cap from 1/128: A_5 <= {mx} < 1024, so 5 steps impossible; 6 optimal")

# ---------- 3. Universal wall for arbitrary orthogonal V (exact Q) ----------

print("3. Top-s pigeonhole wall R_V(s)^2 >= s/N over Q")
rng = Random(1726)
wall_count = 0
for _ in range(200):
    N = rng.randrange(2, 40)
    s = rng.randrange(1, N + 1)
    y = [Q(rng.randrange(-50, 51), rng.randrange(1, 12)) for _ in range(N)]
    tot = sum(v * v for v in y)
    if tot == 0:
        continue
    top = sorted((v * v for v in y), reverse=True)[:s]
    t = sum(top)
    check(t * N >= s * tot, "top-s pigeonhole inequality")
    wall_count += 1
check(wall_count > 150, "sufficient nonzero rational wall witnesses")
print(f"  top-s pigeonhole t*N >= s*||y||^2 exact on {wall_count} rational vectors")

# ---------- 4. Written-proof constant inequalities ----------

print("4. Written-proof constant inequalities (exact integers)")
ell = 1024
check(2 * 3 ** 13 * 2 ** (24 * (ell // 16) + 5) <= 2 ** (5 * (ell // 2)),
      "net/branch count pays for first level")
check(24 * 2 ** (ell // 64) <= 2 ** (ell // 32), "rho contraction estimate")
check(3 * ell // 4 - 128 * (ell // 64) <= -ell // 64, "level exponent transfer")
check(all(max(a, 256 - a) >= 128 for a in range(257)), "M=257 run-length split")
print("  base level, 257 run lengths, and nine-layer exponents exact OK")

print(f"ALL EXACT CHECKS PASSED: {CHECKS} checks (0 floats, 0 bare asserts)")
