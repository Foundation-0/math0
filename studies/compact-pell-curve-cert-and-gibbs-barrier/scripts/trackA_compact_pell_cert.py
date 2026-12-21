#!/usr/bin/env python3
"""Squaring-chain (compact representation) certificates
for x^2 - D y^2 = N, with residue propagation for congruence side conditions.

Exact integers only: 0 floats, 0 bare asserts.  Every check goes through `need`.

Certificate format (all entries are small integers):
    steps = [ (U, V, beta, d, c_uu, c_uv, c_vv, n_next), ... ]
    U, V        : Z-basis of the next lattice L_{i+1} (pairs (a, b) meaning a + b*sqrt(D))
    beta, d     : step multiplier and divisor (d > 0)
    c_xy        : integer coordinates of (x*y*beta)/d in the basis (U, V)
    n_next      : the norm of alpha_{i+1}
Verifier state: basis (u, v) of L_i (start (1,0),(0,1)), integer n_i (start 1),
and residues (s_i, t_i) mod M of alpha_i = s_i u + t_i v (start (1, 0)).
Checks per step: x*y*beta == d*(c0*U + c1*V) for (x,y) in {(u,u),(u,v),(v,v)};
                 n_next * d^2 == n_i^2 * Norm(beta).
Final check: n_k == N.  Soundness (proved in PellCompactCert.lean): then there are
integers X, Y with X^2 - D Y^2 = N and (X, Y) = s_k U_k + t_k V_k, so (X mod M, Y mod M)
is the residue the verifier computed.
"""
import sys

sys.set_int_max_str_digits(0)

FAILS = []
PASSES = [0]


def need(cond, msg):
    if cond:
        PASSES[0] += 1
    else:
        FAILS.append(msg)


# ---------- arithmetic in Z[sqrt D] ----------
def mul(D, x, y):
    return (x[0] * y[0] + D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def norm(D, x):
    return x[0] * x[0] - D * x[1] * x[1]


def conj(x):
    return (x[0], -x[1])


def isqrt(n):
    if n < 0:
        raise ValueError("isqrt of negative")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) // 2)
    while True:
        s = (r + n // r) // 2
        if s >= r:
            return r
        r = s


def sign_qd(D, a, b):
    """Exact sign of a + b*sqrt(D), D > 0 nonsquare."""
    if a >= 0 and b >= 0:
        return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0:
        return -1
    # mixed signs: compare a^2 with D b^2
    if a > 0:  # b < 0
        return 1 if a * a > D * b * b else -1
    return 1 if D * b * b > a * a else -1


def less_qd(D, x, y):
    """x < y as real numbers."""
    return sign_qd(D, y[0] - x[0], y[1] - x[1]) > 0


def egcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def hnf_principal(D, alpha):
    """HNF basis ((A,0),(B,C)) of the lattice alpha*Z[sqrt D] = Z alpha + Z alpha*sqrtD."""
    r1 = alpha
    r2 = mul(D, alpha, (0, 1))
    g, x, y = egcd(r1[1], r2[1])
    if g < 0:
        g, x, y = -g, -x, -y
    w = (x * r1[0] + y * r2[0], g)
    # second-coordinate-free vectors: r1 - (r1[1]/g) w and r2 - (r2[1]/g) w
    z1 = r1[0] - (r1[1] // g) * w[0]
    z2 = r2[0] - (r2[1] // g) * w[0]
    A = abs(egcd(z1, z2)[0])
    B = w[0] % A
    return (A, 0), (B, g)


def coords(basis, z):
    """Integer coordinates of z in an HNF basis ((A,0),(B,C)); None if not in lattice."""
    (A, _), (B, C) = basis
    if z[1] % C:
        return None
    c1 = z[1] // C
    r = z[0] - c1 * B
    if r % A:
        return None
    return (r // A, c1)


# ---------- verifier (independent of the prover) ----------
def verify(D, N, steps, M):
    u, v = (1, 0), (0, 1)
    n = 1
    s, t = 1 % M, 0
    for (U, V, beta, d, cuu, cuv, cvv, n_next) in steps:
        if d <= 0:
            return False, None
        for (x, y, c) in ((u, u, cuu), (u, v, cuv), (v, v, cvv)):
            lhs = mul(D, mul(D, x, y), beta)
            rhs = (d * (c[0] * U[0] + c[1] * V[0]), d * (c[0] * U[1] + c[1] * V[1]))
            if lhs != rhs:
                return False, None
        if n_next * d * d != n * n * norm(D, beta):
            return False, None
        s, t = ((s * s * cuu[0] + 2 * s * t * cuv[0] + t * t * cvv[0]) % M,
                (s * s * cuu[1] + 2 * s * t * cuv[1] + t * t * cvv[1]) % M)
        u, v, n = U, V, n_next
    if n != N:
        return False, None
    X = (s * u[0] + t * v[0]) % M
    Y = (s * u[1] + t * v[1]) % M
    return True, (X, Y)


# ---------- prover ----------
def cf_generators(D, count):
    """mu_j = p_{j-1} + q_{j-1} sqrt D for j = 1..count (principal cycle generators)."""
    a0 = isqrt(D)
    P, Q = 0, 1
    a = a0
    p_prev, p = 1, a0
    q_prev, q = 0, 1
    out = [(p, q)]
    for _ in range(count - 1):
        P = a * Q - P
        Q = (D - P * P) // Q
        a = (a0 + P) // Q
        p_prev, p = p, a * p + p_prev
        q_prev, q = q, a * q + q_prev
        out.append((p, q))
    return out


def cf_period(D):
    a0 = isqrt(D)
    P, Q, a = 0, 1, a0
    L = 0
    while True:
        P = a * Q - P
        Q = (D - P * P) // Q
        a = (a0 + P) // Q
        L += 1
        if a == 2 * a0:
            return L


def prove(D, alpha, small_bound):
    """Squaring chain ending at alpha > 1.  Intermediate alphas are principal-cycle
    generators mu_j with mu_j^2 ~ alpha_{i+1}."""
    # how many generators do we need: up to about sqrt(alpha)
    gens = []
    chunk = 64
    while True:
        gens = cf_generators(D, len(gens) + chunk)
        top = gens[-1]
        if not less_qd(D, mul(D, top, top), alpha):
            break
        chunk *= 2
    chain = [alpha]
    cur = alpha
    while less_qd(D, (small_bound, 0), cur):
        # largest mu_j with mu_j^2 <= cur
        lo, hi = 0, len(gens) - 1
        if less_qd(D, cur, mul(D, gens[0], gens[0])):
            break
        while lo < hi:
            mid = (lo + hi + 1) // 2
            g = gens[mid]
            if less_qd(D, cur, mul(D, g, g)):
                hi = mid - 1
            else:
                lo = mid
        nxt = gens[lo]
        if nxt == cur:
            break
        chain.append(nxt)
        cur = nxt
    chain.reverse()  # alpha_1 (small), ..., alpha_k = alpha
    steps = []
    prev = (1, 0)
    prev_basis = ((1, 0), (0, 1))
    for a in chain:
        npv = norm(D, prev)
        d = npv * npv
        beta = mul(D, a, mul(D, conj(prev), conj(prev)))
        basis = hnf_principal(D, a)
        u, v = prev_basis
        cs = []
        for (x, y) in ((u, u), (u, v), (v, v)):
            z = mul(D, mul(D, x, y), beta)
            if z[0] % d or z[1] % d:
                raise RuntimeError("divisibility failed")
            c = coords(basis, (z[0] // d, z[1] // d))
            if c is None:
                raise RuntimeError("not in next lattice")
            cs.append(c)
        steps.append((basis[0], basis[1], beta, d, cs[0], cs[1], cs[2], norm(D, a)))
        prev, prev_basis = a, basis
    return steps


def cert_bits(steps):
    tot = 0
    for st in steps:
        U, V, beta, d, cuu, cuv, cvv, n_next = st
        for z in (U[0], U[1], V[0], V[1], beta[0], beta[1], d, cuu[0], cuu[1], cuv[0],
                  cuv[1], cvv[0], cvv[1], n_next):
            tot += abs(z).bit_length() + 1
    return tot


def main():
    print("=== Track A: squaring-chain certificates for x^2 - D y^2 = N ===")
    M = 1000003 * 997  # modulus for residue propagation test
    rows = []
    # D prime = 1 mod 4 => x^2 - D y^2 = -1 solvable; plus assorted D.
    tests = [13, 61, 109, 181, 421, 1021, 4021, 9949, 30109, 100049, 1000033]
    for D in tests:
        L = cf_period(D)
        gens = cf_generators(D, L)
        eta = gens[L - 1]  # p_{L-1} + q_{L-1} sqrt D : norm (-1)^L
        N_eta = norm(D, eta)
        targets = [("unit", eta, N_eta)]
        # a hard general-N instance: mid-period generator, norm (-1)^j Q_j
        j = L // 2
        mu = gens[j - 1]
        targets.append(("mid", mu, norm(D, mu)))
        # a power of the unit times a small element: x^2 - D y^2 = N(gamma) N(eta)^5
        gamma = (isqrt(D) + 1, 1)
        big = gamma
        for _ in range(5):
            big = mul(D, big, eta)
        targets.append(("gamma*eta^5", big, norm(D, big)))
        for (tag, alpha, N) in targets:
            steps = prove(D, alpha, 4 * D)
            ok, res = verify(D, N, steps, M)
            need(ok, f"verify failed D={D} {tag}")
            need(res == (alpha[0] % M, alpha[1] % M), f"residue mismatch D={D} {tag}")
            # tamper test: change n_next of the last step -> must fail
            bad = list(steps)
            U, V, beta, d, cuu, cuv, cvv, nn = bad[-1]
            bad[-1] = (U, V, beta, d, cuu, cuv, cvv, nn + 1)
            okb, _ = verify(D, N + 1, bad, M)
            need(not okb, f"tamper accepted D={D} {tag}")
            sol_bits = max(abs(alpha[0]).bit_length(), abs(alpha[1]).bit_length())
            rows.append((D, L, tag, N, len(steps), sol_bits, cert_bits(steps)))
    print(f"{'D':>8} {'period':>6} {'instance':>12} {'N':>8} {'k':>3} {'solution bits':>14} {'cert bits':>10}")
    for (D, L, tag, N, k, sb, cb) in rows:
        Ns = str(N) if abs(N) < 10 ** 7 else f"~2^{abs(N).bit_length()}"
        print(f"{D:>8} {L:>6} {tag:>12} {Ns:>8} {k:>3} {sb:>14} {cb:>10}")
    # Scaling check: cert bits per step are O(log D); steps are O(log log alpha).
    worst = 0
    for (D, L, tag, N, k, sb, cb) in rows:
        per = cb // k
        lim = 40 * D.bit_length() + 40 * abs(N).bit_length() + 200
        need(per <= lim, f"per-step bits too large D={D} {tag}")
        need((1 << (k - 2)) <= 2 * sb + 2 if k >= 2 else True, f"too many steps D={D} {tag}")
        worst = max(worst, per)
    print(f"max cert bits per step: {worst}")

    print()
    print("=== Residues do not certify integral solutions: x^2 - 34 y^2 = -1 ===")
    D = 34
    # rational solution (5/3, 1/3): 25/9 - 34/9 = -1
    need(25 - 34 == -9, "rational point (5/3,1/3)")
    # solvable modulo every m <= 400 (so no mod-m / CRT / local certificate can refute it)
    allm = True
    for m in range(2, 401):
        sq = {}
        for x in range(m):
            sq.setdefault(x * x % m, True)
        found = False
        for y in range(m):
            if ((34 * y * y - 1) % m) in sq:
                found = True
                break
        if not found:
            allm = False
            print("not solvable mod", m)
    need(allm, "x^2-34y^2=-1 solvable mod every m<=400")
    # no integer solution: the fundamental unit is 35 + 6 sqrt 34 (norm +1); a unit of
    # norm -1, eta > 1, would satisfy eta <= eps, hence y <= 6; check exhaustively.
    need(norm(34, (35, 6)) == 1, "35+6sqrt34 unit")
    gens = cf_generators(34, cf_period(34))
    need(cf_period(34) == 4, "period of sqrt 34 is 4 (even)")
    need(gens[-1] == (35, 6), "fundamental unit from CF")
    none = True
    for y in range(0, 7):
        t = 34 * y * y - 1
        if t >= 0:
            r = isqrt(t)
            if r * r == t:
                none = False
    need(none, "no unit of norm -1 below 35+6sqrt34")
    print("x^2 - 34y^2 = -1: rational point yes, solvable mod all m<=400 yes, integer point NO")

    print()
    print(f"checks passed: {PASSES[0]}, failed: {len(FAILS)}")
    for f in FAILS:
        print("FAIL:", f)
    if FAILS:
        sys.exit(1)
    print("ALL OK")


if __name__ == "__main__":
    main()
