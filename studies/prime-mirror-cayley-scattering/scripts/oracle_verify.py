#!/usr/bin/env python3
"""Exact-arithmetic oracle for the prime-mirror Cayley scattering theorems.

Standard library only; it shares no code with the Lean development. Every
quantity in a verification path is an integer, a Fraction or a Gaussian
rational a + b i (a, b in Q). The s = 1 certificate uses rational intervals.
There are no floats and no assert statements; failures raise RuntimeError.

Positive checks
  T1  area law: integral_{r0}^{R} 2(r - r0) dr = (R - r0)^2 (coefficient of pi), exact.
  T2  totient seam: phi(n)/n = prod_{p|n}(1 - 1/p) = sum_{d|n} mu(d)/d, n <= 1500.
  T3  Julia cell J(r) on Pythagorean r; norm-defect identity on a Q x Q[i] grid;
      passive Cayley form 1 - |S|^2 = 4 Re Y/|1 + Y|^2; prime-cell sign gap exactly
      in Q(sqrt p)[i].
  T4  finite contact identity ||eta||^2 - ||Z eta||^2 = sum (1 - |z_k|^2)|eta_k|^2 and
      no nonzero fixed vector of V Z for unitary V and strictly contracting Z.
  T5a Cayley taming (I - VZ)(I + Z)^-1 = I - (V + I) Z (I + Z)^-1; vacuum V = -I gives I.
  T5b D_V(1/conj z) = det(-V) conj D_V(z); |det(-V)| = 1; D_V != 0 when all |z_k| < 1
      or all |z_k| > 1; prime-mirror instance z_k(s) = p_k^{-(s-1/2)} at s = 1/2 + m + it
      with a rational unit phase standing in for p_k^{-it}.
  T6  helicoid: sqrt(r^2 + a^2) - r = a^2/(sqrt(r^2 + a^2) + r), 0 <= . <= a^2/(2r).
Negative controls (NC01..NC23) perturb a statement and must each be rejected. Three further
positive checks (PC01..PC03) only restate a property shown above and are reported separately.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import gcd, isqrt
import sys

FAILS = []
COUNTS = {}
NEG = {"pass": 0, "total": 0}
POS = {"pass": 0, "total": 0, "tags": []}


def check(tag, cond, detail=""):
    COUNTS[tag] = COUNTS.get(tag, 0) + 1
    if not cond:
        FAILS.append(f"{tag}: {detail}")


def reject(tag, claim_holds, detail=""):
    """A negative control passes when the perturbed claim is shown to fail."""
    NEG["total"] += 1
    NEG.setdefault("tags", []).append(tag)
    if claim_holds:
        FAILS.append(f"{tag} NOT REJECTED: {detail}")
    else:
        NEG["pass"] += 1


def confirm(tag, ok, detail=""):
    """A positive check: restates a property already established. It is not a negative control,
    because no wrong claim is perturbed, and it is reported separately."""
    POS["total"] += 1
    POS["tags"].append(tag)
    if ok:
        POS["pass"] += 1
    else:
        FAILS.append(f"{tag} FAILED: {detail}")


# ---------------------------------------------------------------- Gaussian rationals
class G:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re, self.im = Q(re), Q(im)

    def __add__(self, o): o = gq(o); return G(self.re + o.re, self.im + o.im)
    __radd__ = __add__
    def __sub__(self, o): o = gq(o); return G(self.re - o.re, self.im - o.im)
    def __rsub__(self, o): return gq(o) - self
    def __neg__(self): return G(-self.re, -self.im)

    def __mul__(self, o):
        o = gq(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def conj(self): return G(self.re, -self.im)
    def n2(self): return self.re * self.re + self.im * self.im

    def inv(self):
        n = self.n2()
        if n == 0:
            raise RuntimeError("division by zero in Q[i]")
        return G(self.re / n, -self.im / n)

    def __truediv__(self, o): return self * gq(o).inv()
    def __eq__(self, o): o = gq(o); return self.re == o.re and self.im == o.im
    def __hash__(self): return hash((self.re, self.im))
    def is_zero(self): return self.re == 0 and self.im == 0


def gq(x): return x if isinstance(x, G) else G(x)


I_ = G(0, 1)


# ---------------------------------------------------------------- matrices over Q[i]
def eye(n): return [[G(1 if i == j else 0) for j in range(n)] for i in range(n)]
def zeros(n): return [[G(0) for _ in range(n)] for _ in range(n)]
def madd(A, B): return [[A[i][j] + B[i][j] for j in range(len(A))] for i in range(len(A))]
def msub(A, B): return [[A[i][j] - B[i][j] for j in range(len(A))] for i in range(len(A))]
def mscale(c, A): return [[gq(c) * x for x in row] for row in A]
def mneg(A): return mscale(-1, A)
def diag(z): return [[z[i] if i == j else G(0) for j in range(len(z))] for i in range(len(z))]
def adj(A): return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A))]
def meq(A, B): return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A)))


def mmul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum((A[i][t] * B[t][j] for t in range(k)), G(0)) for j in range(m)] for i in range(n)]


def mvec(A, v): return [sum((A[i][t] * v[t] for t in range(len(v))), G(0)) for i in range(len(A))]


def det(A):
    M = [row[:] for row in A]
    n, d = len(M), G(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if not M[r][c].is_zero()), None)
        if piv is None:
            return G(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d = d * M[c][c]
        inv = M[c][c].inv()
        for r in range(c + 1, n):
            f = M[r][c] * inv
            if not f.is_zero():
                M[r] = [M[r][j] - f * M[c][j] for j in range(n)]
    return d


def minv(A):
    n = len(A)
    M = [A[i][:] + eye(n)[i] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if not M[r][c].is_zero()), None)
        if piv is None:
            raise RuntimeError("singular matrix")
        M[c], M[piv] = M[piv], M[c]
        inv = M[c][c].inv()
        M[c] = [x * inv for x in M[c]]
        for r in range(n):
            if r != c and not M[r][c].is_zero():
                f = M[r][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def cayley_unitary(H):
    """V = (I - iH)(I + iH)^-1; unitary whenever H is Hermitian."""
    n = len(H)
    iH = mscale(I_, H)
    return mmul(msub(eye(n), iH), minv(madd(eye(n), iH)))


def DV(V, z):
    n = len(z)
    return det(msub(eye(n), mmul(V, diag(z)))) / det(madd(eye(n), diag(z)))


def sumsq(v): return sum((x.n2() for x in v), Q(0))


# Hermitian test matrices over Q[i] and their Cayley unitaries
HERMS = [
    [[G(1)]],
    [[G(0)]],
    [[G(1, 0), G(1, 2)], [G(1, -2), G(-3, 0)]],
    [[G(Q(1, 2)), G(0, 1)], [G(0, -1), G(2)]],
    [[G(2), G(1, 1), G(0, -1)], [G(1, -1), G(-1), G(Q(1, 3), 2)], [G(0, 1), G(Q(1, 3), -2), G(0)]],
    [[G(0), G(3), G(1, 1)], [G(3), G(1), G(0, Q(1, 2))], [G(1, -1), G(0, Q(-1, 2)), G(-2)]],
    [[G(1), G(0, 1), G(0), G(1)], [G(0, -1), G(0), G(2, 1), G(0)],
     [G(0), G(2, -1), G(-1), G(0, 1)], [G(1), G(0), G(0, -1), G(3)]],
]
UNITARIES = [cayley_unitary(H) for H in HERMS]
# permutation-type unitaries (V + I singular, the antiperiodic-vacuum extreme cases)
UNITARIES.append([[G(0), G(1)], [G(1), G(0)]])
UNITARIES.append([[G(0), G(0), G(0, 1)], [G(1), G(0), G(0)], [G(0), G(-1), G(0)]])
for V in UNITARIES:
    check("T5b-unitary", meq(mmul(adj(V), V), eye(len(V))), "V*V = I")

# rational points with |u| = 1 (stand-ins for p^{-it})
UNIT_PHASES = [G(Q(1 - m * m, 1 + m * m), Q(2 * m, 1 + m * m)) for m in range(-3, 4)] + [G(-1)]
for u in UNIT_PHASES:
    check("T5b-phase", u.n2() == 1, "rational unit phase")


def zvec(n, seed, shrink):
    """Deterministic Q[i] vector; shrink=True gives all |z|<1, False gives all |z|>1."""
    out = []
    for k in range(n):
        a, b = Q((seed * 7 + 3 * k) % 9 - 4, 5), Q((seed * 5 + 2 * k) % 7 - 3, 6)
        z = G(a, b)
        if shrink:
            z = z * G(Q(1, 2)) if z.n2() >= 1 else z
            z = z if not z.is_zero() else G(Q(1, 3), Q(1, 7))
        else:
            z = z + G(2) if (z + G(2)).n2() > 1 else G(3, 1)
        out.append(z)
    return out


# ---------------------------------------------------------------- T1 area law
for r0 in [Q(k, 3) for k in range(-6, 7)]:
    for R in [Q(k, 4) for k in range(-8, 9)]:
        F = lambda x: x * x - 2 * r0 * x  # antiderivative of 2(x - r0)
        check("T1", F(R) - F(r0) == (R - r0) ** 2, f"r0={r0} R={R}")
        if r0 != 0:
            for r in [Q(1, 2), Q(-3, 5), Q(7, 2)]:
                check("T1", (1 - r0 / r) * r == r - r0, "cancel")
reject("NC17-area", (Q(2) - Q(1)) ** 2 == Q(2) ** 2 - Q(1) ** 2, "pi(R^2 - r0^2) in place of pi(R - r0)^2")


# ---------------------------------------------------------------- T2 totient seam
def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mu(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


for n in range(1, 1501):
    phi = sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
    prod = Q(1)
    for p in factor(n):
        prod *= 1 - Q(1, p)
    divs = [d for d in range(1, n + 1) if n % d == 0]
    mob = sum((Q(mu(d), d) for d in divs), Q(0))
    check("T2", Q(phi, n) == prod, f"product n={n}")
    check("T2", Q(phi, n) == mob, f"moebius n={n}")
reject("NC16-totient", Q(sum(1 for k in range(1, 13) if gcd(k, 12) == 1), 12)
       == sum((Q(abs(mu(d)), d) for d in [1, 2, 3, 4, 6, 12]), Q(0)), "|mu| in place of mu, n=12")


# ---------------------------------------------------------------- T3 Julia cell
def m2(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]


I2 = [[Q(1), Q(0)], [Q(0), Q(1)]]
for (a, b, c) in [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29), (4, 3, 5), (0, 1, 1)]:
    r, s = Q(a, c), Q(b, c)
    J = [[-r, s], [s, r]]
    check("T3a", s * s == 1 - r * r and J[0][1] == J[1][0], f"r={r}")
    check("T3a", m2(J, J) == I2, f"J^2 r={r}")
Jbad = [[-Q(1, 2), Q(1, 2)], [Q(1, 2), Q(1, 2)]]
reject("NC14-julia", m2(Jbad, Jbad) == I2, "off-diagonal 1/2 != sqrt(1 - r^2)")

ONE = G(1)
for r in [Q(k, 7) for k in range(-6, 7)] + [Q(1, 2), Q(1, 3)]:
    for z in [G(Q(x, 3), Q(y, 4)) for x in range(-4, 5) for y in range(-4, 5)]:
        den = ONE - G(r) * z
        if den.is_zero():
            continue
        S = (z - G(r)) / den
        check("T3b", 1 - S.n2() == (1 - r * r) * (1 - z.n2()) / den.n2(), f"r={r}")
        if (ONE + z).is_zero():
            continue
        k = (1 + r) / (1 - r)
        Y = G(k) * (ONE - z) / (ONE + z)
        if (ONE + Y).is_zero():
            continue
        S2 = (ONE - Y) / (ONE + Y)
        check("T3b", S2 == S and 1 - S2.n2() == 4 * Y.re / (ONE + Y).n2(), "passive Cayley")
z0, r0 = G(Q(1, 3), Q(1, 4)), Q(1, 2)
reject("NC15-defect", 1 - ((z0 - G(r0)) / (ONE - G(r0) * z0)).n2()
       == (1 + r0 * r0) * (1 - z0.n2()) / (ONE - G(r0) * z0).n2(), "(1 + r^2) in place of (1 - r^2)")


class Qp:
    """a + b sqrt(p) with a, b in Q."""
    __slots__ = ("a", "b", "p")

    def __init__(self, a, b, p): self.a, self.b, self.p = Q(a), Q(b), p
    def __add__(self, o): return Qp(self.a + o.a, self.b + o.b, self.p)
    def __sub__(self, o): return Qp(self.a - o.a, self.b - o.b, self.p)
    def __mul__(self, o):
        return Qp(self.a * o.a + self.b * o.b * self.p, self.a * o.b + self.b * o.a, self.p)
    def is_zero(self): return self.a == 0 and self.b == 0

    def sign(self):
        a, b, p = self.a, self.b, self.p
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0 or (a > 0) == (b > 0):
            return 1 if (a > 0 or (a == 0 and b > 0)) else -1
        d = a * a - b * b * p
        sa = 1 if a > 0 else -1
        return sa if d > 0 else (-sa if d < 0 else 0)


def ppow_half(p, k2):
    e, odd = divmod(k2, 2)
    base = Q(p) ** e
    return Qp(0, base, p) if odd else Qp(base, 0, p)


def qn2(x): return x[0] * x[0] + x[1] * x[1]


for p in [2, 3, 5, 7, 11, 13]:
    r = ppow_half(p, -1)
    for twosigma in range(-5, 8):
        mod = ppow_half(p, 1 - twosigma)
        for u in UNIT_PHASES:
            z = (mod * Qp(u.re, 0, p), mod * Qp(u.im, 0, p))
            one_rz = (Qp(1, 0, p) - r * z[0], Qp(0, 0, p) - r * z[1])
            if qn2(one_rz).is_zero():
                continue
            num = (z[0] - r, z[1])
            sg = (qn2(one_rz) - qn2(num)).sign()
            want = (twosigma > 1) - (twosigma < 1)
            check("T3c", sg == want, f"p={p} 2sigma={twosigma}")
            if p == 5 and twosigma == 0 and u == UNIT_PHASES[4]:
                reject("NC13-signgap", sg == 1, "defect > 0 claimed at Re s = 0 < 1/2")

# ---------------------------------------------------------------- T4 finite contact form
for V in UNITARIES:
    n = len(V)
    for seed in range(6):
        z = zvec(n, seed, True)
        eta = [G(seed - k, k + 1) for k in range(n)]
        Zeta = mvec(diag(z), eta)
        check("T4", sumsq(eta) - sumsq(Zeta) == sum(((1 - z[k].n2()) * eta[k].n2() for k in range(n)), Q(0)),
              "contact identity")
        check("T4", sumsq(mvec(V, Zeta)) == sumsq(Zeta), "isometry")
        check("T4", not det(msub(eye(n), mmul(V, diag(z)))).is_zero(), "no fixed vector")
W2 = mscale(2, eye(2))
reject("NC20-noniso", det(msub(eye(2), mmul(W2, diag([G(Q(1, 2)), G(Q(1, 2))])))).is_zero() is False,
       "W = 2I is not an isometry; W Z(rho) with |z| = 1/2 has fixed vectors")
# mixed-sign weights: a x + b / x = a + b with x = e^{-2 delta w} has the root x = b/a != 1
a_, b_ = Q(1), Q(4)
x_ = b_ / a_
reject("NC21-weights", not (a_ * x_ + b_ / x_ == a_ + b_ and x_ != 1),
       "balance with weights (+1, -1) holds at delta != 0")

# ---------------------------------------------------------------- T5a Cayley taming
for V in UNITARIES + [mscale(G(Q(1, 2), 1), U) for U in UNITARIES[2:5]]:
    n = len(V)
    for seed in range(4):
        Z = [[G(Q((seed + i * 3 + j) % 5 - 2, 3), Q((i + 2 * j + seed) % 3 - 1, 2)) for j in range(n)]
             for i in range(n)]
        A = madd(eye(n), Z)
        if det(A).is_zero():
            continue
        Ai = minv(A)
        lhs = mmul(msub(eye(n), mmul(V, Z)), Ai)
        rhs = msub(eye(n), mmul(mmul(madd(V, eye(n)), Z), Ai))
        check("T5a", meq(lhs, rhs), "taming identity")
        check("T5a", meq(mmul(msub(eye(n), mmul(mneg(eye(n)), Z)), Ai), eye(n)), "vacuum V=-I")
        if n == 2 and seed == 1 and V is UNITARIES[2]:
            reject("NC05-vacuum-sign", meq(mmul(msub(eye(n), mmul(eye(n), Z)), Ai), eye(n)), "V = +I")
            reject("NC06-taming-sign", meq(lhs, msub(eye(n), mmul(mmul(msub(V, eye(n)), Z), Ai))),
                   "(V - I) in place of (V + I)")
            reject("NC07-taming-order", meq(lhs, msub(eye(n), mmul(mmul(Ai, Z), madd(V, eye(n))))),
                   "Z (I+Z)^-1 moved to the left of (V + I)")
for z in [G(Q(1, 3), Q(1, 5)), G(-2, 1), G(Q(7, 2), -3)]:
    check("T5a", z / (ONE + z) == (ONE - (ONE - z) / (ONE + z)) / G(2), "scalar half-tanh")

# ---------------------------------------------------------------- T5b reflection, phase, nonvanishing
for V in UNITARIES:
    n = len(V)
    dmV = det(mneg(V))
    check("T5b-phase", dmV.n2() == 1, "|det(-V)| = 1")
    for seed in range(5):
        for shrink in (True, False):
            z = zvec(n, seed, shrink)
            w = [zk.conj().inv() for zk in z]
            D = DV(V, z)
            check("T5b-refl", DV(V, w) == dmV * D.conj(), "reflection")
            check("T5b-nonzero", not D.is_zero(), f"all |z| {'<' if shrink else '>'} 1")

# prime-mirror instance: s = 1/2 + m + i t, z_k(s) = p_k^{-m} u_k, z_k(1 - conj s) = p_k^{m} u_k
PR = [2, 3, 5, 7]
for V in UNITARIES:
    n = len(V)
    for m in [-2, -1, 1, 2]:
        for shift in range(3):
            u = [UNIT_PHASES[(shift + 2 * k) % len(UNIT_PHASES)] for k in range(n)]
            zs = [G(Q(PR[k]) ** (-m)) * u[k] for k in range(n)]
            zm = [G(Q(PR[k]) ** m) * u[k] for k in range(n)]
            check("T5b-mirror", all(zm[k] == zs[k].conj().inv() for k in range(n)), "z(1 - conj s) = 1/conj z(s)")
            D = DV(V, zs)
            check("T5b-prime", DV(V, zm) == det(mneg(V)) * D.conj(), f"prime reflection m={m}")
            check("T5b-prime", not D.is_zero(), f"D_V(s) != 0 at Re s = 1/2 + {m}")
            if n == 2 and m == 1 and shift == 0 and V is UNITARIES[2]:
                reject("NC22-mirror-point", all(G(Q(PR[k]) ** (-m)) * u[k].conj() == zs[k].conj().inv()
                                                for k in range(n)), "1 + conj s in place of 1 - conj s")

# Beurling non-discrimination: the identities hold verbatim for non-integer 'primes'
BEURLING = [Q(3, 2), Q(5, 4), Q(7, 3), Q(11, 10)]
beurling_ok = True
for V in UNITARIES[2:6]:
    n = len(V)
    zs = [G(BEURLING[k] ** -1) * UNIT_PHASES[k + 1] for k in range(n)]
    zm = [G(BEURLING[k]) * UNIT_PHASES[k + 1] for k in range(n)]
    ok = DV(V, zm) == det(mneg(V)) * DV(V, zs).conj() and not DV(V, zs).is_zero()
    check("T5b-beurling", ok, "q_k rational > 1")
    beurling_ok = beurling_ok and ok
confirm("PC03-beurling", beurling_ok, "reflection and nonvanishing hold verbatim for non-integer q_k > 1")

# negative controls for T5b
U2, U3 = UNITARIES[2], UNITARIES[4]
z2 = zvec(2, 1, True)
w2 = [zk.conj().inv() for zk in z2]
Vbad = mscale(2, U2)
reject("NC01-nonunitary", meq(mmul(adj(Vbad), Vbad), eye(2)), "V = 2U fails V*V = I")
reject("NC02-nonunitary-refl", DV(Vbad, w2) == det(mneg(Vbad)) * DV(Vbad, z2).conj(), "reflection for 2U")
reject("NC03-nonunitary-phase", det(mneg(Vbad)).n2() == 1, "|det(-2U)| = 1")
reject("NC04-nonunitary-zero", not DV(mscale(2, eye(1)), [G(Q(1, 2))]).is_zero(),
       "V = 2 with z = 1/2 inside Re s > 1/2: D = 0")
z3 = zvec(3, 2, True)
w3 = [zk.conj().inv() for zk in z3]
reject("NC08-reflect-point", DV(U3, [zk.conj() for zk in z3]) == det(mneg(U3)) * DV(U3, z3).conj(),
       "w = conj z (point 1 + conj s)")
reject("NC09-phase-detV", DV(U3, w3) == det(U3) * DV(U3, z3).conj(), "det(V) in place of det(-V), n = 3")
reject("NC10-no-conj", DV(U3, w3) == det(mneg(U3)) * DV(U3, z3), "missing complex conjugation")
SWAP = UNITARIES[7]
reject("NC11-mixed-moduli", not DV(SWAP, [G(2), G(Q(1, 2))]).is_zero(),
       "|z1| > 1 > |z2| with V = swap: D = 0")
reject("NC12-critical-line", not DV(eye(2), [G(1), UNIT_PHASES[1]]).is_zero(), "|z| = 1: D = 0")
Hbad = [[G(1), G(1)], [G(0), G(1)]]
Vh = cayley_unitary(Hbad)
reject("NC23-nonhermitian", meq(mmul(adj(Vh), Vh), eye(2)), "Cayley of a non-Hermitian H")


# ---------------------------------------------------------------- s = 1: finite D_V vs pole of b*
class Iv:
    """Closed rational interval [lo, hi]."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None): self.lo, self.hi = Q(lo), Q(lo if hi is None else hi)
    def __add__(self, o): o = iv(o); return Iv(self.lo + o.lo, self.hi + o.hi)
    def __sub__(self, o): o = iv(o); return Iv(self.lo - o.hi, self.hi - o.lo)

    def __mul__(self, o):
        o = iv(o)
        ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(min(ps), max(ps))

    def excludes_zero(self): return self.lo > 0 or self.hi < 0


def iv(x): return x if isinstance(x, Iv) else Iv(x)


def inv_sqrt_iv(p, scale=10 ** 9):
    lo = Q(isqrt(p * scale * scale), scale)
    hi = lo + Q(1, scale)
    if not (lo * lo <= p <= hi * hi):
        raise RuntimeError("sqrt bracket")
    return Iv(1 / hi, 1 / lo)


def det_iv(M):
    """Leibniz expansion of a complex interval matrix (entries are (re, im) pairs)."""
    n = len(M)
    tot = (Iv(0), Iv(0))
    for perm in permutations(range(n)):
        inv_ct = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        term = (Iv(1), Iv(0))
        for i in range(n):
            a, b = term, M[i][perm[i]]
            term = (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
        sgn = -1 if inv_ct % 2 else 1
        tot = (tot[0] + term[0] * sgn, tot[1] + term[1] * sgn)
    return tot


for V in UNITARIES[2:7]:
    n = len(V)
    zs = [inv_sqrt_iv(PR[k]) for k in range(n)]  # z_k(1) = p_k^{-1/2}
    M = [[((Iv(1) if i == j else Iv(0)) - Iv(V[i][j].re) * zs[j], Iv(0) - Iv(V[i][j].im) * zs[j])
          for j in range(n)] for i in range(n)]
    d = det_iv(M)
    finite_nonzero = d[0].excludes_zero() or d[1].excludes_zero()
    check("S1-finite", finite_nonzero, "D_V(1) certified finite and nonzero")
    if V is UNITARIES[4]:
        confirm("PC02-s1-finite", finite_nonzero, "finite-dimensional D_V(1) is finite and nonzero")
# b_N(1) = prod_{p <= P} (1 - p^{-2}) / (1 - p^{-1}) = prod (1 + 1/p) grows without bound (Mertens)
PRIMES = [p for p in range(2, 3000) if factor(p) == {p: 1}]
bN, hit = Q(1), {}
for p in PRIMES:
    bN *= (1 - Q(1, p * p)) / (1 - Q(1, p))
    for K in (2, 3, 4, 5, 6, 7):
        if K not in hit and bN > K:
            hit[K] = p
check("S1-pole", all(K in hit for K in (2, 3, 4, 5, 6, 7)), "b_N(1) exceeds 2..7")
confirm("PC01-s1-unbounded", all(K in hit for K in (2, 3, 4, 5, 6, 7)), "b_N(1) exceeds 7")

# ---------------------------------------------------------------- T6 helicoid
for (rr, aa, ss) in [(3, 4, 5), (4, 3, 5), (5, 12, 13), (12, 5, 13), (8, 15, 17), (20, 21, 29), (7, 0, 7)]:
    for scale in [Q(1), Q(1, 2), Q(3, 7), Q(10)]:
        r, a, S = rr * scale, aa * scale, ss * scale
        check("T6", S * S == r * r + a * a, "Pythagorean")
        check("T6", S - r == a * a / (S + r), "identity")
        check("T6", 0 <= S - r <= a * a / (2 * r), "bounds")
        if (rr, aa, scale) == (3, 4, Q(1)):
            reject("NC18-helicoid-bound", S - r <= a * a / (4 * r), "a^2/(4r) bound")
            reject("NC19-helicoid-identity", S - r == a * a / (S - r), "denominator S - r")
for r in [Q(1, 3), Q(1), Q(5, 2)]:
    prev = None
    for k in range(1, 40):
        a = Q(1, k)
        x = r * r + a * a                      # S^2; S - r in [0, a^2/(2r)] iff r^2 <= x <= (r + a^2/(2r))^2
        ub = a * a / (2 * r)
        check("T6", r * r <= x <= (r + ub) ** 2, "squared bounds")
        if prev is not None:
            check("T6", ub < prev, "bound decreases to 0")
        prev = ub
    check("T6", prev < Q(1, 1000), "a -> 0 limit")

# ---------------------------------------------------------------- report
for tag in sorted(COUNTS):
    sys.stdout.write(f"{tag} checks={COUNTS[tag]}\n")
total = sum(COUNTS.values())
sys.stdout.write(f"TOTAL checks={total} fails={len(FAILS)}\n")
sys.stdout.write(f"NEGATIVE_CONTROLS={NEG['pass']}/{NEG['total']}\n")
sys.stdout.write(f"POSITIVE_CHECKS={POS['pass']}/{POS['total']}\n")
sys.stdout.write(f"S1 b_N(1) first exceeds K at P = {', '.join(f'{K}:{hit[K]}' for K in sorted(hit))}\n")
EXPECTED_NC = 23
EXPECTED_PC = 3
if len(set(NEG["tags"])) != EXPECTED_NC or NEG["total"] != EXPECTED_NC:
    FAILS.append(f"negative-control registry: ran {NEG['total']} of {EXPECTED_NC}")
if len(set(POS["tags"])) != EXPECTED_PC or POS["total"] != EXPECTED_PC:
    FAILS.append(f"positive-check registry: ran {POS['total']} of {EXPECTED_PC}")
if FAILS:
    for f in FAILS[:20]:
        sys.stdout.write(f"FAIL {f}\n")
    raise RuntimeError(f"{len(FAILS)} failures")
sys.stdout.write("EXACT_ORACLE=PASS\n")
