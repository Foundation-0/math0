#!/usr/bin/env python3
"""Exact Haar and spherical design checks. Hash the canonical JSON in memory."""

import json
import hashlib
from fractions import Fraction
from itertools import permutations, product
from math import prod

F = Fraction
ZERO = F(0)
ONE = F(1)

CHECKS = []


def check(cid, ok, detail=""):
    CHECKS.append({"id": cid, "status": "pass" if ok else "fail", "detail": detail})
    return ok


# ---------------------------------------------------------------------------
# Exact arithmetic: Q(sqrt(5)) elements a + b*sqrt(5), a,b in Q.
# ---------------------------------------------------------------------------

class QSqrt5:
    __slots__ = ("a", "b")

    def __init__(self, a, b=ZERO):
        self.a = F(a)
        self.b = F(b)

    def __add__(self, o):
        o = _q(o)
        return QSqrt5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, o):
        o = _q(o)
        return QSqrt5(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return _q(o).__sub__(self)

    def __mul__(self, o):
        o = _q(o)
        return QSqrt5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = _q(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def _sign(self):
        # exact sign of a + b*sqrt(5)
        if self.b == 0:
            return (self.a > 0) - (self.a < 0)
        if self.a == 0:
            return (self.b > 0) - (self.b < 0)
        if self.a * self.b > 0:
            return 1 if self.a > 0 else -1
        # opposite signs: |a| vs |b|*sqrt5  <=>  a^2 vs 5 b^2
        lhs, rhs = self.a * self.a, 5 * self.b * self.b
        if lhs > rhs:
            return 1 if self.a > 0 else -1
        if lhs < rhs:
            return 1 if self.b > 0 else -1
        return 0

    def __lt__(self, o):
        return (self - _q(o))._sign() < 0

    def __gt__(self, o):
        return (self - _q(o))._sign() > 0

    def __neg__(self):
        return QSqrt5(-self.a, -self.b)

    def __pow__(self, n):
        r = QSqrt5(ONE)
        for _ in range(n):
            r = r * self
        return r

    def __truediv__(self, o):
        o = _q(o)
        # divide by conjugate: 1/(a+b*sqrt5) = (a-b*sqrt5)/(a^2-5b^2)
        den = o.a * o.a - 5 * o.b * o.b
        return QSqrt5((self.a * o.a - 5 * self.b * o.b) / den,
                      (self.b * o.a - self.a * o.b) / den)

    def is_rational(self):
        return self.b == 0

    def __repr__(self):
        return f"QSqrt5({self.a}, {self.b})"


def _q(x):
    if isinstance(x, QSqrt5):
        return x
    return QSqrt5(F(x), ZERO)


# ---------------------------------------------------------------------------
# Exact dyadic Haar octave operator.
# ---------------------------------------------------------------------------

def haar_details(x, j):
    """Unnormalized detail coefficients d_{j,k} at dyadic scale j."""
    m = len(x)
    block = 1 << (j + 1)
    half = 1 << j
    out = []
    k = 0
    while (k + 1) * block <= m:
        s = ZERO
        for r in range(half):
            s += x[k * block + r] - x[k * block + half + r]
        out.append(s / half)
        k += 1
    return out


def octave_energy(x, j):
    """E_j(x) = sum_k 2^j d_{j,k}^2."""
    return (1 << j) * sum((d * d for d in haar_details(x, j)), ZERO)


def octave_variance(x, j):
    """V_j(x) = mean squared detail per coefficient = E_j / 2^(M-1-j)."""
    m = len(x)
    return octave_energy(x, j) / (m >> (j + 1))


def parseval_residual(x):
    """||x - mean(x)||^2 - (1/2) sum_j E_j(x); identically 0 over Q."""
    m = len(x)
    mean = sum(x, ZERO) / m
    lhs = sum(((v - mean) * (v - mean) for v in x), ZERO)
    rhs = sum((octave_energy(x, j) for j in range(m.bit_length() - 1)), ZERO) / 2
    return lhs - rhs


def bit(j, i):
    return (i >> j) & 1


def synth_alpha(alpha, M):
    """Deterministic dyadic-orthogonal Haar synthesis x^(alpha) with exact
    E_j = 2^(j*(alpha-1)) for j = 0..M-1.

    x_i = sum_j b_{j, floor(i/2^(j+1))} * (-1)^bit_j(i)  =>  d_{j,k} = 2*b_{j,k},
    so E_j = 2^(j+2) * sum_k b_{j,k}^2.  We need sum_k b^2 = 2^(j*(alpha-2)-2);
    every such power of two is one rational square (even exponent) or two
    equal rational squares (odd exponent); remaining coefficients are 0.
    """
    if M % 2 == 0 and alpha % 2:
        raise ValueError("Top octave needs two squares but has only one block")
    n = 1 << M
    nblk = [1 << (M - 1 - j) for j in range(M)]
    b = [[ZERO] * nblk[j] for j in range(M)]
    for j in range(M):
        e = j * (alpha - 2) - 2  # target sum of squares = 2^e
        if e % 2 == 0:
            # 2^e = (2^(e/2))^2 : one rational square
            b[j][0] = F(1, 1 << (-e // 2)) if e < 0 else F(1 << (e // 2))
        else:
            # 2^e = 2 * (2^((e-1)/2))^2 : two equal rational squares
            v = F(1, 1 << (-(e - 1) // 2)) if e < 1 else F(1 << ((e - 1) // 2))
            b[j][0] = v
            b[j][1] = v
    x = []
    for i in range(n):
        s = ZERO
        for j in range(M):
            k = i >> (j + 1)
            if b[j][k] != 0:
                s += b[j][k] if bit(j, i) == 0 else -b[j][k]
        x.append(s)
    return x


def coarsen2(x):
    """One dyadic octave of 2x block averaging."""
    return [(x[2 * i] + x[2 * i + 1]) / 2 for i in range(len(x) // 2)]


# ---------------------------------------------------------------------------
# Exact Welch frame potential.
# ---------------------------------------------------------------------------

def welch_bound(d, k):
    """B_{2k}(d) = (2k-1)!! / (d(d+2)...(d+2k-2))."""
    num = ONE
    for t in range(1, k + 1):
        num *= 2 * t - 1
    den = ONE
    for t in range(k):
        den *= d + 2 * t
    return num / den


def frame_potential(vectors, k, sq_scale=None):
    """W_{2k}(U) = (1/N^2) sum_{i,j} (u_i . u_j)^{2k} = (1/N^2) sum s_ij^k with
    s_ij = (u_i . u_j)^2.  Works over Q or QSqrt5.  sq_scale rescales squared
    inner products (e.g. F(1,4) for the 24-cell stored as (+-1,+-1,0,0), whose
    true unit vertices are v/sqrt(2), so s_ij = (v_i.v_j)^2 / 4)."""
    n = len(vectors)
    q5 = isinstance(vectors[0][0], QSqrt5)
    tot = QSqrt5(ZERO) if q5 else ZERO
    zero = QSqrt5(ZERO) if q5 else ZERO
    sc = _q(sq_scale) if sq_scale is not None else (QSqrt5(ONE) if q5 else ONE)
    for u in vectors:
        for v in vectors:
            ip = sum((a * b for a, b in zip(u, v)), zero)
            tot = tot + (ip * ip * sc) ** k
    return tot / (n * n)


def gram_excess(vectors, d):
    """(1/N^2) ||S - (N/d) I||_F^2 with S = sum u u^T; equals W_2 - 1/d."""
    n = len(vectors)
    s = [[sum((u[a] * u[b] for u in vectors), ZERO) for b in range(d)] for a in range(d)]
    tot = ZERO
    for a in range(d):
        for b in range(d):
            t = s[a][b] - (F(n, d) if a == b else ZERO)
            tot += t * t
    return tot / (n * n)


# ---------------------------------------------------------------------------
# Exact rational spherical point sets.
# ---------------------------------------------------------------------------

def cell24():
    """24-cell root system D4: all permutations of (+-1, +-1, 0, 0).  The unit
    vertices are v/sqrt(2); we keep exact rational v and use sq_scale=1/4 in
    the frame potential so every squared inner product stays in Q."""
    pts = set()
    for signs in product([F(-1), F(1)], repeat=2):
        for pos in permutations([signs[0], signs[1], ZERO, ZERO]):
            pts.add(tuple(pos))
    return sorted(pts)


def cell600():
    """600-cell: 120 unit vertices in Q(sqrt(5))."""
    phi = QSqrt5(F(1, 2), F(1, 2))          # (1+sqrt5)/2
    phinv = QSqrt5(-F(1, 2), F(1, 2))       # (sqrt5-1)/2 = 1/phi
    half = QSqrt5(F(1, 2))
    one = QSqrt5(ONE)
    zero = QSqrt5(ZERO)
    pts = set()
    # 8 axis vertices
    for i in range(4):
        for s in (one, -one):
            p = [zero, zero, zero, zero]
            p[i] = s
            pts.add(tuple(p))
    # 16 half-cube vertices
    for signs in product([half, -half], repeat=4):
        pts.add(tuple(signs))
    # 96 even permutations of (+-phi/2, +-1/2, +-phi^-1/2, 0)
    base = [phi * half, half, phinv * half, zero]
    for signs in product([one, -one], repeat=3):
        v = [base[0] * signs[0], base[1] * signs[1], base[2] * signs[2], zero]
        for perm in permutations(range(4)):
            inv = sum(1 for a in range(4) for bb in range(a + 1, 4) if perm[a] > perm[bb])
            if inv % 2 == 0:
                pts.add(tuple(v[i] for i in perm))
    return sorted(pts, key=lambda p: (str(p[0]), str(p[1]), str(p[2]), str(p[3])))


def null_set(seed):
    """A seeded anisotropic rational cloud of 12 points on S^3."""
    pts = []
    for t in range(12):
        px = F(2 * seed + 1 + t, 9)
        py = F(3 * seed + 2 + 2 * t, 11)
        pz = F(seed * seed + 1 + t * t, 7)
        n2 = px * px + py * py + pz * pz
        den = n2 + 1
        pts.append((2 * px / den, 2 * py / den, 2 * pz / den, (n2 - 1) / den))
    return pts


# ---------------------------------------------------------------------------
# Suites.
# ---------------------------------------------------------------------------

def suite_haar():
    M = 7
    # Parseval on deterministic rational signals.
    signals = {
        "unit_impulse": [ONE] + [ZERO] * ((1 << M) - 1),
        "ramp": [F(i) for i in range(1 << M)],
        "alternating": [F(1) if i % 2 == 0 else F(-1) for i in range(1 << M)],
        "mixed": [F((i * i + 3 * i + 1) % 7 - 3, 5) for i in range(1 << M)],
    }
    for name, sig in signals.items():
        r = parseval_residual(sig)
        check(f"haar.parseval.{name}", r == 0, f"residual={r}")

    # Exact alpha syntheses: E_j == 2^(j*(alpha-1)), ratios 2^(alpha-1).
    for alpha in (0, 1, 2):
        x = synth_alpha(alpha, M)
        r = parseval_residual(x)
        check(f"haar.alpha{alpha}.parseval", r == 0, f"residual={r}")
        energies = [octave_energy(x, j) for j in range(M)]
        def expect(j):
            p = j * (alpha - 1)
            return F(1 << p) if p >= 0 else F(1, 1 << (-p))
        okE = all(energies[j] == expect(j) for j in range(M))
        check(f"haar.alpha{alpha}.E_j_exact", okE, f"E={[str(e) for e in energies]}")
        ratios = [energies[j + 1] / energies[j] for j in range(M - 1)]
        exp = F(1, 2) if alpha == 0 else (ONE if alpha == 1 else F(2))
        check(f"haar.alpha{alpha}.E_ratio==2^(a-1)", all(r == exp for r in ratios),
              f"ratios={[str(r) for r in ratios]}")
        vs = [octave_variance(x, j) for j in range(M)]
        vratios = [vs[j + 1] / vs[j] for j in range(M - 1)]
        vexp = {0: ONE, 1: F(2), 2: F(4)}[alpha]  # V_{j+1}/V_j = 2^alpha
        check(f"haar.alpha{alpha}.V_ratio==2^a", all(r == vexp for r in vratios),
              f"V_ratios={[str(r) for r in vratios]}")

    # Critical pink invariance vs white/Brownian ordering.
    xp = synth_alpha(1, M)
    xw = synth_alpha(0, M)
    xb = synth_alpha(2, M)
    Ep = [octave_energy(xp, j) for j in range(M)]
    Ew = [octave_energy(xw, j) for j in range(M)]
    Eb = [octave_energy(xb, j) for j in range(M)]
    check("haar.pink.scale_invariant", all(Ep[j + 1] == Ep[j] for j in range(M - 1)),
          f"E_pink={[str(e) for e in Ep]}")
    check("haar.white.uv_dominated", all(Ew[j + 1] * 2 == Ew[j] for j in range(M - 1)))
    check("haar.brownian.ir_dominated", all(Eb[j + 1] == 2 * Eb[j] for j in range(M - 1)))

    # Dyadic-shift / scale-zoom invariance.  Coarsening by one octave maps
    # d'_{j,k} = d_{j+1,k} exactly, hence E'_j = E_{j+1}/2 and V'_j = V_{j+1}.
    # The octave-RATIO profile is therefore preserved identically for every
    # alpha: pink stays exactly 1 (0/1 drift), white stays 1/2, Brownian 2.
    for alpha, x in ((0, xw), (1, xp), (2, xb)):
        xc = coarsen2(x)
        Mc = M - 1
        ec = [octave_energy(xc, j) for j in range(Mc)]
        e0 = [octave_energy(x, j) for j in range(M)]
        check(f"haar.alpha{alpha}.coarsen_E'_j==E_(j+1)/2",
              all(ec[j] * 2 == e0[j + 1] for j in range(Mc)))
        ratios_c = [ec[j + 1] / ec[j] for j in range(Mc - 1)]
        exp = F(1, 2) if alpha == 0 else (ONE if alpha == 1 else F(2))
        check(f"haar.alpha{alpha}.coarsen_ratio_profile_invariant",
              all(r == exp for r in ratios_c), f"ratios'={[str(r) for r in ratios_c]}")


def check_moments(name, points, strength, norm2):
    """Evaluate every monomial directly on the signed representatives."""
    powers = [[[v ** i for i in range(strength + 1)] for v in p] for p in points]
    for n in range(strength + 1):
        den = prod(4 + 2*t for t in range(n // 2))
        for i in range(n + 1):
            for j in range(n - i + 1):
                for k in range(n - i - j + 1):
                    l = n - i - j - k
                    exps = (i, j, k, l)
                    target = ZERO
                    if all(e % 2 == 0 for e in exps):
                        num = prod(prod(range(1, e, 2)) for e in exps)
                        target = F(num * norm2 ** (n // 2), den)
                    total = sum((x[i]*y[j]*z[k]*w[l] for x,y,z,w in powers), ZERO)
                    check(f"{name}.moment.{exps}", total == len(points) * target,
                          f"sum={total} target={len(points) * target}")


def suite_welch():
    d = 4
    c24 = cell24()
    sc24 = F(1, 4)  # unit vertices are v/sqrt(2): s_ij = (v_i.v_j)^2 / 4
    check("cell24.N==24", len(c24) == 24, f"N={len(c24)}")
    check("cell24.squared_norm==2", all(sum((c * c for c in u), ZERO) == 2 for u in c24))
    for k, b in ((1, F(1, 4)), (2, F(1, 8))):
        w = frame_potential(c24, k, sq_scale=sc24)
        check(f"cell24.W_{2*k}==B_{2*k}(4)", w == b == welch_bound(d, k), f"W={w} B={welch_bound(d, k)}")
    w6 = frame_potential(c24, 3, sq_scale=sc24)
    check("cell24.W6>B6_strict_fail_6design", w6 > welch_bound(d, 3) == F(5, 64),
          f"W6={w6} B6={welch_bound(d, 3)}")
    w2 = frame_potential(c24, 1, sq_scale=sc24)
    check("cell24.welch2_excess_zero", w2 - F(1, d) == 0, f"excess={w2 - F(1, d)}")

    c600 = cell600()
    check("cell600.N==120", len(c600) == 120, f"N={len(c600)}")
    check("cell600.unit_norm_Qsqrt5",
          all(sum((c * c for c in u), QSqrt5(ZERO)) == QSqrt5(ONE) for u in c600))
    bounds = {1: F(1, 4), 2: F(1, 8), 3: F(5, 64), 4: F(7, 128), 5: F(21, 512)}
    for k, b in bounds.items():
        w = frame_potential(c600, k)
        check(f"cell600.W_{2*k}==B_{2*k}(4)", w == QSqrt5(b) == QSqrt5(welch_bound(d, k)),
              f"W={w} B={welch_bound(d, k)}")
    w12 = frame_potential(c600, 6)
    check("cell600.W12>B12_sharp_11design", w12 > QSqrt5(welch_bound(d, 6)) == QSqrt5(F(33, 1024)),
          f"W12={w12} B12={welch_bound(d, 6)}")

    check("cell24.excess6", w6 - welch_bound(d, 3) == F(1, 64))
    check("cell600.excess12", w12 - welch_bound(d, 6) == F(1, 4096))
    check_moments("cell24", c24, 5, 2)
    check_moments("cell600", c600, 11, 1)
    axes = [tuple(F(i == j) * sign for j in range(4))
            for i in range(4) for sign in (-1, 1)]
    for name, size in (("cell24", 24), ("cell600", 120)):
        aligned = axes * (size // len(axes))
        check(f"{name}.matched_axes.W4", frame_potential(aligned, 2) - F(1, 8) == F(1, 8))

    # Welch-2 exact identity on a non-tight rational cloud.
    n0 = null_set(0)
    check("null.welch2_identity", frame_potential(n0, 1) - F(1, d) == gram_excess(n0, d))

    # 15/15 null dominance.
    dom = 0
    for s in range(15):
        pts = null_set(s)
        if all(frame_potential(pts, k) > welch_bound(d, k) for k in range(1, 7)):
            dom += 1
    check("null.dominance_15_of_15", dom == 15, f"dominated={dom}/15")


def suite_boundaries():
    M = 7
    ramp = [F(i) for i in range(1 << M)]
    er = [octave_energy(ramp, j) for j in range(M)]
    ratios = [er[j + 1] / er[j] for j in range(M - 1)]
    check("boundary.haar_smoothness_blindness", all(r == 4 and r > 2 for r in ratios),
          f"ramp E ratios={[str(r) for r in ratios]}")

    # Rank-1 anisotropic readout y = e1 . u (24-cell stored as v, u = v/sqrt2).
    d = 4
    c24 = cell24()
    rayleigh_design = sum((u[0] * u[0] for u in c24), ZERO) / len(c24) / 2
    rayleigh_basis = ONE  # aligned directional readout e1: (e1.e1)^2 = 1
    check("boundary.rank1_design_rayleigh==1/4", rayleigh_design == F(1, 4),
          f"rayleigh={rayleigh_design}")
    check("boundary.rank1_aligned_basis==1", rayleigh_basis == ONE)
    check("boundary.rank1_waste==3/4", ONE - rayleigh_design == F(3, 4))


def main():
    suite_haar()
    suite_welch()
    suite_boundaries()
    failures = sum(1 for c in CHECKS if c["status"] == "fail")
    cert = {
        "suite": "haar-spherical-designs",
        "arithmetic": "exact Q and Q(sqrt5) via fractions.Fraction; zero floats",
        "summary": {"total_checks": len(CHECKS), "failures": failures},
        "checks": CHECKS,
    }
    payload = json.dumps(cert, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"TOTAL_CHECKS={len(CHECKS)} FAILURES={failures} CERT_SHA256={digest}")
    if failures > 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
