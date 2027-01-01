#!/usr/bin/env python3
"""R4 zero-float verification oracle for LPI-515 Ring A study
`studies/qgt-eisenstein-markov-ising/` (pure-Init Lean 4.37.1, 68 theorems).

Independently re-verifies every finite/exact claim formalized in
QgtEisensteinMarkovCore.lean across the three N2 pillars:
  V1: arXiv:2612.49181v1 (Mori-Watanabe-Takagi)  -> Pillar 1 (Markov/Ising)
  V2: arXiv:1303.4643v2 (Neupert-Chamon-Mudry)   -> Pillar 2 (QGT/hBN)
  V3: Teloscope / bioRxiv 2026.12.30.777590v1     -> Pillar 3 (Eisenstein/Z^d/so2)

100% pure stdlib int/Fraction arithmetic. Zero floats, zero bare asserts.
R4: byte-identical stdout across `python3 -I -B`, `-I -O -B`, `-I -B -W error`.
"""

from fractions import Fraction
import hashlib
import itertools
import json


def check(cond, msg):
    if not cond:
        raise ValueError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# V1: arXiv:2612.49181v1 (Universal work extraction on 1D spin chains)
# =============================================================================

def verify_v1_mori_2612_49181():
    # 1. Golden-mean stationary Markov chain P = [[0, 1], [1/2, 1/2]], pi = (1/3, 2/3)
    P = (
        (Fraction(0), Fraction(1)),
        (Fraction(1, 2), Fraction(1, 2)),
    )
    pi = (Fraction(1, 3), Fraction(2, 3))
    check(sum(pi) == 1, "pi sums to 1")
    for row in P:
        check(sum(row) == 1, "row stochastic")
    # Stationarity pi @ P == pi
    for j in range(2):
        check(sum(pi[i] * P[i][j] for i in range(2)) == pi[j], f"stationarity j={j}")

    # Exact upper-factorization constant eta = max_{u,v} P(u->v) / pi(v) = 3/2
    ratios = [P[u][v] / pi[v] for u in range(2) for v in range(2)]
    eta = max(ratios)
    check(eta == Fraction(3, 2), f"expected eta=3/2, got {eta}")
    check(min(ratios) == 0, "lower factorization fails because P(0->0)=0")

    def markov_prob(bits):
        p = pi[bits[0]]
        for i in range(len(bits) - 1):
            p *= P[bits[i]][bits[i + 1]]
        return p

    # Exhaustive check of upper factorization rho_{m*k + l} <= eta^k * rho_m^{\otimes k} \otimes rho_l
    # for all (m, k, l) with m*k + l <= 6, plus consistency Tr_{n+1} rho_{n+1} = rho_n
    uf_checks = 0
    for n in range(1, 6):
        for bits in itertools.product((0, 1), repeat=n):
            p_n = markov_prob(bits)
            p_marg = markov_prob(bits + (0,)) + markov_prob(bits + (1,))
            check(p_n == p_marg, f"consistency failed at n={n}, bits={bits}")
    for m in range(1, 6):
        for k in range(1, 6):
            for l in range(1, 6):
                n = m * k + l
                if n > 6:
                    continue
                eta_k = eta ** k
                for bits in itertools.product((0, 1), repeat=n):
                    lhs = markov_prob(bits)
                    prod = Fraction(1)
                    for b in range(k):
                        prod *= markov_prob(bits[b * m : (b + 1) * m])
                    prod *= markov_prob(bits[k * m :])
                    check(lhs <= eta_k * prod, f"upper factorization failed at m={m},k={k},l={l}")
                    uf_checks += 1

    # 2. Pure-integer zero-float falsification of Lemma S.13 Eq. (85) at eps = 1/25, alpha = 1/2:
    #    sigma = diag(24/25, 1/25).
    #    T = [[0, 1/5], [2*sqrt(3)/5, sqrt(2)/10]], char poly p(x) = x^2 - (sqrt(2)/10)x - 2*sqrt(3)/25.
    #    Pivot B = 23/50.
    #    Radical bounds (all pure integer):
    #      7/5 < sqrt(2) < 3/2  <=> 49/25 < 2 < 9/4
    #      sqrt(3) < 7/4        <=> 3 < 49/16
    #      12/5 < sqrt(6)       <=> 144/25 < 6
    check(Fraction(7, 5) ** 2 < 2 < Fraction(3, 2) ** 2, "sqrt(2) bracket")
    check(3 < Fraction(7, 4) ** 2, "sqrt(3) upper bound")
    check(Fraction(12, 5) ** 2 < 6, "sqrt(6) lower bound")

    B = Fraction(23, 50)
    # Since sqrt(2) < 3/2, B > sqrt(2)/20 (right of vertex of p(x))
    check(B > Fraction(3, 40), "B right of parabola vertex")
    # p(B) = B^2 - (sqrt(2)/10)*B - 2*sqrt(3)/25 > B^2 - (3/20)*B - 7/50
    p_B_lb = B * B - Fraction(3, 20) * B - Fraction(7, 50)
    check(p_B_lb == Fraction(13, 5000) and p_B_lb > 0, f"p(B) lb={p_B_lb}")
    # Therefore lambda_max(T) < B = 23/50!
    # Meanwhile (2/3)*Q_{1/2}(rho_1 || sigma_1) = (12*sqrt(2) + 2*sqrt(6)) / 45
    q1_two_thirds_lb = (12 * Fraction(7, 5) + 2 * Fraction(12, 5)) / 45
    check(q1_two_thirds_lb == Fraction(12, 25), f"expected 12/25, got {q1_two_thirds_lb}")
    check(q1_two_thirds_lb > B, "2/3 * Q1 > B > lambda_max => Q1/lambda_max > 3/2 = eta")
    margin_gap = q1_two_thirds_lb - B
    check(margin_gap == Fraction(1, 50), f"margin={margin_gap}")

    # 3. Exact F_2-linear bijection for Theorem S.34 range-l zero-field Ising model:
    #    tau_l(x) = (x_0..x_{min(n,l)-1}, x_0^x_l, ..., x_{n-l-1}^x_{n-1})
    #    Test with exact rational u = e^J in {2, 3, 5} (so e^{-J} = 1/u, q_J = 1/(1+u^2)).
    ising_checks = 0
    for u_int in (2, 3, 5):
        u = Fraction(u_int)
        inv_u = Fraction(1, u_int)
        two_cosh = u + inv_u
        for n in range(1, 7):
            for l in range(1, 7):
                c_nl = min(n, l)
                d_nl = max(n - l, 0)
                Z_expected = (Fraction(2) ** c_nl) * (two_cosh ** d_nl)
                seen_images = set()
                Z_sum = Fraction(0)
                for bits in itertools.product((0, 1), repeat=n):
                    # Image under tau_l
                    img = bits[:c_nl] + tuple(bits[i] ^ bits[i + l] for i in range(d_nl))
                    seen_images.add(img)
                    # Unnormalized Boltzmann weight prod_{i=0}^{d_nl-1} u^{(1 if x_i==x_{i+l} else -1)}
                    w = Fraction(1)
                    for i in range(d_nl):
                        w *= u if (bits[i] == bits[i + l]) else inv_u
                    Z_sum += w
                    # Exact product probability after tau_l: 2^{-c_nl} * prod (u/(u+u^{-1}) or u^{-1}/(u+u^{-1}))
                    prob_direct = w / Z_expected
                    prob_prod = Fraction(1, 2 ** c_nl)
                    for y in img[c_nl:]:
                        prob_prod *= (u / two_cosh) if y == 0 else (inv_u / two_cosh)
                    check(prob_direct == prob_prod, f"Ising bijection prob mismatch u={u_int},n={n},l={l}")
                    ising_checks += 1
                check(len(seen_images) == (1 << n), f"tau_l not bijective at n={n},l={l}")
                check(Z_sum == Z_expected, f"partition function mismatch u={u_int},n={n},l={l}")

    # 4. Exact sharp two-sided factorization constant for range-l Ising:
    #    eta_exact(l, u) = ((1 + u^2) / 2)^l for u = e^J > 1
    #    Verify BOTH upper and lower factorization on n = m*k + l_rem <= 6 for l = 1, 2, u = 2, 3
    ising_fac_checks = 0
    for u_int in (2, 3):
        u = Fraction(u_int)
        inv_u = Fraction(1, u_int)
        two_cosh = u + inv_u
        for rng in (1, 2):
            eta_ex = ((1 + u * u) / 2) ** rng

            def ising_prob(bits, rng=rng, u=u, inv_u=inv_u, two_cosh=two_cosh):
                n = len(bits)
                c_nl = min(n, rng)
                d_nl = max(n - rng, 0)
                w = Fraction(1)
                for i in range(d_nl):
                    w *= u if (bits[i] == bits[i + rng]) else inv_u
                return w / ((Fraction(2) ** c_nl) * (two_cosh ** d_nl))

            for m in range(1, 5):
                for k in range(1, 5):
                    for l_rem in range(1, 5):
                        n = m * k + l_rem
                        if n > 6:
                            continue
                        ek = eta_ex ** k
                        for bits in itertools.product((0, 1), repeat=n):
                            pn = ising_prob(bits)
                            pp = Fraction(1)
                            for b in range(k):
                                pp *= ising_prob(bits[b * m : (b + 1) * m])
                            pp *= ising_prob(bits[k * m :])
                            check(pp <= ek * pn and pn <= ek * pp,
                                  f"sharp Ising factorization failed u={u_int},rng={rng},n={n}")
                            ising_fac_checks += 1
            # Verify sharpness: on n = rng + 1 (m=rng, k=1, l_rem=1) or n = 2*rng (m=rng, k=1, l_rem=rng),
            # taking alternating spins across all rng cut bonds achieves exact lower ratio (1/eta_ex)!
            bits_anti = tuple(0 if i < rng else 1 for i in range(2 * rng))
            pn_anti = ising_prob(bits_anti)
            pp_anti = ising_prob(bits_anti[:rng]) * ising_prob(bits_anti[rng:])
            check(pp_anti == eta_ex * pn_anti, f"sharpness of eta_exact failed u={u_int},rng={rng}")

    # 5. Disconnected-image / Phi not in I_{r,K} bin-infimum theorem check
    #    For discrete values in [2, 3] U [5, 6] with delta = 3/5, every non-empty bin j has
    #    b_j = min(Theta_j) == min(Theta_j \ Theta_{j+1}) in [a_j, a_{j+1}) => 0 <= D - b_j < delta.
    delta = Fraction(3, 5)
    vals = [Fraction(2), Fraction(11, 5), Fraction(14, 5), Fraction(3), Fraction(5), Fraction(28, 5), Fraction(6)]
    J = int(max(vals) // delta)
    for j in range(J + 1):
        a_j = j * delta
        a_j1 = (j + 1) * delta
        bin_j = [v for v in vals if a_j <= v < a_j1]
        theta_j = [v for v in vals if v >= a_j]
        if bin_j:
            b_j = min(bin_j)
            check(min(theta_j) == b_j, f"min(Theta_j) != inf(bin_j) at j={j}")
            for v in bin_j:
                check(0 <= v - b_j < delta, f"work accuracy violated at j={j}, v={v}")

    return {
        "golden_mean_eta": str(eta),
        "upper_factorization_exact_checks": uf_checks,
        "lemma_s13_counterexample_eps": "1/25",
        "lemma_s13_pivot_B": str(B),
        "lemma_s13_pB_lower_bound": str(p_B_lb),
        "lemma_s13_two_thirds_Q1_lower_bound": str(q1_two_thirds_lb),
        "ising_bijection_checks": ising_checks,
        "ising_sharp_factorization_checks": ising_fac_checks,
    }


# =============================================================================
# V2: arXiv:1303.4643v2 (Neupert-Chamon-Mudry 2013)
# =============================================================================

class QC:
    """Exact Gaussian rational a + b*i over Q."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o):
        o = o if isinstance(o, QC) else QC(o)
        return QC(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        o = o if isinstance(o, QC) else QC(o)
        return QC(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return QC(-self.re, -self.im)

    def __mul__(self, o):
        o = o if isinstance(o, QC) else QC(o)
        return QC(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        o = o if isinstance(o, QC) else QC(o)
        den = o.re * o.re + o.im * o.im
        return QC((self.re * o.re + self.im * o.im) / den, (self.im * o.re - self.re * o.im) / den)

    def conj(self):
        return QC(self.re, -self.im)

    def __eq__(self, o):
        o = o if isinstance(o, QC) else QC(o)
        return self.re == o.re and self.im == o.im


class QSqrt3:
    """Exact quadratic field Q(sqrt(3)): a + b*sqrt(3)."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, QSqrt3) else QSqrt3(o)
        return QSqrt3(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = o if isinstance(o, QSqrt3) else QSqrt3(o)
        return QSqrt3(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        o = o if isinstance(o, QSqrt3) else QSqrt3(o)
        return QSqrt3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        o = o if isinstance(o, QSqrt3) else QSqrt3(o)
        return self.a == o.a and self.b == o.b


def verify_v2_neupert_1303_4643():
    # 1. Exact rational Pauli-Bloch 2-band identities on Pythagorean quadruples (d_x, d_y, d_z, E)
    #    Test H^TI(k) = v k_y sigma_x - v k_x sigma_y + m sigma_z => d = (v k_y, -v k_x, m), E = sqrt(v^2(k_x^2+k_y^2)+m^2)
    #    Pick Pythagorean quadruples (v*k_x, v*k_y, m, E) with E > 0 and m > 0:
    quads = [
        (1, 2, 2, 3),
        (2, 3, 6, 7),
        (1, 4, 8, 9),
        (4, 4, 7, 9),
        (2, 6, 9, 11),
        (3, 4, 12, 13),
        (2, 10, 11, 15),
        (1, 12, 12, 17),
        (6, 10, 15, 19),
        (8, 9, 12, 17),
    ]
    ti_checks = 0
    for v_int in (1, 2, 3):
        v = Fraction(v_int)
        for vkx, vky, m_int, E_int in quads:
            check(vkx * vkx + vky * vky + m_int * m_int == E_int * E_int, "Pythagorean quadruple")
            kx = Fraction(vkx, v_int)
            ky = Fraction(vky, v_int)
            m = Fraction(m_int)
            E = Fraction(E_int)
            # d = (v*ky, -v*kx, m), n = d / E
            n = (v * ky / E, -v * kx / E, m / E)
            check(sum(c * c for c in n) == 1, "unit Bloch vector")
            dd = [(Fraction(0), -v, Fraction(0)), (v, Fraction(0), Fraction(0))]
            dn = []
            for mu in range(2):
                dot = sum(n[i] * dd[mu][i] for i in range(3))
                dn.append(tuple((dd[mu][i] - n[i] * dot) / E for i in range(3)))

            # Exact Q_{mu,nu}^{11} = (1/4) [dn_mu . dn_nu - i * n . (dn_mu x dn_nu)]
            def cross3(a, b):
                return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

            Q = [[None, None], [None, None]]
            for mu in range(2):
                for nu in range(2):
                    g_val = Fraction(1, 4) * sum(dn[mu][i] * dn[nu][i] for i in range(3))
                    cr = cross3(dn[mu], dn[nu])
                    om_val = -Fraction(1, 4) * sum(n[i] * cr[i] for i in range(3))
                    Q[mu][nu] = QC(g_val, om_val)

            # Verify direct eigenstate computation (unnormalized |psi1> = (d_x - i d_y, -(E + d_z)), norm^2 = 2 E (E + m))
            # and verify A^{12}_mu A^{21}_nu == +Q^{11}_{mu,nu} (NOT -Q^{11}!) purely over Q(i) without square roots!
            # Using projector P_1 = (I - n.sigma)/2, P_2 = (I + n.sigma)/2:
            #   sum_{a>1} A^{1a}_mu A^{a1}_nu = Tr[P_1 (d_mu P_1) P_2 (d_nu P_1)]?
            #   Wait: let's verify explicitly with exact rational |u1>, |u2> via rational normalization:
            #   Note <u1|d_mu u2><u2|d_nu u1> = <d_mu u1|u2><u2|d_nu u1> * (-1) =>
            #   A^{12}_mu A^{21}_nu = (-i <u1|d_mu u2>)(-i <u2|d_nu u1>) = - (-<d_mu u1|u2>)<u2|d_nu u1> = +<d_mu u1|P_2|d_nu u1>!
            #   Check directly with normalized basis via unnormalized vectors w1, w2 with |w1|^2 = |w2|^2 = N2 = 2 E (E + m):
            #   w1 = (v*ky + i*v*kx, -(E + m)), w2 = (E + m, v*ky - i*v*kx)
            #   dw1_x = (i*v, -v^2*kx/E), dw1_y = (v, -v^2*ky/E)
            #   dw2_x = (v^2*kx/E, -i*v), dw2_y = (v^2*ky/E, v)
            #   Because |w1|^2 = |w2|^2 = N2 and <w1|w2> = 0:
            #     <u1|d_mu u2> = <w1|dw2_mu>/N2  (derivative of 1/sqrt(N2) drops out since <w1|w2>=0!)
            #     <u2|d_nu u1> = <w2|dw1_nu>/N2  (same!)
            #   SO ZERO SQUARE ROOTS NEEDED!!
            N2 = 2 * E * (E + m)
            w1 = (QC(v * ky, v * kx), QC(-(E + m), 0))
            w2 = (QC(E + m, 0), QC(v * ky, -v * kx))
            # Check H w1 = -E w1, H w2 = +E w2, <w1|w2> = 0, |w1|^2 = |w2|^2 = N2
            H = ((QC(m, 0), QC(v * ky, v * kx)), (QC(v * ky, -v * kx), QC(-m, 0)))

            def matvec(M, vec):
                return (M[0][0] * vec[0] + M[0][1] * vec[1], M[1][0] * vec[0] + M[1][1] * vec[1])

            def vdot(a, b):
                return a[0].conj() * b[0] + a[1].conj() * b[1]

            check(matvec(H, w1) == (QC(-E) * w1[0], QC(-E) * w1[1]), "H w1 = -E w1")
            check(matvec(H, w2) == (QC(E) * w2[0], QC(E) * w2[1]), "H w2 = +E w2")
            check(vdot(w1, w2) == QC(0), "orthogonality")
            check(vdot(w1, w1) == QC(N2) and vdot(w2, w2) == QC(N2), "norm^2 = 2E(E+m)")

            dw1 = [
                (QC(0, v), QC(-v * v * kx / E, 0)),
                (QC(v, 0), QC(-v * v * ky / E, 0)),
            ]
            dw2 = [
                (QC(v * v * kx / E, 0), QC(0, -v)),
                (QC(v * v * ky / E, 0), QC(v, 0)),
            ]
            for mu in range(2):
                for nu in range(2):
                    A12_mu = QC(0, -1) * (vdot(w1, dw2[mu]) / QC(N2))
                    A21_nu = QC(0, -1) * (vdot(w2, dw1[nu]) / QC(N2))
                    check(A12_mu * A21_nu == Q[mu][nu], f"Eq.(11) exact +Q failed at mu={mu},nu={nu}")

            # Verify exact closed form of Q^{11} for H^TI:
            # Q_exact = (v^2 / (4 E^4)) * [[v^2 ky^2 + m^2, -v^2 kx ky - i m E], [-v^2 kx ky + i m E, v^2 kx^2 + m^2]]
            c = (v * v) / (4 * (E ** 4))
            Q_closed = [
                [QC(c * (v * v * ky * ky + m * m), 0), QC(-c * v * v * kx * ky, -c * m * E)],
                [QC(-c * v * v * kx * ky, c * m * E), QC(c * (v * v * kx * kx + m * m), 0)],
            ]
            for mu in range(2):
                for nu in range(2):
                    check(Q[mu][nu] == Q_closed[mu][nu], "closed form Q_TI mismatch")

            # Rank-1 identity: det(Q_exact) == 0 identically (det g == (Im Q12)^2)
            det_exact = Q[0][0] * Q[1][1] - Q[0][1] * Q[1][0]
            check(det_exact == QC(0), "exact 2-band det(Q) != 0")
            check(Q[0][0].re > 0 and Q[1][1].re > 0, "spectral positivity g_{mu,mu} > 0")

            # Compare with Paper Eq. (17): Re is 2x Exact, Im is -1x Exact, det != 0!
            Q_eq17 = [
                [QC(2 * Q[0][0].re, 0), QC(2 * Q[0][1].re, -Q[0][1].im)],
                [QC(2 * Q[1][0].re, -Q[1][0].im), QC(2 * Q[1][1].re, 0)],
            ]
            det_eq17 = Q_eq17[0][0] * Q_eq17[1][1] - Q_eq17[0][1] * Q_eq17[1][0]
            expected_det_eq17 = QC(Fraction(3, 16) * (v ** 4) * (m ** 2) / (E ** 6), 0)
            check(det_eq17 == expected_det_eq17 and det_eq17.re > 0, "Eq.(17) det mismatch")
            ti_checks += 1

    # 2. Exact C_3 Schur's Lemma on Sym^2(R^2) over Q(sqrt(3)):
    #    R = (1/2) * [[-1, -sqrt(3)], [sqrt(3), -1]]
    R = (
        (QSqrt3(Fraction(-1, 2), 0), QSqrt3(0, Fraction(-1, 2))),
        (QSqrt3(0, Fraction(1, 2)), QSqrt3(Fraction(-1, 2), 0)),
    )

    def matmul2(A, B):
        return (
            (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
        )

    RT = ((R[0][0], R[1][0]), (R[0][1], R[1][1]))
    I2 = ((QSqrt3(1), QSqrt3(0)), (QSqrt3(0), QSqrt3(1)))
    check(matmul2(RT, R) == I2, "R in SO(2)")
    check(matmul2(matmul2(R, R), R) == I2, "R^3 = I")
    # Check basis of Sym^2(R^2): E0 = I2 (invariant), E1 = diag(1,-1), E2 = [[0,1],[1,0]]
    # Verify exact action of R^T S R - S on S = a*I + u*E1 + b*E2:
    # For any (a, u, b) in {-2..2}^3, R^T S R == S iff u == 0 and b == 0!
    c3_checks = 0
    for a in range(-2, 3):
        for u in range(-2, 3):
            for b in range(-2, 3):
                S = ((QSqrt3(a + u), QSqrt3(b)), (QSqrt3(b), QSqrt3(a - u)))
                rot_S = matmul2(matmul2(RT, S), R)
                inv = (rot_S == S)
                check(inv == (u == 0 and b == 0), f"C_3 Schur failed at a={a},u={u},b={b}")
                c3_checks += 1

    # 3. Exact Two-Band Sublattice-Embedding Gauge-Shift Identity, TRS Evenness, & C_3 Orbit Cancellation:
    #    For any unit vector n in S^2(Q), tangent derivatives dn_1, dn_2 perp n, and shift tau = (t1, t2):
    #    dn'_mu = dn_mu + tau_mu * (e_z x n)
    #    Verify g'_{mu,nu} - g_{mu,nu} == (1/4)[tau_mu V_nu + tau_nu V_mu] + (1/4) tau_mu tau_nu (1 - n_z^2),
    #    where V_mu = (e_z x n) . dn_mu = n_x dn_{mu,y} - n_y dn_{mu,x}.
    #    Key parity result: under TRS k -> -k (n(-k) = (n_x, -n_y, n_z), dn(-k) = (-dn_x, +dn_y, -dn_z)),
    #    V_mu is EVEN (V(-k) = +V(k)), so TRS alone does NOT kill <V>!
    #    Instead, C_3 rotational symmetry (I + R + R^2 = 0 over Q(sqrt(3))) forces the BZ average <V> = 0,
    #    leaving <g'_{mu,nu}> = <g_{mu,nu}>_phys + (1/4) tau_mu tau_nu <1 - n_z^2> strictly minimized at tau = 0!
    R2 = matmul2(R, R)
    # Verify I + R + R^2 == 0 over Q(sqrt(3)) (forces C_3-covariant vector integral <V> == 0!)
    for r_i in range(2):
        for c_j in range(2):
            check(I2[r_i][c_j] + R[r_i][c_j] + R2[r_i][c_j] == QSqrt3(0), "I + R + R^2 != 0")

    gauge_checks = 0
    for vkx, vky, m_int, E_int in quads[:5]:
        n = (Fraction(vkx, E_int), Fraction(vky, E_int), Fraction(m_int, E_int))
        t_raw = [(Fraction(1), Fraction(-2), Fraction(3)), (Fraction(-5), Fraction(1), Fraction(2))]
        dn = []
        for tr in t_raw:
            dot = sum(n[i] * tr[i] for i in range(3))
            dn.append(tuple(tr[i] - n[i] * dot for i in range(3)))
        ez_x_n = (-n[1], n[0], Fraction(0))
        # TRS partner at -k: n_neg = (nx, -ny, nz), dn_neg = (-dn_x, +dn_y, -dn_z)
        n_neg = (n[0], -n[1], n[2])
        dn_neg = [(-v[0], v[1], -v[2]) for v in dn]
        ez_x_n_neg = (-n_neg[1], n_neg[0], Fraction(0))
        # Vector V = (V_1, V_2)
        V_vec = [sum(ez_x_n[i] * dn[mu][i] for i in range(3)) for mu in range(2)]
        V_neg = [sum(ez_x_n_neg[i] * dn_neg[mu][i] for i in range(3)) for mu in range(2)]
        # Verify TRS makes V EVEN (V_neg == +V_vec)
        check(V_neg == V_vec, "TRS parity of V must be EVEN (+1)")
        # Verify C_3 orbit sum V + R*V + R^2*V == 0 over Q(sqrt(3))
        Vq = (QSqrt3(V_vec[0]), QSqrt3(V_vec[1]))
        RV = (R[0][0] * Vq[0] + R[0][1] * Vq[1], R[1][0] * Vq[0] + R[1][1] * Vq[1])
        R2V = (R2[0][0] * Vq[0] + R2[0][1] * Vq[1], R2[1][0] * Vq[0] + R2[1][1] * Vq[1])
        check(Vq[0] + RV[0] + R2V[0] == QSqrt3(0) and Vq[1] + RV[1] + R2V[1] == QSqrt3(0),
              "C_3 orbit sum of V must vanish")
        for tau in [(Fraction(0), Fraction(-1)), (Fraction(1, 2), Fraction(-3, 4)), (Fraction(2), Fraction(1))]:
            dn_p = [tuple(dn[mu][i] + tau[mu] * ez_x_n[i] for i in range(3)) for mu in range(2)]
            for mu in range(2):
                for nu in range(2):
                    g_orig = Fraction(1, 4) * sum(dn[mu][i] * dn[nu][i] for i in range(3))
                    g_new = Fraction(1, 4) * sum(dn_p[mu][i] * dn_p[nu][i] for i in range(3))
                    lin = Fraction(1, 4) * (tau[mu] * V_vec[nu] + tau[nu] * V_vec[mu])
                    quad = Fraction(1, 4) * tau[mu] * tau[nu] * (1 - n[2] * n[2])
                    check(g_new - g_orig == lin + quad, "gauge shift identity failed")
                    gauge_checks += 1

    # 4. Exact Eq. (26) counterexample vs Schur-complement covariance P X (1-P) X P:
    #    Let P = diag(1, 0) in C^2, X = [[a, b], [b, c]] Hermitian.
    #    Then P X P X P = diag(a^2, 0), whereas P X (1-P) X P = diag(b^2, 0) = P(X^2 - (PXP)^2)P!
    a_x, b_x, c_x = Fraction(3), Fraction(2), Fraction(5)
    pxpxp_11 = a_x * a_x
    pxqxp_11 = b_x * b_x
    px2p_11 = a_x * a_x + b_x * b_x
    check(px2p_11 - pxpxp_11 == pxqxp_11 and pxpxp_11 != pxqxp_11, "Eq.(26) covariance separation")

    return {
        "ti_pythagorean_checks": ti_checks,
        "c3_schur_checks": c3_checks,
        "gauge_shift_and_trs_checks": gauge_checks,
        "eq26_pxpxp_vs_cov": (int(pxpxp_11), int(pxqxp_11)),
    }


# =============================================================================
# V3: Teloscope (Richman-Elowitz 2026, bioRxiv 2026.12.30.777590v1)
# =============================================================================

def verify_v3_teloscope():
    # 1. Eisenstein Z[omega] hexagonal lattice theorem:
    #    Units zeta^0..zeta^5 in basis (1, zeta) where zeta = e^{i pi/3}, N(a + b*zeta) = a^2 + a*b + b^2
    units_e = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))

    # Universal mod-3 obstruction: a^2 + a*b + b^2 != 2 (mod 3) for ALL (a, b) in (Z/3Z)^2
    mod3_vals = set((a * a + a * b + b * b) % 3 for a in range(3) for b in range(3))
    check(mod3_vals == {0, 1}, f"unexpected Eisenstein norms mod 3: {mod3_vals}")

    def is_contiguous_c6(bits):
        s = sum(bits)
        if s in (0, 1, 5, 6):
            return True
        return sum(1 for k in range(6) if bits[k] == 0 and bits[(k + 1) % 6] == 1) == 1

    def canon_dn(bits):
        n = len(bits)
        forms = []
        for r in range(n):
            rot = bits[r:] + bits[:r]
            forms.append(rot)
            forms.append(tuple(reversed(rot)))
        return min(forms)

    e_orbits = {}
    edge_g2, link_g2 = set(), set()
    edge_count, link_count = 0, 0
    for mask in range(64):
        bits = tuple((mask >> k) & 1 for k in range(6))
        a = sum(units_e[k][0] for k in range(6) if bits[k])
        b = sum(units_e[k][1] for k in range(6) if bits[k])
        L = sum(bits)
        G2 = a * a + a * b + b * b
        check(G2 % 3 != 2, "Eisenstein norm congruent to 2 mod 3!")
        contig = is_contiguous_c6(bits)
        if 2 <= L <= 4:
            if contig:
                edge_g2.add(G2)
                edge_count += 1
            else:
                link_g2.add(G2)
                link_count += 1
        orb = canon_dn(bits)
        if orb in e_orbits:
            check(e_orbits[orb] == (L, G2), "orbit invariant mismatch")
        else:
            e_orbits[orb] = (L, G2)

    check(len(e_orbits) == 13, f"expected 13 D_6 orbits, got {len(e_orbits)}")
    check(len(set(e_orbits.values())) == 13, "Z[omega] (L, G^2) not injective on all 13 D_6 orbits")
    check(link_g2 == {0, 1} and edge_g2 == {3, 4}, f"gap mismatch: link={link_g2}, edge={edge_g2}")
    check(link_count == 32 and edge_count == 18, f"counts: link={link_count}, edge={edge_count}")

    # 2. Universal hypercubic Z^d theorem for d = 1, 2, 3, 4:
    #    Every subset S of {+-e_1, ..., +-e_d} with c antipodal pairs has G(S)^2 = L - 2c,
    #    and (L, G^2) is 100% injective on all (d+1)(d+2)/2 B_d-orbits!
    zd_orbit_counts = {}
    for d in (1, 2, 3, 4):
        seen_orbs = {}
        for mask in range(1 << (2 * d)):
            # Pair k has +e_k at bit 2k and -e_k at bit 2k+1
            L = 0
            c_pairs = 0
            g2 = 0
            for k in range(d):
                bp = (mask >> (2 * k)) & 1
                bm = (mask >> (2 * k + 1)) & 1
                L += bp + bm
                if bp == 1 and bm == 1:
                    c_pairs += 1
                diff = bp - bm
                g2 += diff * diff
            check(g2 == L - 2 * c_pairs, f"Z^{d} G^2 != L - 2c")
            # Under B_d (signed permutations of axes), orbit is uniquely determined by
            # (# of axes with both +-, # of axes with 1 sign, # of axes with 0) = (c_pairs, L - 2*c_pairs, d - L + c_pairs)
            orb_sig = (c_pairs, L - 2 * c_pairs, d - L + c_pairs)
            if orb_sig in seen_orbs:
                check(seen_orbs[orb_sig] == (L, g2), "B_d invariant mismatch")
            else:
                seen_orbs[orb_sig] = (L, g2)
        expected_orbs = (d + 1) * (d + 2) // 2
        check(len(seen_orbs) == expected_orbs, f"Z^{d} orbit count")
        check(len(set(seen_orbs.values())) == expected_orbs, f"Z^{d} (L, G^2) not injective")
        zd_orbit_counts[f"Z^{d}"] = expected_orbs

    # 3. Sharpness boundaries: C_8 exact Z[sqrt(2)] collisions & 3D FCC exact collisions
    c8_exact = (
        ((2, 0), (0, 0)),
        ((0, 1), (0, 1)),
        ((0, 0), (2, 0)),
        ((0, -1), (0, 1)),
        ((-2, 0), (0, 0)),
        ((0, -1), (0, -1)),
        ((0, 0), (-2, 0)),
        ((0, 1), (0, -1)),
    )

    def sq_zsqrt2(p):
        return (p[0] * p[0] + 2 * p[1] * p[1], 2 * p[0] * p[1])

    c8_orbs = {}
    for mask in range(256):
        bits = tuple((mask >> k) & 1 for k in range(8))
        sx = (sum(c8_exact[k][0][0] for k in range(8) if bits[k]),
              sum(c8_exact[k][0][1] for k in range(8) if bits[k]))
        sy = (sum(c8_exact[k][1][0] for k in range(8) if bits[k]),
              sum(c8_exact[k][1][1] for k in range(8) if bits[k]))
        sx2, sy2 = sq_zsqrt2(sx), sq_zsqrt2(sy)
        g2_4 = (sx2[0] + sy2[0], sx2[1] + sy2[1])
        c8_orbs[canon_dn(bits)] = (sum(bits), g2_4)
    c8_buckets = {}
    for orb, val in c8_orbs.items():
        c8_buckets.setdefault(val, []).append(orb)
    c8_collisions = [k for k, v in c8_buckets.items() if len(v) > 1]
    check(len(c8_orbs) == 30 and len(c8_collisions) == 4, f"C_8 expected 30 orbits / 4 collisions")

    # 3D FCC minimal collision at L=3, 2*G^2 = 2
    fcc_a = ((0, -1, -1), (0, -1, 1), (0, 1, -1))
    fcc_b = ((0, -1, 1), (0, 1, -1), (-1, 0, -1))
    # Verify all have squared length 2, same sum norm^2 = 2, yet distinct pairwise dot-product multisets!
    for grp in (fcc_a, fcc_b):
        for v in grp:
            check(sum(c * c for c in v) == 2, "FCC vector norm^2 != 2")
        s = tuple(sum(v[i] for v in grp) for i in range(3))
        check(sum(c * c for c in s) == 2, "FCC collision sum norm^2 != 2")
    dots_a = sorted(sum(fcc_a[i][k] * fcc_a[j][k] for k in range(3)) for i in range(3) for j in range(i + 1, 3))
    dots_b = sorted(sum(fcc_b[i][k] * fcc_b[j][k] for k in range(3)) for i in range(3) for j in range(i + 1, 3))
    check(dots_a == [-2, 0, 0] and dots_b == [-2, -1, 1] and dots_a != dots_b,
          f"FCC non-isomorphic check failed: {dots_a} vs {dots_b}")

    # 4. Protuberance slab impedance match & rational monotonicity check
    D_A, k_A = Fraction(2, 100), Fraction(2, 10)
    D_D, k_D = Fraction(2, 10), Fraction(2, 100)
    check(D_A * k_A == D_D * k_D == Fraction(1, 250), "Protuberance impedance equality")
    check((D_D / k_D) / (D_A / k_A) == 100, "Protuberance length-scale ratio^2 == 100")

    # 5. Ratiometric 2-type control asymmetric mutant-invasion check (Methods p. 24)
    #    d = (s_other - s_own) / (s_other + s_own),
    #    p_div = min(1, 3/2 * max(d - 3/200, 0)), p_die = 1/4 * max(-d - 3/200, 0)
    thresh = Fraction(3, 200)
    for qA in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4)):
        # Steady state: qA * N_A = N_B => f_A = 1 / (1 + qA)
        N_A = Fraction(12)
        N_B = qA * N_A
        f_A = N_A / (N_A + N_B)
        check(f_A == Fraction(1) / (1 + qA), "steady ratio formula")
        s_own, s_other = qA * N_A, N_B
        d_wt = (s_other - s_own) / (s_other + s_own)
        check(d_wt == 0, "wildtype net drift == 0 at equilibrium")
        # Other-signal knockout (s_other -> 0): d = -1 => dies unconditionally
        d_ko_other = (Fraction(0) - s_own) / (Fraction(0) + s_own)
        check(d_ko_other == -1 and -d_ko_other - thresh == Fraction(197, 200) > 0, "other-KO dies")
        # Own-signal knockout (s_own -> 0): d = +1 => proliferates unconditionally (runaway!)
        d_ko_own = (s_other - Fraction(0)) / (s_other + Fraction(0))
        check(d_ko_own == 1 and d_ko_own - thresh == Fraction(197, 200) > 0, "own-KO runaway")

    # 6. so2.py Gram-Plucker syzygies & so2_velocity.py exact radial-disk Jacobian (d=1, 2)
    vecs = [(Fraction(3), Fraction(4)), (Fraction(-5), Fraction(12)), (Fraction(8), Fraction(15)), (Fraction(7), Fraction(-24))]
    for i in range(4):
        for j in range(i + 1, 4):
            dot = vecs[i][0] * vecs[j][0] + vecs[i][1] * vecs[j][1]
            cr = vecs[i][0] * vecs[j][1] - vecs[i][1] * vecs[j][0]
            ni2 = vecs[i][0] ** 2 + vecs[i][1] ** 2
            nj2 = vecs[j][0] ** 2 + vecs[j][1] ** 2
            check(dot * dot + cr * cr == ni2 * nj2, "Cauchy-Binet syzygy")
    # Plucker 3-term determinant syzygy on 4 vectors in R^2
    def det2(a, b):
        return a[0] * b[1] - a[1] * b[0]
    plucker = (
        det2(vecs[0], vecs[1]) * det2(vecs[2], vecs[3])
        - det2(vecs[0], vecs[2]) * det2(vecs[1], vecs[3])
        + det2(vecs[0], vecs[3]) * det2(vecs[1], vecs[2])
    )
    check(plucker == 0, "Plucker 3-term syzygy failed")

    # Exact 2D Jacobian of f(u) = u / (1 + |u|/c) at Pythagorean u = (3, 4), |u| = 5, c = 2:
    # df_i/du_j = delta_ij / (1 + r/c) - (u_i u_j) / (c * r * (1 + r/c)^2)
    for ux, uy, r, cap in [(3, 4, 5, 2), (5, 12, 13, 7), (8, 15, 17, 3)]:
        ux, uy, r, cap = Fraction(ux), Fraction(uy), Fraction(r), Fraction(cap)
        denom = 1 + r / cap
        J00 = 1 / denom - (ux * ux) / (cap * r * denom * denom)
        J01 = -(ux * uy) / (cap * r * denom * denom)
        J11 = 1 / denom - (uy * uy) / (cap * r * denom * denom)
        detJ = J00 * J11 - J01 * J01
        v_norm = r / denom
        expected_det = (1 - v_norm / cap) ** 3  # rank=2 => rank + 1 = 3!
        check(detJ == expected_det, f"so2_velocity 2D Jacobian mismatch: {detJ} vs {expected_det}")

    return {
        "eisenstein_mod3_norms": sorted(mod3_vals),
        "eisenstein_d6_orbits": len(e_orbits),
        "eisenstein_link_g2": sorted(link_g2),
        "eisenstein_edge_g2": sorted(edge_g2),
        "eisenstein_counts": {"link": link_count, "edge": edge_count},
        "hypercubic_orbits": zd_orbit_counts,
        "c8_orbits_and_collisions": (len(c8_orbs), len(c8_collisions)),
        "fcc_L3_dot_multisets": (dots_a, dots_b),
    }


def main():
    payload = {
        "V1_mori_2612_49181": verify_v1_mori_2612_49181(),
        "V2_neupert_1303_4643": verify_v2_neupert_1303_4643(),
        "V3_teloscope_777590": verify_v3_teloscope(),
    }
    blob = json.dumps(payload, sort_keys=True, indent=2)
    digest = hashlib.sha256(blob.encode("utf-8")).hexdigest()
    print(blob)
    print(f"PAYLOAD_SHA256={digest}")


if __name__ == "__main__":
    main()
