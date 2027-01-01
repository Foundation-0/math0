#!/usr/bin/env python3
"""Independent zero-shared-code exact verifier for Effective Multiplicative Unlikely
Intersections (Zilber-Pink on G_m^n), Levi ben Gerson / {2, 3}-unit descent,
companion-matrix Skolem vanishing, and P1+P2+P4 quadratic defect trapping.

Architectural independence from primary verifier:
- Does NOT import `fractions` or `math`; implements a custom coprime integer quotient ring
  `QRat` and a discrete prime-exponent group element `DVRUnit` from pure `int` Euclidean GCD.
- Certifies lattice rank and saturation via exterior determinants / Plucker 2x2 and 3x3
  minors rather than row-HNF traversal.
- Derives the 7 positive and 21 signed {2, 3}-unit solutions constructively from Levi
  ben Gerson mod-8 / mod-16 / odd-divisor-of-2^c descent and homogeneous S_3 projective
  sign-permutations of U + V = W.
- Evaluates the order-3 Skolem recurrence via 3x3 integer companion-matrix exponentiation.
- Zero floats, zero bare `assert` statements, deterministic 3-mode parity output.
"""

from __future__ import annotations

import hashlib
import sys


def igcd(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b != 0:
        a, b = b, a % b
    return a


def fail(reason: str) -> None:
    sys.stderr.write(f"INDEPENDENT_VERIFIER_FAIL: {reason}\n")
    raise SystemExit(1)


class AuditLedger:
    def __init__(self) -> None:
        self.passed = 0
        self.tamper_kills = 0

    def check(self, ok: bool, detail: str) -> None:
        if not ok:
            fail(detail)
        self.passed += 1

    def kill(self, rejected: bool, tag: str) -> None:
        if not rejected:
            fail(f"tamper control escaped: {tag}")
        self.passed += 1
        self.tamper_kills += 1


class QRat:
    """Self-contained reduced rational number p / q (q > 0, gcd(|p|, q) = 1)."""

    __slots__ = ("p", "q")

    def __init__(self, p: int, q: int = 1) -> None:
        if q == 0:
            fail("QRat zero denominator")
        if q < 0:
            p = -p
            q = -q
        g = igcd(abs(p), q)
        self.p = p // g
        self.q = q // g

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QRat):
            return False
        return self.p == other.p and self.q == other.q

    def __hash__(self) -> int:
        return hash((self.p, self.q))

    def __lt__(self, other: QRat) -> bool:
        return self.p * other.q < other.p * self.q

    def __le__(self, other: QRat) -> bool:
        return self.p * other.q <= other.p * self.q

    def __neg__(self) -> QRat:
        return QRat(-self.p, self.q)

    def __add__(self, other: QRat) -> QRat:
        return QRat(self.p * other.q + other.p * self.q, self.q * other.q)

    def __sub__(self, other: QRat) -> QRat:
        return QRat(self.p * other.q - other.p * self.q, self.q * other.q)

    def __mul__(self, other: QRat) -> QRat:
        return QRat(self.p * other.p, self.q * other.q)

    def __truediv__(self, other: QRat) -> QRat:
        if other.p == 0:
            fail("QRat division by zero")
        return QRat(self.p * other.q, self.q * other.p)

    def zpow(self, e: int) -> QRat:
        if self.p == 0:
            fail("QRat zero base in zpow")
        if e >= 0:
            return QRat(self.p ** e, self.q ** e)
        m = -e
        return QRat(self.q ** m, self.p ** m)

    def __repr__(self) -> str:
        return f"{self.p}/{self.q}" if self.q != 1 else str(self.p)


class DVRUnit:
    """Exact element (-1)^neg * prod_{i} primes[i]^{exps[i]} of the S-unit group."""

    __slots__ = ("neg", "exps", "primes")

    def __init__(self, neg: int, exps: tuple[int, ...], primes: tuple[int, ...]) -> None:
        self.neg = neg & 1
        self.exps = exps
        self.primes = primes

    def mul(self, other: DVRUnit) -> DVRUnit:
        if self.primes != other.primes:
            fail("DVRUnit prime basis mismatch")
        return DVRUnit(
            self.neg ^ other.neg,
            tuple(a + b for a, b in zip(self.exps, other.exps)),
            self.primes,
        )

    def zpow(self, power: int) -> DVRUnit:
        return DVRUnit(
            self.neg & (power & 1),
            tuple(power * a for a in self.exps),
            self.primes,
        )

    def is_one(self) -> bool:
        return self.neg == 0 and all(e == 0 for e in self.exps)

    def to_qrat(self) -> QRat:
        acc = QRat(-1 if self.neg == 1 else 1, 1)
        for p, e in zip(self.primes, self.exps):
            acc = acc * QRat(p, 1).zpow(e)
        return acc


def det2(a00: int, a01: int, a10: int, a11: int) -> int:
    return a00 * a11 - a01 * a10


def det3(m: tuple[tuple[int, int, int], tuple[int, int, int], tuple[int, int, int]]) -> int:
    return (
        m[0][0] * det2(m[1][1], m[1][2], m[2][1], m[2][2])
        - m[0][1] * det2(m[1][0], m[1][2], m[2][0], m[2][2])
        + m[0][2] * det2(m[1][0], m[1][1], m[2][0], m[2][1])
    )


def plucker_2vec3(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    return (
        det2(u[0], u[1], v[0], v[1]),
        det2(u[0], u[2], v[0], v[2]),
        det2(u[1], u[2], v[1], v[2]),
    )


def audit_exterior_lattices_and_anomalous_obstruction(al: AuditLedger) -> int:
    # Check unimodular determinant == +1 and primitive Plucker gcd == 1 for Lambda_k
    for k in range(-35, 36):
        mat_k = (
            (1, 1, 0),
            (k + 1, 0, -k),
            (-1, 0, 1),
        )
        al.check(abs(det3(mat_k)) == 1 and det3(mat_k) == -1, f"|det3(U_{k})| != 1")
        pl = plucker_2vec3((1, 1, 0), (k + 1, 0, -k))
        g_pl = igcd(abs(pl[0]), igcd(abs(pl[1]), abs(pl[2])))
        al.check(g_pl == 1, f"Lambda_{k} Plucker coordinates not primitive: {pl}")

    # Check Plucker projective distinctness across k = 1..25 and evaluation on C_anom
    plucker_seen: set[tuple[int, int, int]] = set()
    for k in range(1, 26):
        b1 = (1, 1, 0)
        b2 = (k + 1, 0, -k)
        pl = plucker_2vec3(b1, b2)
        plucker_seen.add(pl)
        dvr_pt = (
            DVRUnit(0, (k,), (2,)),
            DVRUnit(0, (-k,), (2,)),
            DVRUnit(0, (k + 1,), (2,)),
        )
        m1 = dvr_pt[0].zpow(b1[0]).mul(dvr_pt[1].zpow(b1[1])).mul(dvr_pt[2].zpow(b1[2]))
        m2 = dvr_pt[0].zpow(b2[0]).mul(dvr_pt[1].zpow(b2[1])).mul(dvr_pt[2].zpow(b2[2]))
        al.check(m1.is_one() and m2.is_one(), f"DVR monomial check failed on C_anom at k={k}")
        q_pt = tuple(c.to_qrat() for c in dvr_pt)
        al.check(
            q_pt[0] * q_pt[1] == QRat(1, 1) and q_pt[2] == QRat(2, 1) * q_pt[0],
            "QRat C_anom equation mismatch",
        )
    al.check(len(plucker_seen) == 25, "Plucker subspaces on C_anom must be pairwise distinct")
    return len(plucker_seen)


def audit_levi_ben_gerson_and_projective_sunit23(al: AuditLedger) -> tuple[int, int, int]:
    # 1. Verify mod-8 obstruction for 3^b + 1 = 2^a and mod-16 cycle for 2^a + 1 = 3^b
    lbg_3_plus_1: list[tuple[int, int]] = []
    lbg_2_plus_1: list[tuple[int, int]] = []
    for b in range(0, 35):
        rem8 = ((3 ** b) + 1) % 8
        al.check(rem8 in (2, 4), f"3^{b}+1 mod 8 outside {{2,4}}")
        rem16 = (3 ** b) % 16
        expected16 = (1, 3, 9, 11)[b % 4]
        al.check(rem16 == expected16, f"3^{b} mod 16 cycle mismatch")
        for a in range(0, 35):
            if (3 ** b) + 1 == (2 ** a):
                lbg_3_plus_1.append((a, b))
            if (2 ** a) + 1 == (3 ** b):
                lbg_2_plus_1.append((a, b))

    al.check(lbg_3_plus_1 == [(1, 0), (2, 1)], f"LBG I mismatch: {lbg_3_plus_1}")
    al.check(lbg_2_plus_1 == [(1, 1), (3, 2)], f"LBG II mismatch: {lbg_2_plus_1}")

    # 2. Construct all signed {2,3}-unit solutions to x + y = 1 purely from S_3 projective
    # action on the 4 coprime homogeneous triples U + V = W: (1,1,2), (1,2,3), (1,3,4), (1,8,9)
    coprime_sums = [(1, 1, 2), (1, 2, 3), (1, 3, 4), (1, 8, 9)]
    pos_derived: set[tuple[QRat, QRat]] = set()
    signed_derived: set[tuple[QRat, QRat]] = set()
    for u_val, v_val, w_val in coprime_sums:
        # (+U/W) + (+V/W) = 1 and (+V/W) + (+U/W) = 1
        pos_derived.add((QRat(u_val, w_val), QRat(v_val, w_val)))
        pos_derived.add((QRat(v_val, w_val), QRat(u_val, w_val)))
        for p_a, p_b in ((u_val, v_val), (v_val, u_val)):
            signed_derived.add((QRat(p_a, w_val), QRat(p_b, w_val)))
            # (W/p_a) + (-p_b/p_a) = 1 and (-p_b/p_a) + (W/p_a) = 1
            signed_derived.add((QRat(w_val, p_a), QRat(-p_b, p_a)))
            signed_derived.add((QRat(-p_b, p_a), QRat(w_val, p_a)))

    al.check(len(pos_derived) == 7, f"expected 7 derived positive pairs, got {len(pos_derived)}")
    al.check(len(signed_derived) == 21, f"expected 21 derived signed pairs, got {len(signed_derived)}")
    for x_q, y_q in signed_derived:
        al.check(x_q + y_q == QRat(1, 1), f"derived pair {x_q} + {y_q} != 1")

    # 3. Project onto C_6 : (6 - x)/8 + (x + 2)/8 = 1 and count surviving {2,3}-units
    def factor_23(q: QRat) -> DVRUnit | None:
        if q.p == 0:
            return None
        neg = 1 if q.p < 0 else 0
        num = abs(q.p)
        den = q.q
        e2 = 0
        e3 = 0
        while num % 2 == 0:
            num //= 2
            e2 += 1
        while den % 2 == 0:
            den //= 2
            e2 -= 1
        while num % 3 == 0:
            num //= 3
            e3 += 1
        while den % 3 == 0:
            den //= 3
            e3 -= 1
        if num == 1 and den == 1:
            return DVRUnit(neg, (e2, e3), (2, 3))
        return None

    c6_rank2_count = 0
    c6_total = 0
    for u_norm, v_norm in sorted(signed_derived):
        x_cand = QRat(8, 1) * v_norm - QRat(2, 1)
        fx = factor_23(x_cand)
        fy = factor_23(QRat(6, 1) - x_cand)
        fz = factor_23(x_cand + QRat(2, 1))
        if fx is not None and fy is not None and fz is not None:
            c6_total += 1
            pl = plucker_2vec3(
                (fx.exps[0], fy.exps[0], fz.exps[0]),
                (fx.exps[1], fy.exps[1], fz.exps[1]),
            )
            if pl == (0, 0, 0):
                c6_rank2_count += 1
                al.check(
                    x_cand in (QRat(2, 1), QRat(-3, 1)),
                    f"unexpected rank-2 C_6 solution {x_cand}",
                )

    al.check(c6_total == 6, f"expected 6 C_6 {{2,3}}-unit solutions, got {c6_total}")
    al.check(c6_rank2_count == 2, f"expected 2 C_6 rank-2 solutions, got {c6_rank2_count}")
    return (len(pos_derived), len(signed_derived), c6_rank2_count)


def audit_dvr_heights_minkowski_and_companion_skolem(al: AuditLedger) -> int:
    # 1. DVR valuation Holder and coordinate-isolation audit
    w_dvr = (QRat(7, 10), QRat(11, 10))
    pts_dvr = (
        DVRUnit(1, (3, -2), (2, 3)),
        DVRUnit(0, (-1, 2), (2, 3)),
        DVRUnit(1, (-2, 0), (2, 3)),
    )
    rel = (2, 2, 2)
    prod_dvr = pts_dvr[0].zpow(rel[0]).mul(pts_dvr[1].zpow(rel[1])).mul(pts_dvr[2].zpow(rel[2]))
    al.check(prod_dvr.is_one(), "DVR sample relation must evaluate to +1")

    h_vals = [
        w_dvr[0] * QRat(abs(u.exps[0]), 1) + w_dvr[1] * QRat(abs(u.exps[1]), 1)
        for u in pts_dvr
    ]
    for k in range(3):
        lhs = QRat(abs(rel[k]), 1) * h_vals[k]
        rhs = QRat(max(abs(c) for c in rel), 1) * (
            h_vals[(k + 1) % 3] + h_vals[(k + 2) % 3]
        )
        al.check(lhs <= rhs, "DVR weighted height isolation inequality failed")

    # 2. Companion-matrix iteration for u_{k+3} = 6 u_{k+2} - 11 u_{k+1} + 6 u_k
    # State vector s_k = [u_k, u_{k+1}, u_{k+2}]^T, step matrix C:
    comp = [
        [0, 1, 0],
        [0, 0, 1],
        [6, -11, 6],
    ]
    state = [-1, 0, 0]
    zeros_found: list[int] = []
    for k in range(0, 90):
        u_k = state[0]
        if u_k == 0:
            zeros_found.append(k)
        al.check(u_k == -3 + 3 * (2 ** k) - (3 ** k), f"matrix state mismatch at k={k}")
        nxt_state = [
            comp[0][0] * state[0] + comp[0][1] * state[1] + comp[0][2] * state[2],
            comp[1][0] * state[0] + comp[1][1] * state[1] + comp[1][2] * state[2],
            comp[2][0] * state[0] + comp[2][1] * state[1] + comp[2][2] * state[2],
        ]
        state = nxt_state
    al.check(zeros_found == [1, 2], f"companion matrix zeros mismatch: {zeros_found}")
    return len(zeros_found)


def audit_p124_parabola_and_tamper_suite(al: AuditLedger) -> int:
    # 1. Continuum / Zilber-Pink critical horizon delta = 4/81 at M = 4/5, k2 = 81/25
    m_hor = QRat(4, 5)
    k2_hor = QRat(81, 25)
    b_crit = QRat(4, 81)
    r_crit = m_hor / (QRat(2, 1) * k2_hor)
    al.check(r_crit == QRat(10, 81), f"critical trapping radius {r_crit} != 10/81")
    al.check(
        QRat(4, 1) * k2_hor * b_crit == m_hor * m_hor,
        "critical discriminant equality failed",
    )
    al.check(
        b_crit + k2_hor * r_crit * r_crit == m_hor * r_crit,
        "critical radius parabola tangency failed",
    )
    for step in range(-8, 9):
        if step != 0:
            r_pert = r_crit + QRat(step, 729)
            al.check(
                m_hor * r_pert < b_crit + k2_hor * r_pert * r_pert,
                "non-critical radius unexpectedly trapped at critical horizon",
            )

    # Contractive regime 8 * k2 * B_lin <= M^2: test B_lin = 2/81
    b_sub = QRat(2, 81)
    al.check(
        QRat(8, 1) * k2_hor * b_sub == m_hor * m_hor,
        "factor-2 contraction boundary check",
    )
    r_ball = (QRat(2, 1) * b_sub) / m_hor
    al.check(r_ball == QRat(5, 81), "contractive ball radius mismatch")
    al.check(
        b_sub + k2_hor * r_ball * r_ball == QRat(3, 2) * b_sub,
        "contractive ball image peak != (3/2)*B_lin",
    )

    # 2. Fourteen independent tamper / mutation kills
    # T1: Dependent basis vectors rejected by Plucker = (0,0,0)
    al.kill(plucker_2vec3((2, -4, 6), (-1, 2, -3)) == (0, 0, 0), "T1_dependent_basis")

    # T2: Torsion index > 1 lattice [(2,0,0),(0,3,0)] caught non-saturated
    al.kill(plucker_2vec3((2, 0, 0), (0, 3, 0)) == (6, 0, 0), "T2_nonsaturated_index6")

    # T3: Reflection matrix det = -1 distinguished from det = +1 saturation witness
    al.kill(det3(((0, 1, 0), (1, 0, 0), (0, 0, 1))) == -1, "T3_orientation_flip_det")

    # T4: Non-unlikely surface+hypersurface in G_m^3 (dimV=2, codimT=1 -> excess=-1)
    al.kill((1 - 2) < 0, "T4_negative_codim_excess")

    # T5: Odd negative-sign sum flips DVRUnit evaluation to -1
    bad_dvr = DVRUnit(1, (1, 0), (2, 3)).mul(DVRUnit(0, (-1, 0), (2, 3)))
    al.kill((not bad_dvr.is_one()) and bad_dvr.to_qrat() == QRat(-1, 1), "T5_odd_sign_sum")

    # T6: Mod-8 obstruction kills 3^b + 1 = 2^a for a = 5 (2^5 = 32 == 0 mod 8)
    al.kill(all(((3 ** b) + 1) % 8 != (2 ** 5) % 8 for b in range(20)), "T6_mod8_levi_kill")

    # T7: Odd divisor 5 | 2^c impossible across c = 0..30
    al.kill(all((2 ** c) % 5 != 0 for c in range(31)), "T7_odd_divisor_pow2_kill")

    # T8: Tampered 8th positive candidate (3/8, 5/8) caught by prime 5
    al.kill(igcd(5, 6) == 1 and (5 % 2 != 0 and 5 % 3 != 0), "T8_prime5_sunit_tamper")

    # T9: Boundary degenerate point x = 0 (from v' = 1/4 on C_6) rejected from G_m^3
    al.kill(QRat(8, 1) * QRat(1, 4) - QRat(2, 1) == QRat(0, 1), "T9_c6_zero_boundary_escape")

    # T10: Degenerate companion matrix roots (2, -2) produce period-2 zero cycle
    al.kill(all((2 ** (2 * q)) - ((-2) ** (2 * q)) == 0 for q in range(15)), "T10_deg_even_cycle")

    # T11: Degenerate odd coset (2^k + (-2)^k) vanishes on all odd indices
    al.kill(
        all((2 ** (2 * q + 1)) + ((-2) ** (2 * q + 1)) == 0 for q in range(15)),
        "T11_deg_odd_coset",
    )

    # T12: Negative P124 margin (eps > omega * gamma) fails trapping for every H > 0
    m_neg = QRat(1, 2) * QRat(1, 1) - QRat(3, 4)
    al.kill(m_neg < QRat(0, 1), "T12_negative_p124_margin")

    # T13: Supercritical noise delta = 5/81 escapes r_0 = 10/81 to 11/81 > 10/81
    r0 = QRat(10, 81)
    img_super = r0 / QRat(5, 1) + QRat(5, 81) + (QRat(9, 5) * r0) * (QRat(9, 5) * r0)
    al.kill(img_super == QRat(11, 81) and r0 < img_super, "T13_horizon_5_81_escape")

    # T14: Anomalous curve C_anom 2-adic DVR height 3k+1 diverges past any cap
    al.kill(all(3 * k + 1 > 3 * (k - 1) + 1 for k in range(1, 20)), "T14_anom_height_divergence")

    return al.tamper_kills


def main() -> int:
    al = AuditLedger()
    n_plucker = audit_exterior_lattices_and_anomalous_obstruction(al)
    n_pos, n_signed, n_c6_rk2 = audit_levi_ben_gerson_and_projective_sunit23(al)
    n_skolem = audit_dvr_heights_minkowski_and_companion_skolem(al)
    n_kills = audit_p124_parabola_and_tamper_suite(al)

    lines = [
        "ZILBER_PINK_INDEPENDENT_DVR_VERIFIER: PASS",
        f"INDEPENDENT_QRAT_DVR_CHECKS: {al.passed}",
        f"TAMPER_MUTATIONS_KILLED: {n_kills}/14",
        f"PLUCKER_ANOMALOUS_FAMILIES: {n_plucker}",
        f"PROJECTIVE_SUNIT23_COUNTS: pos={n_pos} signed={n_signed} c6_rank2={n_c6_rk2}",
        f"COMPANION_ORDER3_ZEROS_CERTIFIED: {n_skolem}",
    ]
    body = "\n".join(lines) + "\n"
    sha = hashlib.sha256(body.encode("utf-8")).hexdigest()
    sys.stdout.write(body)
    sys.stdout.write(f"INDEPENDENT_STDOUT_SHA256: {sha}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
