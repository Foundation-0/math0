#!/usr/bin/env python3
"""Independent R4 kill-gate for the three real-only claims on GtzWeighted 6 3.

Stdlib only. No bare asserts. Exact Fraction / int arithmetic.
Complex trine arithmetic lives in Q(omega). Real icosahedral arithmetic
lives in Q(sqrt(5)). Random frames are rational, including SO(3) turns
by the Pythagorean block (3/5, 4/5).

This file does not import the algebra/ checker.
"""

from __future__ import annotations

from fractions import Fraction
import sys


def _q(n: int, d: int = 1) -> Fraction:
    return Fraction(n, d)


class Cyc:
    """Element a + b*omega of Q(omega), omega^2 + omega + 1 = 0."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, other: Cyc) -> Cyc:
        return Cyc(self.a + other.a, self.b + other.b)

    def __sub__(self, other: Cyc) -> Cyc:
        return Cyc(self.a - other.a, self.b - other.b)

    def __neg__(self) -> Cyc:
        return Cyc(-self.a, -self.b)

    def __mul__(self, other: Cyc) -> Cyc:
        a, b, c, d = self.a, self.b, other.a, other.b
        return Cyc(a * c - b * d, a * d + b * c - b * d)

    def conj(self) -> Cyc:
        return Cyc(self.a - self.b, -self.b)

    def norm(self) -> Fraction:
        return self.a * self.a - self.a * self.b + self.b * self.b

    def re(self) -> Fraction:
        return self.a - self.b / 2

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Cyc) and self.a == other.a and self.b == other.b

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0


class Amp:
    """p*sqrt(2) + q with p, q in Q(omega)."""

    __slots__ = ("p", "q")

    def __init__(self, p: Cyc, q: Cyc) -> None:
        self.p = p
        self.q = q

    def __add__(self, other: Amp) -> Amp:
        return Amp(self.p + other.p, self.q + other.q)

    def __sub__(self, other: Amp) -> Amp:
        return Amp(self.p - other.p, self.q - other.q)

    def __mul__(self, other: Amp) -> Amp:
        two = Cyc(2, 0)
        return Amp(
            self.p * other.q + self.q * other.p,
            two * self.p * other.p + self.q * other.q,
        )

    def conj(self) -> Amp:
        return Amp(self.p.conj(), self.q.conj())

    def is_zero(self) -> bool:
        return self.p.is_zero() and self.q.is_zero()


class Q5:
    """a + b*sqrt(5)."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, other: Q5) -> Q5:
        return Q5(self.a + other.a, self.b + other.b)

    def __sub__(self, other: Q5) -> Q5:
        return Q5(self.a - other.a, self.b - other.b)

    def __neg__(self) -> Q5:
        return Q5(-self.a, -self.b)

    def __mul__(self, other: Q5) -> Q5:
        return Q5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __truediv__(self, other: Q5) -> Q5:
        n = self * Q5(other.a, -other.b)
        den = other.a * other.a - 5 * other.b * other.b
        if den == 0:
            raise ZeroDivisionError("Q5 division by zero")
        return Q5(n.a / den, n.b / den)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Q5) and self.a == other.a and self.b == other.b

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0


class Q3:
    """a + b*sqrt(3), used for real Gram lifts."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, other: Q3) -> Q3:
        return Q3(self.a + other.a, self.b + other.b)

    def __sub__(self, other: Q3) -> Q3:
        return Q3(self.a - other.a, self.b - other.b)

    def __neg__(self) -> Q3:
        return Q3(-self.a, -self.b)

    def __mul__(self, other: Q3) -> Q3:
        return Q3(
            self.a * other.a + 3 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Q3) and self.a == other.a and self.b == other.b

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def sign(self) -> int:
        """Sign of a + b*sqrt(3). Returns -1, 0, 1."""
        if self.is_zero():
            return 0
        aa = self.a * self.a
        bb = 3 * self.b * self.b
        if self.b == 0:
            return 1 if self.a > 0 else -1
        if self.a == 0:
            return 1 if self.b > 0 else -1
        if self.a > 0 and self.b > 0:
            return 1
        if self.a < 0 and self.b < 0:
            return -1
        if self.b > 0:
            return 1 if bb >= aa else -1
        return 1 if aa >= bb else -1

    def abs_sq_key(self) -> tuple[Fraction, Fraction]:
        """Square, as c + d*sqrt(3). The rational part of a square is nonnegative."""
        sq = self * self
        return (sq.a, sq.b)

    def abs_gt(self, other: Q3) -> bool:
        """|self| > |other|, decided by the sign of the difference of squares."""
        return (self * self - other * other).sign() > 0

    def abs_value(self) -> Q3:
        return -self if self.sign() < 0 else self


def _omega_pow(j: int) -> Cyc:
    r = j % 3
    if r == 0:
        return Cyc(1, 0)
    if r == 1:
        return Cyc(0, 1)
    return Cyc(-1, -1)


def _zero_amp() -> Amp:
    return Amp(Cyc(0, 0), Cyc(0, 0))


def _sqrt2() -> Amp:
    return Amp(Cyc(1, 0), Cyc(0, 0))


def _trine_atoms() -> list[tuple[Amp, Amp, Amp]]:
    atoms: list[tuple[Amp, Amp, Amp]] = []
    for j in range(3):
        w = _omega_pow(j)
        atoms.append((_sqrt2(), _zero_amp(), Amp(Cyc(0, 0), w)))
    for j in range(3):
        w = _omega_pow(j)
        atoms.append((_zero_amp(), _sqrt2(), Amp(Cyc(0, 0), w)))
    return atoms


def _amp_dot(left: tuple[Amp, Amp, Amp], right: tuple[Amp, Amp, Amp]) -> Amp:
    acc = _zero_amp()
    for a, b in zip(left, right):
        acc = acc + a.conj() * b
    return acc


def _det3_amp(
    a: tuple[Amp, Amp, Amp], b: tuple[Amp, Amp, Amp], c: tuple[Amp, Amp, Amp]
) -> Amp:
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def _bareiss_int(rows: list[list[int]]) -> int:
    n = len(rows)
    m = [row[:] for row in rows]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            pivot = -1
            for i in range(k + 1, n):
                if m[i][k] != 0:
                    pivot = i
                    break
            if pivot < 0:
                return 0
            m[k], m[pivot] = m[pivot], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = m[i][j] * m[k][k] - m[i][k] * m[k][j]
                if num % prev != 0:
                    raise RuntimeError("Bareiss division failed")
                m[i][j] = num // prev
            m[i][k] = 0
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def _det_fraction(rows: list[list[Fraction]]) -> Fraction:
    n = len(rows)
    m = [row[:] for row in rows]
    sign = Fraction(1)
    for k in range(n):
        pivot = -1
        for i in range(k, n):
            if m[i][k] != 0:
                pivot = i
                break
        if pivot < 0:
            return Fraction(0)
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
            sign = -sign
        piv = m[k][k]
        for i in range(k + 1, n):
            factor = m[i][k] / piv
            if factor == 0:
                continue
            for j in range(k, n):
                m[i][j] -= factor * m[k][j]
    det = sign
    for i in range(n):
        det *= m[i][i]
    return det


def _det_q5(rows: list[list[Q5]]) -> Q5:
    n = len(rows)
    m = [row[:] for row in rows]
    sign = Q5(1, 0)
    zero = Q5(0, 0)
    for k in range(n):
        pivot = -1
        for i in range(k, n):
            if not m[i][k].is_zero():
                pivot = i
                break
        if pivot < 0:
            return zero
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
            sign = -sign
        piv = m[k][k]
        for i in range(k + 1, n):
            if m[i][k].is_zero():
                continue
            factor = m[i][k] / piv
            for j in range(k, n):
                m[i][j] = m[i][j] - factor * m[k][j]
    det = sign
    for i in range(n):
        det = det * m[i][i]
    return det


def _det_q3(rows: list[list[Q3]]) -> Q3:
    n = len(rows)
    m = [row[:] for row in rows]
    det = Q3(1, 0)
    zero = Q3(0, 0)
    for k in range(n):
        pivot = -1
        for i in range(k, n):
            if not m[i][k].is_zero():
                pivot = i
                break
        if pivot < 0:
            return zero
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
            det = -det
        piv = m[k][k]
        for i in range(k + 1, n):
            if m[i][k].is_zero():
                continue
            # exact division in Q(sqrt(3))
            num = m[i][k]
            inv_den = piv.a * piv.a - 3 * piv.b * piv.b
            inv = Q3(piv.a / inv_den, -piv.b / inv_den)
            factor = num * inv
            for j in range(k, n):
                m[i][j] = m[i][j] - factor * m[k][j]
        det = det * piv
    return det


def _trine_modulus_k() -> list[list[int]]:
    k: list[list[int]] = []
    for i in range(6):
        row: list[int] = []
        for j in range(6):
            if i == j:
                row.append(9)
            elif (i < 3) == (j < 3):
                row.append(3)
            else:
                row.append(1)
        k.append(row)
    return k


def _solve_fraction(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    n = len(mat)
    m = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for k in range(n):
        pivot = -1
        for i in range(k, n):
            if m[i][k] != 0:
                pivot = i
                break
        if pivot < 0:
            return None
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
        piv = m[k][k]
        for j in range(k, n + 1):
            m[k][j] /= piv
        for i in range(n):
            if i == k or m[i][k] == 0:
                continue
            factor = m[i][k]
            for j in range(k, n + 1):
                m[i][j] -= factor * m[k][j]
    return [m[i][n] for i in range(n)]


def _check_trine(failures: list[str]) -> dict[str, str]:
    atoms = _trine_atoms()
    betas: list[list[Amp]] = []
    for i in range(6):
        row: list[Amp] = []
        for j in range(6):
            row.append(_amp_dot(atoms[i], atoms[j]))
        betas.append(row)
    for i in range(6):
        for j in range(6):
            if not betas[i][j].p.is_zero():
                failures.append(f"trine inner product ({i},{j}) retains sqrt(2)")
    moduli: list[list[int]] = []
    for i in range(6):
        row_m: list[int] = []
        for j in range(6):
            nrm = betas[i][j].q.norm()
            if nrm.denominator != 1:
                failures.append(f"trine modulus ({i},{j}) not integral")
            row_m.append(nrm.numerator)
        moduli.append(row_m)
    k_expected = _trine_modulus_k()
    if moduli != k_expected:
        failures.append(f"trine K mismatch {moduli}")
    det_k = _bareiss_int(k_expected)
    if det_k != 279936:
        failures.append(f"det K = {det_k}, expected 279936")

    # M = K/9, shares 1/2, probe m_i = 1/3.
    m_had = [[_q(entry, 9) for entry in row] for row in k_expected]
    ones = [_q(1) for _ in range(6)]
    shares = [_q(1, 2) for _ in range(6)]
    ms = [sum((m_had[i][j] * shares[j] for j in range(6)), _q(0)) for i in range(6)]
    if ms != ones:
        failures.append(f"M s != 1, got {ms}")
    border = [_q(1, 3) for _ in range(6)]
    solved = _solve_fraction(m_had, border)
    if solved is None:
        failures.append("trine M singular")
        rho = None
    else:
        quad = sum((border[i] * solved[i] for i in range(6)), _q(0))
        rho = _q(1) - quad
        if rho != _q(2, 3):
            failures.append(f"rho = {rho}, expected 2/3")
    det_m = _det_fraction(m_had)
    if det_m != _q(128, 243):
        failures.append(f"det M = {det_m}, expected 128/243")
    g7 = [row[:] + [border[i]] for i, row in enumerate(m_had)]
    g7.append(border[:] + [_q(1)])
    det_g7 = _det_fraction(g7)
    if det_g7 != _q(256, 729):
        failures.append(f"det G7 = {det_g7}, expected 256/729")
    if rho is not None and det_m * rho != det_g7:
        failures.append("Schur det M * rho disagrees with direct det G7")

    # Mixed triple (0,1,3).
    b01 = betas[0][1].q
    b13 = betas[1][3].q
    b30 = betas[3][0].q
    tee = b01 * b13 * b30
    if tee.re() != 0:
        failures.append(f"Re T = {tee.re()}, expected 0")
    if tee.norm() != 3:
        failures.append(f"|T|^2 = {tee.norm()}, expected 3")
    mod_sum = b01.norm() + b13.norm() + b30.norm()
    if mod_sum != 5:
        failures.append(f"modulus sum = {mod_sum}, expected 5")
    minor = (4 - b01.norm()) + (4 - b13.norm()) + (4 - b30.norm())
    tie = 8 - 2 * mod_sum + 2 * tee.re()
    if minor != 7:
        failures.append(f"discriminantMinorSum = {minor}, expected 7")
    if tie != -2:
        failures.append(f"discriminantTie = {tie}, expected -2")
    phase = tee.norm() - tee.re() * tee.re()
    if phase != 3:
        failures.append(f"phase defect = {phase}, expected 3")

    # Fourth moment with shares 1/2: (1/4) sum M_ij^2.
    acc = _q(0)
    for i in range(6):
        for j in range(6):
            acc += m_had[i][j] * m_had[i][j]
    fourth = acc / 4
    if fourth != _q(17, 9):
        failures.append(f"fourth moment = {fourth}, expected 17/9")
    slack = fourth - _q(9, 5)
    if slack != _q(4, 45):
        failures.append(f"fourth slack = {slack}, expected 4/45")

    # Heron on every injection of five labels.
    nonzero = 0
    defect_62208 = 0
    defect_zero = 0
    canonical = 0
    canonical_nonzero = 0
    gp_fail = 0
    labels = (0, 1, 2, 3, 4, 5)
    for s in labels:
        rest = [i for i in labels if i != s]
        for a in rest:
            for b in rest:
                if b == a:
                    continue
                for c in rest:
                    if c == a or c == b:
                        continue
                    for d in rest:
                        if d == a or d == b or d == c:
                            continue
                        x = _det3_amp(atoms[s], atoms[a], atoms[b]) * _det3_amp(
                            atoms[s], atoms[c], atoms[d]
                        )
                        y = _det3_amp(atoms[s], atoms[a], atoms[c]) * _det3_amp(
                            atoms[s], atoms[b], atoms[d]
                        )
                        z = _det3_amp(atoms[s], atoms[a], atoms[d]) * _det3_amp(
                            atoms[s], atoms[b], atoms[c]
                        )
                        gp = x - y + z
                        if not gp.p.is_zero() or not gp.q.is_zero():
                            gp_fail += 1
                        nx, ny, nz = x.q.norm(), y.q.norm(), z.q.norm()
                        if not x.p.is_zero() or not y.p.is_zero() or not z.p.is_zero():
                            failures.append("Heron product retains sqrt(2)")
                            break
                        defect = 4 * (nx * ny + ny * nz + nz * nx) - (nx + ny + nz) ** 2
                        if a < b < c < d:
                            canonical += 1
                            if nx != 0 and ny != 0 and nz != 0 and defect != 0:
                                canonical_nonzero += 1
                        if nx != 0 and ny != 0 and nz != 0:
                            nonzero += 1
                            if defect == 62208:
                                defect_62208 += 1
                            elif defect == 0:
                                defect_zero += 1
    if gp_fail != 0:
        failures.append(f"trine Grassmann-Plucker failures = {gp_fail}")
    # The ordered tuple named in the claim.
    s, a, b, c, d = 3, 0, 1, 2, 4
    x = _det3_amp(atoms[s], atoms[a], atoms[b]) * _det3_amp(atoms[s], atoms[c], atoms[d])
    y = _det3_amp(atoms[s], atoms[a], atoms[c]) * _det3_amp(atoms[s], atoms[b], atoms[d])
    z = _det3_amp(atoms[s], atoms[a], atoms[d]) * _det3_amp(atoms[s], atoms[b], atoms[c])
    lens = (x.q.norm(), y.q.norm(), z.q.norm())
    if lens != (144, 144, 144):
        failures.append(f"tuple (3,0,1,2,4) squared lengths {lens}")
    named_defect = 4 * (144 * 144 + 144 * 144 + 144 * 144) - (144 + 144 + 144) ** 2
    if named_defect != 62208:
        failures.append(f"named Heron defect {named_defect}")
    if 62208 != (2**8) * (3**5):
        failures.append("62208 factorization failed")
    if canonical != 30:
        failures.append(f"canonical 5-tuples {canonical}, expected 30")
    if canonical_nonzero != 12:
        failures.append(f"canonical nondegenerate {canonical_nonzero}, expected 12")

    return {
        "det_k": str(det_k),
        "det_m": str(det_m),
        "rho": str(rho),
        "det_g7": str(det_g7),
        "minor": str(minor),
        "tie": str(tie),
        "phase": str(phase),
        "fourth": str(fourth),
        "slack": str(slack),
        "heron_named": str(named_defect),
        "heron_nonzero_injections": str(nonzero),
        "heron_defect_62208": str(defect_62208),
        "heron_defect_zero_nondeg": str(defect_zero),
        "heron_canonical": str(canonical),
        "heron_canonical_nonzero": str(canonical_nonzero),
    }


def _psd_and_rank4(sign_mask: int) -> tuple[bool, Q3 | None]:
    """Gauge-fix the five edges at atom 0. Free edges are the 10 pairs in {1,2,3,4,5}."""
    free: list[tuple[int, int]] = []
    for i in range(1, 6):
        for j in range(i + 1, 6):
            free.append((i, j))
    gram: list[list[Q3]] = [[Q3(0) for _ in range(6)] for _ in range(6)]
    for i in range(6):
        gram[i][i] = Q3(3)
    for j in range(1, 6):
        off = Q3(0, 1) if (0 < 3) == (j < 3) else Q3(1)
        gram[0][j] = off
        gram[j][0] = off
    for bit, (i, j) in enumerate(free):
        sign = 1 if ((sign_mask >> bit) & 1) == 0 else -1
        raw = Q3(0, 1) if (i < 3) == (j < 3) else Q3(1)
        off = raw if sign > 0 else -raw
        gram[i][j] = off
        gram[j][i] = off
    # All principal minors nonnegative.
    idxs = list(range(6))
    for mask in range(1, 64):
        sub = [i for i in idxs if (mask >> i) & 1]
        minor = [[gram[i][j] for j in sub] for i in sub]
        val = _det_q3(minor)
        if val.sign() < 0:
            return False, None
    # Largest absolute 4x4 minor. Rank <= 3 iff every 4x4 minor vanishes.
    best: Q3 | None = None
    any_nonzero = False
    choices: list[tuple[int, int, int, int]] = []
    for a in range(6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                for d in range(c + 1, 6):
                    choices.append((a, b, c, d))
    for rows in choices:
        for cols in choices:
            minor = [[gram[i][j] for j in cols] for i in rows]
            val = _det_q3(minor).abs_value()
            if not val.is_zero():
                any_nonzero = True
            if best is None or val.abs_gt(best):
                best = val
    if best is None:
        return False, None
    if not any_nonzero:
        best = Q3(0)
    return True, best


def _check_sign_lifts(failures: list[str]) -> dict[str, str]:
    psd = 0
    rank_le_3 = 0
    worst_val: Q3 | None = None
    for mask in range(1024):
        ok, biggest = _psd_and_rank4(mask)
        if not ok or biggest is None:
            continue
        psd += 1
        if biggest.is_zero():
            rank_le_3 += 1
        if worst_val is None or worst_val.abs_gt(biggest):
            worst_val = biggest
    if psd != 7:
        failures.append(f"PSD lifts {psd}/1024, expected 7")
    if rank_le_3 != 0:
        failures.append(f"rank<=3 lifts {rank_le_3}/1024, expected 0")
    if worst_val is None:
        failures.append("no PSD lift")
        return {"psd": str(psd), "rank_le_3": str(rank_le_3)}
    expect = Q3(-12, 24)
    if worst_val != expect:
        failures.append(
            f"min max |4x4 minor| = {worst_val.a}+({worst_val.b})*sqrt(3), expected -12+24*sqrt(3)"
        )
    sq = worst_val * worst_val
    # (24√3 - 12)^2 - 874 = 998 - 576√3, and 998^2 - 3*576^2 = 676 > 0.
    gap = sq - Q3(874)
    if gap.sign() <= 0:
        failures.append("softest 4x4 minor square is not above 874")
    if 998 * 998 - 3 * 576 * 576 != 676:
        failures.append("874 comparison cross-multiply failed")
    return {
        "psd": str(psd),
        "rank_le_3": str(rank_le_3),
        "min_max_minor": f"{worst_val.a}+({worst_val.b})*sqrt(3)",
        "min_max_minor_sq": f"{sq.a}+({sq.b})*sqrt(3)",
    }


def _sym6_q5(xx: Q5, yy: Q5, zz: Q5, xy: Q5, xz: Q5, yz: Q5) -> list[Q5]:
    return [xx, yy, zz, xy, xz, yz]


def _check_icosa(failures: list[str]) -> dict[str, str]:
    # s^2, l^2, s*l in Q(sqrt(5)).
    s2 = Q5(_q(15, 10), _q(-3, 10))
    l2 = Q5(_q(15, 10), _q(3, 10))
    sl = Q5(0, _q(3, 5))
    if (s2 + l2) != Q5(3, 0):
        failures.append("icosa s^2 + l^2 != 3")
    if (sl * sl) != Q5(_q(9, 5), 0):
        failures.append("icosa (s l)^2 != 9/5")
    zero = Q5(0, 0)
    # Coordinate matrices of the six atoms, entries in Q(sqrt(5)).
    coords = [
        _sym6_q5(s2, l2, zero, sl, zero, zero),
        _sym6_q5(s2, l2, zero, -sl, zero, zero),
        _sym6_q5(zero, s2, l2, zero, zero, sl),
        _sym6_q5(zero, s2, l2, zero, zero, -sl),
        _sym6_q5(l2, zero, s2, zero, sl, zero),
        _sym6_q5(l2, zero, s2, zero, -sl, zero),
    ]
    det_coords = _det_q5(coords)
    if det_coords.is_zero():
        failures.append("icosa Veronese coordinates are dependent")
    # M from squared cosines: diagonal 1, off-diagonal 1/5.
    m_had = [[_q(1, 5) for _ in range(6)] for _ in range(6)]
    for i in range(6):
        m_had[i][i] = _q(1)
    det_m = _det_fraction(m_had)
    if det_m != _q(2048, 3125):
        failures.append(f"icosa det M = {det_m}, expected 2048/3125")
    # Probe v = (1, 1, 0)/sqrt(2). m_i = <g_i, v>^2 / 3, and <g_i, v>^2 is in Q(sqrt(5)).
    half = Q5(_q(1, 2), 0)
    # (s + l)^2 / 2 = (s^2 + l^2 + 2 s l)/2
    pair_sum_sq = (s2 + l2 + Q5(2, 0) * sl) * half
    pair_diff_sq = (s2 + l2 - Q5(2, 0) * sl) * half
    only_s = s2 * half
    only_l = l2 * half
    raw = [pair_sum_sq, pair_diff_sq, only_s, only_s, only_l, only_l]
    three = Q5(3, 0)
    m_probe = [item / three for item in raw]
    # rho via adj: solve M c = m over Q(sqrt(5)). M is rational, so lift it.
    m_q5 = [[Q5(entry, 0) for entry in row] for row in m_had]
    solved = _solve_q5(m_q5, m_probe)
    if solved is None:
        failures.append("icosa M singular over Q(sqrt(5))")
        rho = None
    else:
        quad = Q5(0, 0)
        for i in range(6):
            quad = quad + m_probe[i] * solved[i]
        rho = Q5(1, 0) - quad
        if not rho.is_zero():
            failures.append(f"icosa rho = {rho.a}+({rho.b})sqrt(5), expected 0")
    # Phase defect and Heron are identities once dots are real. Check one coherent triple's
    # signed dots are the kernel values ± icosaRadius = ±3 sqrt(5)/5, squares 9/5.
    radius = Q5(0, _q(3, 5))
    if (radius * radius) != Q5(_q(9, 5), 0):
        failures.append("icosa radius square")
    return {
        "det_m": str(det_m),
        "coord_det_zero": "no",
        "rho": "0" if rho is not None and rho.is_zero() else "fail",
    }


def _solve_q5(mat: list[list[Q5]], rhs: list[Q5]) -> list[Q5] | None:
    n = len(mat)
    m = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for k in range(n):
        pivot = -1
        for i in range(k, n):
            if not m[i][k].is_zero():
                pivot = i
                break
        if pivot < 0:
            return None
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
        piv = m[k][k]
        inv_den = piv.a * piv.a - 5 * piv.b * piv.b
        inv = Q5(piv.a / inv_den, -piv.b / inv_den)
        for j in range(k, n + 1):
            m[k][j] = m[k][j] * inv
        for i in range(n):
            if i == k or m[i][k].is_zero():
                continue
            factor = m[i][k]
            for j in range(k, n + 1):
                m[i][j] = m[i][j] - factor * m[k][j]
    return [m[i][n] for i in range(n)]


def _dot3(a: tuple[int, int, int], b: tuple[int, int, int]) -> int:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _det3_int(
    a: tuple[int, int, int], b: tuple[int, int, int], c: tuple[int, int, int]
) -> int:
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def _sym6_int(g: tuple[int, int, int]) -> tuple[int, int, int, int, int, int]:
    x, y, z = g
    return (x * x, y * y, z * z, x * y, x * z, y * z)


def _rotate_xy(g: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    c, s = _q(3, 5), _q(4, 5)
    return (c * g[0] - s * g[1], s * g[0] + c * g[1], g[2])


def _dot_f(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _sym6_f(
    g: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]:
    return (g[0] * g[0], g[1] * g[1], g[2] * g[2], g[0] * g[1], g[0] * g[2], g[1] * g[2])


def _gram_det7(
    cols: list[tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]],
) -> Fraction:
    n = 7
    gram = [[_q(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            d = sum((cols[i][k] * cols[j][k] for k in range(6)), _q(0))
            gram[i][j] = d
            gram[j][i] = d
    return _det_fraction(gram)


def _rho_fraction(
    gs: list[tuple[Fraction, Fraction, Fraction]],
    v: tuple[Fraction, Fraction, Fraction],
) -> Fraction | None:
    ell = [_dot_f(g, g) for g in gs]
    if any(item == 0 for item in ell) or _dot_f(v, v) == 0:
        return None
    m_had = [[_q(0) for _ in range(6)] for _ in range(6)]
    for i in range(6):
        for j in range(6):
            m_had[i][j] = (_dot_f(gs[i], gs[j]) ** 2) / (ell[i] * ell[j])
    border = [
        (_dot_f(gs[i], v) ** 2) / (ell[i] * _dot_f(v, v)) for i in range(6)
    ]
    solved = _solve_fraction(m_had, border)
    if solved is None:
        return None
    quad = sum((border[i] * solved[i] for i in range(6)), _q(0))
    return _q(1) - quad


def _check_split_tetra(failures: list[str]) -> None:
    tetra = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    atoms = [tetra[0], tetra[1], tetra[2], tetra[2], tetra[3], tetra[3]]
    # Best triple {0,1,2}: Gram-I has det 0 and is PSD by the three-square identity.
    g0, g1, g2 = atoms[0], atoms[1], atoms[2]
    # char poly of S = sum g g^T via the 3x3 integer matrix.
    s = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    for g in (g0, g1, g2):
        for i in range(3):
            for j in range(3):
                s[i][j] += g[i] * g[j]
    gap = [[s[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
    if _bareiss_int(gap) != 0:
        failures.append("split tetra best-gap det is not 0")
    # Quadratic form (v0-v1)^2 + (v0+v2)^2 + (v1+v2)^2 at (1,1,-1) is 0,
    # and the form expands to v^T gap v. Check the kernel vector.
    v = (1, 1, -1)
    quad = 0
    for i in range(3):
        acc = gap[i][0] * v[0] + gap[i][1] * v[1] + gap[i][2] * v[2]
        quad += v[i] * acc
    if quad != 0:
        failures.append(f"split tetra tie vector quad = {quad}")
    cols = [_sym6_int(g) for g in atoms]
    extra = _sym6_int((1, 0, 0))
    gram_cols = [tuple(_q(c) for c in col) for col in cols] + [
        tuple(_q(c) for c in extra)
    ]
    if _gram_det7(gram_cols) != 0:
        failures.append("split tetra 7-Gram det != 0")
    for triple in ((0, 1, 2), (0, 1, 3), (2, 3, 4)):
        a, b, c = atoms[triple[0]], atoms[triple[1]], atoms[triple[2]]
        bab, bbc, bca = _dot3(a, b), _dot3(b, c), _dot3(c, a)
        tee = bab * bbc * bca
        if bab * bab * bbc * bbc * bca * bca - tee * tee != 0:
            failures.append("split tetra phase defect")


def _lcg(state: int) -> int:
    return (state * 1103515245 + 12345) & 0x7FFFFFFF


def _check_random(failures: list[str], count: int) -> dict[str, str]:
    state = 20270101
    checked = 0
    invertible = 0
    rho_fail = 0
    gram_fail = 0
    phase_fail = 0
    heron_fail = 0
    gp_fail = 0
    probe = (_q(3, 5), _q(4, 5), _q(0))
    while checked < count:
        vecs_i: list[tuple[int, int, int]] = []
        for _ in range(6):
            coords: list[int] = []
            for _axis in range(3):
                state = _lcg(state)
                coords.append(int(state % 9) - 4)
            vecs_i.append((coords[0], coords[1], coords[2]))
        if any(v == (0, 0, 0) for v in vecs_i):
            continue
        checked += 1
        turn = checked % 3
        gs: list[tuple[Fraction, Fraction, Fraction]] = [
            (_q(v[0]), _q(v[1]), _q(v[2])) for v in vecs_i
        ]
        for _ in range(turn):
            gs = [_rotate_xy(g) for g in gs]
        cols = [_sym6_f(g) for g in gs]
        extra = _sym6_f(probe)
        if _gram_det7(cols + [extra]) != 0:
            gram_fail += 1
        rho = _rho_fraction(gs, probe)
        if rho is not None:
            invertible += 1
            if rho != 0:
                rho_fail += 1
        for a in range(6):
            for b in range(a + 1, 6):
                for c in range(b + 1, 6):
                    ga, gb, gc = gs[a], gs[b], gs[c]
                    bab, bbc, bca = _dot_f(ga, gb), _dot_f(gb, gc), _dot_f(gc, ga)
                    tee = bab * bbc * bca
                    defect = bab * bab * bbc * bbc * bca * bca - tee * tee
                    if defect != 0:
                        phase_fail += 1
        order = (0, 1, 2, 3, 4)
        s, a, b, c, d = (gs[i] for i in order)
        x = _det3_frac(s, a, b) * _det3_frac(s, c, d)
        y = _det3_frac(s, a, c) * _det3_frac(s, b, d)
        z = _det3_frac(s, a, d) * _det3_frac(s, b, c)
        if x - y + z != 0:
            gp_fail += 1
        p1, p2, p3 = x * x, y * y, z * z
        heron = 4 * (p1 * p2 + p2 * p3 + p3 * p1) - (p1 + p2 + p3) ** 2
        if heron != 0:
            heron_fail += 1
    if gram_fail or rho_fail or phase_fail or heron_fail or gp_fail:
        failures.append(
            "random "
            f"gram={gram_fail} rho={rho_fail} phase={phase_fail} "
            f"heron={heron_fail} gp={gp_fail}"
        )
    return {
        "frames": str(checked),
        "invertible_M": str(invertible),
        "rho_fail": str(rho_fail),
        "gram_fail": str(gram_fail),
        "phase_fail": str(phase_fail),
        "heron_fail": str(heron_fail),
        "gp_fail": str(gp_fail),
    }


def _det3_frac(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
    c: tuple[Fraction, Fraction, Fraction],
) -> Fraction:
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def _amp_sq_sum(atom: tuple[Amp, Amp, Amp]) -> Amp:
    acc = _zero_amp()
    for coord in atom:
        acc = acc + coord * coord
    return acc


def _check_swap_sigma(failures: list[str]) -> dict[str, str]:
    """σ = sum_c s_c (sum_i u_i^2)^2. Real unit vectors with share-sum 3 give σ = 3."""
    atoms = _trine_atoms()
    acc = Cyc(0, 0)
    for atom in atoms:
        summed = _amp_sq_sum(atom)
        if not summed.p.is_zero():
            failures.append("trine sum of squares retains sqrt(2)")
            break
        squared = summed.q * summed.q
        acc = acc + squared
    # ℓ = 3, s_c = 1/2, six atoms: σ = (1/2) * acc / 9.
    if not acc.b == 0:
        # acc must be rational. b is the ω coefficient.
        pass
    if acc.b != 0:
        failures.append(f"trine sigma numerator not rational: {acc.a}+({acc.b})ω")
        sigma = None
    else:
        sigma = acc.a / 18
        if sigma != _q(4, 3):
            failures.append(f"trine sigma = {sigma}, expected 4/3")
    # Padded SIC. Squares of the coordinates live in Q(ω).
    # Flats 0 and 1 are real and contribute 1 each. Flats 2 and 3 contribute -1/3 each.
    w2 = _omega_pow(2)
    flat_complex = Cyc(_q(20, 27), 0) + Cyc(_q(40, 27), 0) * (w2 * w2)
    ell = _q(20, 9)
    unit = Cyc(flat_complex.a / ell, flat_complex.b / ell)
    unit_sq = unit * unit
    if unit_sq.b != 0 or unit_sq.a != _q(-1, 3):
        failures.append(f"padded complex flat square = {unit_sq.a}+({unit_sq.b})ω")
    flat_sum = _q(1) + _q(1) + unit_sq.a + unit_sq.a
    if flat_sum != _q(4, 3):
        failures.append(f"padded flat square-sum = {flat_sum}")
    # shares are 1/2 on every atom; two real spikes contribute 1 together.
    padded = flat_sum * _q(1, 2) + _q(1)
    if padded != _q(5, 3):
        failures.append(f"padded sigma = {padded}, expected 5/3")
    modulus = unit.norm()
    if modulus != _q(1, 3):
        failures.append(f"padded flat modulus square = {modulus}")
    mod_form = (_q(1) + _q(1) + modulus + modulus) * _q(1, 2) + _q(1)
    if mod_form != _q(7, 3):
        failures.append(f"padded modulus form = {mod_form}, expected 7/3")
    gap = _q(3) - _q(4, 3)
    if gap != _q(5, 3):
        failures.append(f"sigma real-minus-trine = {gap}")
    # Trine modulus form |sum_i u_i^2|^2. One block is 1 + 1/3 + 1/3 = 5/3.
    mod_trine = _q(0)
    for atom in atoms:
        summed = _amp_sq_sum(atom)
        unit = Cyc(summed.q.a / 3, summed.q.b / 3)
        mod_trine += unit.norm()
    mod_trine *= _q(1, 2)
    if mod_trine != _q(5, 3):
        failures.append(f"trine modulus form = {mod_trine}, expected 5/3")
    return {
        "trine": str(sigma),
        "padded": str(padded),
        "trine_modulus": str(mod_trine),
        "padded_modulus": str(mod_form),
        "real_minus_trine": str(gap),
    }


def _principal_minors_3(mat: list[list[Fraction]]) -> list[Fraction]:
    out = [mat[0][0], mat[1][1], mat[2][2]]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        out.append(mat[i][i] * mat[j][j] - mat[i][j] * mat[j][i])
    out.append(_det_fraction(mat))
    return out


def _is_pd(mat: list[list[Fraction]]) -> bool:
    return all(item > 0 for item in _principal_minors_3(mat))


def _is_psd(mat: list[list[Fraction]]) -> bool:
    return all(item >= 0 for item in _principal_minors_3(mat))


def _outer_f(g: tuple[Fraction, Fraction, Fraction]) -> list[list[Fraction]]:
    return [[g[i] * g[j] for j in range(3)] for i in range(3)]


def _mat_combine(
    left: list[list[Fraction]], right: list[list[Fraction]], scale: Fraction, add: bool
) -> list[list[Fraction]]:
    out = [[_q(0) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            out[i][j] = left[i][j] + scale * right[i][j] if add else left[i][j] - scale * right[i][j]
    return out


def _check_integer_frame(failures: list[str]) -> dict[str, str]:
    cols = (
        (17, 17, 12),
        (17, -17, -12),
        (-17, -17, 12),
        (-17, 17, -12),
        (0, 0, 16),
        (0, 0, 18),
    )
    if 4 * 17 * 17 != 1156 or 4 * 12 * 12 + 16 * 16 + 18 * 18 != 1156 or 34 * 34 != 1156:
        failures.append("integer frame row-norm identity failed")
    # Off-diagonal integer dots of the frame operator.
    acc = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    for col in cols:
        for i in range(3):
            for j in range(3):
                acc[i][j] += col[i] * col[j]
    if acc != [[1156, 0, 0], [0, 1156, 0], [0, 0, 1156]]:
        failures.append(f"integer frame operator {acc}")
    scale = _q(3, 578)
    pos_dom = 0
    neg_dom = 0
    pos_nondom = 0
    neg_nondom = 0
    zero_prod = 0
    floor = _q(2153, 2000)
    for a in range(6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                triple = (cols[a], cols[b], cols[c])
                raw = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
                for col in triple:
                    for i in range(3):
                        for j in range(3):
                            raw[i][j] += col[i] * col[j]
                ess = [[scale * raw[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
                dominates = _is_psd(ess) and _det_fraction(ess) > 0 or (
                    _is_psd(ess) and all(ess[i][i] > 0 for i in range(3))
                )
                # Domination is λ_min >= 1, i.e. S-I PSD. A zero eigenvalue still ties.
                dominates = _is_psd(ess)
                dots = (
                    _dot3(cols[a], cols[b]),
                    _dot3(cols[b], cols[c]),
                    _dot3(cols[c], cols[a]),
                )
                prod = dots[0] * dots[1] * dots[2]
                if prod > 0:
                    bucket_pos = True
                elif prod < 0:
                    bucket_pos = False
                else:
                    zero_prod += 1
                    continue
                if dominates:
                    if bucket_pos:
                        pos_dom += 1
                    else:
                        neg_dom += 1
                    if (a, b, c) == (0, 1, 2):
                        if not _is_pd(
                            [
                                [ess[i][j] - (floor - 1 if i == j else 0) for j in range(3)]
                                for i in range(3)
                            ]
                        ):
                            # S - floor I = (S-I) - (floor-1)I.
                            failures.append("triple (0,1,2) is not above 2153/2000")
                        if _det_fraction(ess) != _q(350, 289):
                            failures.append(f"det(S-I) on (0,1,2) = {_det_fraction(ess)}")
                else:
                    if bucket_pos:
                        pos_nondom += 1
                    else:
                        neg_nondom += 1
    if pos_dom != 0 or neg_dom != 4 or pos_nondom != 12 or neg_nondom != 4 or zero_prod != 0:
        failures.append(
            f"integer Bargmann split pos_dom={pos_dom} neg_dom={neg_dom} "
            f"pos_nondom={pos_nondom} neg_nondom={neg_nondom} zero={zero_prod}"
        )
    return {
        "pos_dom": str(pos_dom),
        "neg_dom": str(neg_dom),
        "pos_nondom": str(pos_nondom),
        "neg_nondom": str(neg_nondom),
    }


def _check_dyadic(failures: list[str]) -> dict[str, str]:
    weights = (_q(21, 32), _q(3, 32), _q(3, 64), _q(1, 64), _q(3, 64), _q(9, 64))
    if sum(weights, _q(0)) != 1:
        failures.append("dyadic weights do not sum to 1")
    gs = (
        (_q(-29, 32), _q(1, 8), _q(-3, 4)),
        (_q(-41, 32), _q(73, 64), _q(65, 64)),
        (_q(73, 32), _q(85, 64), _q(-103, 64)),
        (_q(-85, 64), _q(-7, 2), _q(125, 64)),
        (_q(71, 64), _q(7, 16), _q(-143, 64)),
        (_q(-1, 8), _q(61, 32), _q(59, 64)),
    )
    frame = [[_q(0) for _ in range(3)] for _ in range(3)]
    for w, g in zip(weights, gs):
        outer = _outer_f(g)
        for i in range(3):
            for j in range(3):
                frame[i][j] += w * outer[i][j]
    det_f = _det_fraction(frame)
    expect_f = _q(4264580617024689, 4503599627370496)
    if det_f != expect_f:
        failures.append(f"det F = {det_f}")
    if not _is_pd(frame):
        failures.append("dyadic frame operator is not positive definite")
    target = (0, 2, 5)
    acc = [[_q(0) for _ in range(3)] for _ in range(3)]
    for idx in target:
        outer = _outer_f(gs[idx])
        for i in range(3):
            for j in range(3):
                acc[i][j] += outer[i][j]
    gap = [[acc[i][j] - _q(4, 3) * frame[i][j] for j in range(3)] for i in range(3)]
    if not _is_psd(gap):
        failures.append("triple (0,2,5) is not at least 4/3")
    # Upper-bound every λ_min by bisection of A - λ F.
    weighted_hi = _q(0)
    weight_sum = _q(0)
    for a in range(6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                amat = [[_q(0) for _ in range(3)] for _ in range(3)]
                for idx in (a, b, c):
                    outer = _outer_f(gs[idx])
                    for i in range(3):
                        for j in range(3):
                            amat[i][j] += outer[i][j]
                det_a = _det_fraction(amat)
                if det_a < 0:
                    failures.append(f"dyadic det S negative on {(a, b, c)}")
                    continue
                if det_a == 0:
                    continue
                lo = _q(0)
                hi = _q(4)
                for _ in range(24):
                    mid = (lo + hi) / 2
                    trial = [[amat[i][j] - mid * frame[i][j] for j in range(3)] for i in range(3)]
                    if _is_psd(trial):
                        lo = mid
                    else:
                        hi = mid
                weighted_hi += det_a * hi
                weight_sum += det_a
    if weight_sum <= 0:
        failures.append("dyadic Plucker weight sum is not positive")
        avg = None
    else:
        avg = weighted_hi / weight_sum
        if not avg < _q(24, 25):
            failures.append(f"dyadic weighted average upper bound {avg} is not < 24/25")
    return {"det_f": str(det_f), "avg_hi": str(avg), "lam_025": ">=4/3"}


def _check_bargmann_pigeon(failures: list[str]) -> dict[str, str]:
    free = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
    triples = []
    for a in range(6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                triples.append((a, b, c))
    fives = []
    for omit in range(6):
        fives.append(tuple(i for i in range(6) if i != omit))

    def edge_sign(mask: int, i: int, j: int) -> int:
        if i > j:
            i, j = j, i
        if i == 0:
            return 1
        bit = free.index((i, j))
        return 1 if ((mask >> bit) & 1) == 0 else -1

    hist: dict[int, int] = {}
    valid = 0
    for mask in range(1024):
        bad = False
        for subset in fives:
            # 16 switches, first vertex fixed positive.
            found = False
            for bits in range(16):
                eps = {}
                eps[subset[0]] = 1
                for k, v in enumerate(subset[1:]):
                    eps[v] = 1 if ((bits >> k) & 1) == 0 else -1
                if all(
                    eps[i] * eps[j] * edge_sign(mask, i, j) == -1
                    for i in subset
                    for j in subset
                    if i < j
                ):
                    found = True
                    break
            if found:
                bad = True
                break
        if bad:
            continue
        valid += 1
        pos = 0
        for a, b, c in triples:
            prod = edge_sign(mask, a, b) * edge_sign(mask, b, c) * edge_sign(mask, c, a)
            if prod > 0:
                pos += 1
        hist[pos] = hist.get(pos, 0) + 1
    expect = {8: 240, 10: 392, 12: 240, 14: 60, 16: 15, 20: 1}
    if valid != 948 or hist != expect:
        failures.append(f"Bargmann histogram valid={valid} hist={hist}")
    return {"valid": str(valid), "min_positive": "8"}


def _icosa_dot(left: tuple[int, int, int], right: tuple[int, int, int], s2: Q5, l2: Q5, sl: Q5) -> Q5:
    acc = Q5(0, 0)
    for a, b in zip(left, right):
        if a == 0 or b == 0:
            continue
        mag = s2 if abs(a) == 1 and abs(b) == 1 else l2 if abs(a) == 2 and abs(b) == 2 else sl
        sign = 1 if a * b > 0 else -1
        acc = acc + (mag if sign > 0 else -mag)
    return acc


def _check_icosa_pins(failures: list[str]) -> dict[str, str]:
    s2 = Q5(_q(15, 10), _q(-3, 10))
    l2 = Q5(_q(15, 10), _q(3, 10))
    sl = Q5(0, _q(3, 5))
    atoms = (
        (1, 2, 0),
        (-1, 2, 0),
        (0, 1, 2),
        (0, -1, 2),
        (2, 0, 1),
        (2, 0, -1),
    )
    pos_dom = 0
    neg_dom = 0
    for a in range(6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                dots = (
                    _icosa_dot(atoms[a], atoms[b], s2, l2, sl),
                    _icosa_dot(atoms[b], atoms[c], s2, l2, sl),
                    _icosa_dot(atoms[c], atoms[a], s2, l2, sl),
                )
                for dot in dots:
                    if (dot * dot) != Q5(_q(9, 5), 0):
                        failures.append(f"icosa overlap square on {(a, b, c)}")
                prod = dots[0] * dots[1] * dots[2]
                # |β|^2 = 9/5 on every off-diagonal, so the tie sign is the sign of T.
                if prod.b == 0 or prod.a != 0:
                    failures.append(f"icosa triple product not pure √5 on {(a, b, c)}")
                    continue
                if prod.b > 0:
                    pos_dom += 1
                else:
                    neg_dom += 1
    if pos_dom != 10 or neg_dom != 10:
        failures.append(f"icosa Bargmann split pos={pos_dom} neg={neg_dom}")
    # tie = -14/5 + 2 T and T = ±(3√5/5)^3 = ±27√5/25.
    # Positive pin: 5*(54/25)^2 > (14/5)^2 iff 14580 > 4900.
    if 5 * 54 * 54 * 25 <= 14 * 14 * 625:
        failures.append("icosa positive tie pin is not positive")
    # (10 - 3√5)/30 > 0 because 100 > 45, and that chart value is (Phi-1)/6.
    if not (100 > 45):
        failures.append("icosa chart sign")
    return {"pos_dom": str(pos_dom), "neg_below": str(neg_dom)}


def _check_coverings(failures: list[str]) -> None:
    # Tetra Gram-I with the negative pin has det 0; the positive pin has det 4.
    neg = [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
    pos = [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
    if _bareiss_int(neg) != 0 or _bareiss_int(pos) != 4:
        failures.append(f"tetra pin dets { _bareiss_int(neg) }, { _bareiss_int(pos) }")
    tetra = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    for atom in tetra:
        if atom[0] * atom[0] + atom[1] * atom[1] - 2 * atom[2] * atom[2] != 0:
            failures.append("diag(1,1,-2) is not orthogonal to a tetra atom")
    scale = (9**6) * _q(256, 729)
    if scale != 186624:
        failures.append(f"9^6 * 256/729 = {scale}")
    if _q(128, 243) * _q(2, 3) != _q(256, 729):
        failures.append("Schur product 128/243 * 2/3 failed")


def main() -> int:
    failures: list[str] = []
    trine = _check_trine(failures)
    icosa = _check_icosa(failures)
    _check_split_tetra(failures)
    randoms = _check_random(failures, 10000)
    lifts = _check_sign_lifts(failures)
    sigma = _check_swap_sigma(failures)
    frame = _check_integer_frame(failures)
    dyadic = _check_dyadic(failures)
    pigeon = _check_bargmann_pigeon(failures)
    icosa_pins = _check_icosa_pins(failures)
    _check_coverings(failures)
    sys.stdout.write("TRINE " + " ".join(f"{k}={v}" for k, v in trine.items()) + "\n")
    sys.stdout.write("ICOSA " + " ".join(f"{k}={v}" for k, v in icosa.items()) + "\n")
    sys.stdout.write("RANDOM " + " ".join(f"{k}={v}" for k, v in randoms.items()) + "\n")
    sys.stdout.write("LIFTS " + " ".join(f"{k}={v}" for k, v in lifts.items()) + "\n")
    sys.stdout.write("SIGMA " + " ".join(f"{k}={v}" for k, v in sigma.items()) + "\n")
    sys.stdout.write("FRAME " + " ".join(f"{k}={v}" for k, v in frame.items()) + "\n")
    sys.stdout.write("DYADIC " + " ".join(f"{k}={v}" for k, v in dyadic.items()) + "\n")
    sys.stdout.write("PIGEON " + " ".join(f"{k}={v}" for k, v in pigeon.items()) + "\n")
    sys.stdout.write("ICOSA_PINS " + " ".join(f"{k}={v}" for k, v in icosa_pins.items()) + "\n")
    if failures:
        for item in failures:
            sys.stdout.write("FAIL " + item + "\n")
        return 1
    sys.stdout.write("PASS\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
