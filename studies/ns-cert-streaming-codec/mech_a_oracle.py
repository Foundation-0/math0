#!/usr/bin/env python3
"""Predicates for the multi-zone tail lift.

The Python certificate locks a single tail level. The Lean structure
PieceWeights is indexed by the sizes of the epsilon and mu families, so it
already allows more than one piece. These predicates are the J = 1 rules and
the lifted rules. J = 1 inputs take the same yes/no answer under both.

Coercivity uses the multiplier gap from CoerciveChallenge.lean: the pairing
of the force with the multiplier, minus c times the weighted energy, minus
c_mu times the seminorm, minus the actuator pairings. The published coercivity
constant is 3/50. On the strict exterior of the forcing support the force
term is zero.

The transport floor below is a normalization (Omega1 = 1, force scale |y|/2).
It is not the measured Omega1 of the certified run.
"""

from __future__ import annotations

import math
from fractions import Fraction


FORCING_RADIUS = 165
L_STAR = 78
C_BUDGET = Fraction(3, 50)
C_MU = Fraction(1, 10)
NAIVE_PORT_FILES = 75799
DATA_FILES = 80670
N_CELLS = 2548
H0 = 40960
LMAX = 15


def check(cond, msg):
    if not cond:
        raise SystemExit("CHECK_FAIL: " + msg)


def tail_level(levels, value):
    """Count of levels strictly below value. Same rule as TailEnclosures.level."""
    return sum(1 for level in levels if value > level)


def forcing_gate_locked(levels, en, ell):
    """Original gate: every forcing mode lies in the diamond of levels[0]."""
    return abs(ell) <= levels[0] and abs(ell - en) <= levels[0]


def forcing_gate(levels, en, ell):
    """Lifted gate: the diamond of the highest piece.

    With one level the highest piece is levels[0], so the answer matches
    forcing_gate_locked.
    """
    level = levels[-1]
    return abs(ell) <= level and abs(ell - en) <= level


def zone_admissible(levels, zones, tops, exterior):
    """Cell zones that the lifted admissible-charge gate accepts.

    exterior[i] is true when the closest corner of cell i satisfies
    rho^2 + z^2 > 165^2. A one-level table ignores that flag and keeps the
    original rule: every zone is 1 and every top equals the only level.
    """
    if len(levels) < 1:
        return False
    if not (len(zones) == len(tops) == len(exterior)):
        return False
    if len(levels) == 1:
        return all(zone == 1 for zone in zones) and all(top == levels[0] for top in tops)
    highest = len(levels)
    for zone, top, is_exterior in zip(zones, tops, exterior):
        if not (1 <= zone <= highest and top == levels[zone - 1]):
            return False
        if (not is_exterior) and zone != highest:
            return False
    return True


def multiplier_gap(period_pairing, weighted_energy, seminorm_sq, actuator_pairings, c, c_mu):
    """PieceWeights.multiplierGap on exact rationals.

    actuator_pairings holds the products kappa_i * periodPairing(act_i, M).
    """
    cross = sum((Fraction(term) for term in actuator_pairings), Fraction(0))
    return (
        Fraction(period_pairing)
        - Fraction(c) * Fraction(weighted_energy)
        - Fraction(c_mu) * Fraction(seminorm_sq)
        - cross
    )


def minimal_transport_k(radius_sq_num, scale_sq):
    """Smallest integer k >= 1 with 800 k^2 scale_sq >= 3 radius_sq_num.

    Under the unit normalization this is G >= 3/50 for G = 16 k^2 / |y|^2.
    radius_sq_num / scale_sq is |y|^2.
    """
    check(radius_sq_num > 0, "radius_sq")
    check(scale_sq > 0, "scale_sq")
    lo = 1
    hi = 1
    while 800 * hi * hi * scale_sq < 3 * radius_sq_num:
        hi *= 2
        check(hi <= (1 << 24), "transport k overflow")
    while lo < hi:
        mid = (lo + hi) // 2
        if 800 * mid * mid * scale_sq >= 3 * radius_sq_num:
            hi = mid
        else:
            lo = mid + 1
    check(800 * lo * lo * scale_sq >= 3 * radius_sq_num, "k below the gate")
    if lo > 1:
        check(800 * (lo - 1) * (lo - 1) * scale_sq < 3 * radius_sq_num, "k not minimal")
    return lo


def surplus(radius_sq_num, scale_sq, k):
    """G - c = (800 k^2 scale_sq - 3 radius_sq) / (50 radius_sq)."""
    num = 800 * k * k * scale_sq - 3 * radius_sq_num
    den = 50 * radius_sq_num
    return Fraction(num, den)


def cell_kind(level, i, j, h0=H0, radius=FORCING_RADIUS):
    """Interior, strict exterior, or straddle of the circle |y| = radius.

    Coordinates are the dyadic square [i, i+1] x [j, j+1] at this level
    inside the quarter square [0, h0]^2. The test is exact integer arithmetic.
    Strict exterior means the closest corner is outside the circle.
    """
    scale = 1 << level
    close = (i * h0) * (i * h0) + (j * h0) * (j * h0)
    far = ((i + 1) * h0) * ((i + 1) * h0) + ((j + 1) * h0) * ((j + 1) * h0)
    bound = radius * radius * scale * scale
    if far <= bound:
        return "interior"
    if close > bound:
        return "exterior"
    return "straddle"


def corner_on_circle(level, i, j, h0=H0, radius=FORCING_RADIUS):
    scale = 1 << level
    bound = radius * radius * scale * scale
    for di in (0, 1):
        for dj in (0, 1):
            dist = ((i + di) * h0) * ((i + di) * h0) + ((j + dj) * h0) * ((j + dj) * h0)
            if dist == bound:
                return True
    return False


def dyadic_terms(value):
    """Return (numerator, exponent) for a finite nonnegative float64.

    The stored value equals numerator * 2**exponent. None means the value
    is not a proven exterior corner.
    """
    value = float(value)
    if not math.isfinite(value) or value < 0.0:
        return None
    if value == 0.0:
        return 0, 0
    mant, exp = math.frexp(value)
    scaled = mant * float(1 << 53)
    num = int(scaled)
    if scaled != num:
        return None
    return num, exp - 53


def dyadic_outside(rho, z, radius=FORCING_RADIUS):
    """Exact rho**2 + z**2 > radius**2 for float64 dyadic rationals.

    Products are Python integers. A square that rounds across the circle
    in float64 cannot change the class. Equality stays inside the disk.
    """
    pr = dyadic_terms(rho)
    pz = dyadic_terms(z)
    if pr is None or pz is None:
        return False
    rn, re = pr
    zn, ze = pz
    er, ez = 2 * re, 2 * ze
    shift = min(er, ez, 0)
    left = rn * rn * (1 << (er - shift)) + zn * zn * (1 << (ez - shift))
    right = radius * radius * (1 << (-shift))
    return left > right


def within_ulps(left, right, n_ulps):
    if left == right:
        return True
    if math.isnan(left) or math.isnan(right):
        return False
    step = left
    for _ in range(n_ulps):
        step = math.nextafter(step, right)
        if step == right:
            return True
    return False


def self_check():
    """J = 1 agreement, exterior admission, and the coercivity gap."""
    report = {}
    j1_cases = 0
    for level in (0, 1, 7, 78):
        levels = [level]
        tops_choices = [level]
        if level > 0:
            tops_choices.append(level - 1)
        tops_choices.append(level + 1)
        for n_cells in (0, 1, 2):
            zones_space = []

            def fill(acc):
                if len(acc) == n_cells:
                    zones_space.append(tuple(acc))
                    return
                for zone in (0, 1, 2):
                    acc.append(zone)
                    fill(acc)
                    acc.pop()

            fill([])
            top_space = []

            def fill_tops(acc):
                if len(acc) == n_cells:
                    top_space.append(tuple(acc))
                    return
                for top in tops_choices:
                    acc.append(top)
                    fill_tops(acc)
                    acc.pop()

            fill_tops([])
            for zones in zones_space:
                for tops in top_space:
                    for flag in (False, True):
                        exterior = tuple(flag for _ in range(n_cells))
                        old = (
                            len(levels) == 1
                            and all(zone == 1 for zone in zones)
                            and all(top == levels[0] for top in tops)
                        )
                        new = zone_admissible(levels, zones, tops, exterior)
                        check(old == new, "J=1 zone gate drifted")
                        j1_cases += 1
        span = range(-2, level + 3)
        for en in span:
            for ell in span:
                check(
                    forcing_gate(levels, en, ell) == forcing_gate_locked(levels, en, ell),
                    "J=1 forcing gate drifted at %s,%s" % (en, ell),
                )
                j1_cases += 1
    report["j1_cases"] = j1_cases

    low, high = 40, 78
    levels = [low, high]
    check(tail_level(levels, low) == 0, "low piece index")
    check(tail_level(levels, low + 1) == 1, "just above the low piece")
    check(tail_level(levels, high + 1) == 2, "above the high piece")
    check(tail_level([high], high + 1) == 1, "one-level tail index")
    check(all(tail_level([high], value) == 0 for value in range(high + 1)), "resolved class")

    rejected = 0
    accepted = 0
    for en in range(-high - 1, high + 2):
        for ell in range(-high - 1, high + 2):
            new_ok = forcing_gate(levels, en, ell)
            old_ok = forcing_gate_locked(levels, en, ell)
            in_high = abs(ell) <= high and abs(ell - en) <= high
            in_low = abs(ell) <= low and abs(ell - en) <= low
            check(new_ok == in_high, "high diamond")
            check(old_ok == in_low, "low diamond")
            if in_high and not in_low:
                check(new_ok and not old_ok, "outer mode of the high piece")
                rejected += 1
            if new_ok:
                accepted += 1
    check(rejected > 0, "no mode sits between the two diamonds")
    report["modes_rejected_by_old_gate_only"] = rejected
    report["modes_accepted_by_new_gate"] = accepted

    check(
        zone_admissible(levels, [1], [low], [True]),
        "exterior cell on the low zone",
    )
    check(
        zone_admissible(levels, [2], [high], [False]),
        "cell that meets the ball on the high zone",
    )
    check(
        not zone_admissible(levels, [1], [low], [False]),
        "cell that meets the ball on the low zone",
    )
    check(
        not zone_admissible(levels, [2], [low], [True]),
        "top does not match the zone",
    )
    check(
        not zone_admissible(levels, [0], [low], [True]),
        "zone 0",
    )
    check(
        zone_admissible([high], [1], [high], [True]),
        "one-level exterior cell",
    )
    check(
        not zone_admissible([high], [2], [high], [True]),
        "one-level rejects zone 2",
    )

    gap_exterior = multiplier_gap(1, 1, 0, [], C_BUDGET, C_MU)
    gap_actuator = multiplier_gap(1, 1, 0, [Fraction(1, 10)], C_BUDGET, C_MU)
    check(gap_exterior == Fraction(47, 50), "exterior gap %s" % gap_exterior)
    check(gap_actuator == Fraction(21, 25), "actuator gap %s" % gap_actuator)
    check(gap_exterior - gap_actuator == Fraction(1, 10), "zero force drops the actuator term")
    check(gap_exterior > 0 and gap_actuator > 0, "both gaps positive")
    gap_float = 1.0 - float(C_BUDGET) * 1.0 - float(C_MU) * 0.0
    check(within_ulps(gap_float, float(gap_exterior), 2), "float gap %s" % gap_float)

    radius = FORCING_RADIUS + 1
    k = minimal_transport_k(radius * radius, 1)
    check(k == 11, "k at radius 166 is %s" % k)
    margin = surplus(radius * radius, 1, k)
    check(margin == Fraction(14132, 1377800), "margin %s" % margin)
    check(margin == Fraction(3533, 344450), "reduced margin %s" % margin)
    check(margin > 0, "margin vanished")
    check(surplus(radius * radius, 1, k - 1) < 0, "smaller k still clears")
    margin_float = (800.0 * k * k - 3.0 * radius * radius) / (50.0 * radius * radius)
    check(within_ulps(margin_float, float(margin), 2), "float margin %s" % margin_float)
    check(margin_float > 0.0, "float margin sign")

    rho_hex = float.fromhex("0x1.d2b0c30200317p+6")
    z_hex = float.fromhex("0x1.d2b0c30200315p+6")
    check(dyadic_outside(rho_hex, z_hex), "hex corner failed the exact outside test")
    check((rho_hex * rho_hex + z_hex * z_hex) <= (165.0 * 165.0), "float hex corner")
    check(not dyadic_outside(165.0, 0.0), "corner on the circle")
    check(dyadic_outside(math.nextafter(165.0, math.inf), 0.0), "corner just outside")
    check(not dyadic_outside(-1.0, 200.0), "negative corner")
    check(not dyadic_outside(float("nan"), 0.0), "nan corner")
    check(not dyadic_outside(float("inf"), 0.0), "infinite corner")

    report["gap_exterior"] = str(gap_exterior)
    report["gap_actuator"] = str(gap_actuator)
    report["margin_166"] = str(margin)
    report["status"] = "PASS"
    return report


def main():
    report = self_check()
    for key in sorted(report):
        print("%s=%s" % (key, report[key]))


if __name__ == "__main__":
    main()
