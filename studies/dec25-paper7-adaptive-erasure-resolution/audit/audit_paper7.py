#!/usr/bin/env python3
"""Cross-family independent audit of Paper 7 adaptive-erasure resolution.

Zero shared code with deliverable scripts. Pure stdlib: fractions.Fraction, int.
No floats, no bare asserts. Deterministic output under -I -B, -I -O -B, -I -B -W error.

Verifies:
(a) Fixed-cut expectation eps_m = 1/(4m), adaptive blowup 2m (loss 1/2),
    exact 1/(2c) bound for c blocks, sharpness at c = 2m.
(b) Convex visibility-weight gap positivity iff non-affine on [1-b/F, 1].
(c) Brute-force F_5 enumeration: 125 triples, 625 quadruples, labels 0/t^2/t,
    energies 3/2, 4/3, 3/2, 25 fibers of size 5, plus 4 tampered negative controls.
"""

from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, gcd
import json
import sys


def check(cond, msg):
    if not cond:
        raise RuntimeError("AUDIT FAIL: " + msg)


# ============================================================
# (a) Fixed-cut expectation and adaptive blowup
# ============================================================

def hypergeom_pmf(N, K, n, i):
    """P(X=i) for Hypergeometric(N total, K success, n draws)."""
    if i < 0 or i > K or n - i > N - K or i > n:
        return Q(0)
    return Q(comb(K, i) * comb(N - K, n - i), comb(N, n))


def expected_abs_diff_hypergeom(N, K, n):
    """E[|X - X'|] for iid X,X' ~ Hypergeometric(N, K, n). Direct summation."""
    total = Q(0)
    for i in range(0, min(K, n) + 1):
        pi = hypergeom_pmf(N, K, n, i)
        if pi == 0:
            continue
        for j in range(0, min(K, n) + 1):
            pj = hypergeom_pmf(N, K, n, j)
            if pj == 0:
                continue
            total += pi * pj * abs(i - j)
    return total


def fixed_cut_max_expectation(k):
    """max over a of E[|X-X'|]/(2k) for the fixed-cut model.

    X ~ Hyp(2k, k, a) counts reds among a selected on side 1.
    X' ~ Hyp(2k, k, a) iid counts reds among a omitted on side 2.
    Loss = |X-X'|/(2k).
    """
    d = 2 * k
    best = Q(0)
    best_a = []
    for a in range(d + 1):
        e = expected_abs_diff_hypergeom(d, k, a)
        loss = e / d
        if loss > best:
            best = loss
            best_a = [a]
        elif loss == best:
            best_a.append(a)
    return best, best_a


def defect_numerator(k, r, b):
    """cap - min(k,r) - min(k,b) where cap = min(2k, r+b)."""
    cap = min(2 * k, r + b)
    return cap - min(k, r) - min(k, b)


def adaptive_max_defect(k, copies):
    """Max over all (r,b) with 0<=r,b<=2k of defect/(copies*2k)."""
    best = Q(0)
    best_rb = None
    for r in range(2 * k + 1):
        for b in range(2 * k + 1):
            num = defect_numerator(k, r, b)
            val = Q(num, copies * 2 * k)
            if val > best:
                best = val
                best_rb = (r, b)
    return best, best_rb


def verify_part_a():
    results = []
    for m in (1, 2, 3, 4):
        k = m * m + 1
        eps = Q(1, 4 * m)

        # Fixed-cut maximum expectation
        fixed_max, argmax = fixed_cut_max_expectation(k)
        check(fixed_max <= eps, f"m={m}: fixed_max {fixed_max} > eps {eps}")

        # Adaptive maximum (copies=1): should be 1/2
        adapt_max, adapt_rb = adaptive_max_defect(k, 1)
        check(adapt_max == Q(1, 2), f"m={m}: adaptive max {adapt_max} != 1/2")
        check(adapt_rb == (2 * k, 0) or adapt_rb == (0, 2 * k),
              f"m={m}: adaptive argmax {adapt_rb} not all-red or all-blue")

        # Blowup ratio
        ratio = adapt_max / eps
        check(ratio == 2 * m, f"m={m}: ratio {ratio} != {2*m}")

        # c-copy repair: max defect = 1/(2c)
        for c in (1, 2 * m - 1, 2 * m, 2 * m + 1):
            if c < 1:
                continue
            cmax, _ = adaptive_max_defect(k, c)
            expected = Q(1, 2 * c)
            check(cmax == expected, f"m={m},c={c}: max {cmax} != 1/(2c)={expected}")
            if c == 2 * m:
                check(cmax <= eps, f"m={m},c=2m: {cmax} > eps {eps}")
                check(cmax == eps, f"m={m},c=2m: {cmax} != eps (not sharp)")
            if c == 2 * m - 1 and c >= 1:
                check(cmax > eps, f"m={m},c=2m-1: {cmax} <= eps (should fail)")

        results.append({
            "m": m, "k": k, "eps": str(eps),
            "fixed_max": str(fixed_max), "argmax": argmax,
            "adaptive_max": str(adapt_max), "ratio": str(ratio),
            "c2m_max": str(Q(1, 4 * m)),
            "c2m_minus_1_max": str(Q(1, 2 * (2 * m - 1))) if 2 * m > 1 else "N/A",
        })
    return results


# ============================================================
# (b) Convex visibility-weight gap
# ============================================================

def visibility_gap(n, b, N, F, W):
    """Flat-gap G_W = (b/n)(S(x) - S(y)) where x=b/F, y=1/N.

    phi(u) = W(1-u), S(u) = (phi(u)-phi(0))/u.
    """
    x = Q(b, F)
    y = Q(1, N)

    def phi(u):
        return W(Q(1) - u)

    def S(u):
        return (phi(u) - phi(Q(0))) / u

    return Q(b, n) * (S(x) - S(y))


def is_affine_on(W, lo, hi, samples=20):
    """Check if W is affine on [lo, hi] by sampling."""
    pts = [lo + (hi - lo) * Q(i, samples) for i in range(samples + 1)]
    vals = [W(p) for p in pts]
    if len(pts) < 2:
        return True
    slope = (vals[1] - vals[0]) / (pts[1] - pts[0])
    for i in range(2, len(pts)):
        s = (vals[i] - vals[0]) / (pts[i] - pts[0])
        if s != slope:
            return False
    return True


def verify_part_b():
    results = []
    # Test cases: (n, b, N, F) -> x=b/F, interval [1-x, 1]
    cases = [(4, 2, 3, 5), (8, 4, 4, 12), (10, 3, 5, 11), (2, 1, 3, 2)]

    laws = {
        "affine_z": lambda z: z,           # affine everywhere -> gap=0
        "affine_2z+1": lambda z: 2 * z + 1,  # affine everywhere -> gap=0
        "square": lambda z: z * z,          # strictly convex -> gap>0
        "cubic": lambda z: z ** 3,          # strictly convex on [0,1] -> gap>0
        "hinge_in": lambda z: max(Q(0), Q(3, 4) - z),   # corner at 3/4
        "hinge_out": lambda z: max(Q(0), Q(1, 4) - z),  # corner at 1/4
    }

    for n, b, N, F in cases:
        x = Q(b, F)
        lo = Q(1) - x  # 1 - b/F
        hi = Q(1)
        row = {"n": n, "b": b, "N": N, "F": F, "interval": [str(lo), str(hi)]}
        for name, W in laws.items():
            gap = visibility_gap(n, b, N, F, W)
            affine = is_affine_on(W, lo, hi)
            # The theorem: gap > 0 iff W is nonaffine on [1-b/F, 1]
            # (for convex W; we test convex examples)
            row[name] = {"gap": str(gap), "affine_on_interval": affine}
            if name.startswith("affine"):
                check(gap == 0, f"affine {name} gap {gap} != 0 at {(n,b,N,F)}")
                check(affine, f"affine {name} detected nonaffine")
            if name in ("square", "cubic"):
                check(gap > 0, f"convex {name} gap {gap} <= 0 at {(n,b,N,F)}")
                check(not affine, f"convex {name} detected affine")
        results.append(row)

    # Specific sharp test: hinge with corner inside vs outside [1-x, 1]
    # For (n,b,N,F)=(4,2,3,5): x=2/5, interval [3/5, 1]
    # hinge_in has corner at 3/4 which is in [3/5, 1] -> nonaffine -> gap>0
    # hinge_out has corner at 1/4 which is NOT in [3/5, 1] -> affine on interval -> gap=0
    n, b, N, F = 4, 2, 3, 5
    x = Q(b, F)
    lo = Q(1) - x
    g_in = visibility_gap(n, b, N, F, laws["hinge_in"])
    g_out = visibility_gap(n, b, N, F, laws["hinge_out"])
    check(g_in > 0, f"hinge_in gap {g_in} <= 0 (corner inside interval)")
    check(g_out == 0, f"hinge_out gap {g_out} != 0 (corner outside interval)")

    # Verify the secant condition: gap>0 iff y*phi(x)-y*phi(0) > x*phi(y)-x*phi(0)
    # i.e., y*(phi(x)-phi(0)) > x*(phi(y)-phi(0))
    for name, W in laws.items():
        def phi(u):
            return W(Q(1) - u)
        x = Q(b, F)
        y = Q(1, N)
        lhs = y * (phi(x) - phi(Q(0)))
        rhs = x * (phi(y) - phi(Q(0)))
        gap = visibility_gap(n, b, N, F, W)
        check((gap > 0) == (lhs > rhs),
              f"secant condition mismatch for {name}: gap={gap}, lhs={lhs}, rhs={rhs}")

    return results


# ============================================================
# (c) F_5 brute-force enumeration
# ============================================================

def rank_mod5(rows):
    """Rank of a list of vectors over F_5 via Gaussian elimination."""
    rows = [list(r) for r in rows]
    if not rows:
        return 0
    ncols = len(rows[0])
    pivot_cols = set()
    r = 0
    for c in range(ncols):
        # Find a row with nonzero entry in column c
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] % 5 != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], -1, 5)
        rows[r] = [(x * inv) % 5 for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % 5 != 0:
                factor = rows[i][c]
                rows[i] = [(a - factor * b) % 5 for a, b in zip(rows[i], rows[r])]
        pivot_cols.add(c)
        r += 1
        if r == len(rows):
            break
    return len(pivot_cols)


def max_collinear_subset(vectors):
    """Max size of subset of vectors lying in a common 2D subspace of F_5^3.

    A subset lies in a 2D subspace iff its rank is <= 2.
    """
    n = len(vectors)
    best = 1
    for size in range(n, 1, -1):
        for idxs in combinations(range(n), size):
            subset = [vectors[i] for i in idxs]
            if rank_mod5(subset) <= 2:
                return size
    return best


def lcm_slopes(d0, d1, d2, d3):
    """Least concave majorant slopes (s1,s2,s3) for points (0,d0),(1,d1),(2,d2),(3,d3).

    Minimizes (s1, s1+s2, s1+s2+s3) lexicographically subject to:
      s1 >= s2 >= s3, s1 >= d1-d0, s1+s2 >= d2-d0, s1+s2+s3 >= d3-d0.
    Returns slopes relative to d0 (i.e., actual slopes of the majorant).
    """
    # Shift so d0=0
    a1 = d1 - d0
    a2 = d2 - d0
    a3 = d3 - d0

    best = None
    # Brute-force over rational candidates: s1 is determined by constraints
    # The LCM slopes are among: a1, a2/2, a3/3, (a2-a1), (a3-a1)/2, (a3-a2), etc.
    # We solve the LP exactly by considering the dual.
    # For 3 variables with simple constraints, enumerate vertex solutions.

    candidates_s1 = set()
    candidates_s1.add(a1)
    candidates_s1.add(a3 / 3)
    candidates_s1.add(a2 / 2)
    # s1 could also be determined by s1 = s2 = s3 = a3/3, or s1 = a1 with s2 from a2
    # Add intersection points
    for s1 in list(candidates_s1):
        # Given s1, min s2 = max(a2 - s1, (a3 - s1)/2) subject to s2 <= s1
        s2_lower = max(a2 - s1, (a3 - s1) / 2)
        if s2_lower <= s1:
            candidates_s1.add(s1)  # already there
    # Also try s1 from the constraint s1 = s2 (boundary)
    # If s1 = s2, then 2*s1 >= a2, 3*s1 >= a3, s1 >= a1
    s1_eq = max(a1, a2 / 2, a3 / 3)
    candidates_s1.add(s1_eq)

    best_slopes = None
    best_key = None
    for s1 in candidates_s1:
        if s1 < a1:
            continue
        # Min s2 given s1
        s2_min = max(a2 - s1, (a3 - s1) / 2)
        if s2_min > s1:
            continue
        s2 = s2_min
        # Min s3 given s1, s2
        s3_min = a3 - s1 - s2
        if s3_min > s2:
            continue
        s3 = max(s3_min, Q(-10**9))  # can be negative? No, slopes of majorant of nonnegative data
        # Actually s3 can be anything <= s2 as long as sum >= a3
        # To minimize f(3) = s1+s2+s3, we want s3 as small as possible: s3 = a3 - s1 - s2
        # But s3 must be <= s2. If a3-s1-s2 > s2, infeasible.
        s3 = a3 - s1 - s2
        if s3 > s2:
            continue
        # Check concavity
        if not (s1 >= s2 >= s3):
            continue
        # Check dominance
        if s1 < a1 or s1 + s2 < a2 or s1 + s2 + s3 < a3:
            continue
        key = (s1, s1 + s2, s1 + s2 + s3)
        if best_key is None or key < best_key:
            best_key = key
            best_slopes = (s1, s2, s3)

    if best_slopes is None:
        raise RuntimeError(f"No valid LCM found for d=({d0},{d1},{d2},{d3})")
    return best_slopes


def energy_from_K(K, n):
    """Energy = 4/3 + (3/2)*max(0, K/n - 2/3)^2.  (Equation 8 of report.)"""
    a = Q(K, n)
    excess = max(Q(0), a - Q(2, 3))
    return Q(4, 3) + Q(3, 2) * excess * excess


def energy_from_lcm(K, n):
    """Compute energy via explicit LCM construction (independent of formula)."""
    d0 = Q(0)
    d1 = Q(K, n)
    d2 = Q(1) + Q(1, n)
    d3 = Q(2)
    s1, s2, s3 = lcm_slopes(d0, d1, d2, d3)
    return s1 * s1 + s2 * s2 + s3 * s3


def fiber_check(t, w):
    """Verify the observation map has 25 fibers of size 5 each.

    For (v,x,y) in F_5^3, map to ((x - v/t) mod 5, (y - w*v/t) mod 5).
    Each of the 25 outputs should have exactly 5 preimages.
    """
    t_inv = pow(t, -1, 5)
    hist = {}
    for v in range(5):
        for x in range(5):
            for y in range(5):
                m = (v * t_inv) % 5
                key = ((x - m) % 5, (y - w * m) % 5)
                hist[key] = hist.get(key, 0) + 1
    return len(hist) == 25 and all(c == 5 for c in hist.values())


def verify_part_c():
    results = {}

    # Fiber size check for all (t,w) with t nonzero
    fiber_ok = True
    for t in (1, 2, 3, 4):
        for w in range(5):
            if not fiber_check(t, w):
                fiber_ok = False
    check(fiber_ok, "fiber size check failed")
    results["fibers"] = {"cells": 25, "fiber_size": 5, "all_20_params_ok": fiber_ok}

    # Labels: t = (1, -1, 2) = (1, 4, 2) mod 5 for triples
    #         t = (1, -1, 2, -2) = (1, 4, 2, 3) mod 5 for quadruples
    labels3 = (1, 4, 2)
    labels4 = (1, 4, 2, 3)

    # --- Triples: all 125 assignments of (w1, w2, w3) ---
    triple_counts = {}
    triple_examples = {}
    for w1, w2, w3 in product(range(5), repeat=3):
        ws = (w1, w2, w3)
        vectors = [(labels3[i], 1, ws[i]) for i in range(3)]
        K = max_collinear_subset(vectors)
        e_formula = energy_from_K(K, 3)
        e_lcm = energy_from_lcm(K, 3)
        check(e_formula == e_lcm,
              f"triple {ws}: formula {e_formula} != lcm {e_lcm} (K={K})")
        key = str(e_formula)
        triple_counts[key] = triple_counts.get(key, 0) + 1

        # Record specific examples
        if ws == (0, 0, 0):
            triple_examples["zero"] = {"K": K, "energy": str(e_formula)}
        if ws == (1, 1, 4):  # w_i = t_i^2 mod 5: 1^2=1, 4^2=1, 2^2=4
            triple_examples["quadratic"] = {"K": K, "energy": str(e_formula)}
        if ws == (1, 4, 2):  # w_i = t_i: linear label
            triple_examples["linear"] = {"K": K, "energy": str(e_formula)}

    # Verify distribution: 25 with energy 3/2, 100 with energy 4/3
    check(triple_counts.get("3/2", 0) == 25,
          f"triples: expected 25 at 3/2, got {triple_counts.get('3/2', 0)}")
    check(triple_counts.get("4/3", 0) == 100,
          f"triples: expected 100 at 4/3, got {triple_counts.get('4/3', 0)}")
    check(sum(triple_counts.values()) == 125, "triples: total != 125")

    # Verify specific examples
    check(triple_examples["zero"]["energy"] == "3/2", "zero label energy != 3/2")
    check(triple_examples["quadratic"]["energy"] == "4/3", "quadratic label energy != 4/3")
    check(triple_examples["linear"]["energy"] == "3/2", "linear label energy != 3/2")
    check(triple_examples["zero"]["K"] == 3, "zero label K != 3")
    check(triple_examples["quadratic"]["K"] == 2, "quadratic label K != 2")
    check(triple_examples["linear"]["K"] == 3, "linear label K != 3")

    results["triples"] = {
        "counts": triple_counts,
        "examples": triple_examples,
        "total": 125,
    }

    # --- Quadruples: all 625 assignments of (w1, w2, w3, w4) ---
    quad_counts = {}
    for w1, w2, w3, w4 in product(range(5), repeat=4):
        ws = (w1, w2, w3, w4)
        vectors = [(labels4[i], 1, ws[i]) for i in range(4)]
        K = max_collinear_subset(vectors)
        e_formula = energy_from_K(K, 4)
        e_lcm = energy_from_lcm(K, 4)
        check(e_formula == e_lcm,
              f"quad {ws}: formula {e_formula} != lcm {e_lcm} (K={K})")
        key = str(e_formula)
        quad_counts[key] = quad_counts.get(key, 0) + 1

    # Verify distribution: 25 at 3/2, 400 at 43/32, 200 at 4/3
    check(quad_counts.get("3/2", 0) == 25,
          f"quads: expected 25 at 3/2, got {quad_counts.get('3/2', 0)}")
    check(quad_counts.get("43/32", 0) == 400,
          f"quads: expected 400 at 43/32, got {quad_counts.get('43/32', 0)}")
    check(quad_counts.get("4/3", 0) == 200,
          f"quads: expected 200 at 4/3, got {quad_counts.get('4/3', 0)}")
    check(sum(quad_counts.values()) == 625, "quads: total != 625")

    results["quadruples"] = {
        "counts": quad_counts,
        "total": 625,
    }

    return results


# ============================================================
# Negative controls (must FAIL)
# ============================================================

def negative_controls():
    """Four tampered controls that MUST be rejected."""
    rejected = []

    # Control 1: duplicate evaluation point breaks Vandermonde independence
    def control_duplicate():
        # Two identical primes means two identical evaluation rows -> rank drops
        rows = [[1, 2, 4], [1, 2, 4], [1, 3, 4]]  # first two identical
        r = rank_mod5(rows)
        check(r == 3, "duplicate rows should drop rank")
    try:
        control_duplicate()
        raise RuntimeError("CONTROL 1 ACCEPTED (BAD)")
    except RuntimeError as e:
        if "AUDIT FAIL" in str(e):
            rejected.append("duplicate_evaluation_point")
        else:
            raise

    # Control 2: fixed mean passed off as uniform bound
    def control_fixed_as_uniform():
        m = 2
        k = m * m + 1
        eps = Q(1, 4 * m)
        fixed_max, _ = fixed_cut_max_expectation(k)
        adapt_max, _ = adaptive_max_defect(k, 1)
        # Claim: adaptive max <= eps (false: adaptive max = 1/2 > eps)
        check(adapt_max <= eps, "adaptive max exceeds fixed-cut bound")
    try:
        control_fixed_as_uniform()
        raise RuntimeError("CONTROL 2 ACCEPTED (BAD)")
    except RuntimeError as e:
        if "AUDIT FAIL" in str(e):
            rejected.append("fixed_mean_passed_off_as_uniform")
        else:
            raise

    # Control 3: undersized repair (c < 2m) claimed sufficient
    def control_undersized_repair():
        m = 3
        k = m * m + 1
        eps = Q(1, 4 * m)
        c = 2 * m - 1  # one short of sharp threshold
        cmax, _ = adaptive_max_defect(k, c)
        check(cmax <= eps, f"c={c} repair achieves eps (false)")
    try:
        control_undersized_repair()
        raise RuntimeError("CONTROL 3 ACCEPTED (BAD)")
    except RuntimeError as e:
        if "AUDIT FAIL" in str(e):
            rejected.append("undersized_repair")
        else:
            raise

    # Control 4: affine labels passed off as independent (energy 4/3 instead of 3/2)
    def control_affine_as_independent():
        labels3 = (1, 4, 2)
        ws = (1, 4, 2)  # w_i = t_i (linear/affine label)
        vectors = [(labels3[i], 1, ws[i]) for i in range(3)]
        K = max_collinear_subset(vectors)
        e = energy_from_K(K, 3)
        # Claim: affine labels give energy 4/3 (false: they give 3/2, same as zero)
        check(e == Q(4, 3), "affine labels should give 4/3 (false)")
    try:
        control_affine_as_independent()
        raise RuntimeError("CONTROL 4 ACCEPTED (BAD)")
    except RuntimeError as e:
        if "AUDIT FAIL" in str(e):
            rejected.append("affine_labels_passed_off_as_independent")
        else:
            raise

    check(len(rejected) == 4, f"expected 4 rejections, got {len(rejected)}")
    return rejected


# ============================================================
# Main
# ============================================================

def main():
    out = {"audit": "paper7_adaptive_erasure", "verdict": "PENDING"}

    part_a = verify_part_a()
    out["part_a_fixed_cut"] = part_a

    part_b = verify_part_b()
    out["part_b_visibility"] = part_b

    part_c = verify_part_c()
    out["part_c_finite_field"] = part_c

    controls = negative_controls()
    out["negative_controls_rejected"] = controls

    out["verdict"] = "ALL_CHECKS_PASSED"
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
