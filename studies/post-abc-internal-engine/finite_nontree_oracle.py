#!/usr/bin/env python3
"""Exact rational checks for a four-point metric and log-volume examples.

The checks comprise a valuation-distance control, an explicit four-point
violation, discrete log-volume experiments, an exact multiplicative ratio,
and a perturbation enumeration. Only the explicit witness (Test 2) is a certified
metric violation; Tests 3-4 concern candidate distances that need not be metrics.
All comparisons use exact rational arithmetic.
"""

from fractions import Fraction
import math
import sys
from itertools import product

# ============================================================================
# Four-point condition checker
# ============================================================================

def check_four_point(d):
    """Check d02+d13 <= max(d01+d23, d03+d12) for 4x4 matrix d."""
    d01, d02, d03 = d[0][1], d[0][2], d[0][3]
    d12, d13, d23 = d[1][2], d[1][3], d[2][3]
    diag = d02 + d13
    s1 = d01 + d23
    s2 = d03 + d12
    mx = max(s1, s2)
    return {
        "d01": d01, "d02": d02, "d03": d03,
        "d12": d12, "d13": d13, "d23": d23,
        "diag": diag, "s1": s1, "s2": s2, "max_side": mx,
        "violates": diag > mx,
        "slack": diag - mx,
    }


def check_four_point_symmetric(d):
    """Order-independent four-point test: the largest of the three pairing sums must be
    attained at least twice. Returns (sorted sums descending, violates)."""
    sums = sorted([d[0][1] + d[2][3], d[0][2] + d[1][3], d[0][3] + d[1][2]], reverse=True)
    return sums, sums[0] != sums[1]


def check_triangle(d, n=4):
    """Verify triangle inequality for all triples."""
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if d[i][j] > d[i][k] + d[k][j]:
                    return False, (i, j, k)
    return True, None


# ============================================================================
# (a) Negative control: valuation-distance control
# ============================================================================

def padic_valuation(n, p):
    if n == 0:
        return 0
    v = 0
    n = abs(n)
    while n % p == 0:
        n //= p
        v += 1
    return v


def padic_distance_matrix(numbers, primes):
    """d(i,j) = sum_p |v_p(a_i) - v_p(a_j)| for the selected primes."""
    n = len(numbers)
    d = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            dist = Fraction(0)
            for p in primes:
                vi = padic_valuation(numbers[i], p)
                vj = padic_valuation(numbers[j], p)
                dist += Fraction(abs(vi - vj))
            d[i][j] = dist
    return d


# ============================================================================
# (c) Engine mechanism: Discrete log-volume pair distances
# ============================================================================

def pair_log_volume(beta, r, vals, probs):
    """
    E[max(X + beta, r)] for discrete X taking values vals with probs probs.
    This is the 'pairLogVolume' from New/Model/Gaussian/LogVolume/Basic.lean.
    Convex in (beta, r) as a weighted sum of maxima.
    """
    total = Fraction(0)
    for v, p in zip(vals, probs):
        total += p * max(v + beta, r)
    return total


def logvolume_metric_distance(label_i, label_j, vals, probs):
    """
    Distance between labels (beta_i, r_i) and (beta_j, r_j) derived from
    the Gaussian log-volume structure.

    The cross term gives the following candidate distance:

      d((b1,r1), (b2,r2)) = |LV(b1, r1) - LV(b2, r2)| + |LV(b1, r2) - LV(b2, r1)|

    where LV(beta, r) = E[max(X + beta, r)]. Metric properties are checked
    separately for each example.
    """
    b1, r1 = label_i
    b2, r2 = label_j
    lv11 = pair_log_volume(b1, r1, vals, probs)
    lv22 = pair_log_volume(b2, r2, vals, probs)
    lv12 = pair_log_volume(b1, r2, vals, probs)
    lv21 = pair_log_volume(b2, r1, vals, probs)
    return abs(lv11 - lv22) + abs(lv12 - lv21)


def logvolume_distance_matrix(labels, vals, probs):
    n = len(labels)
    d = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                d[i][j] = logvolume_metric_distance(labels[i], labels[j], vals, probs)
    return d


# ============================================================================
# (b) Explicit metric violating the four-point condition
# ============================================================================

def make_distance_matrix(dist_dict, n=4):
    d = [[Fraction(0)] * n for _ in range(n)]
    for (i, j), v in dist_dict.items():
        d[i][j] = v
        d[j][i] = v
    return d


# ============================================================================
# Main test suite
# ============================================================================

def run_tests():
    results = []
    print("=" * 70)
    print("EXACT RATIONAL ORACLE: Finite Non-Tree Witness")
    print("=" * 70)
    print()

    # ------------------------------------------------------------------
    # Test 1: valuation distances (selected negative control)
    # ------------------------------------------------------------------
    print("Test 1: L1 valuation distances (checker discrimination on two examples)")
    print("-" * 50)
    # The L1 valuation distance is NOT tree-like in general. [2,3,6,30] over primes
    # [2,3,5,7] satisfies the four-point condition, while [1,2,3,6] over primes [2,3]
    # reproduces exactly the C4 metric (pairing sums 4, 2, 2). Both outcomes are asserted,
    # so this test fails if the checker cannot tell the two cases apart.
    t1_ok = True
    for nums, primes, expect_violation, expect_sums in (
            ([2, 3, 6, 30], [2, 3, 5, 7], False, [3, 3, 3]),
            ([1, 2, 3, 6], [2, 3], True, [4, 2, 2])):
        d = padic_distance_matrix(nums, primes)
        sums, violates = check_four_point_symmetric(d)
        tri_ok, _ = check_triangle(d)
        print(f"  numbers={nums} primes={primes}")
        print(f"  pairing sums (descending)={[int(x) for x in sums]}  triangle_ok={tri_ok}  "
              f"violates={violates} (expected {expect_violation})")
        t1_ok = (t1_ok and tri_ok and violates == expect_violation
                 and [int(x) for x in sums] == expect_sums)
    ok = t1_ok
    results.append(("T1_valuation_examples", ok,
                    "pairing sums [3,3,3] accepted; [4,2,2] (C4 metric) rejected"))
    print(f"  [{'PASS' if ok else 'FAIL'}] Checker accepts the first example and rejects the second")
    print()

    # ------------------------------------------------------------------
    # Test 2: Explicit metric violation (POSITIVE TEST)
    # ------------------------------------------------------------------
    print("Test 2: Explicit metric violating four-point (positive test)")
    print("-" * 50)
    # d01=d23=1, d03=d12=1, d02=d13=2
    # Triangle: d02 <= d01+d12 = 2 OK, d02 <= d03+d23 = 2 OK, etc.
    # Four-point: d02+d13 = 4 > max(1+1, 1+1) = 2.  Slack = 2.
    dists = {
        (0, 1): Fraction(1), (0, 2): Fraction(2), (0, 3): Fraction(1),
        (1, 2): Fraction(1), (1, 3): Fraction(2), (2, 3): Fraction(1),
    }
    d = make_distance_matrix(dists)
    r = check_four_point(d)
    tri_ok, bad = check_triangle(d)
    print(f"  distances={dists}")
    print(f"  d02+d13={r['diag']}  max(sides)={r['max_side']}  slack={r['slack']}")
    print(f"  triangle_ok={tri_ok}  violates={r['violates']}")
    ok = r['violates'] and tri_ok and r['slack'] == Fraction(2)
    results.append(("T2_metric_violation", ok,
                    f"slack={r['slack']}, tri={tri_ok}"))
    print(f"  [{'PASS' if ok else 'FAIL'}] Valid metric breaks four-point")
    print()

    # ------------------------------------------------------------------
    # Test 3: Gaussian log-volume distances (ENGINE MECHANISM)
    # ------------------------------------------------------------------
    print("Test 3: Discrete log-volume pair distances")
    print("-" * 50)
    # Discrete centered distribution approximating Gaussian:
    # values -2,-1,0,1,2 with binomial-like probs
    vals = [Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(2)]
    probs = [Fraction(1, 16), Fraction(1, 4), Fraction(3, 8), Fraction(1, 4), Fraction(1, 16)]

    # Choose a rectangular set of labels.
    # Evaluate the cross term together with the direct difference.
    labels = [
        (Fraction(0), Fraction(0)),   # 0: (beta=0, r=0)
        (Fraction(2), Fraction(0)),   # 1: (beta=2, r=0)
        (Fraction(0), Fraction(2)),   # 2: (beta=0, r=2)
        (Fraction(2), Fraction(2)),   # 3: (beta=2, r=2)
    ]
    d = logvolume_distance_matrix(labels, vals, probs)
    r = check_four_point(d)
    tri_ok, bad = check_triangle(d)
    print(f"  labels={labels}")
    print(f"  d02+d13={r['diag']}={float(r['diag']):.6f}")
    print(f"  d01+d23={r['s1']}={float(r['s1']):.6f}")
    print(f"  d03+d12={r['s2']}={float(r['s2']):.6f}")
    print(f"  slack={r['slack']}={float(r['slack']):.6f}  violates={r['violates']}")
    print(f"  triangle_ok={tri_ok}")
    # Exact values for this fixed label set, asserted so that any change is detected.
    # For this label set the four-point inequality holds (with equality) and the
    # candidate distance does NOT satisfy the triangle inequality, so it is neither a
    # four-point violation nor a metric; it is recorded as a non-example.
    ok = (not r['violates'] and r['slack'] == 0 and not tri_ok)
    results.append(("T3_logvolume", ok,
                    f"slack={float(r['slack']):.6f}, viol={r['violates']}, tri={tri_ok}"))
    print(f"  [{'PASS' if ok else 'FAIL'}] no four-point violation (slack 0) and triangle inequality "
          f"fails (recorded non-example)")
    print()

    # ------------------------------------------------------------------
    # Test 4: Counterexample search -- find log-volume label sets that
    #         violate the four-point condition
    # ------------------------------------------------------------------
    print("Test 4: Counterexample search over log-volume labels")
    print("-" * 50)
    search_vals = [Fraction(-1), Fraction(0), Fraction(1)]
    search_probs = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
    label_opts = [
        (Fraction(b), Fraction(r))
        for b in [Fraction(-1), Fraction(0), Fraction(1), Fraction(2)]
        for r in [Fraction(-1), Fraction(0), Fraction(1), Fraction(2)]
    ]
    found = []
    total = 0
    for combo in product(label_opts, repeat=4):
        total += 1
        if len(set(combo)) < 4:
            continue
        d = logvolume_distance_matrix(list(combo), search_vals, search_probs)
        r = check_four_point(d)
        if r['violates'] and r['slack'] > 0:
            found.append((combo, r['slack']))
            if len(found) >= 3:
                break
    print(f"  Searched {total} combinations")
    print(f"  Found {len(found)} four-point violations (triangle inequality not required)")
    for combo, slack in found:
        print(f"    slack={slack}={float(slack):.6f} labels={combo}")
    ok = len(found) > 0
    results.append(("T4_search", ok, f"found={len(found)}"))
    print(f"  [{'PASS' if ok else 'FAIL'}] Search finds candidate-distance violations of the "
          f"four-point inequality (not evidence about metrics)")
    print()

    # ------------------------------------------------------------------
    # Test 5: exact multiplicative ratio associated with the metric inequality.
    # ------------------------------------------------------------------
    print("Test 5: Multiplicative ratio of diagonal and side bounds")
    print("-" * 50)
    # For the explicit distances, exponentiation gives 2^4 / 2^2 = 4.
    # A corresponding tensor functional would require an additional
    # realisation argument before applying spectral duality.
    d2 = make_distance_matrix(dists)          # the explicit metric of Test 2
    r2 = check_four_point(d2)
    slack = r2['slack']
    ratio_num = 2 ** int(r2['diag']) // 2 ** int(r2['max_side'])
    assert slack.denominator == 1 and 2 ** int(slack) == ratio_num
    print(f"  sides bound: d01+d23 = {r2['s1']}, d03+d12 = {r2['s2']}")
    print(f"  diagonals:   d02+d13 = {r2['diag']}")
    print(f"  slack = {slack}")
    print(f"  F(diagonals)/F(sides) = 2^slack = {ratio_num} > 1")
    ok = ratio_num == 4 and r2['diag'] == 4 and r2['max_side'] == 2
    results.append(("T5_ratio", ok, f"ratio={ratio_num}"))
    print(f"  [{'PASS' if ok else 'FAIL'}] Multiplicative ratio verified")
    print()

    # ------------------------------------------------------------------
    # Test 6: Stability -- small perturbations preserve the violation
    # ------------------------------------------------------------------
    print("Test 6: Stability of the violation under perturbation")
    print("-" * 50)
    base_dists = {
        (0, 1): Fraction(1), (0, 2): Fraction(2), (0, 3): Fraction(1),
        (1, 2): Fraction(1), (1, 3): Fraction(2), (2, 3): Fraction(1),
    }
    violation_count = 0
    triangle_count = 0
    total_pert = 0
    # Perturb each distance by +/- eps (all 2^6 corner perturbations) for several eps < 1/2.
    # The four-point violation (the claim of stability_under_perturbation) must persist in
    # every case. The triangle inequality is counted separately: it is not claimed.
    keys = list(base_dists.keys())
    epsilons = [Fraction(1, 10), Fraction(1, 4), Fraction(2, 5), Fraction(49, 100)]
    for eps in epsilons:
        for mask in range(2 ** len(keys)):
            total_pert += 1
            perturbed = {}
            for idx, k in enumerate(keys):
                sign = 1 if (mask >> idx) & 1 else -1
                perturbed[k] = base_dists[k] + sign * eps
            d = make_distance_matrix(perturbed)
            r = check_four_point(d)
            tri_ok, _ = check_triangle(d)
            violation_count += bool(r['violates'])
            triangle_count += bool(tri_ok)
    print(f"  Perturbations with four-point violation: {violation_count}/{total_pert}")
    print(f"  Perturbations that also keep the triangle inequality (not claimed): "
          f"{triangle_count}/{total_pert}")
    ok = violation_count == total_pert
    results.append(("T6_stability", ok, f"violations={violation_count}/{total_pert}"))
    print(f"  [{'PASS' if ok else 'FAIL'}] Four-point violation persists in every corner perturbation")
    print()

    # ------------------------------------------------------------------
    # Summary
    # ------------------------------------------------------------------
    print("=" * 70)
    print("SUMMARY")
    print("=" * 70)
    all_pass = True
    for name, passed, msg in results:
        status = "PASS" if passed else "FAIL"
        if not passed:
            all_pass = False
        print(f"  [{status}] {name}: {msg}")
    print()
    print(f"Overall: {'ALL PASS' if all_pass else 'SOME FAILURES'}")
    return all_pass


if __name__ == "__main__":
    success = run_tests()
    sys.exit(0 if success else 1)
