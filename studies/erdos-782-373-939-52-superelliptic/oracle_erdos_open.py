"""Exact-Q / exact-Z verification oracle for the Open Erdos Problems Lean 4 portfolio.

Zero floats, zero bare assert statements (R4 compliant: identical output under
python3 -I -B, python3 -I -O -B, and python3 -I -B -W error).
"""

from fractions import Fraction
import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_CHECK_FAILED: {msg}")


def is_square(n: int) -> bool:
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def prime_factors_with_mult(n: int) -> dict[int, int]:
    check(n > 0, f"prime_factors expects n > 0, got {n}")
    out: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def is_r_full(r: int, n: int) -> bool:
    if n <= 0:
        return False
    facs = prime_factors_with_mult(n)
    return all(e >= r for e in facs.values())


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    return list(prime_factors_with_mult(n).items()) == [(n, 1)]


def verify_erdos_782_and_hyperelliptic() -> None:
    # 1. Superelliptic genus criterion 2*N < (N - 1) * d
    for N, d in [(2, 5), (2, 6), (3, 4), (4, 3), (5, 3)]:
        check(2 * N < (N - 1) * d, f"superelliptic genus failed for ({N}, {d})")
    for N, d in [(2, 4), (3, 3)]:
        check(not (2 * N < (N - 1) * d), f"genus boundary should fail for ({N}, {d})")

    # 2. Quasi-progression controls
    qp3 = [1, 25, 49]
    check(all(is_square(x) for x in qp3), "qp3 elements must be squares")
    diffs3 = [qp3[i + 1] - qp3[i] for i in range(len(qp3) - 1)]
    check(diffs3 == [24, 24], "qp3 differences must be constant 24 (C=0)")

    qp4 = [1, 4, 9, 16]
    check(all(is_square(x) for x in qp4), "qp4 elements must be squares")
    diffs4 = [qp4[i + 1] - qp4[i] for i in range(len(qp4) - 1)]
    check(diffs4 == [3, 5, 7] and max(diffs4) - min(diffs4) == 4, "qp4 diameter must be 4")

    # 3. Hilbert cube controls: 2D and 3D
    c2_a, c2_b = 0, [9, 16]
    c2_verts = [c2_a + (c2_b[0] if m & 1 else 0) + (c2_b[1] if m & 2 else 0) for m in range(4)]
    check(c2_verts == [0, 9, 16, 25] and all(is_square(v) for v in c2_verts), "2D Hilbert cube")

    c3_a, c3_b = 4, [4485, 7392, 20160]
    c3_verts = []
    for mask in range(8):
        v = c3_a
        for bit in range(3):
            if (mask >> bit) & 1:
                v += c3_b[bit]
        c3_verts.append(v)
    expected_roots = [2, 67, 86, 109, 142, 157, 166, 179]
    check(
        c3_verts == [r * r for r in expected_roots],
        f"3D Hilbert cube vertices mismatch: {c3_verts}",
    )
    check(all(is_square(v) for v in c3_verts), "3D Hilbert cube squares")

    # 4. Non-vanishing discriminant of degree-5 shift polynomial on sample 5-tuples
    for shifts in [(0, 1, 2, 3, 4), (0, 9, 16, 25, 36), (4, 4489, 7396, 11881, 20164)]:
        disc_sq = 1
        for i in range(5):
            for j in range(i + 1, 5):
                diff = shifts[j] - shifts[i]
                check(diff > 0, f"shifts not strictly increasing: {shifts}")
                disc_sq *= diff * diff
        check(disc_sq > 0, "discriminant must be positive")

    # 5. Subset-sum pigeonhole lemma check
    for m in range(1, 7):
        gens = [k + 1 if k % 2 == 0 else -(k + 1) for k in range(2 * m + 1)]
        pos = [g for g in gens if g > 0]
        neg = [g for g in gens if g < 0]
        chosen = pos if len(pos) >= m + 1 else neg
        check(len(chosen) >= m + 1, f"pigeonhole failed at m={m}")
        partials = [0]
        for g in chosen[: m + 1]:
            partials.append(partials[-1] + g)
        if chosen[0] < 0:
            partials = list(reversed(partials))
        check(
            len(partials) == m + 2 and all(partials[i] < partials[i + 1] for i in range(m + 1)),
            f"strictly increasing subset sums failed at m={m}",
        )
    print("PASS: Erdos782 + UniformHyperelliptic (qp3, qp4, 2D/3D cubes, genus, pigeonhole)")


def verify_erdos_373() -> None:
    # 1. All 4 classical solutions
    classical = [
        (9, [7, 3, 3, 2]),
        (10, [7, 6]),
        (10, [7, 5, 3]),
        (16, [14, 5, 2]),
    ]
    for n, lst in classical:
        prod = 1
        for a in lst:
            prod *= math.factorial(a)
        check(math.factorial(n) == prod, f"factorial equality failed for {(n, lst)}")
        check(all(lst[i] >= lst[i + 1] for i in range(len(lst) - 1)), f"monotonicity {(n, lst)}")
        check(lst[0] < n - 1, f"strict head bound {(n, lst)}")
        check(all(a > 1 for a in lst), f"a > 1 {(n, lst)}")

    # 2. Relaxed threshold infinite family (k!, [k! - 1, k]) for k = 3..9
    for k in range(3, 10):
        n = math.factorial(k)
        a1 = n - 1
        a2 = k
        check(a1 >= a2 and a1 == n - 1 and a2 > 1, f"relaxed family bounds k={k}")
        # Verify n! = a1! * a2! algebraically via n = (a1 + 1) = k!
        check(a1 + 1 == math.factorial(a2), f"relaxed family identity k={k}")

    # 3. Legendre 2-adic formula v_2(m!) + popcount(m) == m for m = 0..256
    for m in range(257):
        v2 = 0
        q = m // 2
        while q > 0:
            v2 += q
            q //= 2
        pop = bin(m).count("1")
        check(v2 + pop == m, f"Legendre identity failed at m={m}")

    # 4. Elementary Stirling upper bound m! * 7^m <= 3 * (3*m)^m for m = 5..40
    for m in range(5, 41):
        lhs = math.factorial(m) * (7 ** m)
        rhs = 3 * ((3 * m) ** m)
        check(lhs <= rhs, f"Stirling upper bound failed at m={m}")

    # 5. Prouhet-Tarry-Escott cubic identity m(m+3)^2 + 4 == (m+1)^2(m+4) for m = 1..100
    for m in range(1, 101):
        A = m * (m + 3) ** 2
        B = 4
        C = (m + 1) ** 2 * (m + 4)
        check(A + B == C, f"PTE identity failed at m={m}")
        check(math.gcd(A, B) <= 4, f"PTE gcd bound failed at m={m}")
        supp_abc = set(prime_factors_with_mult(A * B * C).keys())
        supp_consec = {2} | set(prime_factors_with_mult(m * (m + 1) * (m + 3) * (m + 4)).keys())
        check(supp_abc.issubset(supp_consec), f"PTE radical support failed at m={m}")

    # 6. Exact-Q exponent budgets (using log 2 < 694/1000, eps = 1/10)
    log2_hi = Fraction(694, 1000)
    eps = Fraction(1, 10)
    # Case j <= 4: (1 + eps) * 0.12 * 2 * log2_hi < 1
    budget_small_j = (1 + eps) * Fraction(12, 100) * 2 * log2_hi
    check(budget_small_j < 1, f"j<=4 budget failed: {budget_small_j}")
    # Case j >= 5: (1 + eps) * 1.56 * 2 * log2_hi < 3
    budget_large_j = (1 + eps) * Fraction(156, 100) * 2 * log2_hi
    check(budget_large_j < 3, f"j>=5 budget failed: {budget_large_j}")
    print(
        f"PASS: Erdos373 (4 classical, Legendre 0..256, Stirling 5..40, PTE 1..100, "
        f"Q-budgets {budget_small_j}<1 and {budget_large_j}<3)"
    )


def merge_factorizations(parts: list[tuple[int, int]]) -> dict[int, int]:
    """Combine exact prime factorizations of prod_i base_i ** exp_i."""
    out: dict[int, int] = {}
    for base, exp in parts:
        check(base > 0 and exp >= 0, f"invalid factor ({base}, {exp})")
        for p, e in prime_factors_with_mult(base).items():
            out[p] = out.get(p, 0) + e * exp
    return out


def verify_erdos_939() -> None:
    # 1. Exact-Q exponent comparison at r = 4, r = 5, general r >= 4
    for r in range(4, 11):
        B = 2 * r
        generic_exp = Fraction(B, B - 1) * Fraction(r - 1, r)
        check(generic_exp == Fraction(2 * r - 2, 2 * r - 1), f"r={r} exponent algebra")
        check(generic_exp < 1, f"r={r} generic exponent must be < 1")
    # Compare against upstream AbcManyTerms exponent C(r-2, 2) at r = 5:
    upstream_r5 = Fraction(math.comb(3, 2), 1) * Fraction(4, 5)
    generic_r5 = Fraction(10, 9) * Fraction(4, 5)
    check(upstream_r5 == Fraction(12, 5) and upstream_r5 > 1, "upstream r=5 stalls")
    check(generic_r5 == Fraction(8, 9) and generic_r5 < 1, "generic r=5 succeeds")

    # 2. Cambie's r = 5 witness
    cambie = [2 ** 8 * 3 ** 10 * 5 ** 7, 2 ** 12 * 23 ** 6, 11 ** 5 * 13 ** 5]
    cambie_sum = 3 ** 7 * 61 ** 5
    check(len(set(cambie)) == 3, "Cambie card == 3")
    check(math.gcd(*cambie) == 1, "Cambie coprime")
    check(sum(cambie) == cambie_sum, "Cambie exact sum")
    cambie_facs = [
        merge_factorizations([(2, 8), (3, 10), (5, 7)]),
        merge_factorizations([(2, 12), (23, 6)]),
        merge_factorizations([(11, 5), (13, 5)]),
        merge_factorizations([(3, 7), (61, 5)]),
    ]
    for val, facs in zip(cambie + [cambie_sum], cambie_facs):
        rebuilt = 1
        for p, e in facs.items():
            check(is_prime(p) and e >= 5, f"Cambie 5-full failed at p={p}, e={e}")
            rebuilt *= p ** e
        check(rebuilt == val, "Cambie factorization product mismatch")

    # 3. Nitaj's r = 3 control
    n1, n2, n3 = 2 ** 3 * 3 ** 5 * 73 ** 3, 271 ** 3, 919 ** 3
    check(math.gcd(n1, n2) == 1 and n1 + n2 == n3, "Nitaj r=3 coprime sum")
    check(all(is_r_full(3, x) for x in (n1, n2, n3)), "Nitaj 3-full")

    # 4. Prime-indexed r = 6 infinite family + HasRelationOfSize 7 quadratic curve
    primes_gt_60 = [q for q in range(61, 130) if is_prime(q)]
    check(len(primes_gt_60) == 14, f"expected 14 primes in [61,129], got {len(primes_gt_60)}")
    for q in primes_gt_60:
        X = q ** 6
        Y = 30 ** 6
        terms = [12 * X * Y ** 5, 40 * X ** 3 * Y ** 3, 12 * X ** 5 * Y, (X - Y) ** 6]
        total = (X + Y) ** 6
        check(terms[0] < terms[1] < terms[2] < terms[3], f"r=6 ordering q={q}")
        check(sum(terms) == total, f"r=6 exact sum q={q}")
        check(math.gcd(*terms) == 1, f"r=6 global gcd == 1 q={q}")
        # Verify exact prime factorizations and 6-fullness for all 4 summands and sum
        term_facs = [
            merge_factorizations([(12, 1), (q, 6), (30, 30)]),
            merge_factorizations([(40, 1), (q, 18), (30, 18)]),
            merge_factorizations([(12, 1), (q, 30), (30, 6)]),
            merge_factorizations([(X - Y, 6)]),
            merge_factorizations([(X + Y, 6)]),
        ]
        for val, facs in zip(terms + [total], term_facs):
            rebuilt = 1
            for p, e in facs.items():
                check(e >= 6, f"r=6 6-fullness failed at q={q}, p={p}, e={e}")
                rebuilt *= p ** e
            check(rebuilt == val, f"r=6 factorization mismatch q={q}")
        # Verify exact quadratic relation 100 * r0 * r2 - 9 * r1^2 == 0 in Q
        x0 = -total
        r0 = Fraction(12 * X ** 5 * Y, x0)
        r1 = Fraction(40 * X ** 3 * Y ** 3, x0)
        r2 = Fraction(12 * X * Y ** 5, x0)
        rel_val = Fraction(100, 1) * r0 * r2 - Fraction(9, 1) * r1 * r1
        check(rel_val == 0, f"quadratic relation failed at q={q}: {rel_val}")
    print(
        f"PASS: Erdos939 (r=4..10 Q-exponents, r=5 {generic_r5}<1 vs {upstream_r5}>1, "
        f"Cambie r=5, Nitaj r=3, 14 primes r=6 + 100*r0*r2 - 9*r1^2 == 0)"
    )


def pow_set(A: set[int], h: int) -> set[int]:
    cur = {1}
    for _ in range(h):
        cur = {u * v for u in cur for v in A}
    return cur


def verify_erdos_52() -> None:
    # 1. AP sumset control
    for N in range(1, 21):
        A = set(range(1, N + 1))
        sumset = {a + b for a in A for b in A}
        check(len(sumset) == 2 * N - 1, f"AP sumset N={N}")

    # 2. GP iterated product + t=0 obstruction + shifted product expansion (t=1)
    for M in range(1, 10):
        A = {2 ** i for i in range(M)}
        for h in range(2, 5):
            Ah = pow_set(A, h)
            check(len(Ah) == h * (M - 1) + 1, f"GP A^h M={M}, h={h}")
            A0h = pow_set({a + 0 for a in A}, h)
            check(len(A0h) == h * (M - 1) + 1, f"GP (A+0)^h M={M}, h={h}")
        if M >= 4:
            A1_sq = pow_set({a + 1 for a in A}, 2)
            A_sq = pow_set(A, 2)
            check(len(A1_sq) > len(A_sq), f"shifted product expands on GP at M={M}")
        # Bivariate polynomial y(a+y) on GP
        if M >= 4:
            img = {y * (a + y) for a in A for y in A}
            check(len(img) > 2 * M - 1, f"polynomial image y(a+y) expands on GP at M={M}")
    print("PASS: Erdos52 (AP 1..20, GP h=2..4, t=0 obstruction, t=1 and y(a+y) expansion)")


def main() -> None:
    verify_erdos_782_and_hyperelliptic()
    verify_erdos_373()
    verify_erdos_939()
    verify_erdos_52()
    print("ALL_EXACT_Q_ORACLE_CHECKS_PASSED")


if __name__ == "__main__":
    main()
