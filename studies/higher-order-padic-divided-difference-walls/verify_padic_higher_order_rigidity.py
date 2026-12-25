#!/usr/bin/env python3
"""
Exact integer/rational verification oracle for:
  1. Complete mod-2 polynomial classification preserving arbitrary-tree 2-adic
     Vandermonde valuations, step-2 odd-leaf dichotomy, and odd-prime impossibility.
  2. Higher-order (d = 3, 4, general d) Bessel-Vandermonde 2-adic rigidity,
     universal parity-count cutoffs, and all-depth Hensel cancellation walls.

Strict arithmetic policy:
  - Pure integer (//, %) and exact fractions.Fraction arithmetic only.
  - Zero floats, zero `/` division operators, zero `assert` statements.
"""

from fractions import Fraction
from itertools import combinations


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def v2(n):
    if n == 0:
        return None
    n = abs(n)
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def vp(n, p):
    if n == 0:
        return None
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def popcount(n):
    return bin(n).count("1")


def exact_det_int(mat):
    """Exact determinant of an integer matrix via Fraction Gaussian elimination."""
    n = len(mat)
    a = [[Fraction(val, 1) for val in row] for row in mat]
    sign = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] * Fraction(pv.denominator, pv.numerator)
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    det = Fraction(sign, 1)
    for i in range(n):
        det *= a[i][i]
    check(det.denominator == 1, "Integer matrix determinant must be integral")
    return det.numerator


# =============================================================================
# PART 1: WALL A — MOD-2 TREE CLASSIFICATION, STEP-2 LAW & ODD-PRIME OBSTRUCTION
# =============================================================================


def poly_eval(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_sub(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def poly_scale(c, p):
    return [c * a for a in p]


def poly_mul(p, q):
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_comp(p, q):
    res = []
    for c in reversed(p):
        res = poly_add([c], poly_mul(res, q))
    return res


def f_step(s, b_poly, x):
    return x + s * poly_eval(b_poly, x)


def f_iter(s, b_poly, n, x):
    val = x
    for _ in range(n):
        val = f_step(s, b_poly, val)
    return val


def tree_eval(s, tree, x):
    """Evaluate tree-composed displacement operator D_T^{(s)}(x)."""
    kind = tree[0]
    if kind == "leaf":
        _, b_poly, n = tree
        return f_iter(s, b_poly, n, x) - x
    elif kind == "fork":
        _, t1, t2 = tree
        return tree_eval(s, t1, x + tree_eval(s, t2, x)) - tree_eval(s, t1, x)
    raise RuntimeError("Unknown tree node: " + str(kind))


def poly_eval_mod(coeffs, x, mod):
    acc = 0
    xm = x % mod
    for c in reversed(coeffs):
        acc = (acc * xm + c) % mod
    return acc


def f_step_mod(s, b_poly, x, mod):
    return (x + s * poly_eval_mod(b_poly, x, mod)) % mod


def f_iter_mod(s, b_poly, n, x, mod):
    val = x % mod
    for _ in range(n):
        val = f_step_mod(s, b_poly, val, mod)
    return val


def tree_eval_mod(s, tree, x, mod):
    """Exact evaluation of D_T^{(s)}(x) modulo mod (preserves exact v_p whenever v_p < v_p(mod))."""
    kind = tree[0]
    if kind == "leaf":
        _, b_poly, n = tree
        return (f_iter_mod(s, b_poly, n, x, mod) - x) % mod
    elif kind == "fork":
        _, t1, t2 = tree
        y = (x + tree_eval_mod(s, t2, x, mod)) % mod
        return (tree_eval_mod(s, t1, y, mod) - tree_eval_mod(s, t1, x, mod)) % mod
    raise RuntimeError("Unknown tree node: " + str(kind))


def tree_det3_mod(s, tree, a, b, c, mod):
    fa = tree_eval_mod(s, tree, a, mod)
    fb = tree_eval_mod(s, tree, b, mod)
    fc = tree_eval_mod(s, tree, c, mod)
    return ((b - a) * (fc - fa) - (c - a) * (fb - fa)) % mod


def tree_weight(s, tree):
    kind = tree[0]
    if kind == "leaf":
        return s
    elif kind == "fork":
        _, t1, t2 = tree
        return tree_weight(s, t1) + tree_weight(s, t2)
    raise RuntimeError("Unknown tree node")


def tree_det3(s, tree, a, b, c):
    fa = tree_eval(s, tree, a)
    fb = tree_eval(s, tree, b)
    fc = tree_eval(s, tree, c)
    return (b - a) * (fc - fa) - (c - a) * (fb - fa)


def delta3(a, b, c):
    return (b - a) * (c - a) * (c - b)


def f2_div_rem_by_x4_xp1_4(mask):
    """Remainder of polynomial (bitmask over F_2) modulo x^4(x+1)^4 = x^8 + x^4."""
    # x^8 ≡ x^4 (mod x^8 + x^4), so shift bits >= 8 down by 4 repeatedly
    m = mask
    while m >= 256:
        top = m.bit_length() - 1
        m ^= (1 << top) ^ (1 << (top - 4))
    return m


def f2_div_rem_by_x3_xp1_3(mask):
    """Remainder of polynomial (bitmask over F_2) modulo x^3(x+1)^3 = x^6 + x^5 + x^4 + x^3."""
    m = mask
    mod = (1 << 6) | (1 << 5) | (1 << 4) | (1 << 3)
    while m >= 64:
        top = m.bit_length() - 1
        m ^= mod << (top - 6)
    return m


def mask_to_poly(mask):
    if mask == 0:
        return [0]
    out = []
    m = mask
    while m:
        out.append(m & 1)
        m >>= 1
    return out


def verify_wall_a():
    checks = 0

    # A1: Exhaustive classification over all 2^11 = 2048 polynomials over F_2 of degree <= 10
    c1_set = []
    c0_set = []
    tree_ok = []
    orbit_ok = []

    for mask in range(1 << 11):
        poly = mask_to_poly(mask)
        in_c1 = f2_div_rem_by_x4_xp1_4(mask) == 0b111  # 1 + x + x^2
        in_c0 = f2_div_rem_by_x3_xp1_3(mask) == 0b110  # x + x^2
        if in_c1:
            c1_set.append(mask)
        if in_c0:
            c0_set.append(mask)

        # Test minimal trees T1 = leaf(B,1) on all triples mod 8 and T2 = fork(T1,T1) at (0,2,4) and (1,3,5)
        t1 = ("leaf", poly, 1)
        t2 = ("fork", t1, t1)
        ok_t1 = True
        for a, b, c in [(0, 1, 2), (0, 2, 4), (1, 3, 5), (0, 1, 3), (0, 2, 3), (0, 1, 4)]:
            d = tree_det3(4, t1, a, b, c)
            dl = delta3(a, b, c)
            if v2(d) != 2 + v2(dl):
                ok_t1 = False
                break
        ok_t2 = False
        if ok_t1:
            ok_t2 = True
            for a, b, c in [(0, 2, 4), (1, 3, 5), (0, 1, 2)]:
                d = tree_det3(4, t2, a, b, c)
                dl = delta3(a, b, c)
                if v2(d) != 4 + v2(dl):
                    ok_t2 = False
                    break
        if ok_t1 and ok_t2:
            tree_ok.append(mask)
            if (poly_eval(poly, 0) & 1) == 1 and (poly_eval(poly, 1) & 1) == 1:
                orbit_ok.append(mask)

    check(len(c1_set) == 8, f"Expected 8 polynomials in C1 (deg<=10), got {len(c1_set)}")
    check(len(c0_set) == 32, f"Expected 32 polynomials in C0 (deg<=10), got {len(c0_set)}")
    check(set(tree_ok) == set(c1_set) | set(c0_set), "Exhaustive deg<=10 tree law must equal C1 U C0")
    check(set(orbit_ok) == set(c1_set), "Exhaustive deg<=10 tree+orbit law must equal C1")
    checks += 2048

    # A1b: Independent-leaf deep binary trees in C1 (including non-square 1+x+x^2+x^5+x^9) and C0
    b_std = [1, 1, 1]
    b_nonsq = [1, 1, 1, 0, 0, 1, 0, 0, 0, 1]  # 1+x+x^2+x^5+x^9 in C1 \ F_2[x^2]
    b_c1_mix = [1, 1, 1, 0, 1, 0, 0, 0, 1]    # 1+x+x^2+x^4+x^8 in C1
    b_c0_a = [0, 1, 1]                         # x+x^2 in C0
    b_c0_b = [0, 1, 1, 1, 1, 1, 1]             # x+x^2+x^3(x+1)^3 in C0

    check(f2_div_rem_by_x4_xp1_4(0b1000100111) == 0b111, "b_nonsq must be in C1")
    check(f2_div_rem_by_x3_xp1_3(0b1111110) == 0b110, "b_c0_b must be in C0")

    c1_trees = [
        ("leaf", b_nonsq, 1),
        ("leaf", b_nonsq, 3),
        ("fork", ("leaf", b_nonsq, 1), ("leaf", b_c1_mix, 3)),
        ("fork", ("fork", ("leaf", b_std, 1), ("leaf", b_nonsq, 1)), ("leaf", b_c1_mix, 1)),
        ("fork", ("leaf", b_nonsq, 1), ("fork", ("leaf", b_c1_mix, 1), ("leaf", b_std, 3))),
    ]
    c0_trees = [
        ("leaf", b_c0_a, 1),
        ("leaf", b_c0_b, 3),
        ("fork", ("leaf", b_c0_a, 1), ("leaf", b_c0_b, 1)),
        ("fork", ("leaf", b_c0_b, 1), ("fork", ("leaf", b_c0_a, 1), ("leaf", b_c0_b, 1))),
    ]
    triples = [(0, 1, 2), (0, 2, 4), (1, 3, 5), (-3, 1, 7), (2, 6, 14)]

    for tr in c1_trees + c0_trees:
        w = tree_weight(2, tr)  # step 4 = 2^2, weight in v2 is 2 * (#leaves)
        for a, b, c in triples:
            dl = delta3(a, b, c)
            target = w + v2(dl)
            mod = 1 << (target + 8)
            d_mod = tree_det3_mod(4, tr, a, b, c, mod)
            check(v2(d_mod) == target, f"Step-4 tree mismatch: got {v2(d_mod)}, expected {target}")
            checks += 1
    # Also cross-check unreduced exact integer evaluation on moderate-degree trees
    for tr in [
        ("leaf", b_nonsq, 1),
        ("fork", ("leaf", b_std, 1), ("leaf", b_nonsq, 1)),
        ("fork", ("leaf", b_c0_a, 1), ("leaf", b_c0_b, 1)),
    ]:
        w = tree_weight(2, tr)
        for a, b, c in [(0, 1, 2), (0, 2, 4), (1, 3, 5)]:
            d = tree_det3(4, tr, a, b, c)
            check(v2(d) == w + v2(delta3(a, b, c)), "Unreduced step-4 exact integer check failed")
            checks += 1

    # Negative boundary controls for Wall A1
    b_bad_fork = [1, 1, 1, 1, 3, 3, 1]  # 1+x+x^2+x^3(x+1)^3 over Z
    t_bad_leaf = ("leaf", b_bad_fork, 1)
    t_bad_fork = ("fork", t_bad_leaf, t_bad_leaf)
    for a, b, c in triples:
        check(v2(tree_det3(4, t_bad_leaf, a, b, c)) == 2 + v2(delta3(a, b, c)),
              "b_bad_fork should still pass leaf T1")
        checks += 1
    d_jump = tree_det3(4, t_bad_fork, 0, 2, 4)
    check(d_jump == 512 * 17057544865964825780476881, "Exact fork jump witness mismatch")
    check(v2(d_jump) == 9 and 4 + v2(delta3(0, 2, 4)) == 8, "b_bad_fork must jump at fork (0,2,4)")
    b_bad_leaf = [1, 1, 1, 0, 1, 1]  # 1+x+x^2+x^4+x^5 fails leaf T1 at (0,1,3)
    d_bad_leaf = tree_det3(4, ("leaf", b_bad_leaf, 1), 0, 1, 3)
    check(v2(d_bad_leaf) > 2 + v2(delta3(0, 1, 3)),
          "b_bad_leaf must jump at leaf (0,1,3)")
    checks += 3

    # A2: Step-2 exact odd-leaf vs even-leaf dichotomy
    step2_shapes = [
        lambda ns, bs: ("leaf", bs[0], ns[0]),
        lambda ns, bs: ("fork", ("leaf", bs[0], ns[0]), ("leaf", bs[1], ns[1])),
        lambda ns, bs: ("fork", ("leaf", bs[0], ns[0]), ("fork", ("leaf", bs[1], ns[1]), ("leaf", bs[2], ns[2]))),
        lambda ns, bs: ("fork", ("fork", ("leaf", bs[0], ns[0]), ("leaf", bs[1], ns[1])), ("leaf", bs[2], ns[2])),
    ]
    for family_name, bs in [("C1", [b_nonsq, b_std, b_c1_mix]), ("C0", [b_c0_a, b_c0_b, b_c0_a])]:
        for idx, mk in enumerate(step2_shapes):
            arity = 1 if idx == 0 else (2 if idx == 1 else 3)
            # Build all tuples of leaf counts in {1,2,3}
            tuples = [()]
            for _ in range(arity):
                tuples = [t + (n,) for t in tuples for n in (1, 2, 3)]
            for ns in tuples:
                tr = mk(ns, bs)
                w2 = tree_weight(1, tr)  # step 2 = 2^1
                all_odd = all((n & 1) == 1 for n in ns)
                for a, b, c in [(0, 1, 2), (0, 2, 4), (1, 3, 5), (-2, 1, 5)]:
                    dl = delta3(a, b, c)
                    target = w2 + v2(dl)
                    mod = 1 << (target + 8)
                    d_mod = tree_det3_mod(2, tr, a, b, c, mod)
                    val = v2(d_mod)
                    if all_odd:
                        check(val == target,
                              f"Step-2 odd-leaf law failed ({family_name}, ns={ns}, ({a},{b},{c})): {val} vs {target}")
                    else:
                        check(val is None or val >= target + 1,
                              f"Step-2 even-leaf jump failed ({family_name}, ns={ns}, ({a},{b},{c})): {val} vs >= {target + 1}")
                    checks += 1

    # A3: Odd-prime impossibility for p in {3, 5, 7, 11}
    # Exhaustively verify p=3 on all 3^5=243 polynomials mod 3 of degree <= 4
    def eval_mod_p(coeffs, x, p):
        acc = 0
        for c in reversed(coeffs):
            acc = (acc * x + c) % p
        return acc

    def deriv_mod_p(coeffs, x, p):
        acc = 0
        for i in range(len(coeffs) - 1, 0, -1):
            acc = (acc * x + i * coeffs[i]) % p
        return acc

    def dd2_mod_p(coeffs, a, b, c, p):
        """Exact second divided difference B[a, b, c] mod p (including confluent a=b or a=b=c)."""
        # Horner synthetic division by (x - a) then (x - b), evaluated at c mod p
        q1 = []
        acc = 0
        for coeff in reversed(coeffs):
            q1.append(acc)
            acc = (acc * a + coeff) % p
        q1.reverse()
        q2 = []
        acc = 0
        for coeff in reversed(q1):
            q2.append(acc)
            acc = (acc * b + coeff) % p
        q2.reverse()
        return eval_mod_p(q2, c, p)

    def t1_everywhere_ok(coeffs, p):
        for a in range(p):
            for b in range(a, p):
                for c in range(b, p):
                    if dd2_mod_p(coeffs, a, b, c, p) == 0:
                        return False
        return True

    for p in (3, 5):
        deg_cap = 4 if p == 3 else 3
        total = p ** (deg_cap + 1)
        for code in range(total):
            coeffs = []
            tmp = code
            for _ in range(deg_cap + 1):
                coeffs.append(tmp % p)
                tmp //= p
            if t1_everywhere_ok(coeffs, p):
                # Theorem A3 guarantees there MUST exist r in F_p with B'(r) ≡ 0 (mod p)!
                zeros = [r for r in range(p) if deriv_mod_p(coeffs, r, p) == 0]
                check(len(zeros) >= 1, f"Odd-prime involution theorem violated for p={p}, B={coeffs}")
                r = zeros[0]
                # And T4 = 4-leaf right-nested fork MUST jump in v_p at (r, r+p, r+2p)!
                leaf = ("leaf", coeffs, 1)
                t4 = ("fork", leaf, ("fork", leaf, ("fork", leaf, leaf)))
                dl = delta3(r, r + p, r + 2 * p)
                mod_p = p ** (vp(dl, p) + 8)
                d4 = tree_det3_mod(p, t4, r, r + p, r + 2 * p, mod_p)
                v = vp(d4, p)
                check(v is None or v >= 4 + vp(dl, p) + 1,
                      f"T4 odd-prime jump failed for p={p}, B={coeffs}, r={r}: v={v}, expected >= {5 + vp(dl, p)}")
                checks += 1
            else:
                checks += 1

    # Also test p = 7, 11 with explicit quadratic-like polynomials (which pass T1 everywhere mod p!)
    for p in (7, 11):
        for a2 in range(1, p):
            for a1 in range(p):
                coeffs = [1, a1, a2]
                check(t1_everywhere_ok(coeffs, p), "Quadratic with p∤a2 must pass T1 mod p")
                zeros = [r for r in range(p) if deriv_mod_p(coeffs, r, p) == 0]
                check(len(zeros) == 1, "Quadratic has unique derivative root mod odd prime p")
                r = zeros[0]
                leaf = ("leaf", coeffs, 1)
                t4 = ("fork", leaf, ("fork", leaf, ("fork", leaf, leaf)))
                dl = delta3(r, r + p, r + 2 * p)
                mod_p = p ** (vp(dl, p) + 8)
                d4 = tree_det3_mod(p, t4, r, r + p, r + 2 * p, mod_p)
                v = vp(d4, p)
                check(v is None or v >= 5 + vp(dl, p),
                      f"T4 jump failed for p={p}, B={coeffs}")
                checks += 1

    return checks


# =============================================================================
# PART 2: WALL B — BESSEL-VANDERMONDE RIGIDITY, CUTOFFS & HENSEL WALLS
# =============================================================================


def tri(n):
    return (n * (n + 1)) // 2


def bessel_table(max_n, x):
    bs = [1]
    if max_n >= 1:
        bs.append(1 + 2 * x)
    for n in range(max_n - 1):
        bs.append((4 * n + 6) * x * bs[n + 1] + bs[n])
    return bs


def dd_table(us, max_j):
    """Exact Newton divided differences P_j[us] for j = 0..max_j via recursion."""
    d = len(us)
    # dp[k][j] = DD(us[k:], j), k from d-1 down to 0
    dp = [[0] * (max_j + 1) for _ in range(d)]
    # Base: single point us[d-1]
    dp[d - 1][0] = 1
    for j in range(max_j):
        dp[d - 1][j + 1] = dp[d - 1][j] * (us[d - 1] - tri(j))
    for k in range(d - 2, -1, -1):
        dp[k][0] = 0
        for j in range(max_j):
            dp[k][j + 1] = dp[k + 1][j] + dp[k][j] * (us[k] - tri(j))
    return dp[0]


def vandermonde(us):
    prod = 1
    for i in range(len(us)):
        for j in range(i + 1, len(us)):
            prod *= (us[j] - us[i])
    return prod


def det3_fast(u0, u1, u2, u3, b0, b1, b2, b3):
    v123 = (u2 - u1) * (u3 - u1) * (u3 - u2)
    v023 = (u2 - u0) * (u3 - u0) * (u3 - u2)
    v013 = (u1 - u0) * (u3 - u0) * (u3 - u1)
    v012 = (u1 - u0) * (u2 - u0) * (u2 - u1)
    return -b0 * v123 + b1 * v023 - b2 * v013 + b3 * v012


def det4_fast(u0, u1, u2, u3, u4, b0, b1, b2, b3, b4):
    def v3(a, b, c, d):
        return (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)
    return (
        b0 * v3(u1, u2, u3, u4)
        - b1 * v3(u0, u2, u3, u4)
        + b2 * v3(u0, u1, u3, u4)
        - b3 * v3(u0, u1, u2, u4)
        + b4 * v3(u0, u1, u2, u3)
    )


def bessel_det_general(ns, x, bs):
    d = len(ns) - 1
    mat = []
    for n in ns:
        u = tri(n)
        row = [u ** k for k in range(d)] + [bs[n]]
        mat.append(row)
    return exact_det_int(mat)


def verify_wall_b():
    checks = 0

    # B1: Universal parity-count zero-tail cutoff & exact sharpness at 2(d+m)-1
    for d in range(1, 6):
        for m in range(1, 6):
            cutoff = 2 * (d + m)
            mod = 1 << m
            for us in ([2 * i for i in range(d + 1)], [2 * i + 1 for i in range(d + 1)], [0] * (d + 1), [1] * (d + 1)):
                vals = dd_table(us, cutoff + 2)
                for j in (cutoff, cutoff + 1, cutoff + 2):
                    check(vals[j] % mod == 0, f"Cutoff failed for d={d}, m={m}, j={j}, us={us}")
                    checks += 1
    # Sharpness witnesses
    check(dd_table([2, 0, 0], 7)[7] % 4 == 2, "Sharpness (d=2,m=2) at j=7 failed")
    check(dd_table([1, 1, 1, 1], 13)[13] % 16 == 8, "Sharpness (d=3,m=4) at j=13 failed")
    check(dd_table([1, 1, 1, 1, 1], 13)[13] % 8 == 4, "Sharpness (d=4,m=3) at j=13 failed")
    checks += 3

    # Verify det3_fast and det4_fast match raw matrix determinants on sample inputs
    bs_sample = bessel_table(10, 3)
    for ns4 in [(0, 1, 2, 3), (1, 3, 5, 8), (0, 2, 6, 9)]:
        us4 = [tri(n) for n in ns4]
        d_fast = det3_fast(*us4, *[bs_sample[n] for n in ns4])
        d_raw = bessel_det_general(ns4, 3, bs_sample)
        check(d_fast == d_raw, f"det3_fast mismatch on {ns4}")
        checks += 1
    for ns5 in [(0, 1, 2, 3, 4), (0, 2, 4, 6, 9), (1, 2, 5, 7, 10)]:
        us5 = [tri(n) for n in ns5]
        d_fast = det4_fast(*us5, *[bs_sample[n] for n in ns5])
        d_raw = bessel_det_general(ns5, 3, bs_sample)
        check(d_fast == d_raw, f"det4_fast mismatch on {ns5}")
        checks += 1

    # B3: Actual order-4 Bessel-Vandermonde complete global rigidity
    # All C(12, 5) = 792 distinct 5-tuples x 11 values of x = 8,712 exact 5x5 determinants
    xs_d4 = [1, 3, 5, 7, -1, 2, 4, 6, 8, 12, -4]
    combos5 = list(combinations(range(12), 5))
    ts12 = [tri(n) for n in range(12)]
    for x in xs_d4:
        bs = bessel_table(11, x)
        vx = v2(x)
        for n0, n1, n2, n3, n4 in combos5:
            u0, u1, u2, u3, u4 = ts12[n0], ts12[n1], ts12[n2], ts12[n3], ts12[n4]
            vv = v2(vandermonde([u0, u1, u2, u3, u4]))
            det = det4_fast(u0, u1, u2, u3, u4, bs[n0], bs[n1], bs[n2], bs[n3], bs[n4])
            vd = v2(det)
            if vx >= 1:
                expected = vv + 1 + 4 * vx
            else:
                par_sum = (u0 & 1) + (u1 & 1) + (u2 & 1) + (u3 & 1) + (u4 & 1)
                expected = vv + (3 if (par_sum == 0 or par_sum == 5) else 1)
            check(vd == expected,
                  f"d=4 rigidity failed at ns={(n0,n1,n2,n3,n4)}, x={x}: got {vd}, expected {expected}")
            checks += 1

    # B4: General-d even-x rigidity threshold v2(x) >= s2(d) for d = 2..8
    for d in range(2, 9):
        s2d = popcount(d)
        for e in (s2d, s2d + 1):
            x = (1 << e) * 3
            bs = bessel_table(d + 4, x)
            for shift in range(3):
                ns = [shift + i for i in range(d + 1)]
                us = [tri(n) for n in ns]
                vv = v2(vandermonde(us))
                det = bessel_det_general(ns, x, bs)
                expected = vv + s2d + d * e
                check(v2(det) == expected,
                      f"General-d even-x rigidity failed for d={d}, e={e}, ns={ns}: {v2(det)} vs {expected}")
                checks += 1
    # Negative boundary control: d=3, s2(3)=2, e=1 < 2 breaks rigidity when sum T_{ni} is odd
    bs_x2 = bessel_table(10, 2)
    ns_break = (0, 1, 3, 4)  # T = (0, 1, 6, 10), sum = 17 (odd)
    us_break = [tri(n) for n in ns_break]
    vv_break = v2(vandermonde(us_break))
    vd_break = v2(det3_fast(*us_break, *[bs_x2[n] for n in ns_break]))
    check(vd_break >= vv_break + 6 and vv_break + 2 + 3 * 1 == vv_break + 5,
          "Negative control for d=3, e=1 < s2(3) must jump above vV + 5")
    checks += 1

    # B5a: Actual order-3 Bessel-Vandermonde complete 6-regime classification
    # All C(16, 4) = 1820 distinct 4-tuples x 9 values of x = 16,380 exact 4x4 determinants
    xs_d3 = [1, 3, 5, 7, 2, 6, 4, 8, 12]
    combos4 = list(combinations(range(16), 4))
    ts16 = [tri(n) for n in range(16)]
    wall_hits = {"same_parity": 0, "two_two": 0, "dyadic": 0}

    for x in xs_d3:
        bs = bessel_table(15, x)
        vx = v2(x)
        for n0, n1, n2, n3 in combos4:
            u0, u1, u2, u3 = ts16[n0], ts16[n1], ts16[n2], ts16[n3]
            vv = v2(vandermonde([u0, u1, u2, u3]))
            det = det3_fast(u0, u1, u2, u3, bs[n0], bs[n1], bs[n2], bs[n3])
            vd = v2(det)
            s_u = u0 + u1 + u2 + u3
            n_odd = (u0 & 1) + (u1 & 1) + (u2 & 1) + (u3 & 1)

            if vx >= 2:
                check(vd == vv + 2 + 3 * vx, f"d=3 regime 1 failed at {(n0,n1,n2,n3)}, x={x}")
            elif vx == 1:
                if (s_u & 1) == 0:
                    check(vd == vv + 5, f"d=3 regime 2 failed at {(n0,n1,n2,n3)}, x={x}")
                else:
                    check(vd is None or vd >= vv + 6, f"d=3 dyadic wall failed at {(n0,n1,n2,n3)}, x={x}")
                    wall_hits["dyadic"] += 1
            else:
                if n_odd in (1, 3):
                    check(vd == vv + 1, f"d=3 regime 3 failed at {(n0,n1,n2,n3)}, x={x}")
                elif n_odd == 2:
                    if (s_u % 4) == 2:
                        check(vd == vv + 2, f"d=3 regime 4 failed at {(n0,n1,n2,n3)}, x={x}")
                    else:
                        check(vd is None or vd >= vv + 3, f"d=3 two-two wall failed at {(n0,n1,n2,n3)}, x={x}")
                        wall_hits["two_two"] += 1
                else:
                    if (s_u % 4) == ((x - 1) % 4):
                        check(vd == vv + 4, f"d=3 regime 5 failed at {(n0,n1,n2,n3)}, x={x}")
                    else:
                        check(vd is None or vd >= vv + 5, f"d=3 same-parity wall failed at {(n0,n1,n2,n3)}, x={x}")
                        wall_hits["same_parity"] += 1
            checks += 1

    check(all(v > 0 for v in wall_hits.values()), f"Every cancellation wall must be hit: {wall_hits}")

    # B5b/c: Constructive Hensel lifting on ALL 3 cancellation walls for ACTUAL Bessel indices n3!
    # Verify actual Bessel indices n3 > max(n0,n1,n2) realize v2(Delta_3) - v2(V_3) >= v0 + k
    # for k = 0, 1, 2, 3, 4, 5 AND negative control that shifting breaks the excess!
    wall_specs = [
        # (name, x, (n0, n1, n2), base_v0, max_k)
        ("same_parity_x1", 1, (0, 3, 4), 5, 4),      # T = (0, 6, 10) all even
        ("same_parity_x3", 3, (1, 2, 5), 5, 4),      # T = (1, 3, 15) all odd
        ("two_two_x1", 1, (0, 1, 3), 3, 4),          # T = (0, 1, 6) two even, one odd -> n3 odd
        ("two_two_x3", 3, (0, 1, 2), 3, 4),          # T = (0, 1, 3) one even, two odd -> n3 even
        ("dyadic_x2", 2, (0, 1, 2), 6, 4),           # T = (0, 1, 3) sum=4 even -> n3 odd
        ("dyadic_x6", 6, (0, 3, 4), 6, 4),           # T = (0, 6, 10) sum=16 even -> n3 odd
    ]

    for name, x, (n0, n1, n2), v0, max_k in wall_specs:
        max_n = 16 + (1 << (max_k + 3))
        bs = bessel_table(max_n, x)
        u0, u1, u2 = tri(n0), tri(n1), tri(n2)
        for k in range(max_k + 1):
            target = v0 + k
            found = None
            for n3 in range(max(n0, n1, n2) + 1, max_n + 1):
                u3 = tri(n3)
                vv = v2(vandermonde([u0, u1, u2, u3]))
                det = det3_fast(u0, u1, u2, u3, bs[n0], bs[n1], bs[n2], bs[n3])
                vd = v2(det)
                if vd is not None and vd - vv >= target:
                    found = (n3, vd - vv)
                    break
            check(found is not None, f"Failed to find Hensel lift for {name} at depth k={k} (target >={target})")
            # Negative control: nearby index with different residue class in same parity wall has smaller excess
            n3_hit, exc_hit = found
            if k >= 2:
                # Try next index of same parity as tri(n3_hit) that doesn't share the Hensel lift
                dropped = False
                for cand in range(n3_hit + 1, min(n3_hit + 10, max_n + 1)):
                    uc = tri(cand)
                    if (uc & 1) == (tri(n3_hit) & 1):
                        vvc = v2(vandermonde([u0, u1, u2, uc]))
                        detc = det3_fast(u0, u1, u2, uc, bs[n0], bs[n1], bs[n2], bs[cand])
                        vdc = v2(detc)
                        if vdc is not None and vdc - vvc < target:
                            dropped = True
                            break
                check(dropped, f"Negative perturbation control failed for {name} at k={k}")
            checks += 1

    return checks


def main():
    a_checks = verify_wall_a()
    b_checks = verify_wall_b()
    print(f"WALL_A_PASS checks={a_checks}")
    print(f"WALL_B_PASS checks={b_checks}")
    print(f"ALL_PASS total_checks={a_checks + b_checks}")


if __name__ == "__main__":
    main()
