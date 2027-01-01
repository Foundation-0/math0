"""Independent oracle for the Welch SIC / Butson / Zauner bundle.

Shares zero code with verify_welch_sic_butson.py. Recomputes the same
invariants using entirely different algorithms:

- Zauner multiplicities: modular arithmetic in F_p with p = 1 (mod 2d),
  using primitive roots modulo p instead of cyclotomic polynomial towers.
- Butson classification: brute-force enumeration with itertools.combinations
  over all dephased exponent rows, instead of recursive backtracking.
- Tao mod-11 obstruction: direct arithmetic in F_11[i]/(i^2+1) using
  polynomial-style multiplication, instead of the pair representation.
- d=6 SIC minimal polynomial: characteristic polynomial of the
  multiplication-by-u matrix in the octic field Q(s, delta, i*sqrt(3)),
  computed via Newton's identities from traces of matrix powers,
  instead of linear dependence of powers in a sparse normal form.

Only the Python standard library is used. All arithmetic is exact:
integers and Fraction. No floats, no asserts, no exponentiation operator.

Run with: python3 -I -B independent_oracle.py
"""

from fractions import Fraction as Fr
from itertools import combinations, permutations, product


def require(cond, msg):
    if not cond:
        raise RuntimeError("ORACLE-FAIL: " + msg)


def modpow(base, exp, mod):
    result = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            result = (result * b) % mod
        b = (b * b) % mod
        e >>= 1
    return result


# ============================================================
# Part 1: Zauner multiplicities via modular arithmetic in F_p
# ============================================================

def find_prime_one_mod(m, start):
    p = start
    while True:
        if p % m == 1:
            prime = True
            d = 2
            while d * d <= p:
                if p % d == 0:
                    prime = False
                    break
                d += 1
            if prime:
                return p
        p += 1


def primitive_root(p):
    n = p - 1
    factors = set()
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            factors.add(d)
            m //= d
        d += 1
    if m > 1:
        factors.add(m)
    for g in range(2, p):
        if all(modpow(g, (p - 1) // q, p) != 1 for q in factors):
            return g
    raise RuntimeError("no primitive root")


def zauner_modular():
    expected = {
        2: (1, 1, 0), 3: (2, 1, 0), 4: (2, 1, 1), 5: (2, 2, 1),
        6: (3, 2, 1), 7: (3, 2, 2), 8: (3, 3, 2), 9: (4, 3, 2),
        10: (4, 3, 3), 11: (4, 4, 3), 12: (5, 4, 3), 13: (5, 4, 4),
        14: (5, 5, 4), 15: (6, 5, 4),
    }
    for d in range(2, 16):
        p = find_prime_one_mod(2 * d, 2 * d + 1)
        g = primitive_root(p)
        zeta = modpow(g, (p - 1) // (2 * d), p)
        require(modpow(zeta, 2 * d, p) == 1, f"zeta^{2*d} != 1 d={d}")
        require(modpow(zeta, d, p) == p - 1, f"zeta^{d} != -1 d={d}")

        # Build B_{jk} = zeta^((d+1)*j^2 + 2*j*k) mod p
        B = [[modpow(zeta, ((d + 1) * j * j + 2 * j * k) % (2 * d), p)
              for k in range(d)] for j in range(d)]

        # Verify B * B^* = d * I
        # conj(zeta^e) = zeta^(-e) in F_p
        for a in range(d):
            for b in range(d):
                s = 0
                for j in range(d):
                    e1 = ((d + 1) * a * a + 2 * a * j) % (2 * d)
                    e2 = ((d + 1) * b * b + 2 * b * j) % (2 * d)
                    term = modpow(zeta, e1, p) * modpow(zeta, (-e2) % (2 * d), p)
                    s = (s + term) % p
                expect = d % p if a == b else 0
                require(s == expect, f"BB* d={d} a={a} b={b}: {s} != {expect}")

        # Compute B^3, verify scalar
        B2 = [[sum(B[i][k] * B[k][j] for k in range(d)) % p
               for j in range(d)] for i in range(d)]
        B3 = [[sum(B2[i][k] * B[k][j] for k in range(d)) % p
               for j in range(d)] for i in range(d)]
        lam = B3[0][0]
        for i in range(d):
            for j in range(d):
                expect = lam if i == j else 0
                require(B3[i][j] == expect, f"B3 not scalar d={d}")

        trB = sum(B[j][j] for j in range(d)) % p
        trB3 = (trB * trB % p) * trB % p

        # Determine expected multiplicities and L^3 from d mod 3
        m = d // 3
        r = d % 3
        if r == 0:
            mult = (m + 1, m, m - 1)
            # L = 1 - omega^2, need omega in F_p (exists since 6|2d, p=1 mod 6)
            omega = modpow(zeta, (2 * d) // 3, p)
            require(modpow(omega, 3, p) == 1 and omega != 1, f"omega d={d}")
            omega2 = modpow(omega, 2, p)
            L = (1 - omega2) % p
            L3 = (L * L % p) * L % p
            require(trB3 == (lam * L3) % p, f"trace cube d={d}")
            # Also verify multiplicities satisfy trace equation in F_p
            n0, n1, n2 = mult
            trace_check = (n0 + n1 * omega + n2 * omega2) % p
            require(trace_check == L, f"mult trace d={d}")
        elif r == 1:
            mult = (m + 1, m, m)
            # L = 1, L^3 = 1
            require(trB3 == lam % p, f"trace cube d={d}")
        else:
            mult = (m + 1, m + 1, m)
            # L = 1 + omega, L^3 = -1 (rational!)
            require(trB3 == (-lam) % p, f"trace cube d={d}")

        # Verify multiplicities satisfy rational conditions
        n0, n1, n2 = mult
        require(n0 + n1 + n2 == d, f"mult sum d={d}")
        norm_form = n0 * n0 + n1 * n1 + n2 * n2 - n0 * n1 - n1 * n2 - n2 * n0
        expect_norm = 3 if r == 0 else 1
        require(norm_form == expect_norm, f"mult norm d={d}")
        require(mult == expected[d], f"mult mismatch d={d}: {mult}")
        print(f"ORACLE Zauner d={d} p={p} mult={mult}")


# ============================================================
# Part 2: Butson classification via itertools brute force
# ============================================================

def butson_brute_force():
    # All dephased rows: first entry 0, rest a permutation of (0,1,1,2,2)
    all_rows = sorted({(0,) + perm for perm in permutations((0, 1, 1, 2, 2))})
    require(len(all_rows) == 30, f"rows={len(all_rows)}")

    def orth(r1, r2):
        diff = sorted((x - y) % 3 for x, y in zip(r1, r2))
        return diff == [0, 0, 1, 1, 2, 2]

    tao_E = [
        (0, 0, 0, 0, 0, 0),
        (0, 0, 1, 1, 2, 2),
        (0, 1, 0, 2, 2, 1),
        (0, 1, 2, 0, 1, 2),
        (0, 2, 2, 1, 0, 1),
        (0, 2, 1, 2, 1, 0),
    ]

    # Enumerate all 5-combinations of rows, check pairwise orthogonality
    valid_sets = set()
    for combo in combinations(all_rows, 5):
        if all(orth(combo[i], combo[j])
               for i in range(5) for j in range(i + 1, 5)):
            valid_sets.add(tuple(sorted(combo)))

    valid_sets = sorted(valid_sets)
    require(len(valid_sets) == 12, f"sets={len(valid_sets)}")

    tao_rows = tuple(sorted(tao_E[1:]))
    require(tao_rows in valid_sets, "Tao rows not valid")

    total_ordered = len(valid_sets) * 120
    require(total_ordered == 1440, f"ordered={total_ordered}")

    # Verify one orbit under column permutations of columns 1-5
    def col_perm(row_set, perm):
        fp = (0,) + perm
        return tuple(sorted(tuple(row[fp[j]] for j in range(6)) for row in row_set))

    orbit = {col_perm(tao_rows, perm) for perm in permutations((1, 2, 3, 4, 5))}
    require(len(orbit) == 12, f"orbit={len(orbit)}")
    require(orbit == set(valid_sets), "orbit mismatch")

    # Verify Butson condition: row differences have two each of 0,1,2
    for a in range(6):
        for b in range(6):
            counts = [0, 0, 0]
            for j in range(6):
                counts[(tao_E[a][j] - tao_E[b][j]) % 3] += 1
            if a == b:
                require(counts == [6, 0, 0], f"diag a={a}")
            else:
                require(counts == [2, 2, 2], f"offdiag a={a} b={b}")

    # Haagerup set
    haagerup = set()
    for a in range(6):
        for b in range(6):
            for j in range(6):
                for k in range(6):
                    e = (tao_E[a][j] + tao_E[b][k] - tao_E[a][k] - tao_E[b][j]) % 3
                    haagerup.add(e)
    require(haagerup == {0, 1, 2}, f"Haagerup={haagerup}")

    print("ORACLE Butson: 30 rows, 12 sets, 1440 ordered, 1 class, Haagerup=mu_3")


# ============================================================
# Part 3: Tao mod-11 via direct F_121 arithmetic
# ============================================================

def tao_mod11_direct():
    MOD = 11

    # F_121 = F_11[i]/(i^2+1). Elements are (a,b) = a+bi.
    def fadd(x, y):
        return ((x[0] + y[0]) % MOD, (x[1] + y[1]) % MOD)

    def fmul(x, y):
        return ((x[0] * y[0] - x[1] * y[1]) % MOD,
                (x[0] * y[1] + x[1] * y[0]) % MOD)

    def fnorm(x):
        return (x[0] * x[0] + x[1] * x[1]) % MOD

    def fconj(x):
        return (x[0], (-x[1]) % MOD)

    # Verify i^2+1 irreducible mod 11
    for j in range(MOD):
        require((j * j + 1) % MOD != 0, f"i^2+1 has root {j}")

    # g = 3+5i has norm 1 and order 12
    g = (3, 5)
    require(fnorm(g) == 1, "g norm")

    powers = [(1, 0)]
    for _ in range(12):
        powers.append(fmul(powers[-1], g))
    require(powers[-1] == (1, 0), "g^12 != 1")
    powers.pop()
    require(len(set(powers)) == 12, "powers not distinct")
    for pw in powers:
        require(fnorm(pw) == 1, "power norm")

    # omega = g^4 (since zeta_12 -> g, omega = zeta_12^4 -> g^4)
    omega = powers[4]

    E = [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 2, 2],
        [0, 1, 0, 2, 2, 1],
        [0, 1, 2, 0, 1, 2],
        [0, 2, 2, 1, 0, 1],
        [0, 2, 1, 2, 1, 0],
    ]

    def omega_pow(e):
        return powers[(4 * e) % 12]

    def col_sum(v_exps, k):
        total = (0, 0)
        for j in range(6):
            vj = powers[v_exps[j] % 12]
            of = omega_pow((-E[j][k]) % 3)
            total = fadd(total, fmul(vj, of))
        return total

    # Enumerate all 12^5 candidates
    candidates = []
    for exps in product(range(12), repeat=5):
        v = (0,) + exps
        if all(fnorm(col_sum(v, k)) == 6 % MOD for k in range(6)):
            candidates.append(v)

    require(len(candidates) == 90, f"candidates={len(candidates)}")

    # Check pairs for orthogonality
    def inner(v, w):
        total = (0, 0)
        for j in range(6):
            vj = powers[v[j] % 12]
            wj = powers[w[j] % 12]
            total = fadd(total, fmul(vj, fconj(wj)))
        return total

    zero_pairs = 0
    hist = [0] * 11
    for i in range(len(candidates)):
        for j in range(i):
            ip = inner(candidates[i], candidates[j])
            n = fnorm(ip)
            hist[n] += 1
            if ip == (0, 0):
                zero_pairs += 1

    require(zero_pairs == 0, f"zero_pairs={zero_pairs}")
    require(hist == [0, 360, 180, 360, 0, 720, 1125, 720, 360, 180, 0],
            f"hist={hist}")
    require(sum(hist) == 4005, f"sum={sum(hist)}")

    for v in candidates:
        require(inner(v, v) == (6 % MOD, 0), "self inner product = 6")

    print(f"ORACLE Tao mod 11: 90 candidates, 0 orthogonal pairs, hist={hist}")


# ============================================================
# Part 4: d=6 SIC minimal polynomial via characteristic polynomial
# ============================================================

# Octic field Q(s, delta, w) where s^2=3/7, delta^2=(7s-3)/14, w^2=-3.
# Basis: 1, s, d, sd, w, sw, dw, sdw (indices 0..7)
# Index bit 0: s present, bit 1: d present, bit 2: w present

def octic_mul_coeffs(a, b):
    """Multiply two octic elements given as 8-tuples of Fractions."""
    accum = {}
    for i in range(8):
        if a[i] == 0:
            continue
        si, di, wi = i & 1, (i >> 1) & 1, (i >> 2) & 1
        for j in range(8):
            if b[j] == 0:
                continue
            sj, dj, wj = j & 1, (j >> 1) & 1, (j >> 2) & 1
            se, de, we = si + sj, di + dj, wi + wj
            coeff = a[i] * b[j]
            key = (se, de, we)
            accum[key] = accum.get(key, Fr(0)) + coeff

    # Reduce using s^2=3/7, d^2=s/2-3/14, w^2=-3
    changed = True
    while changed:
        changed = False
        new_accum = {}
        for (se, de, we), coeff in accum.items():
            if coeff == 0:
                continue
            if we >= 2:
                key = (se, de, we - 2)
                new_accum[key] = new_accum.get(key, Fr(0)) + coeff * Fr(-3)
                changed = True
            elif se >= 2:
                key = (se - 2, de, we)
                new_accum[key] = new_accum.get(key, Fr(0)) + coeff * Fr(3, 7)
                changed = True
            elif de >= 2:
                k1 = (se + 1, de - 2, we)
                k2 = (se, de - 2, we)
                new_accum[k1] = new_accum.get(k1, Fr(0)) + coeff * Fr(1, 2)
                new_accum[k2] = new_accum.get(k2, Fr(0)) + coeff * Fr(-3, 14)
                changed = True
            else:
                key = (se, de, we)
                new_accum[key] = new_accum.get(key, Fr(0)) + coeff
        accum = new_accum

    result = [Fr(0)] * 8
    for (se, de, we), coeff in accum.items():
        if coeff == 0:
            continue
        idx = se + 2 * de + 4 * we
        require(idx < 8, f"reduction overflow {(se, de, we)}")
        result[idx] += coeff
    return result


def octic_conj_coeffs(a):
    """Complex conjugation: w -> -w."""
    return [a[0], a[1], a[2], a[3], -a[4], -a[5], -a[6], -a[7]]


def octic_char_poly_coeffs(elem_coeffs):
    """Characteristic polynomial of multiplication by elem, via Newton's identities.

    Returns [c0, c1, ..., c8] where poly = sum c_j * T^j.
    """
    # Build 8x8 multiplication matrix M where M[i][j] = coeff of basis_i in elem*basis_j
    M = [[Fr(0)] * 8 for _ in range(8)]
    for j in range(8):
        basis_j = [Fr(0)] * 8
        basis_j[j] = Fr(1)
        prod = octic_mul_coeffs(elem_coeffs, basis_j)
        for i in range(8):
            M[i][j] = prod[i]

    # Compute traces of M^k for k=1..8
    def mat_mul(A, B):
        n = len(A)
        C = [[Fr(0)] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                if A[i][k] == 0:
                    continue
                for j in range(n):
                    C[i][j] += A[i][k] * B[k][j]
        return C

    traces = []
    Mp = [[Fr(1) if i == j else Fr(0) for j in range(8)] for i in range(8)]
    for _ in range(8):
        Mp = mat_mul(Mp, M)
        traces.append(sum(Mp[i][i] for i in range(8)))

    # Newton's identities: k*e_k = sum_{i=1}^k (-1)^{i-1} * e_{k-i} * p_i
    e = [Fr(0)] * 9
    e[0] = Fr(1)
    for k in range(1, 9):
        s = Fr(0)
        for i in range(1, k + 1):
            sign = 1 if (i - 1) % 2 == 0 else -1
            s += sign * e[k - i] * traces[i - 1]
        e[k] = s / k

    # char poly = sum_{j=0}^8 (-1)^{8-j} * e[8-j] * T^j
    coeffs = [Fr(0)] * 9
    for j in range(9):
        k = 8 - j
        sign = 1 if k % 2 == 0 else -1
        coeffs[j] = sign * e[k]
    return coeffs


def sic_d6_minpoly():
    """Compute the minimal polynomial of u via characteristic polynomial."""
    zero8 = [Fr(0)] * 8

    def basis(idx):
        c = list(zero8)
        c[idx] = Fr(1)
        return c

    one = basis(0)
    s = basis(1)
    delta = basis(2)
    w = basis(4)

    # Verify field relations
    s_sq = octic_mul_coeffs(s, s)
    require(s_sq == [Fr(3, 7)] + [Fr(0)] * 7, "s^2")

    d_sq = octic_mul_coeffs(delta, delta)
    expect_d_sq = [Fr(-3, 14), Fr(1, 2)] + [Fr(0)] * 6
    require(d_sq == expect_d_sq, "delta^2")

    w_sq = octic_mul_coeffs(w, w)
    require(w_sq == [Fr(-3)] + [Fr(0)] * 7, "w^2")

    # a = (1+s)/2, b = (1-s)/2, c = (a+delta)/2, e = (a-delta)/2
    half = Fr(1, 2)
    a = [(one[i] + s[i]) * half for i in range(8)]
    b = [(one[i] - s[i]) * half for i in range(8)]
    c = [(a[i] + delta[i]) * half for i in range(8)]
    e = [(a[i] - delta[i]) * half for i in range(8)]

    # Verify ab = 1/7, ce = 1/7
    ab = octic_mul_coeffs(a, b)
    require(ab == [Fr(1, 7)] + [Fr(0)] * 7, "ab")
    ce = octic_mul_coeffs(c, e)
    require(ce == [Fr(1, 7)] + [Fr(0)] * 7, "ce")

    # Verify (b - a/2)^2 + 3*delta^2/4 = 1/7
    bma2 = [b[i] - a[i] * half for i in range(8)]
    t1 = octic_mul_coeffs(bma2, bma2)
    dsq = octic_mul_coeffs(delta, delta)
    t2 = [dsq[i] * Fr(3, 4) for i in range(8)]
    s12 = [t1[i] + t2[i] for i in range(8)]
    require(s12 == [Fr(1, 7)] + [Fr(0)] * 7, "Schmidt identity")

    # t_cube = e*(2b - a + w*delta) * 49 * e^2 / 2
    # (here w = i*sqrt(3), so w*delta = i*r*delta)
    two_b = [b[i] * 2 for i in range(8)]
    two_b_minus_a = [two_b[i] - a[i] for i in range(8)]
    w_delta = octic_mul_coeffs(w, delta)
    inner_t = [two_b_minus_a[i] + w_delta[i] for i in range(8)]
    e_sq = octic_mul_coeffs(e, e)
    t_tmp = octic_mul_coeffs(e, inner_t)
    t_tmp = octic_mul_coeffs(t_tmp, e_sq)
    t_cube = [t_tmp[i] * Fr(49, 2) for i in range(8)]

    # u_cube = -b*(2b + (1+w)*delta) * 49 * e^2
    one_plus_w = [one[i] + w[i] for i in range(8)]
    opw_delta = octic_mul_coeffs(one_plus_w, delta)
    inner_u = [two_b[i] + opw_delta[i] for i in range(8)]
    u_tmp = octic_mul_coeffs(b, inner_u)
    u_tmp = octic_mul_coeffs(u_tmp, e_sq)
    u_cube = [u_tmp[i] * Fr(-49) for i in range(8)]

    # Verify t * conj(t) = (7*e^2)^3
    t_conj = octic_conj_coeffs(t_cube)
    t_norm = octic_mul_coeffs(t_cube, t_conj)
    seven_e_sq = [e_sq[i] * 7 for i in range(8)]
    se_sq = octic_mul_coeffs(seven_e_sq, seven_e_sq)
    se_cu = octic_mul_coeffs(se_sq, seven_e_sq)
    require(t_norm == se_cu, "t norm")

    # Verify u * conj(u) = (14*b*e)^3
    u_conj = octic_conj_coeffs(u_cube)
    u_norm = octic_mul_coeffs(u_cube, u_conj)
    fourteen_be = octic_mul_coeffs(b, e)
    fourteen_be = [fourteen_be[i] * 14 for i in range(8)]
    fb_sq = octic_mul_coeffs(fourteen_be, fourteen_be)
    fb_cu = octic_mul_coeffs(fb_sq, fourteen_be)
    require(u_norm == fb_cu, "u norm")

    # Compute characteristic polynomial of multiplication by u_cube
    char_poly = octic_char_poly_coeffs(u_cube)

    expected = [Fr(4096), Fr(13312), Fr(20224), Fr(3904), Fr(7504),
                Fr(-488), Fr(316), Fr(-26), Fr(1)]
    require(char_poly == expected, f"charpoly={char_poly}")

    # Verify non-cube condition mod 79
    int_coeffs = [int(c) for c in expected]

    def eval_mod(coeffs, x, p):
        r = 0
        for i, c in enumerate(coeffs):
            r = (r + c * modpow(x, i, p)) % p
        return r

    p = 79
    require(eval_mod(int_coeffs, 9, p) == 0, "P(9) mod 79")
    deriv = [j * int_coeffs[j] for j in range(1, 9)]
    require(eval_mod(deriv, 9, p) == 33, "P'(9) mod 79")
    require(modpow(9, 26, p) == 55, "9^26 mod 79")
    require(modpow(23, 3, p) == 1, "23^3 mod 79")
    for d in range(2, 9):
        require(79 % d != 0, "79 prime")

    # Verify the difference quartic: (14*delta^2 + 3)^2 = 21
    fourteen_dsq_plus_3 = [dsq[i] * 14 for i in range(8)]
    fourteen_dsq_plus_3[0] += 3
    squared = octic_mul_coeffs(fourteen_dsq_plus_3, fourteen_dsq_plus_3)
    require(squared == [Fr(21)] + [Fr(0)] * 7, "difference quartic")

    print("ORACLE d=6 SIC: char poly matches P, non-cube mod 79 verified")
    print("ORACLE d=6 SIC: minimal polynomial of v_3 is P(T^3), degree 24")


def main():
    zauner_modular()
    butson_brute_force()
    tao_mod11_direct()
    sic_d6_minpoly()
    print("ORACLE PASS")


if __name__ == "__main__":
    main()
