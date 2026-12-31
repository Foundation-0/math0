"""Exact certificates for flags, residue pencils and integral trace moments."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm, prod


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            yield p, e
        p += 1
    if n > 1:
        yield n, 1


def totient(n):
    return prod((p-1)*p**(e-1) for p, e in factors(n))


def ram(m, s):
    n = m // gcd(m, s)
    f = list(factors(n))
    if any(e > 1 for p, e in f):
        return 0
    return (-1)**len(f) * (totient(m) // totient(n))


def divide(a, g):
    """Ascending coefficients, monic divisor. Pad remainder to quotient-ring rank."""
    d = len(g)-1
    require(d > 0 and g[-1] == 1, "monic")
    b = list(a) + [0]*max(0, d-len(a))
    for i in range(len(b)-1, d-1, -1):
        if b[i]:
            for k in range(d):
                b[i-d+k] -= b[i]*g[k]
    return tuple(b[d:]), tuple(b[:d])


@lru_cache(None)
def cyclo(m):
    g = (-1,) + (0,)*(m-1) + (1,)
    for d in range(1, m):
        if m % d == 0:
            g, rem = divide(g, cyclo(d))
            require(not any(rem), "division", m, d)
    require(len(g)-1 == totient(m), "degree", m)
    return g


def mul(a, b, g):
    h = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                h[i+j] += x*y
    return divide(h, g)[1]


def power_rows(g, count):
    v = (1,) + (0,)*(len(g)-2)
    for _ in range(count):
        yield v
        v = divide((0,) + v, g)[1]


def denom(m, j):
    n = m // gcd(m, 24*j)
    return prod(p**((e+1)//2) for p, e in factors(n))


def phase_rows(m, j, units, g):
    """Row s is S(s,j;m) in the integral power basis."""
    d = len(g)-1
    tail = [(i, c) for i, c in enumerate(g[:-1]) if c]
    rows = []
    for s in range(m):
        a = [0]*m
        for u, v in units:
            a[(s*u+j*v) % m] += 1
        aligned = max(a) == d
        require(aligned == (24*j % m == 0 and (2*(s+j)) % m == 0),
                "phase equality", m, j, s)
        for r in range(m-1, d-1, -1):
            if a[r]:
                for i, c in tail:
                    a[r-d+i] -= c*a[r]
        rows.append(a[:d])
    return rows


def interpolant(m, g, rows):
    """m times the interpolant. Reduce the inverse Fourier transform in X."""
    d = len(g)-1
    b = [rows[-r][:] for r in range(m)]
    tail = [(i, c) for i, c in enumerate(g[:-1]) if c]
    for r in range(m-1, d-1, -1):
        for i, c in tail:
            v = b[r-d+i]
            b[r-d+i] = [x-c*y for x, y in zip(v, b[r])]
    return b[:d]


def check_phases():
    total, moments, integral, pairs = 0, 0, 0, 0
    deep = (64, 81, 121, 125, 128, 169, 243, 256, 343, 512, 625, 729)
    for m in (*range(1, 61), *deep):
        g = cyclo(m)
        d = len(g)-1
        units = [(u, pow(u, -1, m)) for u in range(m) if gcd(u, m) == 1]
        c = [ram(m, i) for i in range(m)]
        if m > 1:
            p = next(factors(m))[0]
            require(max(map(abs, c[1:]))*(p-1) == d, "sharp Ramanujan", m)
        for j in (range(m) if m <= 60 else (1,)):
            rows = phase_rows(m, j, units, g)
            b = interpolant(m, g, rows)
            content = gcd(m, *(gcd(*row) for row in b))
            D = m // content
            require(D == denom(m, j), "denominator", m, j, D)
            require((D == 1) == all(not any(row[1:]) for row in rows),
                    "rationality", m, j)
            if D == 1:
                integral += 1
                require(rows == [[c[(s+j) % m]] + [0]*(d-1) for s in range(m)],
                        "monomial", m, j)
            if m <= 24:
                for s, row in enumerate(rows):
                    for k in range(d):
                        value = sum(c[(s+i) % m]*b[i][k] for i in range(d))
                        require(value == m*row[k], "trace reconstruction", m, j, s, k)
                    moments += 1
            total += 1
            pairs += m
    N = lcm(*range(1, 61))
    upper = sum(Fraction(totient(m), m**3) for m in range(1, 61))
    require(sum(Fraction(abs(ram(m, N)), m**3) for m in range(1, 61)) == upper,
            "finite simultaneous extremum")
    require(upper < sum(Fraction(1, m*m) for m in range(1, 61)), "strict improvement")
    return (f"phase triples={pairs}, denominators={total}, integral={integral}, "
            f"trace reconstructions={moments}, simultaneous extremum through 60")


def det(A):
    """Fraction-free elimination with row exchanges, det(empty)=1."""
    if not A:
        return 1
    a = [list(r) for r in A]
    n = len(a)
    sign, prev = 1, 1
    for i in range(n-1):
        t = next((t for t in range(i, n) if a[t][i]), None)
        if t is None:
            return 0
        if t != i:
            a[i], a[t] = a[t], a[i]
            sign = -sign
        for r in range(i+1, n):
            for k in range(i+1, n):
                a[r][k], rem = divmod(a[i][i]*a[r][k]-a[r][i]*a[i][k], prev)
                require(rem == 0, "fraction-free division")
        prev = a[i][i]
    return sign*a[-1][-1]


def hankel(seq, n, s=0):
    return [seq[s+i:s+i+n] for i in range(n)]


def check_residue():
    runs = 0
    jacobi = 0
    cases = [(cyclo(m), m) for m in range(1, 26)]
    cases += [((0, 0, 1), 0), ((0, 0, 0, 1), 0), ((2, -3, 0, 1), 0)]
    for g, m in cases:
        d = len(g)-1
        mon = list(power_rows(g, 4*d+12))
        der = tuple(i*g[i] for i in range(1, d+1))
        seq = [sum(mon[t+i][i] for i in range(d)) for t in range(2*d+10)]
        require(seq == [mul(der, mon[t], g)[-1] for t in range(len(seq))],
                "regular trace", g)
        if m:
            require(seq == [ram(m, s) for s in range(len(seq))], "cyclotomic trace", m)
        res = [v[-1] for v in mon]
        require(det(hankel(res, d)) == (-1)**(d*(d-1)//2), "residue", g)
        base = det(hankel(seq, d))
        require(bool(base) == bool(m), "separability", g)
        for s in range(4):
            for n in range(1, d+1):
                def value(k, t):
                    return det(hankel(seq, k, t))
                require(value(n+1, s)*value(n-1, s+2) ==
                        value(n, s)*value(n, s+2)-value(n, s+1)**2, "Jacobi", g, n, s)
                jacobi += 1
            for z in (-1, 0, 1, 2):
                shifted = [b-z*a for a, b in zip(seq, seq[1:])]
                gz = sum(x*z**i for i, x in enumerate(g))
                require(det(hankel(shifted, d, s)) ==
                        base*((-1)**d*g[0])**s*(-1)**d*gz, "leg", g, z, s)
                n = min(3, d)
                bordered = hankel(seq, n+1, s)
                bordered[-1] = [z**i for i in range(n+1)]
                require(det(bordered) == (-1)**n*det(hankel(shifted, n, s)),
                        "bordered leg", g, n)
            runs += 1
    return f"residue/trace pencils={runs}, condensation identities={jacobi}"


def check_weighted():
    """Determinants with coefficients in the cyclotomic ring, via subset expansion."""
    count = 0
    for m in range(1, 19):
        g = cyclo(m)
        d = len(g)-1
        if d > 8:
            continue
        units = [(u, pow(u, -1, m)) for u in range(m) if gcd(u, m) == 1]
        ordinary = det(hankel([ram(m, s) for s in range(2*d)], d))
        norm = (-1)**d*g[0]
        for j in range(m):
            moments = phase_rows(m, j, units, g)
            for s in (0, 1):
                @lru_cache(None)
                def minor(mask):
                    if not mask:
                        return (1,) + (0,)*(d-1)
                    i = d-mask.bit_count()
                    v, sign = [0]*d, 1
                    for k in range(d):
                        if mask >> k & 1:
                            term = mul(moments[(s+i+k) % m], minor(mask ^ (1 << k)), g)
                            v = [a+sign*b for a, b in zip(v, term)]
                            sign = -sign
                    return tuple(v)

                require(minor((1 << d)-1) == (ordinary*norm**(s+j),)+(0,)*(d-1),
                        "weighted determinant", m, j, s)
                count += 1
    return f"weighted cyclotomic determinants={count}"


def check_kdv():
    """Use exact jets of a Wronskian at the origin, without evaluating exponentials."""
    from itertools import product
    from math import comb

    def residual(rows, z):
        # Each row holds (spectral root, coefficient) pairs. None means no leg.
        terms = []
        for choice in product(*rows):
            x, w = zip(*choice)
            v = prod(x[j]-x[i] for j in range(len(x)) for i in range(j))
            leg = prod(a-z for a in x) if z is not None else 1
            terms.append((v*leg*prod(w), sum(x), sum(a**3 for a in x)))

        def jet(i, j):
            return sum(w*x**i*t**j for w, x, t in terms)

        matrix = [[sum(w*(a-z if z is not None else 1)*a**i for a, w in row)
                   for i in range(len(rows))] for row in rows]
        require(jet(0, 0) == det(matrix), "Wronskian", rows)
        if not jet(0, 0):
            return None

        # Differentiate tau * d_x log(tau) = d_x tau by the product rule.
        @lru_cache(None)
        def logx(i, j):
            lower = sum(comb(i, a)*comb(j, b)*jet(a, b)*logx(i-a, j-b)
                        for a in range(i+1) for b in range(j+1) if a+b)
            return Fraction(jet(i+1, j)-lower, jet(0, 0))

        return 8*logx(1, 1)-2*logx(4, 0)-24*logx(1, 0)*logx(2, 0)

    count = 0
    for n in range(1, 5):
        rows = [[(a, 1), (-a, a+1)] for a in range(1, n+1)]
        for z in (None, -2, 0, 1, 5):
            defect = residual(rows, z)
            if defect is not None:
                require(defect == 0, "KdV", n, z)
                count += 1
    require(count >= 12 and residual([[(1, 1), (2, 2)]], None) == Fraction(-4, 1),
            "unstable spectral row", residual([[(1, 1), (2, 2)]], None))
    return f"KdV jets={count}, non-invariant row rejected"


def check_trace():
    from itertools import product
    from math import comb
    blocks = lifts = 0
    for p in (2, 3, 5, 7, 11, 13):
        # Matrix units on even and odd copies of the standard module.
        for n, (even, odd) in product((1, 2, 3), ((1, 1), (1, 3), (p, 0), (2, 1))):
            units = list(product(range(n), repeat=2))
            signs = [1]*even + [-1]*odd
            gram = [[sum(t for t in signs if i == l and j == k)
                     for k, l in units] for i, j in units]
            require((det(gram) % p == 0) == ((even-odd) % p == 0),
                    "signed multiplicity", p, n, even, odd)
            blocks += 1
        # X^p and Phi_p(1+X), respectively. All candidate lifted derivatives
        # of the generator have constant coefficient congruent to 1 modulo p.
        for a in range(p):
            require(p*(1+p*a) % (p*p) == p, "nonlift", p)
            lifts += 1
        h = [comb(p, r+1) for r in range(p)]
        require(h[-1] == 1 and all(x % p == 0 for x in h[:-1]) and
                h[0] % (p*p) == p, "Eisenstein", p)
        for a, b in product(range(p), repeat=2):
            require((p*a*p*b-h[0]) % (p*p) != 0, "factor lift", p)
    # A self-adjoint nilpotent in the hyperbolic plane, regular dual numbers.
    require(det([[2, 0], [0, 0]]) == 0 and det([[0, 1], [1, 0]]) == -1,
            "trace versus residue")
    return f"signed blocks={blocks}, derivative constant lifts rejected={lifts}, Eisenstein primes=6"


def check_flags():
    """All endomorphisms and all four intermediate levels over F_2^3."""
    from itertools import product

    # Vectors are bit strings, subspaces are sets of vectors.
    zero, space = frozenset([0]), frozenset(range(8))
    lines = [frozenset([0, x]) for x in range(1, 8)]

    def perp(w):
        return frozenset(x for x in space if all((x & y).bit_count() % 2 == 0 for y in w))

    subs = [zero, *lines, *map(perp, lines), space]
    dim = {w: len(w).bit_length() - 1 for w in subs}
    # Increasing convention. Reversal negates position in either convention.
    flags = {}
    for a, b, c, e in product(subs, repeat=4):
        if a <= b <= c <= e:
            profile = (dim[a], dim[b], dim[c], dim[e])
            flags.setdefault(profile, []).append((a, b, c, e, space))

    def dual(f):
        return tuple(perp(w) for w in f[-2::-1]) + (space,)

    meet = {(a, b): dim[a & b] for a in subs for b in subs}

    def jumps(f):
        return [(i, w, v) for i, (w, v) in enumerate(zip(f, (zero,)+f)) if w != v]

    rev = {f: dual(f) for family in flags.values() for f in family}
    cuts = {f: jumps(f) for f in rev}

    def positions(f, g):
        out = []
        for i, a, prev in cuts[f]:
            for j, b, old in cuts[g]:
                mult = meet[a, b] - meet[prev, b] - meet[a, old] + meet[prev, old]
                require(mult >= 0, f, g, i, j)
                out.extend([j-i] * mult)
        require(len(out) == 3, f, g)
        return sorted(out)

    require(len(rev) == 355 and len(flags) == 35, "enumeration")
    for f, g in product(rev, repeat=2):
        require(positions(rev[f], rev[g]) == [-d for d in reversed(positions(f, g))], f, g)

    def primary(t):
        # Polynomial coefficient masks for all monic irreducibles through degree 3.
        for h in (2, 3, 7, 11, 13):
            d = h.bit_length() - 1
            ht = {}
            for v in space:
                y = 0
                for k in range(d, -1, -1):
                    y = t[y] ^ (v if h >> k & 1 else 0)
                ht[v] = y
            fixed = dim[frozenset(v for v in space if ht[v] == 0)]
            if fixed:
                size = dim[frozenset(v for v in space if ht[ht[ht[v]]] == 0)]
                require(size % d == 0, t, h)
                yield d, size // d, fixed == d

    def predict(profile, s, factors):
        intermediate = sorted(set(profile) - {0, 3})
        retained = [r for r in intermediate if profile.count(r) > s]
        weights = {r: [] for r in retained}
        for alloc in product(*(range(n+1) for _, n, _ in factors)):
            r = sum(i*d for i, (d, _, _) in zip(alloc, factors))
            if r in weights:
                weights[r].append(alloc)
        chains = [chain for chain in product(*weights.values())
                  if all(all(i <= j for i, j in zip(a, b))
                         for a, b in zip(chain, chain[1:]))]
        if not chains:
            return 0
        if len(chains) > 1 or retained != intermediate:
            return 2
        split = any(0 < i < n and not cyclic for alloc in chains[0]
                    for i, (_, n, cyclic) in zip(alloc, factors))
        return 2 if split else 1

    counts = [0, 0, 0]
    forced = two_sided = gaps = 0
    for a, b, c in product(space, repeat=3):
        t = (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
        factors = tuple(primary(t))
        require(sum(d*n for d, n, _ in factors) == 3, t, factors)
        image = {w: frozenset(t[v] for v in w) for w in subs}
        invertible = image[space] == space
        symmetric = all((x & t[y]).bit_count() % 2 == (t[x] & y).bit_count() % 2
                        for x in space for y in space)
        for profile, family in flags.items():
            for s in range(5):
                good = [f for f in family if all(image[f[i]] <= f[i+s] for i in range(4-s))]
                code = min(2, len(good))
                require(code == predict(profile, s, factors), t, profile, s, factors, code)
                counts[code] += 1
                if symmetric and code == 1 and all(u+v == 3 for u, v in zip(profile, profile[::-1])):
                    require(good[0] == rev[good[0]], t, profile)
                    forced += 1
                if invertible:
                    both = sum(all(f[i] <= image[f[i+s]] for i in range(4-s)) for f in good)
                    require((both == 1) == (code == 1), t, profile, s, both)
                    two_sided += 1
                    gaps += int(code != 0 and both == 0)
    require(gaps and forced, "missing witnesses")

    # In odd characteristic the regular trace of the dual numbers has rank one.
    for p in (3, 5, 7, 11, 13):
        rays = [(0, 1)] + [(1, i) for i in range(p)]

        def observed(pair):
            return [(a, b) for a, b in rays if all(
                pair(a, b, x, y) % p or pair(a, a+b, x, y) % p == 0 for x, y in rays)]

        radial = observed(lambda a, b, x, y: 2*a*x)
        cost = [int((a*(a+b)-b*a) % p != 0) for a, b in rays]
        stable = [v for v, d in zip(rays, cost) if d == 0]
        require(stable == observed(lambda a, b, x, y: a*y+b*x) == [(0, 1)], p)
        require(radial == rays and sum(d <= 1 for d in cost) == p+1, p)
    return (f"flags F2^3 pairs={len(rev)**2} empty/unique/multiple={tuple(counts)} "
            f"forced={forced} two_sided={two_sided} feasibility_gaps={gaps} radical_primes=5")


def check_depth():
    """Compute Smith exponents locally, then compare three finite lifting tests."""
    from itertools import product
    from math import gcd

    def smith(matrix, p):
        # Work modulo a power strictly beyond every predicted exponent.
        n = len(matrix)
        modulus = p
        while modulus <= 60:
            modulus *= p
        rows = [[x % modulus for x in row] for row in matrix]
        level = 0
        out = []
        for i in range(n):
            while True:
                pivot = next(((j, k) for j in range(i, n) for k in range(i, n)
                              if rows[j][k] % p), None)
                if pivot:
                    break
                modulus //= p
                if modulus == 1:
                    raise ArithmeticError("Smith test exhausted its precision")
                for j in range(i, n):
                    for k in range(i, n):
                        rows[j][k] //= p
                level += 1
            j, k = pivot
            rows[i], rows[j] = rows[j], rows[i]
            for row in rows:
                row[i], row[k] = row[k], row[i]
            unit = pow(rows[i][i], -1, modulus)
            for row in rows[i+1:]:
                scale = row[i] * unit % modulus
                if scale:
                    for k in range(i+1, n):
                        row[k] = (row[k] - scale * rows[i][k]) % modulus
            out.append(level)
        return out

    # Subtract lower-order roots from the complete periodic power sums.
    moments = {}
    grams = {}
    spectra = 0
    for m in range(1, 61):
        divisors = [u for u in range(1, m) if m % u == 0]
        c = [m * (s == 0) - sum(moments[u][s % u] for u in divisors) for s in range(m)]
        moments[m] = c
        d = sum(gcd(u, m) == 1 for u in range(m))
        gram = [[c[(i+j) % m] for j in range(d)] for i in range(d)]
        grams[m] = gram
        primes = [p for p in range(2, m+1) if m % p == 0 and moments[p][0] == p-1]
        for p in sorted(set(primes + [2, 3])):
            rest, a = m, 0
            while rest % p == 0:
                rest //= p
                a += 1
            small = d // (p-1) if a else 0
            expected = [a-1] * small + [a] * (d-small)
            if smith(gram, p) != expected:
                raise ArithmeticError(("trace spectrum", m, p))
            spectra += 1

    def pairing(x, y):
        return sum(a * b for a, b in zip(x, y))

    def kernels(matrix, p):
        # Enumerate all solutions by lifting one digit at a time.
        table = {1: {(0,) * len(matrix)}}
        digits = list(product(range(p), repeat=len(matrix)))
        for modulus in (1, p, p*p):
            solutions = set()
            for old in table[modulus]:
                for delta in digits:
                    x = tuple(a + modulus*b for a, b in zip(old, delta))
                    if all(pairing(x, row) % (modulus*p) == 0 for row in matrix):
                        solutions.add(x)
            table[modulus*p] = solutions
        return table

    # A two-dimensional block of conductor nine has two distinct positive depths.
    cases = [(grams[3], 3), (grams[4], 2), (grams[8], 2), (grams[12], 3),
             ([[6, -3], [-3, 6]], 3), ([[1, 0], [0, 4]], 2)]
    lifts = 0
    for gram, p in cases:
        exponents = smith(gram, p)
        table = kernels(gram, p)
        for s, r in ((1, 1), (1, 2), (2, 1)):
            low, step = p**s, p**r
            tests = table[low]
            upper = table[low * step]
            image = {tuple(x % low for x in y) for y in upper}
            # The p^r-torsion of coker H is represented by Hx/p^r
            # for x running through the kernel modulo p^r.
            torsion = {tuple(pairing(x, row) // step for row in gram)
                       for x in table[step]}
            survivors = {y for y in tests if all(pairing(y, z) % low == 0 for z in torsion)}
            length = sum(min(e, s) for e in exponents)
            kept = sum(min(e, s+r) - min(e, r) for e in exponents)
            if len(tests) != p**length or image != survivors or len(image) != p**kept:
                raise ArithmeticError(("Hom reduction", gram, p, s, r))
            lifts += 1
    return f"Smith spectra={spectra} (m=1..60), direct Hom reductions={lifts}"


def main():
    for test in (check_flags, check_trace, check_residue, check_kdv, check_weighted, check_phases, check_depth):
        print(test())
    print("PASS")


if __name__ == "__main__":
    main()
