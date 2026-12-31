"""Exact witnesses. See DIVISOR_PROOFS.md, TOC_BOUNDS.md and SCALED_AUDIT.md."""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, isqrt


class InvalidCertificate(ValueError):
    pass


def require(test, label):
    if not test:
        raise InvalidCertificate(label)


def reject(fn, *args):
    try:
        fn(*args)
    except InvalidCertificate:
        return 1
    raise RuntimeError(f"mutation accepted by {fn.__name__}: {args}")


def characteristic(q):
    require(type(q) is int and q >= 2, 'field order')
    p = next((j for j in range(2, isqrt(q)+1) if q % j == 0), q)
    while q % p == 0:
        q //= p
    require(q == 1, 'non-prime-power order')
    return p


def griesmer_tail(q, k, delta):
    total = 0
    for _ in range(1, k):
        delta = (delta+q-1)//q
        total += delta
    return total


def cap(q, d, k):
    """Largest N consistent with Griesmer for [N,k,>=N-d] over Fq."""
    require(q >= 2 and k >= 2 and d >= k-1, 'code parameters')
    lo, hi = 0, q*d+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if griesmer_tail(q, k, mid) <= d:
            lo = mid
        else:
            hi = mid
    require(griesmer_tail(q, k, lo) <= d < griesmer_tail(q, k, hi), 'integer optimum')
    return d+lo


def published(q, g, d, k, n):
    require(max(n-q-1, 0)**2 <= 4*g*g*q, 'Hasse-Weil upper')
    require(k <= d+1 and n <= cap(q, d, k) <= (q+1)*d, 'Lemma 4.2 and Griesmer')
    if k >= 3:
        h = k-2
        a, b = divmod(d-1, h)
        require(g <= a*(a-1)*h+a*(2*b+1) <= a*(a+1)*h, 'Voloch')


@dataclass(frozen=True)
class Level:
    q: int
    i: int
    weights: tuple
    d: int
    n: int
    g: int
    k: int


def candidate(q, i):
    D = q**i
    d = (D*q-1)//(q-1)
    w = tuple((q*D-q**j)//(q-1) for j in range(i, -1, -1))
    return Level(q, i, w, d, D*q+1, (i*q*D-d+1)//2, i+2)


def principal_bound(q, k, d, y):
    """LP dual sum after k-1 Frobenius descents. Requires div(h)=Y-yP."""
    residual = d
    for _ in range(k-1):
        residual = q*residual-y
        require(residual >= 0, 'negative degree with a nonzero section')
    dual = sum(q**j for j in range(k-1))
    require(residual == q**(k-1)*d-dual*y, 'dual identity')
    return Q(q**(k-1)*d, dual)


def certify(c):
    """Reconstruct from local degrees and different exponents."""
    q, i = c.q, c.i
    p = characteristic(q)
    require(type(i) is int and i > 0, 'tower height')
    weights, g2, affine = [1], -2, q
    for _ in range(i):
        t = affine+weights[-1]
        require(t % p == 1 and gcd(t, q) == 1 and t % q == 1, 'ramification')
        require(t-((t-1)//q)*q == 1, 'local parameter')
        weights = [q*a for a in weights]+[t]
        affine *= q
        g2 = q*g2+(q-1)*(t+1)
    require(tuple(weights) == c.weights and 2*c.g-2 == g2 and c.n == affine+1, 'tower data')
    require(c.d == t < 2*weights[0] and all(a < b for a,b in zip(weights,weights[1:])), 'poles')
    require(c.k == 1+len(weights) and c.k == i+2, 'basis size')
    require((q-1)*c.d+2 == c.n and Q((q+1)*c.d, c.n-1) < Q(q+1, q-1), 'ratio')
    require(2*c.g == i*affine-t+1 == (q-1)*sum(weights[1:])-weights[0]+1, 'gap genus')
    if i*(q-1) > 1:
        require(Q(t,c.g) < Q(2, i*(q-1)-1), 'degree to genus')
    if i*(q-1) >= 3:
        require(t < c.g, 'below genus')
    require(principal_bound(q, c.k, t, affine) == affine, 'exact extremum')
    published(q, c.g, c.d, c.k, c.n)


def apery(c):
    """Enumerate pole residues of all standard monomials without x, then count gaps."""
    D = c.weights[0]
    minima = {0}
    for w in c.weights[1:]:
        minima = {a+j*w for a in minima for j in range(c.q)}
    require(len({a % D for a in minima}) == D, 'distinct residues')
    require(sum(a//D for a in minima) == c.g, 'genus by gaps')
    require(sum(1+(c.d-a)//D for a in minima if a <= c.d) == c.k, 'dimension by gaps')
    p = characteristic(c.q)
    require(min(a for a in minima if a % p) == c.d, 'least prime-to-p pole')


def tower_checks():
    checked = small = 0
    for q in (2,3,4,5,7,8,9,11,13,16,17,25,27,32,37,49,64,81,121,256,1024):
        for i in (*range(1,13), 25, 60, 128):
            c = candidate(q, i)
            certify(c)
            checked += 1
            if q**i <= 16384:
                apery(c)
                small += 1
    for i in range(2, 33):
        q = 4**i
        c = candidate(q,i)
        certify(c)
        require(Q(c.d*2**i, c.n-1) < Q(2, 2**i), 'scaled bias')
        require(Q((q+1)*c.d, c.n) < 1+Q(3,q), 'uniform obstruction')
    c = candidate(16, 2)
    require(c == Level(16,2,(256,272,273),273,4097,3960,4), 'reference witness')
    certs = [replace(c, **{field: getattr(c,field)+1}) for field in ('i','d','k','n','g')]
    certs += [replace(c, weights=(256,271,273)), candidate(12,2), replace(c, d=272)]
    bad = sum(reject(certify, x) for x in certs)
    bad += sum(reject(principal_bound,16,k,d,y) for k,d,y in
               [(4,272,4096),(4,273,4097),(5,273,4096)])
    print('N1 tower', checked+31, 'cases, residue enumerations', small, 'rejected', bad)
    print('N1 q=16 i=2 d=273 N=4097 g=3960 k=4 ratio', Q(17*c.d,c.n),
          'Griesmer cap', cap(16,273,4), 'principal cap 4097. OBSTRUCTION uniform f<=1')


def check_scaled():
    """Counting lemma, dimension cutoffs and a complete toy prefix-search oracle.

    The all-size proofs, including the induction steps, are in SCALED_AUDIT.md.
    No oracle, class equality, or class separation is assumed by this script.
    """
    from fractions import Fraction as Q
    from math import factorial

    class Invalid(ValueError):
        pass

    def need(test, why):
        if not test:
            raise Invalid("scaled: " + why)

    rejected = []

    def reject(label, verify, *args):
        try:
            verify(*args)
        except Invalid:
            rejected.append(label)
            return
        raise RuntimeError("scaled mutation accepted: " + label)

    def lg(x):  # ceiling of the binary logarithm on positive integers
        need(type(x) is int and x > 0, "nonpositive logarithm argument")
        return (x - 1).bit_length()

    def original(n, m):
        a = lg(n)**2
        s = 1 << a
        need(m == 2*a and m <= n and 1 << m == s*s, "old dimension")
        need(m <= s and 3*(2*s)**2 <= 1 << (2*a+4), "gate budget")
        need(s >= 16 and s > 2*a+4, "strict table gap")

    def constants(e_bound, d):
        # sum_{j>=4} 1/j! <= (1/24)/(1-1/5).
        upper = sum((Q(1, factorial(j)) for j in range(4)), Q(0)) + Q(5, 96)
        need(upper < e_bound, "factorial induction")
        need(d >= Q(129, 128), "wiring bound")
        need(d**2048 > 3*2048 and d > Q(2049, 2048), "polynomial slack")
        need((e_bound*d**3)**2 < 8, "exponential slack")

    constants(Q(11, 4), Q(129, 128))
    reject("factorial", constants, Q(27, 10), Q(129, 128))
    reject("wires", constants, Q(11, 4), Q(1))
    reject("slack", constants, Q(11, 4), Q(65, 64))

    def dimension(s):
        return lg(s*(2*lg(s)+3)) - 1

    def improved(n, s, m):
        q = lg(s)
        need(q >= 12 and 1 <= m <= n and 128*m <= s, "new dimension")
        need(1 << (m+1) >= s*(2*q+3), "table too short")

    # Whole ceil-log buckets. The old expression fits from ell=8 on by
    # doubling, and bounds the new one. Explicitly test both bucket edges.
    need(2*8**2 == 1 << 7 and 9**2 < 2*8**2, "induction anchor")
    need(12 + lg(12+2) == (1 << 11)//128, "smallest q")
    for ell in range(5, 33):
        q = ell**2
        s = 1 << q
        m = dimension(s)
        need(m == q + lg(q+2) and m < 2*q, "short table formula")
        need(1 << (m-1) <= s*(q+1), "adjacent table obstruction")
        lo, hi = (1 << (ell-1))+1, 1 << ell
        if hi >= 98:
            original(max(lo, 98), 2*q)
            original(hi, 2*q)
        improved(max(lo, 30 if ell == 5 else 42), s, m)
        improved(hi, s, m)
    reject("old cutoff", original, 97, 98)
    reject("bad old length", original, 256, 127)
    reject("new cutoff", improved, 41, 1 << 36, 42)
    reject("short table", improved, 42, 1 << 36, 41)
    reject("size range", improved, 16, 2048, 15)
    reject("wire cap", improved, 17, 2049, 17)

    # B is the last term of the bound with common D=(s+m-1)^2.
    # Check the squared comparison directly at tractable, nontrivial sizes.
    for s in (2049, 2259, 4096, 8192):
        m = dimension(s)
        improved(m, s, m)
        numerator = (s+m-1)**(2*s)
        denominator = factorial(s-1)
        need((3*numerator)**2 < (8*s*s)**s * denominator**2, "3B too large")
        need(s**(2*s) > (2*s)**s * denominator, "B lower bound")
    for n in range(15, 257):
        h = n - (n.bit_length()-1) + 1
        t = (1 << (n+1)) // (2*h+3)
        need(t >= n and lg(t) <= h, "exponential schedule")
        improved(n, t, dimension(t))

    # Two-input circuits, masks in row order 00, 01, 10, 11.
    # Count every ordered program, including repeated wires and dead code.
    inputs = (3, 5)
    explicit = [set(inputs) for _ in range(5)]

    def programs(wires, depth):
        if depth == 4:
            return
        for a in wires:
            outputs = [15 ^ a]
            for b in wires:
                outputs.extend((a & b, a | b))
            explicit[depth+1].update(outputs)
            for out in outputs:
                programs(wires + (out,), depth+1)

    programs(inputs, 0)
    # Independent enumeration up to permutation and semantic redundancy.
    states = {frozenset(inputs)}
    for k in range(5):
        if k:
            explicit[k].update(explicit[k-1])
        need(set().union(*states) == explicit[k], "pruned enumeration")
        if k < 4:
            new = set()
            for state in states:
                fresh = {15 ^ a for a in state}
                for a in state:
                    for b in state:
                        if a < b:
                            fresh.update((a & b, a | b))
                new.update(state | {x} for x in fresh - state)
            states = new

    universe = {format(x, "04b") for x in range(16)}
    hard = [universe - {format(x, "04b") for x in layer} for layer in explicit]
    need(hard[3] == {"0110", "1001"} and not hard[4], "exact size spectrum")
    need({x for x in universe if x.count("1") == 2} - hard[3] ==
         {"0011", "0101", "1010", "1100"}, "matched easy tables")

    def certify(pool, witness):
        need(witness in pool, "table has a small circuit")
        prefix = ""
        for bit in witness:
            possible = any(t.startswith(prefix+"0") for t in pool)
            need((bit == "0") == possible, "not the first viable branch")
            prefix += bit

    for pool in hard[:4]:
        prefix = ""
        for _ in range(4):
            prefix += "0" if any(t.startswith(prefix+"0") for t in pool) else "1"
        certify(pool, prefix)
        need(prefix == min(pool), "prefix search disagrees with full scan")
    reject("same-weight easy", certify, hard[3], "0101")
    reject("nonminimal hard", certify, hard[3], "1001")
    reject("extra gate", certify, hard[4], "0110")
    print("N1 scaled counting: continuous n cutoffs 98 -> 42, original 256;"
          " two-input reachable counts", [len(layer) for layer in explicit],
          "first hard at s=3: 0110; rejected mutations", len(rejected))
    return len(rejected)


def check_repo():
    """Independent replay of the Ben-Aroya target verify.py:95–314.
    Genus and ramification formulas are inputs for the arithmetic tests.
    """
    mutations = 0
    elements = range(16)

    def field16(modulus):
        # Coefficient bit i is the coefficient of X^i over F_2.
        def mul(x, y):
            out = 0
            while y:
                if y & 1:
                    out ^= x
                y >>= 1
                x <<= 1
                if x & 16:
                    x ^= modulus
            return out

        def power(x, n):
            v = 1
            for _ in range(n):
                v = mul(v, x)
            return v

        def inv(x):
            require(x != 0, "zero inverse")
            y = power(x, 14)
            require(mul(x, y) == mul(y, x) == 1, "inverse certificate")
            return y

        for x in elements:
            require(power(x, 16) == x and x ^ x == 0, "Frobenius or additive inverse")
            require(mul(x, 1) == x and mul(x, 0) == 0, "zero or unit")
            if x:
                inv(x)
        for a, b, c in product(elements, repeat=3):
            require(mul(a, b) == mul(b, a), "commutativity")
            require(mul(a, b ^ c) == mul(a, b) ^ mul(a, c), "distributivity")
            require(mul(mul(a, b), c) == mul(a, mul(b, c)), "associativity")

        def tr(x):
            return power(x, 4) ^ x

        def artin(x):
            return mul(x, x) ^ x

        subfield = {x for x in elements if power(x, 4) == x}
        omega = {x for x in elements if tr(x)}
        require(len(subfield) == 4 and len(omega) == 12, "trace kernel")
        require({tr(x) for x in elements} == subfield, "trace image")
        require({x for x in elements if artin(x) == 0} == {0, 1}, "AS zero")
        require({x for x in elements if artin(x) == 1} == subfield - {0, 1}, "AS one")
        require(all(artin(artin(x)) == tr(x) for x in elements), "AS composition")
        for a in omega:
            den = power(a, 3) ^ 1
            require(a != 0 and den != 0, "T2 pole")
            c = mul(power(a, 4), inv(den))
            require(c in subfield - {0}, "T2 value")
            roots = {x for x in elements if tr(x) == c}
            require(len(roots) == 4 and roots <= omega, "T2 splitting")
        return mul, power, inv

    field16(0b11001)  # independent presentation X^4+X^3+1
    mul, power, inv = field16(0b10011)  # target presentation X^4+X+1
    mutations += reject(field16, 0b10101)  # (X^2+X+1)^2
    mutations += reject(inv, 0)

    # New tower: identical pole orders after adding 1, different fibers.
    # The first step uses z0=x. Later all (x,z_previous) pairs are possible
    # for the split tower. Evaluate both right sides on the same pairs.
    def fibers(shift, expected):
        values = [power(y, 16) ^ y for y in elements]
        for x, previous in product(elements, repeat=2):
            rhs = mul(power(x, 16) ^ x, previous) ^ shift
            require(values.count(rhs) == expected, "wrong size of affine fiber")

    fibers(0, 16)
    fibers(1, 0)
    mutations += reject(fibers, 1, 16)
    mutations += reject(fibers, 0, 15)

    def t2(r, m):
        characteristic(r)
        require(m >= 1, "T2 level")
        g = (r**(m//2) - 1) * (r**((m+1)//2) - 1)
        lower = (r-1)*r**m + 1
        require(g < r**m and lower > (r-1)*g+1, "T2 numerator")
        require(lower <= r*r + 1 + 2*r*g, "Hasse-Weil compatibility")
        if m == 2:
            require(2*g-2 == -2*r + 2*(r-1)*r, "T2 level 2 Hurwitz")
        return g, lower

    def first(m, t, final_g):
        g, lower = t2(4, m)
        require(m % 2 == 0 and g == (2**m-1)**2, "T2 even genus")
        count = 3*g
        require(count <= lower-1 and t == 2*(4*g+2)+1, "AS input")
        require(t-1-count == 5*g+4 > 2*g-2, "Riemann-Roch threshold")
        stage = 2*(2*g-2) + t+1
        final = 2*stage + t+1
        require(stage == 4*g+t-3, "first Hurwitz step")
        require(final == 8*g+3*t-5 == 2*final_g-2 == 4*(2*g-2)+3*(t+1),
                "second Hurwitz step")
        require(0 < 4*(2*g+1) < t < final_g, "conorm and small degree")
        require(2*(g+1) > 2*g+1 and (2*g+1)-g+1+1 == g+3 > g, "closure and rank")
        y = 4*count
        require(y == 12*g and y+1 <= 17+8*final_g, "split places")
        if m == 2:
            require(g == 9 and 12 < Q(17*t, y+1) < 13, "weak witness at level 2")
        else:
            require(g >= 225 and 17*t < 12*y < 12*(y+1), "published ratio")
        # Use every guaranteed split place except infinity in the RR condition.
        full = lower-1
        require(t-1-full-(2*g-2) == 3*(2**m-2)**2 > 0, "full split set")
        require(Q(17*t, 4*full) < Q(34, 3), "full-set ratio")

    for m in range(2, 15, 2):
        g = (4**(m//2)-1)**2
        first(m, 8*g+5, 16*g+6)
    mutations += reject(first, 2, 76, 150)
    mutations += reject(first, 2, 77, 151)
    mutations += reject(first, 3, 77, 150)
    mutations += reject(t2, 6, 2)

    def second(r, m, ell):
        g, lower = t2(r, m)
        q = r*r
        require(m % 2 == 0 and 1 <= ell <= g, "even level and dimension")
        d = 2*g+1
        require(2*(g+1) > d and d-g+1 == g+2, "T2 closure and rank")
        require(d < 2*r**m, "improved T2 degree")
        require(Q(d*(q+1), lower) < Q(2*(q+1), r-1) < Q(3*(q+1), r-1),
                "T2 first ratio")
        d = g+ell
        require(Q(d*(q+1), lower) < Q(2*(q+1), r-1), "T2 second ratio")
        if r >= 3:
            require(d < lower-1, "disjoint evaluation set")
        return Q(d, lower)

    for r in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16):
        for m in range(1, 9):
            g, _ = t2(r, m)
            if m % 2 == 0:
                second(r, m, g)
                second(r, m, 1)
    require(t2(2, 3)[0] == 3 and 2*3-2 == 2*(2*1-2)+2*(2-1)*2, "T2 third level")
    require(t2(4, 2) == (9, 49) and t2(4, 4) == (225, 769), "T2 reference values")

    def epsilon(den, r):
        require(Q(2, r-1) <= Q(1, den), "field too small for epsilon certificate")
        require(second(r, 4, (r*r-1)**2) < Q(1, den), "epsilon ratio")

    for den, r in ((2, 5), (4, 9), (8, 17), (16, 37)):
        epsilon(den, r)
    mutations += reject(second, 4, 2, 10)
    mutations += reject(epsilon, 16, 32)
    print("N0 repo replay GF16 in two presentations, T2 fibers 12/12, AS roots 2,2,4,"
          " Thm1 levels 7, Thm2 10 fields x 8 levels, epsilon cases 4")
    print("N1 full split ratio < 34/3, T2 multiplier 3 -> 2,"
          " F16 tower roots 16 vs +1 null 0 on 256 pairs, rejected mutations", mutations)
    return mutations


def check_toc():
    """Exact cases of the all-size deductions in TOC_BOUNDS.md."""
    from collections import Counter

    def hermitian(p, r):
        poles = {p*i + (p+1)*j for j in range(p)
                 for i in range(1+(r-(p+1)*j)//p)}
        K = sum(max(0, 1+(r-j*(p+1))//p) for j in range(p))
        g, q, N = p*(p-1)//2, p*p, p**3+1
        require(len(poles) == K <= r+1 and K >= r+1-g, 'Hermitian dimensions')
        if r >= 2*g-1:
            require(K == r+1-g, 'Riemann-Roch threshold')
        if K >= 2:
            published(q, g, r, K, N)
        require(N == q+1+2*g*p, 'Hasse-Weil equality')
        return K

    def construction(k, L, H, p, r, M):
        e = Q(1, 2**L)
        T = k/(e*e*H)
        require(H in (1,L) and k >= 1 and L >= 1 and k*e*e <= H, 'regime')
        a = p.bit_length()-1
        require(a >= 1 and p == 2**a and p**4 <= T < (2*p)**4, 'field rounding')
        require(r == int(e*p**3) and r <= p*p and a <= L <= 4+4*a, 'pole or log')
        t = r//(p+1)
        K = hermitian(p,r)
        require(t < p and t*(p+1) <= e*p**3 and M == comb(t+2,2) <= K, 'Bezout basis')
        require(K >= (e*p**3/(2*(p+1)))**2, 'Thm 3.7 displayed bound')
        require(72*H*M > k and 288*(2*a*K) > k and (p**5)**4 <= T**5, 'constants')

    trials = 0
    for L in range(1, 9):
        for H in sorted({1,L}):
            end = 4**L*H
            for k in sorted({1,2,3,4,5,7,8,11,16,end//2,end-1,end}):
                if k > end:
                    continue
                T = Q(k*4**L,H)
                if T < 16:
                    require(k < 8 and 2**4 <= T**5, 'one-bit fallback')
                    continue
                p = 1 << ((int(T).bit_length()-1)//4)
                r = p**3//(1 << L)
                construction(k,L,H,p,r,comb(r//(p+1)+2,2))
                trials += 1
    # p=4, e=1/8, k=8 gives r=8 and three unweighted monomials.
    construction(8,3,1,4,8,3)
    bad = reject(construction,8,3,1,8,8,3)
    bad += reject(construction,8,3,1,4,9,3)
    bad += reject(construction,8,3,1,4,8,4)

    for L in range(1,10):
        E = 2**L
        for k in (1,2,7,31,257):
            b = 1
            while b*2**b < k*E:
                b += 1
            q, K = 2**b, (k+b-1)//b
            require((K-1)*E < q and K*b >= k and k*E <= 2**(2*b), 'Reed-Solomon')
            require(q*2*b <= 8*k*E, 'equation 3.1')
        # Parameter arithmetic conditional on sufficiently many rational places.
        q, b = 16*E*E, 4+2*L
        g = q*q
        Y, K = 2*g*E, g+1
        require(Y < (isqrt(q)-1)*g and Y*q*L <= 16*K*b*E**3, 'equation 3.2')
        for s in range(max(1,2*L-2), 2*L+6):
            require(8*L*2**s >= s*E*E, 'large genus lower bound')

    def descent(m, d, dp, Y, Yp, e, base, lifted):
        require(0 < e <= m and lifted == tuple(e*v for v in base), 'valuation lift')
        require(e*max(-v for v in base) <= d and m*dp <= d, 'conorm degree')
        require(0 < Yp <= Y <= m*Yp and dp*Y <= d*Yp, 'Lemma 4.5')
    # Hermitian x projection. Unique pole upstairs with e=p, affine fibers split.
    descent(4,4,1,64,16,4,(0,-1),(0,-4))
    bad += reject(descent,4,4,1,64,15,4,(0,-1),(0,-4))
    bad += reject(descent,4,4,1,64,16,4,(0,-1),(0,-3))

    def lower(q,g,d,K,Y,N):
        b = q.bit_length()-1
        require(q == 2**b and K >= 2 and 0 < 2*d <= Y <= N, 'Theorem 4.1 range')
        published(q,g,d,K,N)
        k, e, n = b*K, Q(d,Y), q*Y
        z = k/e
        L = Q(int(z).bit_length()-1)
        require(2**int(L) <= z < 2**(int(L)+1), 'log bracket')
        if q > k/e**3:
            require(n*n * e**5 * L**2 >= k*k, 'large q')
            return 'large q'
        require(q <= z**3, 'log ratio')
        L = max(L, Q(b,3))  # still a lower bound for log2(k/e)
        # Independent refinement, retaining both additive shifts.
        if K == 2 or Y <= 3*q:
            require(64*n*(e*L)**2 >= k*k, 'refined first term')
        else:
            h = K-2
            u,v = divmod(d-1,h)
            C = u*(u-1)*h+u*(2*v+1)
            require((d-1)**2-h*C == u*h*(h-1)+v*v and g <= C, 'exact slack')
            require(N*N <= 16*g*g*q and (4*n*e*e)**2 >= q*h*h, 'refined genus')
            require((64*n*L)**2 * e**5 >= k*k, 'refined second term')
        if K == 2 or Y <= 4*q:
            if K == 2:
                require(2*q*e >= 1 and 2*n*e*e >= 1, 'pencil')
            else:
                require(4*n >= Y*Y and 2*d >= K, 'few places')
            require(144*n*(e*L)**2 >= k*k, 'first term')
            return 'pencil' if K == 2 else 'few'
        require(g*g > q and N*N <= 16*g*g*q, 'Hasse-Weil step')
        require(g*(K-2) <= 2*d*d and 2*q*e >= 1, 'shifted Castelnuovo and pencil')
        require((8*n*e*e)**2 >= q*(K-2)**2, 'many places')
        require((144*n*L)**2 * e**5 >= k*k, 'second term')
        return 'many'

    cases = ((4096,0,1,2,2,4097), (64,28,8,2,512,513),
             (16,0,3,4,16,17), (16,6,5,3,64,65), (64,28,9,3,512,513))
    require({lower(*c) for c in cases} == {'large q','pencil','few','many'}, 'case coverage')
    bad += reject(lower,64,28,9,3,512,514)
    bad += reject(lower,64,28,1,1,512,513)
    for a in (10,16,32,64):
        p = 2**a
        k, e, n = 2*a, Q(1,p**3), p**5
        U = 5*a
        require(1//p == 1//(p+1) == 0, 'only the weight-zero monomial')
        require(k/e <= 2**U and 144*n < (k/(e*U))**2 and
                (144*n*U)**2 * e**5 < k*k, 'K=1 obstruction')

    # GF(16) as binary polynomials modulo z^4 + z + 1.
    F = range(16)
    def table(poly):
        def times(a,b):
            v = 0
            while b:
                if b & 1:
                    v ^= a
                a = (a << 1) ^ (poly if a & 8 else 0)
                b >>= 1
            return v
        T = [[times(a,b) for b in F] for a in F]
        require(all(sorted(T[a]) == list(F) for a in range(1,16)), 'field multiplication')
        return T

    T = table(19)
    bad += reject(table,17)
    f4 = [T[T[i][i]][T[i][i]] for i in F]
    A = [(x,y) for x,y in product(F,repeat=2) if f4[y]^y == T[f4[x]][x]]
    had = [sum((s & c).bit_count() & 1 for c in F) for s in F]
    require(len(A) == 64 and had == [0]+[8]*15, 'trace and Hadamard')
    def spectra(points):
        affine, projective = Counter(), Counter()
        for a,b,c in product(F,repeat=3):
            if not (a or b or c):
                continue
            symbols = [T[a][x]^T[b][y]^c for x,y in points]
            zeros = symbols.count(0)
            require(2*sum(had[s] for s in symbols) == (64-zeros)*16, 'binary weights')
            affine[zeros] += 1
            projective[zeros+(b == 0)] += 1  # infinity is [0:1:0]
        return affine,projective

    def certify_spectra(aff,proj):
        require(aff == {0:15,1:960,4:240,5:2880} and
                proj == {1:975,5:3120}, 'Hermitian line census')
    certify_spectra(*spectra(A))
    B = [(1-x if x < 2 else x,y) for x,y in A]
    require(len(set(B)) == len(A) and all(Counter(t[i] for t in A) ==
            Counter(t[i] for t in B) for i in (0,1)), 'matched marginals')
    null = spectra(B)
    require(max(null[0]) == max(null[1]) == 7, 'coordinate-swap control')
    bad += reject(certify_spectra,*null)
    require(hermitian(4,5) == 3 and cap(16,4,3) < 65 and
            60 + (60+15)//16 + (60+255)//256 == 65 < cap(16,5,3) == 69,
            'Griesmer equality at fixed length')
    print('N0 ToC 2.6/3.7:', trials, 'dyadic cases, 4.1 K>=2 all four branches;'
          ' OBSTRUCTION K=1; N1 GF16 [65,3,60] 4095 forms, matched null 7 vs 5; mutations', bad)
    return bad


if __name__ == '__main__':
    check_repo()
    check_toc()
    tower_checks()
    check_scaled()
