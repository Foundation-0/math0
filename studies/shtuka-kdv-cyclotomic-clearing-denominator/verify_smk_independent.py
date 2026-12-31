"""Exact finite falsification tests. No project imports or file inputs."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, gcd, lcm, prod

PRIMES = (2, 3, 5, 7, 11, 13)


def demand(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def dim(space):
    return len(space).bit_length() - 1


def position(P, R):
    # Jumps of the R filtration on each P quotient over F2.
    ans = []
    for i, (u, v) in enumerate(zip(P, P[1:])):
        previous = 0
        for j in range(len(R) - 2, -1, -1):
            now = dim(u & R[j]) - dim(v & R[j])
            demand(now >= previous, "induced rank")
            ans.extend([j - i] * (now - previous))
            previous = now
    return sorted(ans)


def flag_trials():
    V = frozenset(range(8))
    O = frozenset([0])
    pt = [frozenset([0, i]) for i in range(1, 8)]
    perp = {u: frozenset(y for y in V if all((x & y).bit_count() % 2 == 0 for x in u))
            for u in [V, O] + pt}
    perp.update({v: u for u, v in perp.items()})
    spaces = list(perp)
    flags = [(V, u, v, w, y, O) for u in spaces for v in spaces if v <= u
             for w in spaces if w <= v for y in spaces if y <= w]
    profiles = defaultdict(list)
    dual = {}
    for P in flags:
        profiles[tuple(map(dim, P[1:-1]))].append(P)
        dual[P] = tuple(perp[u] for u in P[::-1])
    # Check each intersection rank used in every ordered pair of flags.
    for u, v in product(spaces, repeat=2):
        demand(dim(perp[u] & perp[v]) == 3-dim(u)-dim(v)+dim(u & v), "dual table")
    for P in flags:
        for R in flags:
            demand(position(dual[P], dual[R]) == [-i for i in position(P, R)[::-1]],
                   "dual positions")
    counts = Counter()
    for a, b, c in product(V, repeat=3):
        T = [0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c]
        image = {u: frozenset(T[x] for x in u) for u in spaces}
        inv = image[V] == V
        symmetric_map = all((x & T[y]).bit_count() % 2 == (T[x] & y).bit_count() % 2
                            for x in (1, 2, 4) for y in (1, 2, 4))
        # Generalized 0 and 1 spaces by iteration. The residual is simple.
        U = [T[T[T[x]]] for x in V]
        sizes = [dim([x for x in V if not U[x]]),
                 dim([x for x in V if not (U[x] ^ T[T[x]] ^ T[x] ^ x)])]
        simple = 3 - sum(sizes)
        demand(simple in (0, 2, 3), "residual dimension")
        eig = [dim([x for x in V if T[x] == t*x]) for t in (0, 1)]
        boxes = list(product(range(sizes[0]+1), range(sizes[1]+1), (0, simple) if simple else (0,)))
        allocations = {(): [()]}
        for retained in ((1,), (2,), (2, 1)):
            allocations[retained] = [chain for chain in product(boxes, repeat=len(retained))
                if tuple(map(sum, chain)) == retained and
                all(all(i >= j for i, j in zip(x, y)) for x, y in zip(chain, chain[1:]))]
        for ranks, pool in profiles.items():
            ones = [[] for _ in range(5)]
            twos = [[] for _ in range(5)]
            for P in pool:
                TP = tuple(image[u] for u in P)
                cost = max((i-j+1 for i in range(1, 5) for j in range(1, i+1)
                            if not TP[i] <= P[j]), default=0)
                for s in range(cost, 5):
                    ones[s].append(P)
                if inv:
                    full = max(map(abs, position(P, TP)))
                    reverse = max((i-j+1 for i in range(1, 5) for j in range(1, i+1)
                                   if not P[i] <= TP[j]), default=0)
                    demand(full == max(reverse, cost), "position test", P, T)
                    for s in range(full, 5):
                        twos[s].append(P)
            proper = tuple(r for r in (2, 1) if r in ranks)
            for s, accepted in enumerate(ones):
                kept = tuple(r for r in proper if ranks.count(r) > s)
                choices = allocations[kept]
                unique = kept == proper and len(choices) == 1 and all(
                    eig[t] == 1 or box[t] in (0, sizes[t])
                    for box in choices[0] for t in (0, 1))
                demand(bool(accepted) == bool(choices) and unique == (len(accepted) == 1),
                       "flag prediction", T, ranks, s)
                counts[min(2, len(accepted))] += 1
                if unique:
                    P = accepted[0]
                    symmetric = all(i+j == 3 for i, j in zip(ranks, ranks[::-1]))
                    adjoint = all(all((x & T[y]).bit_count() % 2 == 0
                                      for x in u for y in perp[u]) for u in P)
                    demand((P == dual[P]) == (symmetric and adjoint), "self-dual", P)
                    counts["dual"] += P == dual[P]
                    if symmetric_map and symmetric:
                        demand(P == dual[P], "self-adjoint subclass")
                        counts["forced"] += 1
                if inv:
                    demand(unique == (len(twos[s]) == 1), "inverse uniqueness")
                    counts["two"] += 1
                    counts["gap"] += bool(accepted) and not twos[s]
    summary = tuple(counts[x] for x in (0, 1, 2, "two", "gap"))
    demand(summary == (4064, 21564, 63972, 29400, 528), "flag census", summary)
    demand((counts["dual"], counts["forced"]) == (2596, 356), "adjoint census", counts)
    print("F2^3 pairs", len(flags)**2, "empty/single/many/two-sided/gaps", summary,
          "self-dual singletons", counts["dual"], "self-adjoint subclass", counts["forced"])


def boundary_trials():
    matrices = 0
    for p in PRIMES:
        lines = [(1, y) for y in range(p)] + [(0, 1)]
        # Projective enumeration against the characteristic-polynomial test.
        for u, v, w, z in product(range(p), repeat=4):
            fixed = sum((a*(w*a+z*b)-b*(u*a+v*b)) % p == 0 for a, b in lines)
            roots = sum(((u-t)*(z-t)-v*w) % p == 0 for t in range(p))
            demand(fixed == (p+1 if u == z and v == w == 0 else roots), "eigenlines")
            matrices += 1
        def gram(x, y, typ):
            a, b = x
            c, d = y
            return (a*d+b*c, a*c+b*d, 2*a*c, a*c)[typ] % p
        def observers(x, typ):
            return [y for y in lines if not gram(x, y, typ)]
        for r in (0, 1):
            stable = [(a, b) for a, b in lines if (a*(r*b+a)-b*r*a) % p == 0]
            demand(stable == [(0, 1)], "nilpotent/unipotent", p, r)
        demand(observers(stable[0], 0) == stable and observers(stable[0], 1) == [(1, 0)],
               "non-associative form")
        for typ in range(4):
            seen = [x for x in lines if all(not gram((x[0], sum(x)), y, typ)
                                             for y in observers(x, typ))]
            demand(seen == (stable if typ < 2 else lines), "measured", typ, p)
        demand([x for x in lines if len(observers(x, 2)) == p+1] ==
               (lines if p == 2 else stable), "trace radical")
        costs = [int(bool((a*(a+b)-a*b) % p)) for a, b in lines]
        demand([sum(i <= s for i in costs) for s in (0, 1)] == [1, p+1], "threshold")
        demand(all(p*(1+p*i) % (p*p) for i in range(p)), "derivation lift")
        shifted = [comb(p, j+1) for j in range(p)]
        demand(shifted[-1] == 1 and all(c % p == 0 for c in shifted[:-1])
               and shifted[0] % (p*p) == p, "Eisenstein obstruction")
        if p > 2:
            demand(not any((p*i*p*j-shifted[0]) % (p*p) == 0
                           for i, j in product(range(p), repeat=2)), "lifting a proper summand")
        nil = [p*t % (p*p) for t in range(p)]
        demand(any(nil) and not any(x*y % (p*p) for x in nil for y in nil), "square-zero ideal")
    V = frozenset(range(4))
    O = frozenset([0])
    cuts = (1, 2, 4)
    steps = (O, frozenset([0, 1]), frozenset([0, 3]), O)
    def step(u):
        return (V, steps[sum(u > a for a in cuts)], O)
    for t in (Q(7, 6), Q(3, 2), Q(19, 10)):
        grid = sorted([0, 10, *cuts, *(a*t for a in cuts)])
        for u in grid + [Q(x+y, 2) for x, y in zip(grid, grid[1:])]:
            hit = [i for i, a in enumerate(cuts) if a < u <= t*a]
            typ = position(step(u/t), step(u))
            demand(typ == ([[0, 1], [-1, 1], [-1, 0]][hit[0]] if hit else [0, 0]),
                   "dilation", t, u)
            if u in cuts:
                demand(typ != [[0, 1], [-1, 1], [-1, 0]][cuts.index(u)], "closed-left null")
    print("two-dimensional maps", matrices, "measured shifts, derivation obstruction", PRIMES,
          "dilation endpoints and perturbed legs OK")


def divide(a, g):
    # Integral division by a monic polynomial, ascending coefficient order.
    a = list(a)
    d = len(g)-1
    q = []
    while len(a) > d:
        c = a.pop()
        q.append(c)
        if c:
            for i, b in enumerate(g[:-1]):
                a[len(a)-d+i] -= c*b
    return q[::-1], a + [0]*(d-len(a))


@lru_cache(None)
def phi(m):
    f = [-1] + [0]*(m-1) + [1]
    for i in range(1, m):
        if m % i == 0:
            f, rem = divide(f, phi(i))
            demand(not any(rem), "monic division")
    return tuple(f)


def polynomial_product(a, b, g):
    tmp = [0]*(len(a)+len(b)-1)
    for i, c in enumerate(a):
        if c:
            for j, z in enumerate(b):
                tmp[i+j] += c*z
    return divide(tmp, g)[1]


def times_x(a, g):
    return [v-a[-1]*w for v, w in zip([0]+a[:-1], g)]


def determinant(A):
    # Fraction-free row elimination. The empty determinant equals one.
    a = [list(row) for row in A]
    n = len(a)
    sign = prev = 1
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            sign = -sign
            a[k], a[i] = a[i], a[k]
        val = a[i][i]
        for k in range(i+1, n):
            c = a[k][i]
            for j in range(i+1, n):
                a[k][j] = (val*a[k][j]-c*a[i][j]) // prev
        prev = val
    return sign*prev


def hankel(seq, n, offset=0):
    return [seq[i:i+n] for i in range(offset, offset+n)]


def moments():
    identities = 0
    for g in ((0, 0, 1), (1, -2, 1), (-1, 0, 1), (2, -3, 0, 1),
              (1, 0, -2, 0, 1), (0, 1), *(phi(i) for i in range(1, 17))):
        d = len(g)-1
        powers = [[1]+[0]*(d-1)]
        for _ in range(4*d+8):
            powers.append(times_x(powers[-1], g))
        deriv = [i*g[i] for i in range(1, d+1)]
        traces = [sum(powers[s+i][i] for i in range(d)) for s in range(3*d+6)]
        demand(traces == [polynomial_product(v, deriv, g)[-1] for v in powers[:len(traces)]],
               "multiplication trace")
        for w in (powers[0], deriv, powers[1], list(range(1, d+1))):
            seq = [polynomial_product(w, v, g)[-1] for v in powers]
            if w == powers[0]:
                demand(abs(determinant(hankel(seq, d))) == 1, "residue perfection")
            for s in range(3):
                for n in range(1, d+1):
                    def tau(k, r):
                        return determinant(hankel(seq, k, r))
                    demand(tau(n+1, s)*tau(n-1, s+2) ==
                           tau(n, s)*tau(n, s+2)-tau(n, s+1)**2, "condensation")
                    identities += 1
                    for z in (-1, 0, 2):
                        moved = [u-z*v for u, v in zip(seq[1:], seq)]
                        bordered = [seq[i:i+n+1] for i in range(s, s+n)] + [[z**i for i in range(n+1)]]
                        val = determinant(hankel(moved, n, s))
                        demand(val == (-1)**n*determinant(bordered), "border")
                        if n == d:
                            factor = sum(c*z**i for i, c in enumerate(g))
                            demand(val == (-1)**d*factor*tau(d, s), "leg")
    # g=X², w=1. Moving a leg from 0 to 1 changes the full rank.
    demand(determinant([[1, 0], [0, 0]]) == 0 and
           determinant([[1, -1], [-1, 0]]) == -1, "leg perturbation")
    print("multiplication trace, residue, condensation", identities, "bordered legs", 3*identities)


def kdv(rows):
    # Multilinearly expand a Wronskian into scalar exponentials.
    waves = []
    for choices in product(*rows):
        roots, weights = zip(*choices)
        scale = prod(weights)*prod(y-x for j, y in enumerate(roots) for x in roots[:j])
        waves.append((scale, sum(roots), sum(k**3 for k in roots)))
    def tau(i, j):
        return sum(w*a**i*b**j for w, a, b in waves)
    if not tau(0, 0):
        return None
    # Evaluate derivatives of the logarithmic derivative from tau_x = W tau.
    @lru_cache(None)
    def W(i, j):
        lower = sum(comb(i, r)*comb(j, t)*W(r, t)*tau(i-r, j-t)
                    for r in range(i+1) for t in range(j+1) if (r, t) != (i, j))
        return Q(tau(i+1, j)-lower, tau(0, 0))
    return 8*W(1, 1)-2*W(4, 0)-24*W(1, 0)*W(2, 0)


def differential_trials():
    passed = 0
    for n, seed in product(range(1, 5), range(1, 6)):
        rows = [[(k, k+seed), (-k, seed+1)] for k in range(1, n+1)]
        for z in (None, -3, 0, 2, 5):
            mod = rows if z is None else [[(k, w*(k-z)) for k, w in row] for row in rows]
            result = kdv(mod)
            if result is not None:
                demand(result == 0, "KdV", mod)
                passed += 1
    demand(passed > 50 and kdv([[(1, 1), (2, 2)]]) == -4, "KdV control")
    print("invertible Wronskians", passed, "unpaired residual -4")


def rank(A, p):
    pivots = {}
    for row in A:
        y = [x % p for x in row]
        for i in range(len(y)):
            if not y[i]:
                continue
            if i not in pivots:
                inv = pow(y[i], -1, p)
                pivots[i] = [t*inv % p for t in y]
                break
            y = [(a-y[i]*b) % p for a, b in zip(y, pivots[i])]
    return len(pivots)


def realizations():
    for p in PRIMES:
        for n in (1, 2, 3):
            labels = list(product(range(n), repeat=2))
            for plus, minus in ((1, 0), (1, 1), (p, 0), (p+1, 1), (p, 1)):
                signs = [1]*plus + [-1]*minus
                gram = [[sum(s for s in signs if b == c and a == d) for c, d in labels]
                        for a, b in labels]
                demand(rank(gram, p) == (n*n if (plus-minus) % p else 0), "graded block")
            # Trace on upper triangular matrices loses every strict upper entry.
            upper = [(i, j) for i, j in labels if i <= j]
            B = [[int(b == c and a == d) for c, d in upper] for a, b in upper]
            demand(rank(B, p) == n, "triangular image")
        for N in range(1, 6):
            g = [0]*(N+1)+[1]
            basis = [[int(i == j) for i in range(N+1)] for j in range(N+1)]
            residue = [[polynomial_product(u, v, g)[-1] for u in basis] for v in basis]
            trace = [[sum(polynomial_product(polynomial_product(u, v, g), b, g)[k]
                          for k, b in enumerate(basis)) for u in basis] for v in basis]
            demand(rank(residue, p) == N+1 and rank(trace, p) == int((N+1) % p != 0),
                   "truncated polynomial pairings")
            for i in range(N//2+1):
                y = basis[i]
                for _ in range(N-2*i):
                    y = times_x(y, g)
                demand(polynomial_product(y, basis[i], g)[-1] == 1, "Lefschetz")
    # Commutant of a single irreducible 2-dimensional action need not be scalar.
    # Compare the order-three matrix with the same action plus a reflection.
    def multiply(M, N):
        return tuple((M[2*i]*N[j]+M[2*i+1]*N[2+j]) % 2 for i, j in product(range(2), repeat=2))
    A, R = (0, 1, 1, 1), (0, 1, 1, 0)
    commuting = [M for M in product(range(2), repeat=4) if multiply(M, A) == multiply(A, M)]
    demand(len(commuting) == 4 and sum(multiply(M, R) == multiply(R, M) for M in commuting) == 2,
           "scalar commutant hypothesis")
    print("graded blocks, triangular radical, Schur control and Lefschetz tests OK")


def factors(n):
    p = 2
    while p <= n:
        a = 0
        while n % p == 0:
            a += 1
            n //= p
        if a:
            yield p, a
        p += 1


def ramanujan(m, s):
    return prod(p**a - p**(a-1) if s % (p**a) == 0 else
                -p**(a-1) if s % (p**(a-1)) == 0 else 0 for p, a in factors(m))


def mod_gcd(f, g, p):
    def monic(h):
        h = [a % p for a in h]
        while h and not h[-1]:
            h.pop()
        if h:
            u = pow(h[-1], -1, p)
            h = [a*u % p for a in h]
        return h
    a, b = monic(f), monic(g)
    while b:
        a, b = b, monic(divide(a, b)[1])
    return a


def prime_depth(p, n):
    if not n or (p == 2 and n <= 3):
        return Q(0)
    e = p**(n-1)*(p-1)
    if p == 2:
        return Q(1, 2) if n == 4 else Q(n-3, 2)-Q(4, e)
    if n == 1:
        return 1-Q(2, p-1)
    return Q(n, 2)-Q(1, p-1)-Q(int(n % 2 == 0 or p % 4 == 1), e)


def validate_ideal(m, j, B, content):
    # Compute simultaneous valuations at every prime over p without choosing
    # a root. After dividing out p-content, take the gcd of all rows mod p
    # with Phi_m. Phi_{m/p^a} is squarefree and has valuation 1/e locally.
    for p, a in factors(m):
        e = p**(a-1)*(p-1)
        k = 0
        while content % p**(k+1) == 0:
            k += 1
        common = list(phi(m))
        for row in B:
            common = mod_gcd(common, [x//(p**k) for x in row], p)
            if common == [1]:
                break
        base = phi(m//(p**a))
        r = 0
        while common != [1]:
            common, rem = divide(common, base)
            demand(not any(x % p for x in rem), "unequal local depths", m, j, p)
            common = [x % p for x in common]
            r += 1
        n = dict(factors(m//gcd(m, j))).get(p, 0)
        measured = a-k-Q(r, e)
        demand(measured == prime_depth(p, n), "local ideal", m, j, p, measured)
        demand(r < e, "content")


def transform(m):
    # Residue-dual basis: column s is the polynomial part of g/X^(s+1).
    # (X^m-1)' = g' R modulo g, so X R carries it to m times the trace dual.
    g = phi(m)
    d = len(g)-1
    cofactor, rem = divide([-1]+[0]*(m-1)+[1], g)
    demand(not any(rem), "cofactor")
    columns = [polynomial_product(g[s+1:], [0]+cofactor, g) for s in range(d)]
    H = hankel([ramanujan(m, s) for s in range(2*d)], d)
    sparse = [[(i, c) for i, c in enumerate(col) if c] for col in columns]
    for i, row in enumerate(H):
        for k, col in enumerate(sparse):
            demand(sum(row[t]*c for t, c in col) == m*int(i == k), "trace dual", m)
    return H, [[(i, v) for i, v in enumerate(row) if v] for row in zip(*columns)]


def interpolate(T, moments):
    coeff = []
    for row in T:
        vec = [0]*len(T)
        for s, c in row:
            vec = [x+c*y for x, y in zip(vec, moments[s])]
        coeff.append(vec)
    return coeff


def smith(m, H):
    d = len(H)
    disc = determinant(H)
    expected = m**d
    for p, a in factors(m):
        expected //= p**(d//(p-1))
        h = p**(a-1)
        demand(all(x % h == 0 for row in H for x in row), "Smith lower bound")
        scaled = [[x//h for x in row] for row in H]
        demand(rank(scaled, p) == d//(p-1), "Smith multiplicity", m, p)
        # Together with determinant valuation, this leaves no room for
        # an exponent larger than a.
    demand(disc == expected * (-1 if m > 2 and (d//2) % 2 else 1), "discriminant", m)


def phase_vector(m, exponents):
    counts = [0]*m
    for i in exponents:
        counts[i % m] += 1
    return divide(counts, phi(m))[1]


def examine_modulus(m, js):
    g = phi(m)
    d = len(g)-1
    U = [(a, pow(a, -1, m)) for a in range(m) if gcd(a, m) == 1]
    demand(len(U) == d, "unit count")
    H, T = transform(m)
    smith(m, H)
    integral = total = triples = 0
    for j in js:
        vectors = []
        for s in range(m):
            phases = [(s*a+j*b) % m for a, b in U]
            demand(Counter(phases) == Counter(-x % m for x in phases), "reality")
            saturated = len(set(phases)) == 1
            demand(saturated == (24*j % m == 0 and 2*(s+j) % m == 0), "saturation", m, s, j)
            if not saturated:
                demand(d*d-sum(c*c for c in Counter(phases).values()) >= 2*(d-1), "gap")
            v = phase_vector(m, phases)
            if not j:
                demand(v == [ramanujan(m, s)] + [0]*(d-1), "Ramanujan")
            vectors.append(v)
            triples += 1
        if m > 1 and not j:
            p = next(factors(m))[0]
            demand(max(abs(v[0]) for v in vectors[1:]) == d//(p-1) ==
                   abs(vectors[m//p][0]), "nonzero spin sharpness")
        demand(all(not any(row[1:]) for row in vectors) == (24*j % m == 0),
               "rationality", m, j)
        B = interpolate(T, vectors)
        content = gcd(*(x for row in B for x in row))
        demand(content > 0, "zero representative")
        D = m//gcd(content, m)
        demand(next(t for t in range(1, m+1) if 24*j*t*t % m == 0) == D, "integer depth", m, j)
        validate_ideal(m, j, B, content)
        if D == 1:
            power = divide([0]*j + [1], g)[1]
            demand(B == [[m*x]+[0]*(d-1) for x in power], "monomial")
        total += 1
        integral += D == 1
    return total, integral, triples


def phase_trials():
    stats = [examine_modulus(m, range(m)) for m in range(1, 61)]
    summary = tuple(map(sum, zip(*stats)))
    demand(summary == (1830, 244, 73810), "phase census", summary)
    print("interpolants/integral/phase triples through 60", summary)
    for q in (64, 81, 125, 128, 169, 243, 256):
        examine_modulus(q, [1])
    # Scramble the inverse labels to the identity at m=5. Same units, same
    # total exponent and same zeroth moment, different saturation and class.
    _, T = transform(5)
    A = [phase_vector(5, [a*s+pow(a, -1, 5) for a in range(1, 5)]) for s in range(5)]
    B = [phase_vector(5, [a*s+a for a in range(1, 5)]) for s in range(5)]
    demand(A[0] == B[0] and A[4] != B[4] == [4, 0, 0, 0], "scramble")
    demand([gcd(5, *(x for row in interpolate(T, seq) for x in row)) for seq in (A, B)] == [1, 5],
           "scrambled denominator")
    spin = lcm(*range(1, 61))
    demand(all(ramanujan(m, spin) == len(phi(m))-1 for m in range(1, 61)), "common extremum")
    demand(ramanujan(2, 1) == -1 and abs(ramanujan(61, spin)) < 60, "arithmetic limits")
    demand([4*(1-2*h)-1 for h in (Q(1, 4), Q(3, 8), Q(7, 16))] == [1, 0, Q(-1, 2)],
           "rate comparison")
    print("local ideals through 60 plus 64,81,125,128,169,243,256 and phase scramble OK")


def weighted_determinants():
    # Expand minors over the cyclic group ring, specializing to Phi_m only
    # after computing the determinant. No division by a ring element.
    count = 0
    for m in range(1, 25):
        d = len(phi(m))-1
        if d > 6:
            continue
        H, _ = transform(m)
        U = [(a, pow(a, -1, m)) for a in range(m) if gcd(a, m) == 1]
        norm = (-1)**d * phi(m)[0]
        for j in range(m):
            phases = [[(t*a+j*b) % m for a, b in U] for t in range(2*d+1)]
            for shift in (0, 1):
                minors = {0: [1]+[0]*(m-1)}
                for mask in range(1, 1 << d):
                    i = mask.bit_count()-1
                    value = [0]*m
                    for r in range(d):
                        if mask & (1 << r):
                            prev = minors[mask ^ (1 << r)]
                            sign = (-1)**(mask >> (r+1)).bit_count()
                            for z in phases[shift+i+r]:
                                for t, c in enumerate(prev):
                                    value[(t+z) % m] += sign*c
                    minors[mask] = value
                demand(divide(minors[(1 << d)-1], phi(m))[1] ==
                       [determinant(H)*norm**(j+shift)]+[0]*(d-1), "weighted Hankel", m, j)
                count += 1
    print("weighted determinants in cyclic group rings", count)


def hom_trials():
    # Brute-force kernel and image sets over small rings, without diagonalizing.
    reductions = 0
    for m, p, exps, top in ((3, 3, [0, 1], 3), (4, 2, [1, 1], 4),
                            (8, 2, [2]*4, 3), (6, 3, [0, 1], 3),
                            (1, 2, [0], 3)):
        H, _ = transform(m)
        def L(n):
            return sum(min(n, e) for e in exps)
        kernels = {}
        for w in range(1, top+1):
            q = p**w
            images = set()
            kernel = set()
            for x in product(range(q), repeat=len(H)):
                y = tuple(sum(a*b for a, b in zip(row, x)) % q for row in H)
                images.add(y)
                if not any(y):
                    kernel.add(x)
            kernels[w] = kernel
            demand(len(kernel) == p**L(w) and len(images) == p**(w*len(H)-L(w)), "index")
            for s in range(1, w+1):
                reduced = {tuple(i % (p**s) for i in v) for v in kernel}
                demand(reduced <= kernels[s] and len(reduced) == p**(L(w)-L(w-s)), "lifts")
                reductions += 1
    for p in PRIMES:
        for a in (1, 2):
            m = p**a
            d = len(phi(m))-1
            H = hankel([ramanujan(m, i) for i in range(2*d)], d)
            if a == 1:
                # Differences e_i-e_0 form the kernel and subtracting the
                # first row computes the cokernel of the constant matrix.
                B = [[(H[i][j]-H[i][0]-H[0][j]+H[0][0])//p
                      for j in range(1, d)] for i in range(1, d)]
            else:
                B = [[x//p for x in row] for row in H]
            demand(rank(B, p) == (p-2 if a == 1 else p), "Bockstein", p, a)
        for s in (1, 2, 3):
            for e in (1, 2, 3):
                # A representative mod p^s survives exactly e-1 extra steps.
                y = p**(s-1)
                demand((p**e*y) % p**(s+e-1) == 0 and (p**e*y) % p**(s+e) != 0,
                       "last lift")
    # Dual detection of a prescribed class. Each column of the cyclotomic
    # coefficient array must pair to zero with every left kernel vector.
    for p, m, width in ((3, 3, 1), (5, 5, 1), (2, 8, 2)):
        H, _ = transform(m)
        q = p**width
        d = len(H)
        tests = [x for x in product(range(q), repeat=d)
                 if all(sum(a*b for a, b in zip(x, col)) % q == 0 for col in zip(*H))]
        for j in range(m):
            v = [phase_vector(m, [a*t+j*pow(a, -1, m) for a in range(m) if gcd(a, m) == 1])
                 for t in range(d)]
            values = {sum(a*b for a, b in zip(x, col)) % q for x in tests for col in zip(*v)}
            D = next(p**r for r in range(width+1) if all(y*p**r % q == 0 for y in values))
            demand(D == next(t for t in range(1, m+1) if 24*j*t*t % m == 0), "class duality")
    # Finite projections of the common-residue presentation. No finite
    # computation is used to infer nonexistence of a compatible infinite lift.
    for p in (2, 3, 5):
        fibers = Counter()
        kernel = set()
        for c, x, y in product(range(p**3), range(p), range(p**2)):
            image = (c % p, (c+p*x) % p**2, (c+p*y) % p**3)
            fibers[image] += 1
            if not any(image):
                kernel.add((c, x, y))
        demand(kernel == {(p*t, -t % p, -t % (p*p)) for t in range(p*p)}, "relation")
        demand(set(fibers.values()) == {p*p} and set(fibers) ==
               {(z % p, u, z) for z in range(p**3) for u in range(p**2) if (u-z) % p == 0},
               "finite quotient")
    print("direct Hom reductions", reductions, "Bockstein ranks, class tests and quotient OK")


def main():
    flag_trials()
    boundary_trials()
    moments()
    differential_trials()
    realizations()
    weighted_determinants()
    hom_trials()
    phase_trials()
    print("PASS")


if __name__ == "__main__":
    main()
