#!/usr/bin/env python3
"""Independent CPU-only witnesses. No imports from the papers or target projects.
Run from any directory. Output is deterministic JSON. The accompanying report
specifies which claims are finite models, algebraic consequences or limits.
"""

import itertools as it
import json
import math
from fractions import Fraction as Q

RESULTS = {}
CHECKS = {}


def need(condition, context):
    if not condition:
        raise RuntimeError(str(context))
    CHECKS[group] = CHECKS.get(group, 0) + 1


def record(name, **data):
    need(name not in RESULTS, name)
    RESULTS[name] = data


def matmul(a, b):
    return [
        [
            sum(x * y for x, y in zip(row, col, strict=True))
            for col in zip(*b, strict=True)
        ]
        for row in a
    ]


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def det(a):
    # Laplace expansion, including the empty determinant.
    if not a:
        return 1
    return sum(
        (-1) ** j * x * det([r[:j] + r[j + 1 :] for r in a[1:]])
        for j, x in enumerate(a[0])
        if x
    )


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def parity_moment(coeff, j):
    return sum(c * (-1) ** k * k**j for k, c in enumerate(coeff))


def interpolation():
    # phi supported in [-1/8,1/8]. T phi(x)=phi(x-1).
    # f=-phi, P=((1+T)^m - 1)phi. Differentiate the translate
    # polynomial at z=i*pi. Leibniz leaves the bump moments arbitrary.
    m = 4
    weights = [0] + [math.comb(m, k) for k in range(1, m + 1)]
    need(min(weights[1:]) > 0 and 1 - Q(1, 8) > 0, "positive right support")
    diff = [1] + weights[1:]
    jets = [parity_moment(diff, j) for j in range(m + 1)]
    need(jets == [0] * m + [24], jets)
    for j in range(m):
        for l in range(j + 1):
            need(
                math.comb(j, l) * parity_moment(weights, j - l) == -int(l == j),
                ("Leibniz coefficient of bump derivative", j, l),
            )
    # The complex conjugate node has exactly the same phase.
    need(parity_moment([0, 4, 6, 4, 0], 0) != -1, "truncated correction")

    # Unit integral phi. cos t >= 1-t^2/2 and pi < 22/7 certify separation.
    def cos_lower(r):
        return 1 - (Q(22, 7) * r) ** 2 / 2

    target_max = -cos_lower(Q(1, 8))
    need(target_max < 0 < cos_lower(Q(1, 4)), "disjoint half-planes at i*pi")
    need(parity_moment(weights, 0) == -1 and sum(weights) == 15, "DC obstruction")
    # Without input decay take the locally finite sum of translates of phi
    # by 2k (k>=1). Each complete bump adds the SAME nonzero moment.
    for n in (1, 2, 32):
        need(
            sum(parity_moment([0] * (2 * k) + [1], 0) for k in range(1, n + 1)) == n
            and n * target_max <= -n * Q(7, 8),
            "divergent partial moments",
        )
    # Fixed test parameters r=2, lambda=r0=x=1. Evaluate directly and by endpoints.
    u = [Q(2) ** k for k in range(-2, 3)]
    w = [3 * s * s / ((1 + s * s) * (1 + 4 * s * s)) for s in u]
    mass = Q(16, 17) - Q(1, 65)
    need(min(w) > 0 and sum(w) == mass and parity_moment(w, 0) != 0, "test grid")
    # Apply a positive finite translation average on the log-grid.
    v = [
        sum(diff[j] * w[k - j] for j in range(m + 1) if 0 <= k - j < len(w)) / 2**m
        for k in range(len(w) + m)
    ]
    need(min(v) > 0 and sum(v) == mass, "averaging preserves only total mass here")
    need([parity_moment(v, j) for j in range(4)] == [0] * 4, "Nyquist jets")
    need(parity_moment(v, 4) == Q(24, 16) * parity_moment(w, 0), "exact multiplicity")
    record(
        "P1",
        positive_translates=weights,
        support=["7/8", "33/8"],
        node="+-i*pi",
        difference_multiplier_jets=jets,
        target_max=target_max,
        cone_obstruction="Re >= 0 on [0,1/4], target < 0; negative DC impossible",
        grid_sum=mass,
        grid_alternating=parity_moment(w, 0),
        filtered=v,
    )
    # Character transform on (Z/2)^8, independent of any butterfly algorithm.
    chi = [[1 - 2 * ((k & u).bit_count() % 2) for u in range(256)] for k in range(256)]
    need(list(map(sum, chi)) == [256] + [0] * 255, "common offset projects to DC")
    x = [i % 7 - 3 for i in range(256)]
    f = [sum(z * t for z, t in zip(row, x)) for row in chi]
    need(sum(t * t for t in f) == 256 * sum(t * t for t in x), "Parseval")
    need(
        all(
            sum(a * (b + 7) for a, b in zip(row, x)) == f[k] + 1792 * int(k == 0)
            for k, row in enumerate(chi)
        ),
        "translated spectrum",
    )
    # Signs by character and table lookup need not commute with adding a constant.
    need(chi[1][1] == -1 and min(chi[1]) < 0, "positive orthant not preserved")
    # coordinatewise min / intersection
    meet = lambda a, b: tuple(map(min, a, b))
    need(
        meet((2, 0), (0, 3)) == (0, 0) and meet((2, 0), (1, 3)) != (0, 0),
        "shared slack",
    )
    record(
        "Walsh",
        constant_shift=7,
        shift_at_zero=1792,
        nontrivial_fixed=255,
        squared_norm=sum(t * t for t in f),
    )


def matrix(w, edges):
    a = [[v * int(i == j) for j in range(len(w))] for i, v in enumerate(w)]
    for (i, j), c in edges.items():
        a[i][j] = a[j][i] = c
    return a


def matchings(w, edges):
    vals = list(edges)
    total = 0
    for k in range(len(w) // 2 + 1):
        for pairs in it.combinations(vals, k):
            used = set(it.chain.from_iterable(pairs))
            if len(used) == 2 * k:
                total += math.prod(-(edges[p] ** 2) for p in pairs) * math.prod(
                    x for i, x in enumerate(w) if i not in used
                )
    return total


def deletion(w, edges, active):
    # Scalar consequences of the two normalized slot operations, lambda=1.
    if not active:
        return 1
    for i in sorted(active):
        incident = [e for e in edges if i in e and active.issuperset(e)]
        if len(incident) <= 1:
            free = w[i] * deletion(w, edges, active - {i})
            if not incident:
                return free
            pair = incident[0]
            return free - edges[pair] ** 2 * deletion(w, edges, active - set(pair))
    raise RuntimeError("residual graph has no leaf")


def forest_sweep():
    # Enumerate every simple graph on <=5 vertices and filter by disjoint sets.
    count = trees = 0
    for n in range(1, 6):
        pairs = list(it.combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            parts = [{i} for i in range(n)]
            e = {}
            for k, (i, j) in enumerate(pairs):
                if bits >> k & 1:
                    if parts[i] is parts[j]:
                        break
                    union = parts[i] | parts[j]
                    for h in union:
                        parts[h] = union
                    e[i, j] = Q(k % 3 + 1, 2)
            else:
                count += 1
                trees += int(len(e) == n - 1)
                for w in (
                    [0] * n,
                    [Q((i + bits) % 5 - 2, 3) for i in range(n)],
                    [7] * n,
                ):
                    need(
                        deletion(w, e, set(range(n)))
                        == matchings(w, e)
                        == det(matrix(w, e)),
                        ("forest", bits, n, w),
                    )
    need((count, trees) == (339, 146), (count, trees))
    # pin reconstruction
    w = [3, 4, 5]
    e = {(0, 1): 1, (1, 2): 2}

    def pin(*inds):
        return det(matrix([v + int(i in inds) for i, v in enumerate(w)], e))

    L = pin()
    C = [[0] * 3 for i in range(3)]
    for i in range(3):
        C[i][i] = Q(pin(i), L) - 1
        for j in range(i):
            z = pin(i) * pin(j) - L * pin(i, j)
            s = math.isqrt(z)
            need(s * s == z, "pin square")
            C[i][j] = C[j][i] = Q(s, L)
    need(
        matmul(C, matrix(w, {p: -x for p, x in e.items()})) == eye(3),
        "inverse recovery",
    )
    record(
        "P2_forest",
        graphs=count,
        trees=trees,
        assignments=3 * count,
        seven_pins=[L, pin(0), pin(1), pin(2), pin(0, 1), pin(0, 2), pin(1, 2)],
        absolute_inverse=C,
    )


def rooted(n):
    # All tight jobs see a start and all the other jobs. -1 denotes the start.
    count = 0
    for f in it.product(*[[-1] + [j for j in range(n) if i != j] for i in range(n)]):
        ends = list(range(n))
        for _ in range(n):
            ends = [-1 if i == -1 else f[i] for i in ends]
        count += int(max(ends) == -1)
    return count


def cycles():
    # Symbolic determinant, each entry is a single variable.
    variables = ["xab", "ayc", "bcz"]
    terms = {}
    for order in it.permutations(range(3)):
        mon = "".join(sorted(variables[i][j] for i, j in enumerate(order)))
        sign = (-1) ** sum(i > j for i, j in it.combinations(order, 2))
        terms[mon] = terms.get(mon, 0) + sign
    need(terms == {"xyz": 1, "aaz": -1, "bby": -1, "ccx": -1, "abc": 2}, terms)
    for a, b, c in [(1, 1, 1), (2, 3, 5)]:
        edges = {(0, 1): a, (0, 2): b, (1, 2): c}
        for w in it.product(range(-2, 3), repeat=3):
            m = matchings(w, edges)
            need(det(matrix(w, edges)) - m == 2 * a * b * c, "triangle term")
            for i in range(3):
                inc = list(w)
                inc[i] += 2
                j, k = sorted(set(range(3)) - {i})
                wanted = 2 * (w[j] * w[k] - edges[j, k] ** 2)
                for constant in (0, 2 * a * b * c, -2 * a * b * c, 17):
                    need(
                        (matchings(inc, edges) + constant) - (m + constant) == wanted,
                        "constant invisible",
                    )
    # On a multiaffine function the eight corner values determine all
    # coefficients. Edge differences span rank 7 (compute it, over Q).
    corners = list(it.product(range(2), repeat=3))
    H = [
        [int(z == x) - int(z == y) for z in corners]
        for x, y in it.combinations(corners, 2)
        if sum(u != v for u, v in zip(x, y)) == 1
    ]
    need(rank(H) == 7 and all(sum(r) == 0 for r in H), "one free scalar")
    s = {(0, 1): 1, (0, 2): 1, (1, 2): 1}
    neg = {pair: -1 for pair in s}
    t = matrix([0] * 3, s)
    # The three rational eigenvectors distinguish + and - cycles of equal energy.
    U = [[1, 1, 1], [1, -1, 1], [1, 0, -2]]
    need(
        det(U) != 0 and matmul(t, U) == matmul(U, matrix([2, -1, -1], {})), "congruence"
    )
    need(det(t) == 2 and det(matrix([0] * 3, neg)) == -2, "orientation flip")
    signed = [det(matrix([2] * 3, d)) for d in (neg, s)]
    need(signed == [0, 4], "signed Laplacian ambiguity")
    rooted_counts = [rooted(j) for j in (2, 3)]
    need(
        rooted_counts == [3, 16] and rooted_counts[1] == det(matrix([3] * 3, neg)),
        "tight-parent enumeration",
    )
    need(matchings([3] * 3, neg) == 18 and det(matrix([3] * 3, s)) == 20, "EIM sign")
    # Exact Schur fill on both cycle orientations (all equal signs).
    schur = []
    for sign in (-1, 1):
        A = matrix([3] * 3, {p: sign for p in s})
        S = [[A[i][j] - Q(A[i][0] * A[0][j], 3) for j in (1, 2)] for i in (1, 2)]
        need(
            det(A) == 3 * det(S) and det(A) != 3 * S[0][0] * S[1][1],
            "discarded coupling",
        )
        schur.append(S)
    # 2-by-2 energy threshold
    for a, b, c in [(2, 1, 3), (1, 1, 1), (1, 2, 1)]:
        for x, y in it.product(range(-3, 4), repeat=2):
            energy = a * x * x - 2 * b * x * y + c * y * y
            need(
                a * energy == (a * x - b * y) ** 2 + (a * c - b * b) * y * y,
                "GFM identity",
            )
            if a * c > b * b and (x or y):
                need(energy > 0, "strict")
        need(
            a * b * b - 2 * b * b * a + c * a * a == a * (a * c - b * b),
            "attained boundary",
        )
    # Equal energies, rational spherical Gram matrices I+/-1/3 off diagonal.
    gram = [matrix([1] * 3, {p: Q(sign, 3) for p in s}) for sign in (-1, 1)]
    need([det(g) for g in gram] == [Q(16, 27), Q(20, 27)], "Gram cycle")
    # SELECTORS h=4,t=8, four exchanges then a disjoint closing edge.
    seq = [list(range(k, 4)) + list(range(4, 4 + k)) for k in range(5)]
    e = {}
    for k, (u, v) in enumerate(it.pairwise(seq)):
        (a,) = set(u) - set(v)
        (b,) = set(v) - set(u)
        e[k, k + 1] = (-1) ** (u.index(a) + v.index(b))
    need(not (set(seq[0]) & set(seq[-1])), "closing step")
    e[0, 4] = 1
    host = [det(matrix([0] * 5, e)), det(matrix([0] * 5, {**e, (0, 4): -1}))]
    need(host == [2, -2] and matchings([0] * 5, e) == 0, "odd disjoint reversal")
    equilateral = matrix([1] * 3, {p: Q(-1, 2) for p in s})
    need(
        rank(equilateral) == 2
        and det(equilateral) == 0
        and matchings([1] * 3, {p: Q(-1, 2) for p in s}) == Q(1, 4),
        "obtuse null direction",
    )
    # A 0-width leaf attached to vertex 0 of a triangle forces the pair.
    need(
        det(matrix([0, 3, 3, 0], {**s, (0, 3): 2})) == -4 * (9 - 1),
        "leaf punctures cycle",
    )
    record(
        "P2_cycle",
        equilateral_gap=Q(-1, 4),
        determinant=terms,
        difference_rank=7,
        chi_minus_det="C(seams) - 2abc",
        C="undetermined by unary deletions",
        unit_triangle={"matching": 0, "det": 2, "chi_minus_det": "C - 2"},
        signed_L=signed,
        rooted=rooted_counts,
        schur=schur,
        selector=host,
        Gram=[det(g) for g in gram],
    )


def rank(rows):
    m = [list(map(Q, row)) for row in rows]
    k = 0
    for j in range(len(m[0])):
        for i in range(k, len(m)):
            if m[i][j]:
                m[i], m[k] = m[k], m[i]
                for r in range(k + 1, len(m)):
                    q = m[r][j] / m[k][j]
                    m[r] = [y - q * x for x, y in zip(m[k], m[r])]
                k += 1
                break
    return k


def tower():
    # C = Z^r + finite cyclic summands. Count the left side by residues
    # mod p^m and the right side by annihilated elements, independently.
    def sizes(p, m, r, left, right):
        q = p**m
        a = q**r
        b = 1
        for e in left:
            a *= p**e // len({(q * x) % (p**e) for x in range(p**e)})
        for e in right:
            b *= sum((q * x) % (p**e) == 0 for x in range(p**e))
        return a * b

    cases = 0
    for p, r, left, right in it.product(
        (2, 3, 5), range(3), [(), (1,), (2,), (1, 3)], [(), (1,), (2,), (2, 2)]
    ):
        order = [sizes(p, m, r, left, right) for m in range(6)]
        inc = []
        for m in range(5):
            delta = r + sum(e > m for e in left + right)
            need(order[m + 1] == order[m] * p**delta, (p, r, left, right, m))
            need(
                (order[m] == order[m + 1])
                == (r == 0 and max(left + right, default=0) <= m),
                "plateau",
            )
            inc.append(delta)
        need(all(a >= b for a, b in it.pairwise(inc)), "concavity")
        cases += 1
    examples = [
        [sizes(2, m, r, l, ()) for m in (1, 2)]
        for r, l in [(0, (1,)), (0, (2,)), (1, ())]
    ]
    need(examples == [[2, 2], [2, 4], [2, 4]], "one-level ambiguity")
    # m=2. C=Z/4, T=Z/2, split model. Descent is reduction and x4.
    B = set(it.product(range(4), range(2)))
    down = {(x % 4, 4 * y % 2) for x, y in B}
    upker = {(x, y) for x, y in B if (4 * x % 4, y) == (0, 0)}
    need(
        down == upker and len(down) == 4 and len(B) // len(down) == 2, "separated parts"
    )
    # Same lengths need not mean isomorphisms on adjacent maps.
    need(len({(x % 4, 2 * y % 2) for x, y in B}) != len(B), "descent is not iso")
    # Common Gram, distinct initial indices at 5.
    a = [[5, 0], [0, 5]]
    b = [[3, -4], [4, 3]]
    need(
        det(a) == det(b) == 25 and matmul(transpose(a), a) == matmul(transpose(b), b),
        "Gram",
    )

    def kernels(A, q):
        return sum(
            all((u * x + v * y) % q == 0 for u, v in A)
            for x, y in it.product(range(q), repeat=2)
        )

    counts = [[kernels(A, 5**j) for j in range(4)] for A in [a, b]]
    need(counts == [[1, 25, 25, 25], [1, 5, 25, 25]], "depth-1 separation")
    # EIM-1 return grid, a cyclic kernel on rational times mod Z.
    u, v = 0, 1
    for _ in range(24):
        u, v = v, u + v
    g = math.gcd(u, v - u - 1)
    need(g == 144, "return grid")
    grids = {}
    for p in (2, 3, 5):
        grids[p] = [
            sum(x * u % p**m == 0 and x * (v - u - 1) % p**m == 0 for x in range(p**m))
            for m in range(6)
        ]
        need(grids[p] == [math.gcd(g, p**m) for m in range(6)], "return filtration")

    # Exact threshold for distinguishing the embedded point subgroup.
    # Coordinates: x mod min(4,2^j) and y in (Z/4)[2^j].
    def level(j):
        return {
            (x, y) for x in range(min(4, 2**j)) for y in range(4) if 2**j * y % 4 == 0
        }

    def ascend(j, v):
        return (2 * v[0] % min(4, 2 ** (j + 1)), v[1])

    def descend(j, v):
        return (v[0] % min(4, 2 ** (j - 1)), 2 * v[1] % 4)

    for N in (2, 3, 4):

        def shear(j, v, N=N):
            return (v[0], (v[1] + 2 ** (N - j) * v[0]) % 4)

        for j in range(N + 1):
            need({shear(j, v) for v in level(j)} == level(j), "level automorphism")
            if j:
                need(
                    all(
                        shear(j - 1, descend(j, v)) == descend(j, shear(j, v))
                        for v in level(j)
                    ),
                    "descent commutes",
                )
                need(
                    all(
                        shear(j, ascend(j - 1, v)) == ascend(j - 1, shear(j - 1, v))
                        for v in level(j - 1)
                    ),
                    "ascent commutes",
                )
        need((shear(2, (1, 0)) != (1, 0)) == (N < 4), "shear threshold")
    need(
        {descend(3, descend(4, v)) for v in level(4)}
        == {v for v in level(2) if ascend(3, ascend(2, v)) == (0, 0)}
        == {(x, 0) for x in range(4)},
        "intrinsic subgroup",
    )
    record(
        "P3_tower",
        shear_moves_until=3,
        first_intrinsic_level=4,
        cases=cases,
        levels=list(range(6)),
        examples_orders=examples,
        descent_image=len(down),
        residual_order=len(B) // len(down),
        depth_5=counts,
        g24=g,
        grids=grids,
    )


def cones():
    # A cochain map C=(Q -> Q^2) to D=(Q^2 -> Q) in degrees 0,1.
    # F^0=(1,0)^t, F^1=(0,1). Both composites are zero.
    dc = [[1], [0]]
    dd = [[0, 1]]
    f0 = [[1], [0]]
    f1 = [[0, 1]]
    need(matmul(dd, f0) == matmul(f1, dc), "chain map")
    dm = f0 + [[-x for x in row] for row in dc]
    d0 = [dd[0] + f1[0]]
    need(matmul(d0, dm) == [[0]], "cone square zero")
    h = [1 - rank(dm), 4 - rank(dm) - rank(d0), 1 - rank(d0)]
    need(h == [0, 2, 0] and -h[0] + h[1] - h[2] == (2 - 1) - (1 - 2), "Euler of cone")
    # Take these matrices on copies of the paper's J, length 1, realizations 0.
    # All columns are split by rational row and column operations.
    adj = [1 - rank([[0]]), 1 - rank([[0]])]
    need(adj == [1, 1] and adj[0] - adj[1] == 0, "two-parity blind spot")
    # Integral lattice comparison by 12, computed in log prime coordinates.
    # d_inf=log12, d_p=-log #T{p}; total zero, unlike J^2.
    residues = range(12)
    primary = [
        sum(any(x * p**k % 12 == 0 for k in range(5)) for x in residues)
        for p in [2, 3, 5]
    ]
    need(primary == [4, 3, 1] and math.prod(primary) == 12, "product formula")

    # C2 and M=F2. Constant at level 1, extension J2 with off-diagonal 1.
    # H^1(C2,-)=ker(1+s)/im(s-1). Check the chosen class dies.
    def deriv(a, b):
        return (b, 0)

    pairs = list(it.product(range(2), repeat=2))
    need(
        {deriv(*v) for v in pairs}
        == {v for v in pairs if deriv(*v) == (0, 0)}
        == {(0, 0), (1, 0)},
        "local extension kills H1",
    )
    # Kernel of localization map in a finite linear diagram.
    F = [[1, 0, 1], [0, 1, 1]]
    K = [
        v
        for v in it.product(range(2), repeat=3)
        if all(sum(x * y for x, y in zip(row, v)) % 2 == 0 for row in F)
    ]
    need(K == [(0, 0, 0), (1, 1, 1)], "fiber")
    # C2, trivial Z/2^m. Nonzero hom from C2 does not lift.
    need(
        all(
            {x % (2**m) for x in range(2 ** (m + 1)) if 2 * x % 2 ** (m + 1) == 0}
            == {0}
            for m in range(1, 6)
        ),
        "real place torsion",
    )
    # A batch sum has a nontrivial kernel. Contrast rowwise comparisons.
    need((10 + 10) == (11 + 9) and (10, 10) != (11, 9), "batch cancellation")
    for m in range(2, 13):
        need(
            all(
                ((a - b) % m == 0) == (a == b)
                for a, b in it.product(range(m), repeat=2)
            ),
            "canonical residues",
        )
    # A flat pair of strict finite-interval labels is not an absorbing state.
    t = Q(1, 1024)
    intervals = [(1 - 2 * t, 1 + 2 * t), (1 - t, 1 + 2 * t), (1 + t, 1 + 2 * t)]
    labels = [int(lo > 1) - int(hi < 1) for lo, hi in intervals]
    need(labels == [0, 0, 1], "unresolved twice, then strict")
    record(
        "P3_cone",
        threshold_labels=labels,
        J_dimensions_deg_minus1_to_1=h,
        defect=2,
        invisible=adj,
        integral_exp_d=["12", "1/4", "1/3", "1"],
        primary_orders=primary,
        fiber=K,
    )


# Public mathematical inputs only. Orbit representatives transcribed from
# the public code tables for the four test codes.
CSS = {
    "P14": [
        [0, 14, 28, 42, 56, 70],
        [0, 21, 39, 84, 98, 112],
        [14, 49, 58, 87, 126, 140],
        [28, 49, 94, 100, 137, 154],
        [56, 73, 105, 113, 140, 156],
        [0, 21, 42, 77, 130, 144],
        [0, 39, 67, 70, 149, 165],
        [0, 28, 84, 115, 137, 158],
        [14, 56, 85, 105, 113, 140],
        [42, 70, 110, 124, 133, 161],
    ],
    "P17": [
        [0, 17, 34, 51, 68, 85],
        [0, 21, 49, 102, 119, 136],
        [17, 64, 78, 104, 153, 170],
        [34, 64, 116, 120, 168, 187],
        [68, 87, 132, 145, 170, 197],
        [0, 21, 51, 89, 155, 172],
        [0, 49, 83, 85, 175, 202],
        [0, 34, 102, 138, 168, 190],
        [17, 68, 111, 132, 145, 170],
        [51, 85, 126, 143, 157, 191],
    ],
    "P24": [
        [0, 24, 48, 72, 96, 120],
        [0, 31, 58, 144, 168, 192],
        [24, 89, 101, 164, 216, 240],
        [48, 83, 164, 190, 220, 264],
        [96, 134, 185, 207, 240, 269],
        [0, 31, 72, 127, 233, 257],
        [0, 58, 106, 120, 245, 274],
        [0, 48, 144, 206, 220, 268],
        [24, 96, 159, 185, 207, 240],
        [72, 120, 169, 193, 223, 277],
    ],
    "Q20": [
        [0, 20, 40, 60, 80, 100, 120, 140],
        [0, 35, 48, 73, 87, 103, 139, 141],
        [0, 27, 46, 77, 90, 113, 135, 152],
        [0, 27, 40, 73, 91, 107, 131, 153],
        [0, 20, 48, 77, 85, 108, 137, 145],
        [0, 35, 46, 60, 81, 101, 126, 155],
    ],
}


def css():
    def binary_rank(rows, n):
        rows = [set(r) for r in rows]
        used = 0
        for i in range(n):
            pivot = next((r for r in rows if i in r), None)
            if pivot is not None:
                rows.remove(pivot)
                rows = [r ^ pivot if i in r else r for r in rows]
                used += 1
        return used

    dims = {}
    for name, n, k in [
        ("P14", 168, 28),
        ("P17", 204, 34),
        ("P24", 288, 48),
        ("Q20", 160, 44),
    ]:
        period = int(name[1:])
        rows = [
            {v - v % period + (v + t) % period for v in support}
            for support in CSS[name]
            for t in range(period)
        ]
        half = len(rows) // 2
        X, Z = rows[:half], rows[half:]
        need(all(len(u & v) % 2 == 0 for u in X for v in Z), ("d^2", name))
        rx, rz = binary_rank(X, n), binary_rank(Z, n)
        h = [half - rx, n - rx - rz, half - rz]
        need(
            h[1] == k and rx == rz and h[0] - h[1] + h[2] == 2 * half - n,
            ("Euler", name, h),
        )
        dims[name] = h
    record("css_cochain", cochain_dimensions=dims)


def volumes():
    # Actual twist data, y'^2=d(4 x^3 +4 x^2 -8 x +1) with y'=2y+1
    # for d=1. Compare smooth reduction and traces without curve tables.
    traces = []
    for d in (1, -2, -1):
        p = 3

        def poly(x, d=d):
            return d * (4 * x**3 + 4 * x * x - 8 * x + 1)

        # Cubic in characteristic 3 has linear derivative here.
        need(
            8 * d % 3 != 0
            and all(poly(x) % p or d * (12 * x * x + 8 * x - 8) % p for x in range(p)),
            "bad reduction",
        )
        pts = 1 + sum(
            (y * y - poly(x)) % p == 0 for x, y in it.product(range(p), repeat=2)
        )
        traces.append(p + 1 - pts)
    need(traces == [-2, -2, 2] and all(t != traces[2] for t in traces[:2]), "zero Hom")

    # Formal monomials for the actual relative volume. Compute the top
    # exterior power via permutations. The heights for E are symmetric.
    def exterior(rows):
        out = {}
        for p in it.permutations(range(4)):
            factors = [rows[i][j] for i, j in enumerate(p)]
            if None in factors:
                continue
            sym = tuple(sorted(factors))
            out[sym] = out.get(sym, 0) + (-1) ** sum(
                i > j for i, j in it.combinations(p, 2)
            )
        return {"*".join(t): v for t, v in out.items() if v}

    # Each height column is in units of -2m; u_j is a connected period.
    x = exterior(
        [
            ["u", None, "a", "b"],
            [None, "u0", "c", "d"],
            [None, None, "h11", "h12"],
            [None, None, "h12", "h22"],
        ]
    )
    y = exterior(
        [
            ["u1", None, "e", "f"],
            [None, "u1", "g", "h"],
            [None, None, "h1", None],
            [None, None, None, "h1"],
        ]
    )
    need(
        x == {"h11*h22*u*u0": 1, "h12*h12*u*u0": -1} and y == {"h1*h1*u1*u1": 1},
        "symbolic period blocks",
    )

    # Exact synthetic data for nontrivial components, finite indices and shears.
    def sample(U, H, c, sha, t, td, cp, m):
        scaled = [[-2 * m * v for v in row] for row in H]
        P = [U[0] + [1, 3], U[1] + [2, 7], [0, 0] + scaled[0], [0, 0] + scaled[1]]
        shear = [[1, 0, 0, 0], [0, 1, 0, 0], [2, -1, 1, 0], [1, 2, 0, 1]]
        paths = transpose(shear)
        vol = abs(det(matmul(matmul(shear, P), paths)))
        need(
            vol == abs(det(P)) == abs(det(U) * det(H)) * (2 * m) ** 2,
            "path independence",
        )
        strict = Q(c * sha, (2 * m) ** 2 * t * td)
        omega = c * abs(det(U))
        need(
            vol * strict * cp == omega * abs(det(H)) * Q(sha * cp, t * td),
            "component indices",
        )
        return vol, strict, vol * strict * cp

    ratios = []
    for m in [2, 4, 6]:
        X = sample([[2, 0], [0, 3]], [[3, 1], [1, 2]], 2, 4, 2, 2, 3, m)
        Y = sample([[5, 0], [0, 5]], [[2, 0], [0, 2]], 1, 1, 1, 1, 4, m)
        ratios.append(X[2] / Y[2])
    need(ratios == [Q(9, 20)] * 3, "normalization independent of m")
    # A deliberately different local Euler product on each side.
    b = Q(1, 2) * Q(2, 3)
    DX, DY = Q(5, 6), Q(7, 6)
    punctured = X[2] * DX * b * b / (Y[2] * DY * b * b)
    need(
        punctured == Q(9, 28) and punctured * DY / DX == ratios[0],
        "restore local factors",
    )
    # Norm of 1+sqrt(7) in Q(sqrt(7)). Local absolute values multiply to 1.
    q = det([[1, 7], [1, 1]])
    need(q == -6 and abs(q) * Q(1, 2) * Q(1, 3) == 1, "conjugate product")
    need(
        ratios[0] * b != ratios[0] and ratios[0] / 2 != ratios[0],
        "uncancelled rank/component",
    )
    # Independent 3D lattice shear and orientation reversal.
    L = [[3, 2, 1], [0, 4, 3], [0, 0, 5]]
    V = [[0, 1, 0], [1, 0, 2], [0, 0, 1]]
    W = matmul(L, V)
    need(
        det(V) == -1 and det(W) == -det(L) and det(matmul(transpose(W), W)) == 3600,
        "Gram and covolume",
    )
    # Multiplication on Z[phi] with phi^2=phi+1.
    norm = lambda a, b: det([[a, b], [b, a + b]])
    need(norm(0, 1) == -1 and norm(-1, 2) == -5, "quadratic norm signs")
    record(
        "P4",
        phi_norm=-1,
        varpi_norm=-5,
        traces_mod3=traces,
        formal_X=x,
        formal_Y=y,
        sample_m6_X=X,
        sample_m6_Y=Y,
        sample_ratio=ratios[0],
        punctured=punctured,
        norm=q,
        Gram_det=3600,
    )


def separated_triangle():
    """A deduction using the *extra* guards, not the unary recursion.
    Certify support inequalities in Q and work over Z[e,f,q], where
    e=sqrt(E(A))=sqrt(E(B)), f=sqrt(E(C)), q scales C.
    """
    r = Q(1, 64)
    # A12,B13: [-r,r], id. T23: plateau [-2r,2r], support [-3r,3r].
    # C23: +/-8r with radius r, label flips sqrt(2). Label algebra is XOR.
    need(max(abs(x - y) for x, y in it.product((-r, r), repeat=2)) == 2 * r, "plateau")
    need(Q(2, 1) / (1 - r) < 4, "2 exp(r) <= 2/(1-r) < 4")
    # On either half of C there is no zero shift or nonzero prime turn.
    for center in (8 * r, -8 * r):
        lo, hi = center - 4 * r, center + 4 * r
        need((hi < 0 or lo > 0) and max(abs(lo), abs(hi)) < Q(1, 2), "finite place gap")
    # Complex conjugation = 1, C label = 2. At infinity each chart is a coset.
    for t in range(4):
        chart = {t, t ^ 1}
        need(not {0, 2} <= chart, "infinite chart")
    # If T acts trivially on H(K_AB) and invertibly on H(K_C), the map
    # on H(K_ABC) is invertible but square-zero along two consecutive twists.
    for u, v in it.product(range(-2, 3), repeat=2):
        need(
            matmul([[0, u], [0, 0]], [[0, v], [0, 0]]) == [[0, 0], [0, 0]],
            "two-step LES model",
        )

    # Polynomial calculation from proper FOREST corners alone, using actual
    # pole widths (-2,-1-q,-1-q) so FULL adjusted widths are zero.
    def add(*terms):
        z = {}
        for t in terms:
            for k, v in t.items():
                z[k] = z.get(k, 0) + v
        return {k: v for k, v in z.items() if v}

    def mul(*terms):
        z = {"": 1}
        for t in terms:
            z = add(
                *[
                    {"".join(sorted(k + j)): a * b}
                    for k, a in z.items()
                    for j, b in t.items()
                ]
            )
        return z

    one = {"": 1}
    minus = {"": -1}
    q = {"q": 1}
    edge = [(0, 1, one, {"e": 1}), (0, 2, one, {"e": 1}), (1, 2, q, {"fq": 1})]
    proper = []
    mixed_match = []
    for i in range(8):
        w = [{"": -2}, {"": -1, "q": -1}, {"": -1, "q": -1}]
        a = {}
        for k, (u, v, m, spec) in enumerate(edge):
            if i >> k & 1:
                w[u], w[v] = add(w[u], m), add(w[v], m)
                a[u, v] = spec
        # The seven proper subsets are stars. E=spec^2, remaining axis 3-u-v.
        term = add(
            mul(*w), *(mul(minus, s, s, w[3 - u - v]) for (u, v), s in a.items())
        )
        signed = mul({"": (-1) ** (3 - len(a))}, term)
        mixed_match.append(signed)
        if i != 7:
            proper.append(signed)
        else:
            need(w == [{}, {}, {}] and term == {}, "zero adjusted widths")
    chi = mul(minus, add(*proper))
    need(chi == {"q": -2} and add(*mixed_match) == {"q": 2}, "third mixed difference")
    # Assemble det from the two 3-cycles, no diagonal contributions survive.
    determinant = add(
        *(
            mul(*(a[tuple(sorted((j, k)))] for j, k in enumerate(perm)))
            for perm in it.permutations(range(3))
            if all(j != k for j, k in enumerate(perm))
        )
    )
    gap = add(chi, mul(minus, determinant))
    denom = add(one, {"eef": 1})
    need(gap == mul({"": -2}, q, denom), "substitute q=1/(1+e^2 f)")
    record(
        "P2_guard",
        units="r=1/64",
        time_gap_abs=["1/16", "3/16"],
        normalized_input_masses=["1", "1", "q"],
        root_energies=["e", "e", "q f"],
        chi=chi,
        det=determinant,
        gap=gap,
        scale="q=1/(1+e^2 f)",
        scaled_gap=-2,
        reason="Rules 3 and 4 force acyclic triple slot under the stated supports",
    )


def transport():
    # A signed mask turns the constant input into a nonzero Walsh frequency.
    n = 64
    offsets = [
        sum((-1) ** ((i & j).bit_count() + i) for i in range(n)) for j in range(n)
    ]
    need(offsets == [0, 64] + [0] * 62, "coordinate sign mask")
    # The SiliKernels row index permutes byte columns then uses opposite banks.
    perm = [d ^ ((d & 7) << 5) for d in range(256)]
    need(sorted(perm) == list(range(256)), "invertible byte shuffle")
    for token in (0, 1, 173, 255):
        signs = [
            (-1) ** ((token & x).bit_count() + ((i & 3) & ((i >> 2) & 3)).bit_count())
            for i, x in enumerate(perm)
        ]
        need(sum(signs + [-s for s in signs]) == 0, "opposite-bank common mode")
    # Historical paired rotations over Gaussian integer coordinates.
    for a, b in [(0, 1), (3, 4), (5, -12)]:
        L = [[a, -b], [b, a]]
        R = transpose(L)
        total = [[x + y for x, y in zip(u, v)] for u, v in zip(L, R)]
        need(
            total == [[2 * a, 0], [0, 2 * a]]
            and matmul(L, R) == [[a * a + b * b, 0], [0, a * a + b * b]],
            "conjugate phases",
        )
    # A congruence for a zero diagonal leaf and its adjacent center.
    H = [[0, 2, 0], [2, 3, 5], [0, 5, 7]]
    U = [[1, Q(-3, 4), Q(-5, 2)], [0, 1, 0], [0, 0, 1]]
    need(
        det(U) == 1
        and matmul(matmul(transpose(U), H), U) == [[0, 2, 0], [2, 0, 0], [0, 0, 7]]
        and det(H) == -28,
        "hyperbolic pivot",
    )
    # A two-level flat readout in an unrelated scale-chain feasibility check.
    # The exponent is exactly one. The first two point constraints agree,
    # while the new endpoint changes the feasibility verdict.
    xs = [1, 2, 4]
    ys = [1, 2, 5]
    feasible = [
        all(xs[i] * ys[j] == xs[j] * ys[i] for i, j in it.combinations(range(m), 2))
        for m in (1, 2, 3)
    ]
    need(feasible == [True, True, False], "plateau not absorbing")
    record(
        "transport",
        mask_frequency=offsets.index(64),
        zero_leaf_det=det(H),
        scale_chain=feasible,
        quarter_turn_sum=0,
    )


def laurent():
    # Constant coefficient simplex, a bounded polynomial example over F_3.
    # One f=a/t+b+c*t. The two Laurent windows are ordered by t and by 1/t.
    # Build the entire fiber, retaining all coordinates at each face.
    def rank3(rows):
        basis = {}
        for v in rows:
            row = [x % 3 for x in v]
            for i in range(len(row)):
                x = row[i]
                if x:
                    if i not in basis:
                        basis[i] = [x * y % 3 for y in row]  # x^2=1
                        break
                    row = [(z - x * y) % 3 for z, y in zip(row, basis[i], strict=True)]
        return len(basis)

    results = {}
    for r in [2, 3]:

        def terms(j, r=r):
            return [
                (loc, face, k)
                for loc in (0, 1, 2)
                for face in it.combinations(range(r), j + int(loc == 0))
                if face
                for k in range(3)
            ]

        def entry(y, x):
            t, face, k = y
            s, sub, l = x
            if t and not s:
                return int(face == sub and (k if t == 1 else 2 - k) == l)
            if t != s or k != l:
                return 0
            return sum(
                (-1) ** (i + int(t != 0))
                for i in range(len(face))
                if face[:i] + face[i + 1 :] == sub
            )

        terms_by_degree = [terms(j) for j in range(r + 1)]
        ds = [
            [[entry(y, x) for x in source] for y in target]
            for source, target in it.pairwise(terms_by_degree)
        ]
        for earlier, later in it.pairwise(ds):
            need(
                all(v % 3 == 0 for row in matmul(later, earlier) for v in row),
                "fiber d^2",
            )
        ranks = [0] + list(map(rank3, ds)) + [0]
        dims = [len(t) - ranks[j] - ranks[j + 1] for j, t in enumerate(terms_by_degree)]
        need(dims == [0, 3] + [0] * (r - 1), "single common Laurent section")
        # A sign error on a local restriction destroys the chain condition.
        i = terms_by_degree[2].index((1, (0, 1), 0))
        j = terms_by_degree[1].index((1, (0,), 0))
        ds[1][i][j] *= -1
        need(
            any(v % 3 for row in matmul(ds[1], ds[0]) for v in row),
            "wrong sign survives",
        )
        results[r] = {"dimensions": dims, "differential_ranks": ranks[1:-1]}
    record("P3_Laurent_model", prime=3, by_axes=results)


def quotient_flow():
    # Directed products of cycles. Distances have closed, separable formulas.
    # Use units of 1/4 for edge prices and 1/2 for demands.
    mod = (6, 4, 2)
    points = list(it.product(*(range(n) for n in mod)))
    goals = [points[0], points[-1]]
    rates = [(5, 6), (7, 4), (3, 3)]

    def cost(x, g):
        return sum(
            min((b - a) % n * u, (a - b) % n * v)
            for a, b, n, (u, v) in zip(x, g, mod, rates, strict=True)
        )

    h = {x: min(cost(x, g) for g in goals) for x in points}
    demand = {x: i % 3 + 1 for i, x in enumerate(points)}
    cap = {x: 0 if x in goals else 80 for x in points}
    edges = {}
    for x in points:
        for i, n in enumerate(mod):
            for delta, w in zip([1, -1], rates[i], strict=True):
                y = x[:i] + ((x[i] + delta) % n,) + x[i + 1 :]
                edges[x, y] = w
    need(len(edges) == 240 and all(0 <= h[x] <= cap[x] for x in points), "vertex test")
    need(all(h[x] - h[y] <= w for (x, y), w in edges.items()), "edge test")
    # Send all residual mass down a tight edge, by decreasing distance.
    yflow = dict.fromkeys(edges, 0)
    z = demand.copy()
    for x in sorted(points, key=h.get, reverse=True):
        if x not in goals:
            tight = [v for (u, v), w in edges.items() if u == x and h[x] == h[v] + w]
            need(bool(tight), "no descent")
            v = min(tight)
            yflow[x, v] = z[x]
            z[v] += z[x]
            z[x] = 0

    def audit(flow):
        balance = {x: z[x] - demand[x] for x in points}
        residuals = [z[x] * (cap[x] - h[x]) for x in points]
        dual = sum(cap[x] * z[x] for x in points)
        for (x, y), v in flow.items():
            balance[x] += v
            balance[y] -= v
            dual += v * edges[x, y]
            residuals.append(v * (edges[x, y] - h[x] + h[y]))
        residuals.extend(h[x] * balance[x] for x in points)
        need(
            dual - sum(h[x] * demand[x] for x in points) == sum(residuals), "exact gap"
        )
        return Q(dual, 8), balance, residuals

    obj, b, s = audit(yflow)
    need(
        min(yflow.values()) >= 0
        and min(z.values()) >= 0
        and set(b.values()) == {0}
        and set(s) == {0}
        and obj == Q(535, 4),
        "full LP",
    )
    # Move half a unit from one tight edge to another at the same price.
    # Choose edges with identical endpoint distances and all four vertices distinct.
    e, f = next(
        (e, f)
        for e, f in it.combinations(edges, 2)
        if yflow[e]
        and yflow[f]
        and len(set(e + f)) == 4
        and h[e[1]] > 0
        and tuple(map(h.get, e)) == tuple(map(h.get, f))
    )
    tampered = yflow.copy()
    tampered[e] -= 1
    tampered[f] += 1
    val, b, s = audit(tampered)
    need(
        val == obj and min(b.values()) == -1 and min(s) < 0 < max(s) and sum(s) == 0,
        "signed cancellation masks infeasibility",
    )
    record(
        "quotient_flow",
        objective=obj,
        moved=[e, f],
        signed_residuals=sorted(Q(x, 8) for x in s if x),
        min_balance=Q(-1, 2),
    )


if __name__ == "__main__":
    for case in (
        interpolation,
        forest_sweep,
        cycles,
        separated_triangle,
        transport,
        tower,
        cones,
        laurent,
        quotient_flow,
        css,
        volumes,
    ):
        group = case.__name__
        case()
    print(
        json.dumps(
            {
                "tests": len(CHECKS),
                "checks": sum(CHECKS.values()),
                "by_test": CHECKS,
                "results": RESULTS,
            },
            sort_keys=True,
            default=str,
        )
    )
