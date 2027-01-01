"""Independent static review of pinned challenge files and local proof sources.

Run in place with Python 3.10+ and -I -B. Add --require-all for the four-target
release gate. No prover, compiler, network, imports of project code or caches.
"""
import ast
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, factorial, gcd, prod
from pathlib import Path
import re
import sys
import unicodedata

ROOT = Path(__file__).resolve().parent
REF = ROOT / "refs" / "ComparatorChallenges"
PIN = "d13f23b723b8a846827a245b89c10fc7d3f11612"
METADATA = {
    "FiniteCongruenceGraph": ("OAI.Algebra.Universal.GraphCriterion",
        "4527a9b96cf508c538af6e5c40654257f25bab583ac40fa5e88cb963ee56e66a"),
    "EuclideanRamseyNine": ("OAI.Combinatorics.EuclideanRamsey.NineStatement",
        "7d812e8507ef7dabbe5bbc6b923dbb3f12944c003b53b95b6a6c6cc6ca94b2ae"),
    "GaussianFiniteEntropy": ("OAI.Probability.Localization.Main",
        "3675fc424a5c398905fe5c9c65240a321612e24f9647c049d286dec0e6b5927d"),
    "DimensionTenPair": ("OAI.Analysis.Quantum.DimensionTen.Main",
        "863e75ecab1349374e4d2879fae64d1f20366fd683907715f720e31e91a4cbe8"),
}
STATEMENTS = {
    "FiniteCongruenceGraph": (
        "OAI.FiniteCongruence.graph_criterion",
        "2ee495def2e1228bf13df520f6c66699ec22b2cd3bc1ae7383a30957aae9f967"),
    "EuclideanRamseyNine": (
        "OAI.EuclideanRamsey.NineStatement.nine_circle_configuration",
        "ab8ee7f671e70ade5db03334815dad6f6fc96010e2889b8be3b9fe2f81d99976"),
    "GaussianFiniteEntropy": (
        "OAI.RepeatedLocalization.FiniteEntropy.finite_expected_regularization",
        "37eff76b72a2653affad98f7855e40a1bb1e518df2bf9b9ccdfd780e7b6e54b5"),
    "DimensionTenPair": (
        "OAI.DimensionTen.main_pair",
        "0b18f44a8ed5a3f80b005b35c36257f415a3741d8027616a026c1125c3daf269"),
}


class AuditError(Exception):
    pass


def need(condition, detail):
    if not condition:
        raise AuditError(detail)


def digest(data):
    return sha256(data).hexdigest()


def check_program():
    tree = ast.parse(Path(__file__).read_bytes())
    allowed = set("ast fractions hashlib itertools json math pathlib re sys unicodedata".split())
    for node in ast.walk(tree):
        need(not isinstance(node, ast.Assert), "optimization-dependent check")
        need(not (isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))),
             "inexact numeric literal")
        if isinstance(node, ast.Import):
            need(all(alias.name in allowed for alias in node.names), "unreviewed import")
        if isinstance(node, ast.ImportFrom):
            need(not node.level and node.module in allowed, "unreviewed import")
        if isinstance(node, ast.Name):
            need(node.id not in {"exec", "eval", "compile", "__import__"}, "dynamic code")


def upstream():
    project = REF.resolve().parent
    tool = (project / "lean-toolchain").read_bytes()
    lake = (project / "lakefile.lean").read_bytes()
    need(tool.strip() == b"leanprover/lean4:v4.34.1" and digest(tool) ==
         "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b", "toolchain")
    need(digest(lake) == "78caad7745e4bc9ef2ceae2491e8f27004e7c344ab111b210dc0297f7a9956cb"
         and PIN.encode() in lake and b"autoImplicit, false" in lake, "lakefile")
    originals = {}
    for name, (goal, expected) in STATEMENTS.items():
        raw = (REF / (name + ".lean")).read_bytes()
        need(digest(raw) == expected, name + " upstream digest")
        module, expected_meta = METADATA[name]
        metadata = (REF / (name + ".json")).read_bytes()
        need(digest(metadata) == expected_meta, name + " metadata digest")
        meta = json.loads(metadata)
        need(meta["solution_module"] == module and
             meta["challenge_module"] == "ComparatorChallenges." + name and
             meta["theorem_names"] == [goal] and
             sorted(meta["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"],
             name + " metadata")
        originals[name] = raw.decode("utf-8")
    return originals


# The graph calculation uses equivalence relations as sets of ordered pairs.
# Generate the full congruence family by testing coordinatewise compatibility.
# Compute principal colors by intersection and joins by upper bounds.
def graph_checks():
    algebras = trials = 0
    for n in range(1, 4):
        points = tuple(range(n))
        edges = frozenset(product(points, repeat=2))
        diagonal = frozenset((i, i) for i in points)
        pairs = tuple(combinations(points, 2))
        maps = list(product(points, repeat=n))
        relations = []
        for bits in product((0, 1), repeat=len(pairs)):
            rel = diagonal.union(*(set(((a, b), (b, a))) for (a, b), on in zip(pairs, bits) if on))
            if all(y != u or (x, v) in rel for (x, y), (u, v) in product(rel, repeat=2)):
                relations.append(rel)
        need(len(relations) == (1, 2, 5)[n - 1], "partition count")

        def stable(rel, table):
            # Tables with one entry are nullary, including the one-point case.
            if len(table) == 1:
                return (table[0], table[0]) in rel
            if len(table) == n:
                return all((table[x], table[y]) in rel for x, y in rel)
            return all((table[n*x+u], table[n*y+v]) in rel
                       for (x, y), (u, v) in product(rel, repeat=2))

        binary = [tuple(f(i, j) for i, j in product(points, repeat=2))
                  for f in (min, max, lambda i, j: (i + j) % n, lambda i, j: (i*j + 1) % n)]
        signatures = [(), ((0,),)] + [(f,) for f in maps + binary] + list(combinations(maps, 2))
        for ops in signatures:
            algebras += 1
            lat = [r for r in relations if all(stable(r, op) for op in ops)]
            color = {e: edges.intersection(*(r for r in lat if e in r)) for e in edges}
            need(all(color[e] in lat and (color[e] == diagonal) == (e in diagonal)
                     and color[e] == color[e[::-1]] for e in edges), "principal colors")
            for low, high in product(lat, repeat=2):
                need((low <= high) == all(not color[e] <= low or color[e] <= high for e in edges),
                     "order reflection")
            for r in lat:
                need(all(not (color[i, k] <= r and color[k, j] <= r) or color[i, j] <= r
                         for i, j, k in product(points, repeat=3)), "triangle")
            unary = [f for f in maps if all(color[f[i], f[j]] <= color[i, j] for i, j in edges)]
            need(points in unary and lat == [r for r in relations if all(stable(r, f) for f in unary)],
                 "unary reconstruction")
            # Reversal is immaterial for this symmetric transitive closure.
            for mask in product((0, 1), repeat=len(pairs)):
                seeds = [(a, b) for (a, b), on in zip(pairs, mask) if on] or [(0, 0)]
                joined = edges.intersection(*(r for r in lat if all(color[e] <= r for e in seeds)))
                component = list(points)
                for f in unary:
                    for a, b in seeds:
                        x, y = component[f[a]], component[f[b]]
                        component = [x if k == y else k for k in component]
                need(joined == {(i, j) for i, j in edges if component[i] == component[j]},
                     "marked edge closure")
                trials += 1
    return algebras, trials


# Compute in Q[i]. The nodes are formal substitutions into identities, never
# inputs to a purported nonzero derivation of rational numbers.
def times(z, w):
    a, b = z
    c, d = w
    return (a*c - b*d, a*d + b*c)


def reciprocal(z):
    a, b = z
    return (a / (a*a + b*b), -b / (a*a + b*b))


def address_checks():
    # Affine coordinates put a cell at [a/2^j, (a+1)/2^j).
    # Test both endpoints, internal points, and the parent address.
    for j in range(6):
        for k in range(j, 7):
            ratio = 2**(k-j)
            for b in range(2**k):
                a = b//ratio
                for off in (Q(0), Q(1, 2), Q(1)):
                    x = (b + off)/2**k
                    need((b <= x*2**k < b+1) == (off < 1), "half-open endpoint")
                    need(x*2**j*ratio == x*2**k, "address scale")
                    need(off == 1 or a <= x*2**j < a+1, "ancestor address")
    # Exact one-level stopping rule with uniform interiors. A heavier
    # grandchild would require its parent's conditional mass to exceed one.
    for n in (3, 4, 5):
        size = 2**n
        for counts in ([1]*size, [size-1]+[1]*(size-1), [size, size-1]+[1]*(size-2)):
            remaining = list(range(size))
            attempts = [0]*size
            depth = [0]*size
            while remaining:
                total = sum(counts[i] for i in remaining)
                for i in remaining:
                    attempts[i] += 1
                live = [i for i in remaining if counts[i]**2*size <= total**2]
                for i in set(remaining) - set(live):
                    depth[i] = 1
                    attempts[i] += 1
                residual = sum(counts[i] for i in live)
                if 2*residual >= total:
                    need(all(counts[i]**2*size <= 4*residual**2 for i in live), "regularity")
                    break
                need(len(live) < len(remaining), "retry must remove mass")
                remaining = live
            need(sum(c*(a - 2*d) for c, a, d in zip(counts, attempts, depth)) <= 2*sum(counts),
                 "attempt estimate")


def fuel_checks():
    """Test every horizon of small laws uniform within depth-two atoms.

    For a fiber of integer mass M, store exp(M times its conditional KL)
    as a product of rational density ratios. Fourth powers then compare
    the depth penalty and log-two budget with no transcendental arithmetic.
    """
    cases = transitions = 0
    covered = set()
    for n in (3, 4, 5):
        size = 2**n

        def ratio(cell, atoms):
            mass = sum(atoms.values())
            capacity = size**(2-len(cell))
            need(mass > 0 and all(z[:len(cell)] == cell for z in atoms), "fiber support")
            result = prod(Q(c*capacity, mass)**c for c in atoms.values())
            need(result >= 1, "conditional divergence")
            return result

        def descendants(cell, atoms):
            counts = {}
            for z, c in atoms.items():
                for k in range(len(cell)+1, 3):
                    counts[z[:k]] = counts.get(z[:k], 0) + c
            return counts

        def split(cell, atoms):
            total = sum(atoms.values())
            counts = descendants(cell, atoms)
            heavy = {t for t, c in counts.items() if c*c*size**(len(t)-len(cell)) > total**2}
            groups = {}
            for z, c in atoms.items():
                t = next((z[:k] for k in range(len(cell)+1, 3) if z[:k] in heavy), cell)
                groups.setdefault(t, {})[z] = c
            residual = sum(groups.get(cell, {}).values())
            if not residual:
                covered.add("empty")
            elif 2*residual < total:
                covered.add("retry")
            elif 2*residual == total:
                covered.add("half")
            gain, stopped = 0, 0
            chain = next_kl = Q(1)
            children = []
            for t, group in groups.items():
                m, delta = sum(group.values()), len(t)-len(cell)
                halted = t == cell and 2*m >= total
                if halted:
                    stopped += m
                    need(all(c*c*size**(len(u)-len(t)) <= 4*m*m
                             for u, c in descendants(t, group).items()), "stopped regularity")
                if delta:
                    need(m == counts[t], "first heavy mass")
                    covered.add(("jump", delta))
                gain += m*delta
                factor = ratio(t, group)
                chain *= factor * Q(m*size**delta, total)**m
                next_kl *= factor
                children.append((t, group, halted))
            old = ratio(cell, atoms)
            need(chain == old, "conditional entropy chain rule")
            need(next_kl**4 * 2**(n*gain) <= old**4 * 2**(4*stopped), "split budget")
            need(total <= 2*(gain+stopped), "split progress")
            return children

        laws = [
            {(i, j): 1 for i, j in product(range(size), repeat=2)},
            {(0, 0): 1},
            {(i, 0): 1 for i in range(size)},
            {(i, 0): 1 for i in range(size//2)},
            {(i, j): w for i, w in enumerate((size-1, *([1]*(size-1)))) for j in range(size)},
        ]
        for weights in ((3, 3, 1, 1), (9, 5, 2, 1), (23, 11, 5, 2, 1), (8, 1, 1, 1, 1, 1, 1, 2)):
            laws.append({(i, j): w for i, w in enumerate(weights) for j in range(size)})
            laws.append({(i, 0): w for i, w in enumerate(weights)})
        for atoms in laws:
            cases += 1
            total = sum(atoms.values())
            limit = ratio((), atoms)**4 * 2**(4*total)
            states = [((), atoms, False)]
            length = 0
            for _ in range(2*len(atoms)+3):
                height = sum(len(t)*sum(g.values()) for t, g, _ in states)
                terminal = prod(ratio(t, g) for t, g, stop in states if stop)
                need(sum(sum(g.values()) for _, g, _ in states) == total, "fuel mass")
                need(terminal**4 * 2**(n*height) <= limit, "fuel charge")
                need(length <= 2*(total+height), "fuel attempts")
                if all(stop for _, _, stop in states):
                    break
                future = []
                for t, g, stop in states:
                    if stop:
                        future.append((t, g, stop))
                    else:
                        length += sum(g.values())
                        future.extend(split(t, g))
                        transitions += 1
                states = future
            else:
                raise AuditError("finite test did not terminate")
    need(covered == {"retry", "empty", "half", ("jump", 1), ("jump", 2)}, "branch coverage")
    return cases, transitions


def check_inverse(nodes):
    # Form all seven cardinal polynomials by successive linear factors.
    # Their coefficients must be a left inverse for the power matrix.
    one, zero = (Q(1), Q(0)), (Q(0), Q(0))
    def add(z, w):
        return z[0]+w[0], z[1]+w[1]
    def sub(z, w):
        return z[0]-w[0], z[1]-w[1]
    def inner(left, right):
        acc = zero
        for z, w in zip(left, right, strict=True):
            acc = add(acc, times(z, w))
        return acc
    polys = []
    for i, z in enumerate(nodes):
        coeff = [one]
        for j, w in enumerate(nodes):
            if i == j:
                continue
            old = coeff
            inv = reciprocal(sub(z, w))
            coeff = [times(inv, sub(a, times(b, w))) for a, b in zip([zero]+old, old+[zero])]
        polys.append(coeff)
    rows = list(zip(*polys))
    powers = [one]*7
    for l in range(7):
        for k in range(7):
            need(inner(rows[k], powers) == (one if l == k else zero), "inverse Vandermonde")
        powers = list(map(times, powers, nodes))
    for k in (0, 2):
        w = list(map(times, rows[k], nodes))
        d = [sub(z, nodes[0]) for z in nodes]
        e = [sub(reciprocal(z), reciprocal(nodes[0])) for z in nodes]
        need(inner(w, d) == (one if k == 2 else zero) and inner(w, e) == (one if k == 0 else zero),
             "shifted frame moments")
    for z in nodes:
        # Unit circle and polarized Gram identity over the real coordinates.
        d = sub(z, nodes[0])
        for w in nodes:
            u = sub(w, nodes[0])
            need(add(times(d, sub(reciprocal(w), reciprocal(nodes[0]))),
                     times(u, sub(reciprocal(z), reciprocal(nodes[0])))) ==
                 (2*(d[0]*u[0]+d[1]*u[1]), 0), "polarization")


def circle_checks():
    zero, one, imag = (Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1))
    for start in (-5, 1):
        nodes = []
        for j in range(9):
            t = Q(start + 3*j, 7)
            norm = 1 + t*t
            a, b = (1 - t*t)/norm, 2*t/norm
            need(a*a + b*b == 1 and b/(1+a) == t and norm > 0, "circle chart")
            z = (a, b)
            dt = times((norm / 2, 0), times(z, z))
            ratio = (1, -t)
            need(times(ratio, z) == (1, t) and
                 times(times(times(z, z), z), times(ratio, ratio)) == times((2, 0), dt),
                 "node ratio and prescribed tangent")
            dz = times((-4*t/norm**2, 2*(1-t*t)/norm**2), dt)
            need(dz == times(imag, times(times(z, z), z)), "chart differential")
            need(times(dz, times(reciprocal(z), reciprocal(z))) == times(imag, z),
                 "reciprocal differential")
            nodes.append(z)
        need(len(set(nodes)) == 9, "node separation")
        check_inverse(nodes[:7])
        moments = [zero] * 7
        for z in nodes[:7]:
            value = one
            for w in nodes[:7]:
                if w != z:
                    value = times(value, reciprocal((z[0]-w[0], z[1]-w[1])))
            for k, (a, b) in enumerate(moments):
                moments[k] = a + value[0], b + value[1]
                value = times(value, z)
        need(moments == [zero]*6 + [one], "Lagrange functional")
    # Differentiate a rotating orthonormal frame in dimension three. Track
    # all coefficients of z^2 (Dy . Dy), using the bilinear dot product.
    terms = [zero] * 9
    for x, u, v, du, dv in [(3, 1, 0, 0, 5), (7, 0, 1, -5, 0), (-9, 0, 0, 2, 3)]:
        half = Q(1, 2)
        value = [(half*du, half*dv), (Q(x), Q(0)),
                 (half*(du+v), -half*(dv+u)), zero, (half*v, half*u)]
        for i, j in product(range(5), repeat=2):
            a, b = terms[i+j]
            c, d = times(value[i], value[j])
            terms[i+j] = a+c, b+d
    need(terms[6:] == [one, zero, zero], "bilinear leading terms")
    for m, bins, colors in ((7, 16, 268435456), (9, 20, 512000000000)):
        need(bins**m == colors and Q(m, bins) < Q(1, 2), "color separation")
        for k in range(-2*bins, 2*bins+1):
            x = Q(2*k-1, 2*bins)
            need(0 <= (bins*(x - x//1))//1 < bins, "fractional bin")


# For nonnegative q < 2, enclose exp(q) by Taylor with a geometric
# majorant on the positive tail. Compare exp endpoints to avoid using logs.
def exp_bounds(q):
    need(0 <= q < 2, "exponential interval")
    lo = sum(q**k / factorial(k) for k in range(17))
    return lo, lo + q**17 / factorial(17) / (1 - q/18)


def entropy_checks():
    lower, upper = Q(693, 1000), Q(694, 1000)
    need(exp_bounds(lower)[1] < 2 < exp_bounds(upper)[0], "log two")
    el, eh = exp_bounds(Q(1))
    need(Q(367, 1000) < 1/eh <= 1/el < Q(368, 1000) and upper < 2/eh, "error budget")
    a, a2 = Q(7, 20), Q(1, 8)
    need(a**2 < a2 < Q(9, 25)**2 and 3*a > 1, "level one threshold")
    b = 3*lower/4
    need(2*b >= upper and 4*lower/4 == lower and 1 - 3*upper/4 > 0, "depth coefficient")
    need(1-2*a == Q(3, 10) < 1/eh and exp_bounds(Q(121, 100))[0] > Q(10, 3)
         and Q(3, 10)*Q(121, 100) < 2*b*a, "two level-one branches")
    need(b*(a+4*a2) > 1/el, "two level-two branches")
    need((3*b-lower)/2 - b/8 == 17*lower/32 > 1/el, "one level-two branch")
    # Boundary example. Recompute successive conditional masses from scratch.
    r, s, u = Q(33, 64), Q(31, 64), Q(3, 5)
    weights = (r, r*s, s*s*u, s*s*(1-u))
    need(sum(weights) == 1 and max(weights) == r and s*r*r > Q(1, 8), "retry control")
    for i in range(4):
        probs = [v / sum(weights[i:]) for v in weights[i:]]
        need(probs[0] > Q(1, 2) and all(v <= Q(2, 5) for v in probs[1:]), "retry split")
        for h in range(1, 7):
            need(Q(2, 5)*r**(h-1) < Q(1, 2**h), "deep branch bound")
    entropy = {}
    for v, x, y in ((r, 662, 724), (u, 510, 916)):
        need(exp_bounds(Q(x, 1000))[1]*v < 1 and exp_bounds(Q(y, 1000))[1]*(1-v) < 1,
             "binary entropy logarithms")
        entropy[v] = (v*x + (1-v)*y)/1000
    need(6*(2*upper - (1+s)*entropy[r] - s*s*entropy[u]) < Q(5, 4)
         < Q(4, 3) < 3*lower - 2/el, "dimension two failure")


def proof_constants():
    # Check the tighter rational estimates actually used in Drift, including
    # margins after all simultaneous worst-case substitutions.
    llo, lhi = Q("0.6931471803"), Q("0.6931471808")
    elo, ehi = Q("2.7182818283"), Q("2.7182818286")
    need(exp_bounds(llo)[1] < 2 < exp_bounds(lhi)[0], "nine-place logarithm bounds")
    need(elo < exp_bounds(Q(1))[0] < exp_bounds(Q(1))[1] < ehi, "exponential bounds")
    a, r = Q(353, 1000), Q(294, 1000)
    b, cost, logcap = Q(5198, 10000), Q(15594, 10000), Q(6932, 10000)
    cap1, cap2 = Q(368, 1000), Q(651, 10000)
    need(a*a < Q(1, 8) and 1-2*a == r, "shallow mass cutoff")
    need(cost == 3*b and b < 3*llo/4 and 2*llo > 1, "gain per level")
    need(lhi < logcap < Q(694, 1000) and 1/elo < cap1 and lhi*ehi < 2,
         "log and exponential budgets")
    slope = 1 - 3*logcap + 6*b - cost
    need(slope > 0 and slope/8 - Q(1, 8) + cap2 > 0, "second level tangent")
    need((1 - 2*Q(694, 1000))*r - Q(1, 4) + b*(1-r) > 0, "two first levels")
    need(b/8 == Q(5198, 80000) and b/2 + 2*b/8 > cap1, "two second levels")
    need((cost - logcap)/2 == cap1 + cap2 > 0, "remaining retry case")
    # Fin 7 embeds into Fin 9. A seven-tuple of signed floor residues
    # modulo 32 misses the required half-turn even with unit rounding loss.
    m, scale = 7, 32
    need(set(range(m)) < set(range(9)) and scale**m == 34359738368
         and Q(scale, 2) > m and Q(1, 2) * scale == 16, "floor obstruction")
    for x in range(-2*scale, 2*scale + 1):
        for y in range(-2*scale, 2*scale + 1):
            if x % scale == y % scale:
                need(x-y == scale*(x//scale-y//scale), "signed residue difference")
    need(2*9 < 19 and (10-1)*2 == 18 and 0 < 1, "product zero-set arithmetic")


def integer_rank(rows):
    # Primitive integer rows preserve rational row spans.
    basis = {}
    for row in rows:
        while any(row):
            pivot = next(i for i, x in enumerate(row) if x)
            if pivot not in basis:
                basis[pivot] = row
                break
            old = basis[pivot]
            row = [old[pivot]*x - row[pivot]*y for x, y in zip(row, old, strict=True)]
            common = gcd(*row) or 1
            row = [x // common for x in row]
    return len(basis)


def choi_checks():
    # Check the row order and transpose in the conditional certificate
    # on two rational families with distinct input and middle dimensions.
    left = [[[1, -2, 3], [0, 1, 5]], [[2, 1, -1], [1, 3, 2]]]
    right = [[[1, 4], [3, 0], [-2, 1]], [[2, 1], [-3, 2], [1, -1]]]
    def multiply(a, b):
        return [[sum(x*y for x, y in zip(row, col, strict=True))
                 for col in zip(*b, strict=True)] for row in a]
    def apply_family(family, x):
        terms = [multiply(multiply(k, x), list(zip(*k))) for k in family]
        return [[sum(row) for row in zip(*rows)] for rows in zip(*terms)]
    ks = [multiply(l, r) for l, r in product(left, right)]
    indices = tuple(product(range(2), repeat=2))
    for i, j in indices:
        x = [[int((a, b) == (i, j)) for b in range(2)] for a in range(2)]
        image = apply_family(left, apply_family(right, x))
        need(image == apply_family(ks, x), "Kraus composition")
        for u, v in indices:
            need(image[u][v] == sum(k[u][i]*k[v][j] for k in ks), "Choi entry")
    for k in ks:
        for x in ((Q(1, 3), Q(-2, 7)), (Q(-1), Q(4, 5))):
            y = multiply(k, [[t] for t in x])
            need(sum(x[i]*x[u]*k[u][i] for i, u in indices) ==
                 sum(t*v[0] for t, v in zip(x, y)), "bilinear column test")


def fixed_maps(blocks, sym, ext, hodge, factors):
    """Expand the upstream maps on matrix units in integer coordinates.

    Each input pair i has squared column norm d[i] before normalization.
    Store 2 sqrt(d[i] d[j]) times the exterior map coefficient. This
    simultaneously clears the two exterior and two symmetric denominators.
    """
    d = [1 if i == j else 2 for i, j in sym]
    even = [[(i, i, 1)] if i == j else [(i, j, 1), (j, i, 1)] for i, j in sym]
    odd = [[(i, j, 1), (j, i, -1)] for i, j in ext]
    def gram(frame):
        return [[sum(a*b for i, j, a in col for k, l, b in row if (i, j) == (k, l))
                 for row in frame] for col in frame]
    need(gram(even) == [[d[i]*int(i == j) for j in range(10)] for i in range(10)] and
         gram(odd) == [[2*int(i == j) for j in range(6)] for i in range(6)], "frame norms")
    need(all(sum(hodge[i][a]*hodge[a][j] for a in range(6)) == int(i == j)
             for i, j in product(range(6), repeat=2)), "complement involution")
    pencil = {(i, k, u, w): sum(blocks[i][a][u]*blocks[k][a][w] for a in range(6))
              for i, k, u, w in product(range(4), repeat=4)}
    need(len(pencil) == 256 and all(pencil[i, j, u, v] == pencil[i, j, v, u] == pencil[j, i, u, v]
                                   for i, j, u, v in pencil), "pencil transpose over 256 entries")
    def tensor(i, j, u, v):
        return sum(p*q*r*s*pencil[x, z, a, c]*pencil[y, t, b, e]
                   for x, y, p in even[i] for z, t, q in even[j]
                   for a, b, r in odd[u] for c, e, s in odd[v])
    coords = tuple(product(range(10), range(10), range(6), range(6)))
    exterior = {key: tensor(*key) for key in coords}
    # Independently expand all 36 ordered operators, keeping diagonal pairs.
    ordered = {(a, b): [[sum(p*q*blocks[x][a][s]*blocks[y][b][t]
                           for x, y, p in col for s, t, q in row)
                         for row in odd] for col in even]
               for a, b in product(range(6), repeat=2)}
    need([ordered[p] for p in combinations(range(6), 2)] == factors, "ordered Kraus columns")
    for (a, b), matrix in ordered.items():
        need(all(matrix[i][u] == -ordered[b, a][i][u]
                 for i, u in product(range(10), range(6))), "ordered pair signs")
    adjoint = {k: [[sum(h*x for h, x in zip(row, col, strict=True)) for row in hodge]
                   for col in matrix] for k, matrix in ordered.items()}
    # The first map transposes the input. The second uses the adjoint
    # after transposing the exterior output and conjugating by H.
    first, second = {}, {}
    signs = [[(a, h) for a, h in enumerate(row) if h] for row in hodge]
    for i, j, u, v in coords:
        first[i, j, u, v] = exterior[j, i, u, v]
        second[u, v, i, j] = sum(p*q*exterior[i, j, b, a]
                                  for a, p in signs[u] for b, q in signs[v])
        need(first[i, j, u, v] == sum(k[i][u]*k[j][v] for k in ordered.values()),
             "first map matrix unit")
        need(second[u, v, i, j] == sum(k[i][u]*k[j][v] for k in adjoint.values()),
             "second map matrix unit")
    need(all(first[i, j, u, v] == first[i, j, v, u] and
             second[u, v, i, j] == second[u, v, j, i] for i, j, u, v in coords),
         "fixed output transposes")
    need(ordered[0, 1][0] == [36, 0, 0, 0, 0, 0] and
         ordered[2, 3][0] == [0, 0, 0, 0, 0, 36], "test columns at input zero")
    need(hodge[5][0] == 1 and sum(x*y for x, y in zip(adjoint[0, 1][0], ordered[2, 3][0],
                                                        strict=True)) == 1296, "unscaled product")
    need(all(2*t in (2, 4) for t in d) and prod(2*t for t in d) == 2**16,
         "nonzero diagonal weight determinant squared")
    # The inclusion and projection select the first six indices. At
    # (0,0) each symmetric column has norm one, so each map contributes /2.
    entries = {(r, s): Q(sum(x*y for x, y in zip(kr[0], ks[0], strict=True)), 2*d[0])
               for r, kr in adjoint.items() for s, ks in ordered.items()}
    value = sum(Q(first[0, 0, a, b]*second[a, b, 0, 0], 4*d[0]**2)
                for a, b in product(range(6), repeat=2))
    need(entries[(0, 1), (2, 3)] == 648 and
         sum(v != 0 for v in entries.values()) == 24 and
         sum(v*v for v in entries.values()) == value == 10077696, "composite Choi entry")


def cycle_checks(f):
    # Work in the quotient of F_p[X] by f, with the power basis 1,...,X^19.
    # Nullity of multiplication by g counts the degree of gcd(g, f).
    for p, expected in ((13, [1, 19]), (19, [2, 3, 15])):
        need(f[20] % p != 0, "degree in residue field")
        lead_inv = pow(f[20], -1, p)

        def shift(v):
            t = -lead_inv * v[19]
            return [(a+t*b) % p for a, b in zip([0]+v[:-1], f[:20], strict=True)]

        def columns(v, step):
            result = []
            for _ in range(20):
                result.append(v)
                for _ in range(step):
                    v = shift(v)
            return result

        def nullity(cols):
            pivots = {}
            for v in cols:
                for i in range(20):
                    if v[i]:
                        if i not in pivots:
                            pivots[i] = [(x*pow(v[i], -1, p)) % p for x in v]
                            break
                        v = [(x-v[i]*y) % p for x, y in zip(v, pivots[i], strict=True)]
            return 20-len(pivots)

        one = [1]+[0]*19
        frobenius = columns(one, p)
        need(nullity(frobenius) == 0, "nonreduced residue algebra")
        x = shift(one)
        v = x
        cycles = []
        for k in range(1, 21):
            v = [sum(a*b for a, b in zip(row, v, strict=True)) % p
                 for row in zip(*frobenius, strict=True)]
            diff = [(a-b) % p for a, b in zip(v, x, strict=True)]
            fixed = nullity(columns(diff, 1))
            new, rem = divmod(fixed-sum(n for n in cycles if k % n == 0), k)
            need(not rem and new >= 0, "cycle count")
            cycles.extend([k] * new)
        need(cycles == expected and sum(cycles) == 20, "residue cycle decomposition")
        if p == 19:
            need(sum(n for n in cycles if 15 % n == 0) == 18 and 1 not in cycles,
                 "fixed point counts at 19")
        if p == 13:
            need(cycles.count(1) == 1 and all(19 % n == 0 for n in cycles)
                 and 20 < 2*19, "prime cycle and support bound")
    # The first permutation has exactly one fixed point and the remaining
    # orbit has length 19. The second moves that point and its 15th power
    # exchanges two points. The group argument still needs a lift to the roots.


def arithmetic_certificate(f, rows, inverse, blocks, sym, ext, hodge):
    need(len(f) == 21 and gcd(*f) == 1 and f[-1] == 1368744124433736235929751611421,
         "primitive polynomial")
    need(len(rows) == 10 and all(len(a) == 20 for a in rows) and
         all(type(x) is int for row in rows+[f] for x in row), "coefficient arrays")
    data = json.dumps({"f": f, "R": rows}, sort_keys=True, separators=(",", ":")) + "\n"
    need(digest(data.encode("ascii")) ==
         "787edd314b5195b8decd63f700d955b9033e91ea2c886052abb797a53416c6f4",
         "polynomial data")
    need(len(inverse) == 10 and all(len(row) == 10 for row in inverse) and
         all(type(x) is int and 0 <= x < 13 for row in inverse for x in row), "inverse entries")
    for i, j in product(range(10), repeat=2):
        need(sum(rows[k][i]*inverse[k][j] for k in range(10)) % 13 ==
             sum(inverse[i][k]*rows[j][k] for k in range(10)) % 13 == int(i == j),
             "two-sided inverse modulo 13")
    cycle_checks(f)
    # Bareiss elimination, with the coefficient index first as in minorZ.
    minor = [list(col) for col in zip(*rows, strict=True)][:10]
    prev = 1
    for k in range(9):
        pivot = minor[k][k]
        need(pivot != 0, "zero leading minor")
        for i, j in product(range(k+1, 10), repeat=2):
            minor[i][j], rem = divmod(pivot*minor[i][j]-minor[i][k]*minor[k][j], prev)
            need(rem == 0, "fraction-free elimination")
        prev = pivot
    det = minor[-1][-1]
    need(det.bit_length() == 966 and [det % p for p in (13, 17, 19)] == [4, 2, 16],
         "coefficient determinant")

    def value(coeffs, point):
        v = 0
        for a in reversed(coeffs):
            v = v*point+a
        return v

    # A product of two coordinates has degree at most 38. Check 39
    # consecutive arguments, reconstructing each quotient in the basis
    # 1, (X+19), (X+19)(X+18), ... by exact forward differences.
    ids = list(product(range(6), repeat=2))
    samples = {rs: [] for rs in product(ids, repeat=2)}

    max_block = max(abs(x) for b in blocks for row in b for x in row)
    scale, limit = 10**100, 10**55
    # Each alternating projection has at most four products. Each row of
    # the signed complement has one nonzero entry.
    entry_bound = 6 * (4 * max_block**2)**2
    cap = max(abs(x) for row in rows for x in row)
    bound = 100*20*cap**2*entry_bound + 19*max(map(abs, f))*limit
    need(max_block == 25 and entry_bound == 37500000 and bound < scale,
         "absolute coefficient bound for the polynomial difference")
    need(max(map(abs, f)) <= 10**35 and cap <= 10**35 and
         2*max_block**2 == 1250 and 4*max_block**2 == 2500 and
         6*(6*2500*1)*2500 == 225000000 and 10*225000000*10**35 <= 10**45 and
         10*20*10**35*10**45 <= 10**83 and 21*10**35*limit <= 10**92 and
         10**83+10**92 < scale, "bounds for the packed equality")
    packed = {}
    for t in [*range(-19, 20), scale]:
        val = value(f, t)
        need(val != 0, "interpolation point is a root")
        mat = [[0]*4 for _ in range(4)]
        for (i, j), c in zip(sym, rows, strict=True):
            mat[i][j] = mat[j][i] = value(c, t)
        images = {}
        for a, b in ids:
            z = [[sum(blocks[i][a][u]*mat[i][j]*blocks[j][b][v]
                      for i, j in product(range(4), repeat=2)) for v in range(4)]
                 for u in range(4)]
            images[a, b] = [z[u][v]-z[v][u] for u, v in ext]
        for r, v in images.items():
            hv = [sum(h*x for h, x in zip(row, v, strict=True)) for row in hodge]
            for s, w in images.items():
                q, rem = divmod(sum(x*y for x, y in zip(hv, w, strict=True)), val)
                need(rem == 0, "form quotient evaluation")
                if t == scale:
                    packed[r, s] = q
                else:
                    samples[r, s].append(q)
    unique = set()
    for rs, values in samples.items():
        basis = []
        for k in range(19):
            c, rem = divmod(values[0], factorial(k))
            need(not rem, "nonintegral Newton coefficient")
            basis.append(c)
            values = [y-x for x, y in zip(values, values[1:])]
        need(len(values) == 20 and not any(values), "quotient degree exceeds 18")
        # Expand into monomials independently of the single evaluation.
        mon = [0]*19
        basis_product = [1]
        for k, c in enumerate(basis):
            for a, b in enumerate(basis_product):
                mon[a] += c*b
            basis_product = [x+(19-k)*y for x, y in
                             zip([0]+basis_product, basis_product+[0], strict=True)]
        need(value(mon, scale) == packed[rs], "packed quotient")
        for k, expected in enumerate(mon):
            divisor = scale**k
            decoded = ((packed[rs]+divisor//2)//divisor+limit) % (2*limit)-limit
            need(abs(expected) < limit and decoded == expected, "signed digit")
        unique.add(tuple(basis))
    need(2*(len(rows[0])-1) == 38 and len(f)-1 == 20 and 38-20 == 18
         and 39 > max(38, 20+18), "interpolation degree bound")
    need(len(samples) == 1296 and len(unique) == 241, "ordered polynomial forms")
    print("Integer certificate | 1296 divisibilities | minor mod 13 = 4 | cycles 1+19 and 2+3+15")


def matrix_checks(src):
    def read_literal(name, table=src):
        snippet = table.split("def " + name + " ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
        return ast.literal_eval(snippet.strip().replace("![", "["))
    blocks, hodge = read_literal("blocksZ"), read_literal("hodgeComplement")
    local = (ROOT / "DimensionTenPair_Lemmas.lean").read_text(encoding="utf-8")
    need(read_literal("hodgeZ", local) == hodge, "integer complement drift")
    sym, ext = read_literal("symmetricPairs"), read_literal("exteriorPairs")
    need(sym == list(combinations_with_replacement(range(4), 2)) and
         ext == list(combinations(range(4), 2)), "tensor indices")
    need(len(blocks) == 4 and all(len(m) == 6 and all(len(row) == 4 for row in m) for m in blocks),
         "block dimensions")
    for u, v in product(ext, repeat=2):
        sign = (-1)**sum(a > b for a in u for b in v) if set(u).isdisjoint(v) else 0
        need(hodge[ext.index(u)][ext.index(v)] == sign, "Hodge signs")
    for left, right in product(blocks, repeat=2):
        for i, j in ext:
            need(sum(x[i]*y[j]-x[j]*y[i] for x, y in zip(left, right, strict=True)) == 0,
                 "pencil transpose identity")
    def wedge(a, b, i, j):
        return [sum(blocks[k][a][u]*blocks[l][b][v]-blocks[k][a][v]*blocks[l][b][u]
                    for k, l in {(i, j), (j, i)}) for u, v in ext]
    cols = [[wedge(a, b, i, j) for i, j in sym] for a, b in combinations(range(6), 2)]
    fixed_maps(blocks, sym, ext, hodge, cols)
    arithmetic_certificate(read_literal("elimCoeffs", local), read_literal("rowCoeffs", local),
                           read_literal("inverse13", local), blocks, sym, ext, hodge)
    need(len(cols) == integer_rank([sum(c, []) for c in cols]) == 15, "exterior rank")
    need(integer_rank(sum(cols, [])) == 6 and
         integer_rank([list(row) for c in cols for row in zip(*c)]) == 10, "stacked ranks")
    reflected = [[[sum(x*y for x, y in zip(row, col)) for row in hodge] for col in c] for c in cols]
    def paired(left, right):
        return [sum(x*y for x, y in zip(a, b)) for a, b in product(left, right)]
    need(integer_rank(paired(a, b) for a, b in product(cols, reflected)) == 80,
         "composite Kraus span")
    need(integer_rank(paired(a, b) for a, b in product(cols, repeat=2)) == 100,
         "identity control")
    need(2*(len(sym)-1) == 18 < 19 <= 20 and comb(18, 9) == 48620
         and comb(20, 10) == 184756, "product test counts")


# Accept a narrow syntax subset and keep original offsets through nested comments.
FORBIDDEN = set("""
    sorry sorryAx admit axiom axioms unsafe native_decide native_decide_eq_true
    run_tac run_cmd run_elab elab elab_rules macro macro_rules syntax declare_syntax_cat
    notation infix infixl infixr postfix prefix initialize builtin_initialize
    opaque extern implemented_by implementedBy partial nonrec meta unhygienic
    evalConst ofReduceBool ofReduceNat trustCompiler mkSorry include omit alias export
""".split())
BRACKETS = dict(zip("([{⟨⦃", ")]}⟩⦄", strict=True))
IDENT = re.compile(r"[^\W\d][\w'!?]*")
NUMBER = re.compile(r"[0-9]+(?:\.[0-9]+)?")
COMMAND = re.compile(
    r"^(?:(?:noncomputable|private|protected|local) )*"
    r"(attribute|namespace|section|end|open|import|variable|theorem|lemma|abbrev|def|structure|instance|set_option)"
    r"(?= |$)(?: +([^\s({\[:]+))?", re.MULTILINE)


def scan(src):
    need(src.endswith("\n") and all(c == "\n" or unicodedata.category(c)[0] != "C" for c in src),
         "control character or missing final newline")
    need(not set(re.findall(r"\b\w+\b", src)) & FORBIDDEN, "restricted token")
    chars = list(src)
    pos = level = 0
    stack = []
    numbers = []
    while pos < len(src):
        pair = src[pos:pos+2]
        c = src[pos]
        if pair in ("/-", "-/"):
            level += 1 if pair == "/-" else -1
            need(level >= 0, "stray comment terminator")
            chars[pos:pos+2] = "  "
            pos += 2
        elif level:
            if c != "\n":
                chars[pos] = " "
            pos += 1
        elif pair == "--":
            end = src.index("\n", pos)
            chars[pos:end] = " " * (end - pos)
            pos = end
        else:
            need(c not in '"`«»#', "unsupported quote or command")
            word = IDENT.match(src, pos)
            if word:
                need(word[0] not in FORBIDDEN, "restricted identifier")
                pos = word.end()
                continue
            numeric = NUMBER.match(src, pos)
            if numeric:
                if pos == 0 or src[pos-1] != ".":
                    need(not re.match(r"[\w']", src[numeric.end()]), "unsupported numeral")
                    numbers.append((pos, Q(numeric[0])))
                pos = numeric.end()
                continue
            if c in BRACKETS:
                stack.append(BRACKETS[c])
            if c in BRACKETS.values():
                need(stack and stack.pop() == c, "mismatched delimiters")
            pos += 1
    need(not level and not stack, "unclosed comment or delimiter")
    return "".join(chars), numbers


def parse_commands(clean):
    """Build a namespace and declaration index from flush-left commands."""
    scopes, headers, imports = [], {}, []
    cmds = list(COMMAND.finditer(clean))
    need(not re.search(r"^ +(?:(?:local|private|protected|noncomputable) +)*"
                       r"(?:theorem|lemma|abbrev|def|structure|instance|namespace|section|end|"
                       r"import|set_option|attribute|variable|open)\b", clean, re.M),
         "indented declaration or directive")
    need([m.start() for m in cmds] == [m.start() for m in re.finditer(r"^\S", clean, re.M)],
         "unsupported command layout")
    for i, m in enumerate(cmds):
        kind, label = m.groups()
        stop = cmds[i+1].start() if i+1 < len(cmds) else len(clean)
        command = clean[m.start():stop].strip()
        if kind in ("namespace", "section", "end", "open"):
            need("\n" not in command, "multiline scope directive")
        if kind in ("namespace", "section"):
            need(label or kind == "section", "anonymous namespace")
            scopes.append((kind, label))
        elif kind == "end":
            need(scopes and scopes.pop()[1] == label, "scope mismatch")
        elif kind == "import":
            need(not scopes and command == "import " + label, "nonstandard import")
            imports.append(label)
        elif kind in ("lemma", "theorem", "def", "abbrev", "structure", "instance"):
            if kind == "instance" and label is None:
                continue
            need(label and "." not in label, "invalid declaration name")
            full = ".".join([s for k, s in scopes if k == "namespace"] + [label])
            need(full not in headers, "duplicate declaration " + full)
            headers[full] = (m.start(), stop)
            if kind in ("theorem", "lemma"):
                need(":=" in command and command.rsplit(":=", 1)[1].strip() not in
                     ("", "by", "_", "?_", "by exact ?_"), "empty proof " + full)
        elif kind == "attribute":
            need(command == "attribute [local instance] logSingleton", "unreviewed attribute")
        elif kind == "set_option":
            need(re.fullmatch(r"set_option (maxHeartbeats|maxRecDepth) [1-9]\d*( in)?", command),
                 "unreviewed option")
    need(not scopes, "unclosed scopes")
    return headers, imports


def packing_layout(code, declarations, statement):
    """Check actual left factors, decision bodies and complete right quantifiers."""
    def command(label):
        key = "OAI.DimensionTen.PairLemmas." + label
        need(key in declarations, "missing " + label)
        a, b = declarations[key]
        return code[a:b].strip()

    need(command("radixZ") == "def radixZ : ℤ := 10 ^ 100" and
         command("windowZ") == "def windowZ : ℤ := 10 ^ 55", "packing parameters")
    need(command("digit").split(":=", 1)[1].strip() ==
         "let t := radixZ ^ i.val\n  ((z + t / 2) / t + windowZ) % (2 * windowZ) - windowZ",
         "signed digit convention")
    need(command("packedCheck").split(":=", 1)[1].strip() ==
         "packedForm r s = packZ elimCoeffs * packZ (digit (quotientCode r s))",
         "packed equality")
    cases = []
    for i, j in product(range(6), repeat=2):
        name = f"check{i}{j}"
        expected = (f"private theorem {name} : ∀ a b : Fin 6, packedCheck ({i}, {j}) (a, b) := by"
                    "\n  unfold packedCheck\n  decide")
        need(command(name) == expected, "incorrect packed batch " + name)
        cases.append(name)
    dispatch = command("packed_checks")
    need(dispatch.count("fin_cases i") == 1 and dispatch.count("fin_cases j") == 6 and
         re.findall(r"exact (check\d+) a b", dispatch) == cases, "incomplete batch dispatch")
    need("sub_eq_zero.mpr (packed_checks r s)" in command("form_divisible"),
         "packed result unused")
    # A matching conditional conclusion earns no credit for the missing declaration.
    for name in ("pair_from_polynomials", "pair_from_two_primes"):
        need(command(name).count(statement) == 1, "conditional conclusion drift")
    need("coordinate_minor form_divisible (root_transport ρ p q hp hq hfix hpow hmove htwo)"
         in command("pair_from_two_primes"), "conditional certificate connection")


def review(name, role, text, original):
    goal, _ = STATEMENTS[name]
    tag = "theorem " + goal.split(".")[-1] + " "
    intro, tail = original.split(tag)
    statement, ending = tail.split("\n  sorry\n")
    target = tag + statement
    base = re.sub(r"/--[^/]*-/\s*$", "", intro).rstrip()
    code, nums = scan(text)
    declarations, imports = parse_commands(code)
    options = re.findall(r"^set_option .+$", code, re.M)
    need(options == (["set_option maxHeartbeats 1200000"] if name in
                     {"EuclideanRamseyNine", "GaussianFiniteEntropy", "DimensionTenPair"}
                     else []), name + " configuration")
    need(imports == re.findall(r"^import (\S+)", original, re.M), name + " imports")
    need(text.startswith(base + "\n"), name + " upstream definitions")
    need(text.rstrip().endswith(ending.strip()), name + " namespace endings")
    need(role in {"Solution", "Lemmas"}, name + " role")
    omit = [(0, len(base))]
    if role == "Solution":
        need(goal in declarations, name + " missing target")
        start, end = declarations[goal]
        need(text.count(target) == 1 and code.startswith(target + "\n", start)
             and text.startswith(target + "\n", start), name + " signature drift")
        need(code[end:].strip() == ending.strip(), name + " unexpected commands after target")
        omit.append((start, start+len(target)))
        need(code[start+len(target):end].strip() not in ("", "_", "?_", "exact ?_"), "proof hole")
    else:
        need(goal not in declarations and tag not in text, "unexpected target in supporting source")
        need(name == "DimensionTenPair", "unreviewed supporting source")
        packing_layout(code, declarations, statement)
    values = [q for i, q in nums if not any(lo <= i < hi for lo, hi in omit)]
    return len(declarations), values


# Each map counts every numerical occurrence added to the upstream prefix and
# header. The digest also fixes the signs, denominators, powers and positions.
REVIEWED = {
    "DimensionTenPair_Lemmas.lean": (
        "9384d0751164b5991cdd16d38fc475a2d1f016698c4dc4e887deeafc9f6504a8",
        {0: 196, 1: 65, 2: 34, 3: 26, 4: 48, 5: 25, 6: 61, 7: 9, 8: 11,
         9: 9, 10: 131, 11: 9, 12: 4, 13: 4, 15: 4, 19: 18, 20: 34, 21: 1,
         25: 1, 35: 7, 36: 2, 45: 3, 55: 1, 83: 1, 92: 1, 100: 1, 1250: 1,
         1296: 1, 2500: 1, 1200000: 1, 225000000: 2}),
    "EuclideanRamseyNine_Solution.lean": (
        "4cd70066d53513303e033ff995d6c4b3a06132332a07ec96416c63704363bc54",
        {0: 98, 1: 61, 2: 82, 3: 10, 4: 6, 5: 4, 6: 12, 7: 58, 9: 1, 32: 28, 1200000: 1}),
    "FiniteCongruenceGraph_Solution.lean": (
        "6283d6632cc49efcdf57da3e23c5c0c8807042f7f0f42bb46e195a491cb893e9",
        {0: 8, 1: 5}),
    "GaussianFiniteEntropy_Solution.lean": (
        "eca5a7a25e71513e738c4f1dd15d59deedf26358cec8cb5005ae3ce340d5e4ce",
        {0: 196,
         1: 104,
         2: 137,
         3: 33,
         4: 15,
         8: 1,
         294: 1,
         353: 2,
         368: 4,
         651: 2,
         694: 1,
         1000: 8,
         5198: 7,
         6932: 2,
         10000: 12,
         15594: 2,
         80000: 1,
         1200000: 1}),
}


def audit_sources(originals):
    files = sorted(p for p in ROOT.rglob("*.lean") if "refs" not in p.relative_to(ROOT).parts)
    need(files and {str(p.relative_to(ROOT)) for p in files} == set(REVIEWED),
         "missing or unreviewed source in inventory")
    delivered = set()
    for path in files:
        need(not path.is_symlink(), "unexpected source symlink")
        name, role = path.stem.rsplit("_", 1)
        need(name in originals, "unknown target")
        data = path.read_bytes()
        text = data.decode("utf-8")
        count, values = review(name, role, text, originals[name])
        expected, inventory = REVIEWED[path.name]
        if name == "DimensionTenPair":
            # The large absolute values are recorded in their original order.
            # The signed arrays themselves are checked in arithmetic_certificate.
            large = [str(q) for q in values if q > 225000000]
            need(len(large) == 197 and digest(",".join(large).encode("ascii")) ==
                 "d3f6643e1ce9a373fc13356ad705ff71bfaebad8325af0b5c9896bc179596487",
                 "large coefficient inventory")
        found = {}
        for value in values:
            if value <= 225000000 or name != "DimensionTenPair":
                found[value] = found.get(value, 0) + 1
        need(found == inventory, name + " numeral inventory")
        need(digest(data) == expected, name + " changes require source review")
        if role == "Solution":
            delivered.add(name)
        print(f"{path.name} uncompiled_source | declarations {count} | added numerals {len(values)}")
    return delivered


def negative_controls(graph, original):
    # Exercise the structural checks before considering the file fingerprint.
    examples = [
        graph.replace("theorem graph_criterion", "-- theorem graph_criterion"),
        graph.replace("theorem graph_criterion", "private theorem graph_criterion"),
        graph.replace("↔ HasGraphWitness Lat := by", "→ HasGraphWitness Lat := by"),
        graph.replace("def Representable", "def Nonrepresentable"),
        graph.replace("import Mathlib.Data.Fintype.Defs", "import Mathlib"),
        graph.replace("end OAI", "end AnotherNamespace"),
        graph + "/- outer /- inner -/\n",
        graph + "([)]\n",
        graph + "\u202e\n",
    ]
    for token in ("sorry", "admit", "axiom", "unsafe", "native_decide", "sorryAx", "run_tac"):
        examples.append(graph.replace("  constructor", "  " + token, 1))
    for bad in examples:
        need(bad != graph, "ineffective mutation")
        try:
            review("FiniteCongruenceGraph", "Solution", bad, original)
        except AuditError:
            continue
        raise AuditError("structural mutation accepted")
    clean, numbers = scan("/- /- 99 -/ -/ x.1.2 7 -- ]\n")
    need(clean.strip() == "x.1.2 7" and [q for _, q in numbers] == [7], "token boundaries")
    return len(examples)


def packing_controls(original):
    text = (ROOT / "DimensionTenPair_Lemmas.lean").read_text(encoding="utf-8")
    changes = [
        ("10 ^ 100", "10 ^ 99"),
        ("t / 2", "t / 3"),
        ("packedCheck (2, 5)", "packedCheck (2, 4)"),
        ("exact check51 a b", "exact check50 a b"),
        ("coordinate_minor form_divisible", "coordinate_minor extra_hypothesis"),
        ("PPT Φ₁ ∧ PPT Φ₂", "PPT Φ₁ ∧ PPT Φ₁"),
    ]
    for old, new in changes:
        mutated = text.replace(old, new, 1)
        need(mutated != text, "ineffective packing mutation")
        try:
            review("DimensionTenPair", "Lemmas", mutated, original)
        except AuditError:
            continue
        raise AuditError("packing mutation accepted")
    return len(changes)


def main():
    need(sys.argv[1:] in ([], ["--require-all"]), "unexpected arguments")
    check_program()
    originals = upstream()
    print("Upstream 4/4 | Lean 4.34.1 | Mathlib", PIN, "| autoImplicit false")
    targets = audit_sources(originals)
    algebras, trials = graph_checks()
    need((algebras, trials) == (407, 3111), "finite test coverage")
    circle_checks()
    entropy_checks()
    address_checks()
    laws, steps = fuel_checks()
    need((laws, steps) == (39, 226), "finite-fuel coverage")
    print(f"Exact finite-fuel tests | {laws} laws | {steps} live fibers")
    proof_constants()
    choi_checks()
    matrix_checks(originals["DimensionTenPair"])
    print("Exact checks passed | 407 algebras | 3111 seed cases | circle | entropy | matrix ranks")
    print("Fixed maps | 3600 coefficients each | 36 ordered operators | Choi diagonal 10077696")
    tests = negative_controls((ROOT / "FiniteCongruenceGraph_Solution.lean").read_text(),
                              originals["FiniteCongruenceGraph"])
    tests += packing_controls(originals["DimensionTenPair"])
    print(f"Rejected {tests} structural mutations before fingerprint checking")
    missing = sorted(set(originals) - targets)
    print(f"Static source checks passed | exact target headers {len(targets)}/4 | uncompiled_source")
    if missing:
        print("Missing targets |", ", ".join(missing))
    need(not sys.argv[1:] or not missing, "incomplete four-target submission")


if __name__ == "__main__":
    try:
        main()
    except (AuditError, OSError, UnicodeError, ValueError, TypeError, IndexError, KeyError, SyntaxError) as e:
        print("FAIL", type(e).__name__, str(e) if isinstance(e, AuditError) else "input error")
        sys.exit(1)
