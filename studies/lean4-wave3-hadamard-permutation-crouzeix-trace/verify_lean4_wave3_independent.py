#!/usr/bin/env python3
"""Independent source and exact finite checks. Does not elaborate Lean."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
from math import factorial, isqrt, prod
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
UPSTREAM = ROOT / "refs" / "openai_math" / "lean" / "ComparatorChallenges"
HAD = "HadamardCubeFiber"
PERM = "PartialPermutation"
HIL = "HilbertCrouzeix"
TRACE = "TraceIdealTransportSupport"
DIRECT = "DirectCrouzeix"
UNITS = {HAD: (HAD,), PERM: (PERM,), HIL: (HIL, DIRECT), TRACE: (TRACE,)}
NAMES = {HAD: "HadamardSix", PERM: PERM, HIL: HIL, TRACE: "TraceConeClassification",
         DIRECT: DIRECT}
# Each stored signature includes its declaration keyword and namespace.
GOALS = {
    HAD: ("rowRatio_cubeFiber_sum_zero",),
    PERM: ("complementaryCosets_finite",),
    HIL: ("numericalClosure_geometry", "exists_finite_compression",
          "rational_denominator_isUnit", "zeroConclusion"),
    DIRECT: ("uniform_sharpness",),
    TRACE: (
        "closed_ideal_weight_exists",
        "ExtendedTrace.zero_mem_finiteSquareSet",
        "ExtendedTrace.star_mem_finiteSquareSet",
        "ExtendedTrace.smul_mem_finiteSquareSet",
        "ExtendedTrace.add_mem_finiteSquareSet",
        "ExtendedTrace.mul_mem_finiteSquareSet_left",
        "ExtendedTrace.isClosed_finiteIdeal",
        "ExtendedTrace.mul_mem_finiteIdeal_left",
        "ExtendedTrace.mul_mem_finiteIdeal_right",
        "ExtendedTrace.lowerSemicontinuous_supportWeight",
        "ClosedIdeal.weight_idempotent", "ClosedIdeal.finiteIdeal_weight",
        "ClosedIdeal.le_iff_add_weight", "ExtendedTrace.idempotent_eq_weight",
        "closedIdealEquivOfAdditive_weight",
        "TraceConeEquiv.idealOrderIso_finIdeal", "TraceConeEquiv.idealOrderIso_zeroIdeal",
    ),
}

# Baselines taken exclusively from the five ComparatorChallenges sources.
RAW = {'DirectCrouzeix': '6aff79e03dee428cf5a677dba39da0fe14fe3d9a989a7e6d4bc0f3bf2a148d22',
 'HadamardCubeFiber': '9f412781be8b38c88a6efb3a4528d4c990071a233cd931612d4710213d6366a1',
 'HilbertCrouzeix': '23841ffc513082acb9bb26c50733c4efa852c41f94ec018d8271c0a74feae099',
 'PartialPermutation': 'b4a79c0885d12cac3b96953267880e30366e7a0d99b29aadd05e45b00805431f',
 'TraceIdealTransportSupport': 'd6c228b57bb7df92e03b09d12d23e0d3d9dda330a165e986fecfc2aabd4a2b05'}
INTERFACES = {'DirectCrouzeix': (['UniversalBound', 'numericalRange', 'polynomialValue', 'rangeMaximum',
                     'tensorEvaluation'],
                    '8ecf2e0c5b14cfda8fe0d0741146e9b41bc0097865f3e7e338f1d892b9391743'),
 'HadamardCubeFiber': (['Index', 'IsComplexHadamard', 'Matrix6', 'Unimodular', 'cubeFiber', 'entrywiseSquare',
                        'rowRatio'],
                       'e22462c09a2fd00a4c908baafc62e2c2aeca498ce89e76acaf22fe18ee421047'),
 'HilbertCrouzeix': (['Amplification', 'Coeff', 'CoeffSpace', 'IsCauchyContour', 'RationalMatrix',
                      'ZeroConclusion', 'chosenContour', 'completedIsometry', 'compression', 'contourIndex',
                      'contourIntegral', 'dunfordIntegral', 'holomorphicCalculus', 'holomorphicEval',
                      'matrixPolynomial', 'matrixUnit', 'normSup', 'numericalClosure', 'numericalRange',
                      'poleFreeSet', 'polynomialEval', 'rationalCalculus', 'rationalEval', 'rationalFunction',
                      'tensorInclusion', 'tensorOp'],
                     'b023ac6bd9d9ab79d6ed399243b9945d92ac6e70017feadeccbab6a7d61dd147'),
 'PartialPermutation': (['ComplementaryCosetsFiniteStatement', 'IrreducibleIndex', 'IsUnitary',
                         'LeftCosetCap', 'blockSubgroup', 'complexFourier', 'componentSimple',
                         'components_finite', 'hsNormSq', 'inverseDegreeSum', 'irreducibleDegree',
                         'irreducibleIndex_fintype', 'irreducibleSpace', 'mass', 'regularRep',
                         'symmetricDegreeConstant', 'symmetricInverseDegreeSum'],
                        '3a93bc67e9ae9cd2db244ab6fe82fbc8e19e79b8bcfe38fd263e7cb6152829e6'),
 'TraceIdealTransportSupport': (['CanonicalConvergence', 'ClosedIdeal', 'ClosedIdeal.instance_PartialOrder',
                                 'ClosedIdeal.weight', 'ExtendedTrace', 'ExtendedTrace.add',
                                 'ExtendedTrace.finIdeal', 'ExtendedTrace.finiteIdeal',
                                 'ExtendedTrace.finiteSquareAlgebra', 'ExtendedTrace.finiteSquareSet',
                                 'ExtendedTrace.scale', 'ExtendedTrace.supportWeight', 'ExtendedTrace.zero',
                                 'ExtendedTrace.zeroIdeal', 'IdempotentTrace', 'Positive', 'Positive.add',
                                 'Positive.cut', 'Positive.mulStar', 'Positive.scale', 'Positive.starMul',
                                 'Positive.zero', 'PreservesCanonicalConvergence', 'TraceConeEquiv',
                                 'TraceConeEquiv.idealOrderIso', 'closedIdealEquivIdempotent',
                                 'closedIdealEquivOfAdditive', 'closedIdealOrderEquivOfAdditive',
                                 'idempotentTraceEquiv', 'instance_CoeFun'],
                                'e3e106c3eeef3e1e7aa54ba978775679953c5db9fa4cd324c6900c3989e0ad0e')}
# Audited full proof file digests protect tactics, layout and helper declarations.
FILES = {'HadamardCubeFiber': '1e362c201773c82c67f9a96602cf5412d8b8c8fd795e27ab074ee687bb88cc94',
 'HilbertCrouzeix': 'd0aae8983d7048753a16b9bd82a2e6e669cf104509c69794e7195727d84cda2b',
 'PartialPermutation': '71eafa4b936c78e81e49c8958ddd3a5d3522c19f2f4b74ea4ba4efea4449799d',
 'TraceIdealTransportSupport': 'f2623db9014395bad9a97599d2fa0d16a897f3e944328d5f7692f755c92861f2'}


class Failure(ValueError):
    pass


def check(ok, why):
    if not ok:
        raise Failure(why)


def digest(data):
    return sha256(data).hexdigest()


def seal(record):
    return digest(json.dumps(record, sort_keys=True, ensure_ascii=False,
                             separators=(",", ":")).encode())


def code_only(source):
    """Preserve columns and line breaks. The audited subset has no string syntax."""
    result = list(source)
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            result[i:i+2] = "  "
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            result[i:i+2] = "  "
            i += 2
        elif not depth and source.startswith("--", i):
            j = source.find("\n", i)
            if j < 0:
                j = len(source)
            result[i:j] = " " * (j - i)
            i = j
        else:
            if depth and source[i] != "\n":
                result[i] = " "
            i += 1
    check(depth == 0, "unclosed comment")
    code = "".join(result)
    check(not any(ch in code for ch in '"«»'), "unexpected literal or escaped name")
    return code


PAIR = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
TOKEN = re.compile(r"[\w']+|:=|=>|<;>|↔|→|⊆|::|\S")
DENY = set("""sorry sorryAx sorryAx' admit axiom axioms constant constants opaque
unsafe partial native_decide native_decide_eq_true run_tac run_cmd elab macro
syntax implemented_by extern externName
complete_crouzeix""".split())
DECL = re.compile(
    r"^(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|private|protected|local)\s+)*"
    r"(theorem|lemma|abbrev|def|instance|structure|class|inductive)\s+([\w'.]+|:|[({])"
)
START = re.compile(r"(?m)^(?=\S)")


def commands(source, reference=False):
    clean = code_only(source)
    if not reference:
        check("uncompiled_source" in source, "missing status")
        check(not re.search(r"[\u2013\u2014]|/ho" + r"me/", source), "nonportable text")
        bad = set(TOKEN.findall(clean)) & DENY
        check(not bad, "forbidden token " + str(sorted(bad)))
        check(not re.search(r"(?m)^\s*#|^\s*set_option\s+(?!maxHeartbeats|maxRecDepth|autoImplicit false)", clean),
              "unexpected directive")
    chunks = [s.strip() for s in START.split(clean) if s.strip()]
    check(chunks[:1] == ["import Mathlib"] and
          TOKEN.findall(clean).count("import") == 1, "import must be Mathlib only")
    for s in chunks:
        toks = TOKEN.findall(s)
        ends = []
        for t in toks:
            if t in PAIR:
                ends.append(PAIR[t])
            elif t in PAIR.values():
                check(ends and ends.pop() == t, "delimiter mismatch " + s[:60])
        check(not ends, "unclosed delimiter " + s[:60])
        yield s, toks


def declarations(source, reference=False):
    """Track namespace and effective section declarations at each public interface."""
    scope = []
    binders = []
    pending = []
    found = {}
    for s, ts in commands(source, reference):
        if ts[:2] == ["noncomputable", "section"]:
            ts = ts[1:]
        if ts[0] in {"namespace", "section"}:
            scope.append((ts[0], "".join(ts[1:]), len(binders)))
        elif ts[0] == "end":
            check(scope, "extra end")
            _, name, n = scope.pop()
            check(name == "".join(ts[1:]), "end mismatch for " + name)
            del binders[n:]
        elif ts[0] in {"variable", "universe", "omit", "include"}:
            if ts[-1] == "in":
                pending.append(ts)
            else:
                binders.append(ts)
        elif m := DECL.match(s):
            kind, leaf = m.groups()
            if leaf in {"(", "{"}:
                leaf = "anon_" + seal(ts)
            if leaf == ":":
                leaf = "instance_" + ts[ts.index(":") + 1]
            name = ".".join([v for k, v, _ in scope if k == "namespace"] + [leaf])
            check(name not in found, "duplicate declaration " + name)
            ctx = binders + pending
            pending = []
            found[name] = (kind, ts, ctx)
        else:
            check(ts[0] in {"import", "open", "attribute", "set_option", "@", "notation"},
                  "unknown command " + s[:80])
    check(not scope and not pending, "unterminated section or modifiers")
    return found


def contract(unit, found, definitions, reference=False):
    """Use the proof delimiter, not a named argument or the letI assignment."""
    prefix = "OAI." + NAMES[unit] + "."
    table = {}
    for name in (*GOALS[unit], *definitions):
        full = prefix + name
        check(full in found, "missing " + full)
        kind, toks, ctx = found[full]
        if name in GOALS[unit]:
            check(kind in {"lemma", "theorem"} and toks[:2] == [kind, name.split(".")[-1]],
                  "declaration changed " + full)
            j = next((i for i in range(len(toks)) if toks[i:i+2] == [":=", "by"]), None)
            check(j is not None, "missing proof delimiter " + full)
            proof = toks[j+2:]
            check(proof and (not reference or proof == ["sorry"]), "empty or unexpected proof")
            check(name.split(".")[-1] not in proof, "self reference " + full)
            toks = toks[:j]
        table[full] = (toks, ctx)
    return table


def reference_data(unit, raw):
    found = declarations(raw.decode(), True)
    prefix = "OAI." + NAMES[unit] + "."
    definitions = sorted(k[len(prefix):] for k, v in found.items() if
                         v[0] not in {"lemma", "theorem"} and k.startswith(prefix))
    table = contract(unit, found, definitions, True)
    return definitions, table


OPEN = {
    HAD: ("open scoped BigOperators Matrix",),
    PERM: ("open scoped Classical BigOperators ComplexConjugate MonoidAlgebra",),
    HIL: ("open Complex Set",
          "open scoped TensorProduct Matrix.Norms.L2Operator Classical ComplexConjugate",
          "open scoped Matrix Matrix.Norms.L2Operator Kronecker"),
    TRACE: ("open Filter Topology Classical", "open scoped NNReal ENNReal",
            "open Unitization CStarAlgebra"),
}


def verify_module(unit, text, compare_tree=False):
    found = declarations(text)
    lines = set(code_only(text).splitlines())
    for opening in OPEN[unit]:
        check(opening in lines, "missing scope " + opening)
    for key in UNITS[unit]:
        names, signature = INTERFACES[key]
        actual = contract(key, found, names)
        check(seal(actual) == signature, "interface drift in " + key)
        if compare_tree:
            raw = (UPSTREAM / (key + ".lean")).read_bytes()
            check(digest(raw) == RAW[key], "reference revision changed in " + key)
            expected_names, expected = reference_data(key, raw)
            check(names == expected_names and actual == expected, "mismatch in " + key)
    return len(found)


def rejects(attempt, label):
    try:
        attempt()
    except Failure:
        return
    raise Failure("mutation survived " + label)


def mutate(texts):
    # These changes are checked without consulting whole-file digests.
    cases = [
        (HAD, "import Mathlib", "import Mathlib\nimport ComparatorChallenges.HadamardCubeFiber"),
        (HAD, "namespace HadamardSix", "namespace HadamardSixExtra"),
        (HAD, "open scoped BigOperators Matrix", "open scoped Matrix"),
        (HAD, "Fin 6", "Fin 5"),
        (HAD, "(a b : ℂ) (hne : a ≠ b)", "(a b : ℂ) (hne : a = b)"),
        (HAD, "lemma rowRatio_cubeFiber_sum_zero", "private lemma rowRatio_cubeFiber_sum_zero"),
        (HAD, "lemma rowRatio_cubeFiber_sum_zero", "lemma substituted"),
        (HAD, "lemma rowRatio_cubeFiber_sum_zero", "variable (h : False)\ninclude h\nlemma rowRatio_cubeFiber_sum_zero"),
        (HAD, "exact filter_two_moments", "exact rowRatio_cubeFiber_sum_zero"),
        (HAD, "import Mathlib", "import Mathlib\n/- /- hidden -/"),
        (HAD, "unit_mul_star {z : ℂ}", "unit_mul_star {z : ℂ)"),
        (HAD, "import Mathlib", "import Mathlib\naxiom bogus : False"),
        (HAD, "import Mathlib", "import Mathlib\n/- outer /- inner -/ -/ theorem fake : False := by sorry"),
        (HAD, "exact filter_two_moments", "admit"),
        (HAD, "exact filter_two_moments", "exact Lean.sorryAx"),
        (HAD, "exact filter_two_moments", "native_decide"),
        (PERM, "(V : Type)", "(V : Type*)"),
        (PERM, "by classical exact ∀ g, ∑ h : H, f (g * h)", "by classical exact ∀ g, ∑ h : H, f (h * g)"),
        (PERM, "theorem complementaryCosets_finite :", "theorem complementaryCosets_finite (extra : False) :"),
        (HIL, "open scoped Matrix Matrix.Norms.L2Operator Kronecker", "open scoped Matrix Kronecker"),
        (HIL, "omit [CompleteSpace H] in\ntheorem exists_finite_compression", "theorem exists_finite_compression"),
        (HIL, "theorem rational_denominator_isUnit [Nontrivial H]", "theorem rational_denominator_isUnit [Subsingleton H]"),
        (HIL, "theorem uniform_sharpness", "theorem complete_crouzeix : True := by trivial\ntheorem uniform_sharpness"),
        (HIL, "(hc : UniversalBound c) : 2 ≤ c", "(hc : UniversalBound c) : 1 ≤ c"),
        (TRACE, "open Unitization CStarAlgebra", "open CStarAlgebra"),
        (TRACE, "universe u v", "universe v u"),
        (TRACE, "theorem idealOrderIso_zeroIdeal", "theorem idealOrderIso_zeroIdeal (extra : True)"),
        (TRACE, "τ.zeroIdeal = (F.toEquiv τ).zeroIdeal", "τ.zeroIdeal = (F.toEquiv τ).finIdeal"),
    ]
    for unit, before, after in cases:
        original = texts[unit]
        pos = original.find(before) if unit == PERM else original.rfind(before)
        check(pos >= 0, "stale mutation " + before)
        changed = original[:pos] + after + original[pos+len(before):]
        rejects(lambda: verify_module(unit, changed), before)
    return len(cases)


def sources():
    live = UPSTREAM.is_dir()
    texts = {}
    declarations_count = 0
    for unit in UNITS:
        raw = (ROOT / (unit + "Proof.lean")).read_bytes()
        texts[unit] = raw.decode()
        declarations_count += verify_module(unit, texts[unit], live)
        check(digest(raw) == FILES[unit], "unaudited proof change in " + unit)
    controls = mutate(texts)
    print("Upstream files", "5 matched" if live else "absent, using pinned interfaces")
    print("Checked", declarations_count, "declarations,", sum(map(len, GOALS.values())),
          "targets,", sum(len(d[0]) for d in INTERFACES.values()), "definitions and instances")
    print("Forbidden tokens 0, rejected structural mutations", controls)


# A sixth root q obeys q^2 = q - 1. Coordinates below are in the basis (1,q).
ROOTS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def power_sum(exponents, power=1):
    return tuple(sum(ROOTS[(power * j) % 6][i] for j in exponents) for i in range(2))


def gram_ok(matrix, power):
    for cols in (matrix, tuple(zip(*matrix))):
        for i, r in enumerate(cols):
            for j, s in enumerate(cols):
                z = tuple(x-y for x, y in zip(r, s))
                if power_sum(z, power) != (6 * int(i == j), 0):
                    return False
    return True


def moments():
    total = valid = 0
    sizes = set()
    zero = (0, 0)
    for xs in combinations_with_replacement(range(6), 6):
        total += 1
        m2, conj = power_sum(xs, 2), power_sum(xs, -1)
        has_moments = m2 == conj == zero
        valid += int(has_moments)
        for a in (-1, 1):
            b = -a
            selected = tuple(x for x in xs if (-1)**x == a)
            filtered = power_sum(selected, -1)
            for j in range(2):
                check((a-b)*filtered[j] == m2[j]-b*conj[j], "moment subtraction")
            if has_moments:
                check(power_sum(selected) == zero, "nonzero fibre sum")
                sizes.add(len(selected))
    check((total, valid, sizes) == (462, 3, {0, 3, 6}), "moment coverage")
    rows = ("000000", "001122", "010221", "012012", "022101", "021210")
    cube = tuple(tuple(2*int(c) for c in r) for r in rows)
    check(gram_ok(cube, 1) and gram_ok(cube, 2), "cubic matrix")
    flipped = ((3,) + cube[0][1:],) + cube[1:]
    fourier = tuple(tuple(i*j for j in range(6)) for i in range(6))
    for h, power, i, j, a, ans in ((flipped, 1, 0, 1, -1, (-1, 0)),
                                   (fourier, 2, 3, 0, 1, (3, 0))):
        check(not gram_ok(h, power) and gram_ok(h, 3-power), "deleted Gram condition")
        z = tuple(x-y for x, y in zip(h[i], h[j]))
        check(power_sum(tuple(x for x in z if (-1)**x == a)) == ans, "Gram counterexample")
    print("Hadamard 462 histograms, 3 admissible, both Gram deletions refuted")


def partitions(n, bound):
    if not n:
        yield ()
    for k in range(1, min(n, bound)+1):
        for tail in partitions(n-k, k):
            yield (k,) + tail


@lru_cache(None)
def degree(shape):
    # Remove the cell with the largest label from a standard tableau.
    if not shape:
        return 1
    return sum(degree(shape[:i] + ((x-1,) if x > 1 else ()) + shape[i+1:])
               for i, x in enumerate(shape) if i+1 == len(shape) or x > shape[i+1])


def tableau_checks():
    counts = [1]
    total = 0
    reciprocal = {}
    for n in range(1, 19):
        histogram = Counter()
        degrees = []
        for shape in partitions(n, n):
            d = degree(shape)
            layers = Counter(i+j for i, x in enumerate(shape) for j in range(x))
            k = n - max(len(shape), shape[0])
            histogram[k] += 1
            low = prod(factorial(m) for m in layers.values())
            check(d >= low and low**2 >= 2**k and d >= 2**(k//8), "tableau lower bounds")
            hook = prod(x-j + sum(y > j for y in shape[i+1:])
                        for i, x in enumerate(shape) for j in range(x))
            check(hook*d == factorial(n), "corner recursion versus hook product")
            degrees.append(d)
        check(sum(d*d for d in degrees) == factorial(n), "regular dimension")
        check(all(c <= 2*counts[k] for k, c in histogram.items()), "deficit count")
        z = sum(Q(1, d*d) for d in degrees)
        bound = 2 * sum(Q(c, 2**k) for k, c in enumerate(counts))
        check(z <= bound <= 2*prod(Q(2**j, 2**j-1) for j in range(1, n+1)),
              "finite reciprocal majorant")
        reciprocal[n] = z
        counts.append(len(degrees))
        total += len(degrees)
    check(reciprocal[1] == 1 and reciprocal[2] == 2 and reciprocal[3] == Q(9, 4),
          "degree sum multiplicities")
    print("Permutation tableaux", total, "partitions through 18, exponent 2")
    return reciprocal


def compose(g, h):
    return tuple(g[j] for j in h)


def sign(g):
    return (-1)**sum(x > y for i, x in enumerate(g) for y in g[i+1:])


def plane_energy(group, mass):
    # The permutation module splits orthogonally into constants and sum zero.
    n = len(group[0])
    mean = Q(sum(mass), n)
    return sum((sum(w for g, w in zip(group, mass) if g[j] == i)-mean)**2
               for i, j in product(range(n), repeat=2))


def cap(group, weights, block):
    h = [g for g in group if all(g[j] == j for j in range(len(g)) if j not in block)]
    mass = dict(zip(group, weights))
    return (len(group)//len(h))*max(sum(mass[compose(g, x)] for x in h) for g in group)


def operator_bound(group, weights, energy):
    # For S3 take orthogonal basis e0-e1 and e0+e1-2e2. Check the
    # positive-semidefinite difference of Gram matrices by all minors.
    def image(v):
        return tuple(sum(a*v[g.index(i)] for g, a in zip(group, weights)) for i in range(3))
    u, v = image((1, -1, 0)), image((1, 1, -2))
    a, b = 2*energy-sum(t*t for t in u), 6*energy-sum(t*t for t in v)
    c = sum(x*y for x, y in zip(u, v))
    check(a >= 0 and b >= 0 and a*b >= c*c, "operator exceeds Hilbert-Schmidt")
    return energy > 0 and a*b == c*c


def fourier_checks(z):
    group = tuple(permutations(range(3)))
    covers = [((0, 1, 2),), ((0,), (1,), (2,))]
    covers += [((i,), tuple(j for j in range(3) if j != i)) for i in range(3)]
    total = 0
    tight = 0
    for nums in product(range(3), repeat=6):
        w = tuple(Q(t, max(1, sum(nums))) for t in nums)
        energies = (sum(w)**2, sum(sign(g)*a for g, a in zip(group, w))**2,
                    plane_energy(group, w))
        check(energies[0]+energies[1]+2*energies[2] == 6*sum(x*x for x in w), "Plancherel")
        tight += int(operator_bound(group, w, energies[2]))
        for blocks in covers:
            b = len(blocks)
            bound = max(cap(group, w, block) for block in blocks)
            constant = sum(z[len(block)] for block in blocks)
            for energy, d in zip(energies, (1, 1, 2)):
                # Clear the positive b-th root before comparing, with u=2.
                check((d * energy)**b <= (bound * constant)**b * d**4, "coset transfer")
                total += 1
    check(0 < tight < 728, "operator inequality coverage")
    # In S4 the S3 cutoff sqrt(3) retains just trivial and sign. Track left
    # cosets explicitly, and compare the kernel with projection on the right.
    group = tuple(permutations(range(4)))
    h = tuple(g for g in group if g[3] == 3)
    kernel = {x: Q(1+sign(x), len(h)) for x in h}
    def project(f, wrong=False):
        return {g: sum(kernel[x]*f[compose(x, g) if wrong else compose(g, x)] for x in h)
                for g in group}
    def transform(f):
        return [[sum(f[g] for g in group if g[j] == i) for j in range(4)] for i in range(4)]
    p = transform({g: kernel.get(g, 0) for g in group})
    mismatch = 0
    for a in group:
        f = {g: Q(int(g == a)*2 + int(g == group[0]), 3) for g in group}
        q = project(f)
        mismatch += int(q != project(f, True))
        check(project(q) == q and sum(t*t for t in q.values()) ==
              sum(f[g]*q[g] for g in group), "projection energy")
        t, tq = transform(f), transform(q)
        check(all(tq[i][j] == sum(t[i][k]*p[k][j] for k in range(4))
                  for i, j in product(range(4), repeat=2)), "right projection")
        b = cap(group, f.values(), (0, 1, 2))
        check(3*plane_energy(group, tuple(q.values())) <= 24*sum(x*x for x in q.values())
              <= 2*b, "projected Bessel or coset bound")
    check(mismatch > 0, "left and right controls indistinguishable")
    print("Coset inequalities", total, "tight plane tests", tight,
          "S4 projection tests 24, sidedness failures", mismatch)

def times(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c)


def conjugate(x):
    return (x[0], -x[1])


def squared(x):
    return x[0]**2 + x[1]**2


def geometry():
    # Exact unit phases, including the zero case, with a sign chosen for
    # nonnegative real overlap. Cross terms use first-slot conjugate linearity.
    scalars = tuple(product(range(-2, 3), repeat=2))
    phases = wrong = 0
    for p, r in product(scalars, repeat=2):
        w = (p[0]-r[0], p[1]+r[1])
        length = isqrt(squared(w))
        if length**2 != squared(w):
            continue
        phase = tuple(Q(x, length) for x in conjugate(w)) if length else (1, 0)
        for overlap in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            c = phase if times(phase, overlap)[0] >= 0 else tuple(-x for x in phase)
            check(squared(c) == 1 and times(c, w)[1] == 0, "rotation")
            check(times(c, p)[1] + times(conjugate(c), r)[1] == 0, "mixed term")
            wrong += int(times(c, p)[1] + times(c, r)[1] != 0)
            a = times(c, overlap)[0]
            for j in range(5):
                s, t = Q(4-j, 4), Q(j, 4)
                check(s*s + 2*s*t*a + t*t >= Q(1, 2), "segment vanished")
            phases += 1
    check(phases and wrong, "missing conjugation control")
    maxima = [0, 0]
    for x, y in product(scalars, repeat=2):
        norm = squared(x) + squared(y)
        if not norm:
            continue
        # The two squared Rayleigh quotients for 2 E12, with normalization
        # cleared. The second measures the action on a unit vector.
        value = Q(4*squared(times(conjugate(x), y)), norm**2)
        action = Q(4*squared(y), norm)
        maxima = [max(maxima[0], value), max(maxima[1], action)]
    check(maxima == [1, 4], "sharpness witness")
    check(Q(19, 10)**2 * maxima[0] < maxima[1], "suboptimal constant accepted")
    # For N=2 E12 the evaluation of any quadratic reduces to a I + b N.
    for a, b in product(range(-3, 4), repeat=2):
        p = (a, 2*b, 0, a)
        check((p[0]*p[3]-p[1]*p[2] != 0) == (a != 0), "spectral mapping")
        if a:
            inverse = (Q(1, a), Q(-2*b, a*a), 0, Q(1, a))
            check(matmul(p, inverse) == matmul(inverse, p) == (1, 0, 0, 1),
                  "two-sided inverse")
    print("Hilbert phase cases", phases, "wrong conjugations detected", wrong,
          "sharpness squared maxima 1 and 4")


def compression():
    # Non-invariant spans of shift chains. Evaluate the compressed sum in
    # coordinates, then embed into the ambient array and compare directly.
    cases = lost = 0
    for d, m, q in product(range(5), range(4), range(4)):
        coeff = [[[((k+2)*(r+1)+j+1)*(-1)**(j+k) for j in range(m)]
                  for r in range(m)] for k in range(d+1)]
        v = [[(i+1)*(j+2) for j in range(m)] for i in range(q)]
        def apply(height):
            out = [0]*(q*(d+2)*m)
            for i in range(q):
                vector = [1] + [0]*(height-1)
                for block in coeff:
                    for r, row in enumerate(block):
                        bv = sum(x*y for x, y in zip(row, v[i]))
                        for step, x in enumerate(vector):
                            out[(i*(d+2)+step)*m+r] += x*bv
                    vector = [0] + vector[:-1]
            return out
        expected = [sum(coeff[k][r][j]*v[i][j] for j in range(m)) if k <= d else 0
                    for i in range(q) for k in range(d+2) for r in range(m)]
        check(apply(d+1) == expected == apply(d+2), "compression mismatch")
        if d and m and q:
            lost += int(apply(d) != expected)
        cases += 1
    check(cases == 80 and lost == 36, "last iterate was not detected")
    print("Compression cases", cases, "shortened spans rejected", lost)


def matmul(a, b):
    return tuple(a[2*i]*b[j] + a[2*i+1]*b[j+2] for i, j in product(range(2), repeat=2))


def gram(x):
    return matmul((x[0], x[2], x[1], x[3]), x)


def positive(x):
    a, b, c, d = x
    return b == c and min(a, d, a*d-b*c) >= 0


def squares():
    matrices = tuple(product((-1, 0, 1), repeat=4))
    evaluated = noncommuting = 0
    for x, y in product(matrices, repeat=2):
        p, q = gram(x), gram(y)
        plus = gram(tuple(a+b for a, b in zip(x, y)))
        minus = gram(tuple(a-b for a, b in zip(x, y)))
        check(all(a+b == 2*(c+d) for a, b, c, d in zip(plus, minus, p, q)) and
              positive(minus), "sum of squares order")
        discr = (p[0]-p[3])**2 + 4*p[1]**2
        root = isqrt(discr)
        if root**2 != discr:
            continue
        norm2 = Q(p[0]+p[3]+root, 2)
        xy = gram(matmul(x, y))
        check(positive(tuple(norm2*a-b for a, b in zip(q, xy))), "left multiplication")
        evaluated += 1
        noncommuting += int(matmul(x, y) != matmul(y, x))
    check(noncommuting > 0, "only scalar examples")
    # Unitization sandwich identity with a self-adjoint contraction.
    for x, r in product(matrices, (0, Q(1, 3), 1)):
        e = (1, 0, 0, r)
        f = (0, 0, 0, 1-r)
        b = tuple(a+c for a, c in zip(gram(x), (1, 0, 0, 1)))
        diff = tuple(t-u for t, u in zip(b, matmul(e, b)))
        sandwich = matmul(matmul(f, b), f)
        check(tuple(t-u for t, u in zip(diff, matmul(diff, e))) == sandwich,
              "sandwich expansion")
        check(positive(tuple(t-u for t, u in zip(sandwich, gram(matmul(x, f))))),
              "residual comparison")
    print("Trace matrix pairs 6561, exact norm comparisons", evaluated,
          "noncommuting", noncommuting)


# None is the absorbing infinite value for addition. In a product, zero wins.
def plus(a, b):
    return None if a is None or b is None else a+b


def scale(a, b):
    if a == 0 or b == 0:
        return 0
    return None if a is None or b is None else a*b


def trace_value(tau, a):
    value = 0
    for x, y in zip(tau, a):
        value = plus(value, scale(x, y))
    return value


def add_weights(a, b):
    return tuple(map(plus, a, b))


def ideals():
    indices = range(3)
    carriers = [frozenset(i for i in indices if m >> i & 1) for m in range(8)]
    def weight(ideal):
        return tuple(0 if i in ideal else None for i in indices)
    def finite(tau):
        return frozenset(i for i in indices if tau[i] is not None)
    def zero(tau):
        return frozenset(i for i in indices if tau[i] == 0)
    reversals = 0
    for i, j in product(carriers, repeat=2):
        check(finite(weight(i)) == i, "weight ideal")
        absorbed = add_weights(weight(i), weight(j)) == weight(i)
        check(absorbed == (i <= j), "weight inclusion")
        reversals += int(absorbed != (j <= i))
    check(reversals, "reversed order survived")
    tested = separated = 0
    for tau in product((0, Q(1, 2), 2, None), repeat=3):
        fin, null = finite(tau), zero(tau)
        check((tau == add_weights(tau, tau)) == (tau == weight(fin)), "idempotent values")
        separated += int(null < fin and 0 < len(null) and len(fin) < 3)
        for i in carriers:
            t = add_weights(tau, weight(i))
            check((t == tau) == (fin <= i) and (t == weight(i)) == (i <= null),
                  "absorption direction")
        for a in product((0, Q(1, 2), 2), repeat=3):
            value = trace_value(tau, a)
            check(trace_value(weight(fin), a) == (None if value is None else 0),
                  "small positive scalar limit")
            check(trace_value(weight(null), a) == (0 if value == 0 else None),
                  "large scalar limit")
            check(trace_value(tuple(scale(0, w) for w in tau), a) == 0, "zero times infinity")
            for eps in (Q(1, 4), Q(1, 2), 1, 2):
                cut = tuple(max(t-eps, 0) for t in a)
                when_cut = trace_value(tau, cut)
                check(value is None or (when_cut is not None and when_cut <= value), "cut order")
                if eps == Q(1, 4):
                    check((when_cut is None) == (value is None), "positive cut support")
            tested += 1
        for perm in permutations(indices):
            def transport(t):
                return tuple(scale(i+1, t[j]) for i, j in enumerate(perm))
            for selector in (finite, zero):
                check(weight(selector(transport(tau))) == transport(weight(selector(tau))),
                      "transport interchanges ideals")
    check(separated == 12 and tested == 1728, "strict support example")
    print("Trace evaluations", tested, "strictly separated ideals", separated,
          "reversed inclusions rejected", reversals)


def main():
    sources()
    moments()
    fourier_checks(tableau_checks())
    geometry()
    compression()
    squares()
    ideals()
    print("PASS independent static and finite checks (uncompiled_source)")


if __name__ == "__main__":
    try:
        main()
    except (Failure, OSError, UnicodeError) as problem:
        print("FAIL", problem)
        sys.exit(1)
