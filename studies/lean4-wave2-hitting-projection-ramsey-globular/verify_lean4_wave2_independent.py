"""Independent, exact regression checks for the four uncompiled sources.

No imports from a peer verifier. A successful run checks the specified source
inventory and finite tests only. Read the individual target statuses separately.
"""
import ast
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
import re
import sys
import unicodedata


ROOT = Path(__file__).resolve().parent
REFS = ROOT / "refs" / "openai_math" / "lean" / "ComparatorChallenges"


class Failure(ValueError):
    pass


def require(condition, detail):
    if not condition:
        raise Failure(detail)


def rejected(check, detail):
    try:
        check()
    except Failure:
        return
    raise Failure("mutation survived: " + detail)


def elimination(rows):
    """Rank and (for square matrices) signed determinant over the rationals."""
    table = [list(map(Q, row)) for row in rows]
    width = len(table[0])
    require(all(len(row) == width for row in table), "ragged array")
    rank, det = 0, Q(1)
    for col in range(width):
        pivot = next((j for j in range(rank, len(table)) if table[j][col]), None)
        if pivot is None:
            continue
        if pivot != rank:
            table[pivot], table[rank] = table[rank], table[pivot]
            det *= -1
        row = table[rank]
        det *= row[col]
        for other in table[rank + 1:]:
            if other[col]:
                k = other[col] / row[col]
                for j in range(col, width):
                    other[j] -= k * row[j]
        rank += 1
    return rank, det if rank == width == len(table) else Q(0)


def letter(a, x):
    # Solve (t+a)y'=x with y(0)=0, without expanding a geometric series.
    y = [Q(0)]
    for r in range(1, len(x)):
        y.append((Q(x[r-1]) - (r-1)*y[-1]) / (a*r))
    return tuple(y)


def column(poly, width, start=0, reverse=False):
    total = [Q(0)] * width
    for word, coeff in poly.items():
        v = tuple(int(j == start) for j in range(width))
        for a in (word if reverse else reversed(word)):
            v = letter(a, v)
        total = [x + coeff*y for x, y in zip(total, v)]
    return total


def residual_rank(p):
    prefixes, suffixes = set(), set()
    for w in p:
        for k in range(len(w)+1):
            prefixes.add(w[:k])
            suffixes.add(w[k:])
    return elimination([[p.get(a+b, 0) for b in sorted(suffixes)]
                        for a in sorted(prefixes)])[0]


def combine(p, q, multiply):
    if multiply:
        result = {}
        for a, x in p.items():
            for b, y in q.items():
                result[a+b] = result.get(a+b, 0) + x*y
    else:
        result = {a: p.get(a, 0) + q.get(a, 0) for a in p.keys() | q.keys()}
    return {a: x for a, x in result.items() if x}


def formula_tests():
    for a, q in product(range(1, 8), range(8)):
        v = letter(a, [int(k == q) for k in range(13)])
        for r, entry in enumerate(v):
            expected = Q((-1)**(r-q-1), r*a**(r-q)) if r > q else 0
            require(entry == expected, "rational generator entry")
    # Exhaust all ordered full trees through size five with the given leaves.
    levels = {1: [{(): -1}, {}, {(): 1}, {(1,): 1}, {(2,): 1}]}
    # Track the representation state count independently of the residual rank.
    costs = {1: [(1, 1), (1, 1), (1, 1), (2, 0), (2, 0)]}
    for size in (3, 5):
        costs[size] = [(r+t, c+e)
                       for left in range(1, size, 2)
                       for (r, c), (t, e), _ in product(costs[left], costs[size-left-1], range(2))]
        levels[size] = [combine(p, q, m)
                        for left in range(1, size, 2)
                        for p, q, m in product(levels[left], levels[size-left-1], (False, True))]
    require([len(levels[i]) for i in (1, 3, 5)] == [5, 50, 1000], "formula enumeration")
    nonzero = 0
    for size, polys in levels.items():
        for p, (states, scalars) in zip(polys, costs[size], strict=True):
            require(states + scalars == size + 1, "scalar leaf correction")
            if not p:
                continue
            nonzero += 1
            rank = residual_rank(p)
            upper = comb(rank, 2) + rank - 1
            col = column(p, upper+1)
            require(any(col), "no hit through the residual bound")
            h = next(j for j, x in enumerate(col) if x)
            require(1 <= rank <= states <= size+1 and h <= upper <= 2*size**2 < 4*size**2,
                    "residual order chain")
    for n, s in product(range(1, 21), range(1, 32)):
        for rank in range(1, s+2):
            require((n-1)*comb(rank, 2)+rank-1 <= n*s*s < 2*n*s*s, "order arithmetic")
    # Test the falling-factorial change of basis including j greater than the degree.
    for degrees in combinations(range(9), 5):
        mat = [[prod(m-k for k in range(j)) for m in degrees] for j in range(5)]
        require(elimination(mat)[1] == prod(b-a for a, b in combinations(degrees, 2)),
                "scaled Wronskian leading determinant")
    for n in range(1, 10):
        linear = {(a,): Q((-a)**(n-1), prod(b-a for b in range(1, n+1) if b != a))
                  for a in range(1, n+1)}
        require(residual_rank(linear) == 2 and
                column(linear, n+1) == [0]*n + [Q(1, n*factorial(n))], "sharp linear family")
    # A zero column at this width need not mean every column is zero.
    p = {(1, 1): 1, (1, 2): -4, (2, 1): 2}
    expect = [0]*5 + [Q(-1, 240)]
    require(column(p, 6) == expect and column(p, 5, 1)[4] == Q(-1, 48), "ordered product")
    require(column(p, 6, reverse=True)[3] == Q(-1, 4), "order control")
    rejected(lambda: require(column(p, 6, reverse=True) == expect, "order"), "reversed letters")
    # At n=s=1 the only nonzero cases are nonzero scalars and the unique variable.
    for leaf in ({(): -1}, {(): 1}, {(1,): 1}):
        require(sum(leaf.values()) != 0, "exceptional one by one evaluation")
    rejected(lambda: require(any(column({(1,): 1}, 1)), "leaf"), "ordinary entry at n=s=1")
    return f"trees=1055 nonzero={nonzero} sharp=9 mutations=2"


def dot(a, b):
    require(len(a) == len(b), "dimension")
    return sum(x*y for x, y in zip(a, b))


def ratio(d, omit=False, exponent=None):
    # Sum the absolute maximal minors of the zonotope generators by block.
    generators = [tuple(-int(i == j) for i in range(d)) for j in range(d)]
    if not omit:
        generators.append((1,)*d)
    minors = [abs(elimination(rows)[1]) for rows in combinations(generators, d)]
    require(all(m == 1 for m in minors), "unimodular tiles")
    body = (sum(minors) * Q(1, factorial(d-1)*factorial(d))**d)**2
    original = Q(1, factorial(d))**2
    simplex = Q((2*d+1)*(2*d)**(2*d), factorial(2*d))
    denom = simplex * original**(2*d-1 if exponent is None else exponent)
    require(denom > 0, "positive denominator")
    return body / denom


def projection_tests():
    for d in range(2, 6):
        vertices = [tuple(t-u for u in x) for t in (0, 1) for x in product((0, 1), repeat=d)]
        directions = list(product((-1, 0, 1), repeat=d))
        for w in directions:
            h = sum(max(0, -i) for i in w) + max(0, sum(w))
            require(h == max(dot(w, v) for v in vertices), "support function")
            # Compute signed facet slopes using the original simplex charts.
            units = [tuple(int(i == j) for i in range(d)) for j in range(d)]
            total = 0
            for i in range(d):
                if w[i] < 0:
                    total += abs(elimination(units[:i]+units[i+1:]+[w])[1])
            if sum(w) > 0:
                shear = [u[:-1]+(-1,) for u in units[:-1]]
                total += abs(elimination(shear+[w])[1])
            require(total == h, "outgoing facet determinants")
        for y in product(range(-2, 3), repeat=d):
            # Doubled coordinates test cube, boundary ties, and excluded points.
            tests = max(y)-min(y) <= 2
            tile = all(v <= 0 for v in y) or any(
                m >= 0 and all(m-2 <= v <= m for v in y) for m in y)
            require(tile == tests, "cell coverage on half grid")
    for d in range(2, 13):
        require(ratio(d) == Q((d+1)**2*comb(2*d, d), (2*d+1)*2**(2*d)), "normalization")
    target = Q(22355476, 22020096)
    require(ratio(9) < 1 < ratio(10) == target and
            121*comb(20, 10)-21*2**20 == 335380, "threshold")
    require(10*Q(1, 20) < 1, "strict simplex interior coordinate test")
    for bad in (ratio(10, omit=True), ratio(10, exponent=18), ratio(9)):
        rejected(lambda: require(bad == target, "ratio"), "wrong volume formula")
    return "dimensions=2..12 facet_grids=4 ratio=22355476/22020096 mutations=3"


def color(weights, norm_sq, scale=2, bins=None):
    m = 2*len(weights)+1 if bins is None else bins
    code = 0
    for w in weights:
        t = Q(w*norm_sq, scale)
        digit = (m*(t-t//1))//1
        require(0 <= digit < m, "signed fractional part")
        code = m*code + digit
    require(0 <= code < m**len(weights), "color type")
    return code


def ramsey_tests():
    require(len({49*i+7*j+k for i, j, k in product(range(7), repeat=3)}) == 343,
            "color encoding")
    copies = 0
    for a, b in combinations(range(1, 7), 2):
        indices = (0, a, b)
        weights = tuple(Q(1, prod(i-j for j in indices if i != j)) for i in indices)
        require(sum(weights) == 0 and dot(weights, indices) == 0, "affine dependence")
        for (u, v, length), dx, dy in product(
                ((3, 4, 5), (-5, 12, 13), (0, -1, 1)), range(-3, 4), range(-2, 3)):
            pts = [(Q(dx, 2)+i*Q(u, length), Q(dy, 3)+i*Q(v, length)) for i in indices]
            q = [dot(x, x) for x in pts]
            require(all(dot(weights, coord) == 0 for coord in zip(*pts)) and
                    dot(weights, q) == 1, "transport of weights")
            for j, p in enumerate(pts):
                distances = [(x-p[0])**2+(y-p[1])**2 for x, y in pts]
                require(distances == [(i-indices[j])**2 for i in indices] and
                        dot(weights, distances) == 1, "weighted distances")
            require(len({color(weights, t) for t in q}) > 1, "monochromatic copy")
            copies += 1
    for s in range(1, 101):
        m = 2*s+1
        require(2 <= m**s and Q(s, m) < Q(1, 2), "uniform color bound")
    w = (Q(1, 2), -1, Q(1, 2))
    translated = [Q(k*k, 4) for k in (1, 3, 5)]
    for scale, bins in ((1, 7), (2, 1)):
        rejected(lambda: require(len({color(w, q, scale, bins) for q in translated}) > 1,
                                 "separation"), "bad half shift or bin count")
    return f"copies={copies} signed_bins=343 mutations=2"


def quotient_classes(points, edges):
    # Quot identifies endpoints in the equivalence closure, including reverse paths.
    label = {p: p for p in points}
    for a, b in edges:
        if a in label and b in label:
            x, y = label[a], label[b]
            label = {p: x if c == y else c for p, c in label.items()}
    return frozenset(label.values())


def globular_profile(n, extra, bridge):
    # Pointed reflexive globular sets up to degree n+5. All omitted higher
    # levels continue by identity. This tests an inference, not a model pushout.
    faces = [[(0, 0)]]
    for j in range(1, n+6):
        links = [(p, p) for p in range(len(faces[-1]))]
        if j == n+2 and extra:
            links.append((0, 0))
        if j == n+3 and bridge:
            links.append((0, 1))
        for a, b in links:
            require(faces[-1][a] == faces[-1][b], "globular identities")
        faces.append(links)
    profile = []
    for j, row in enumerate(faces[:-1]):
        loops = [k for k, edge in enumerate(row) if edge == (0, 0)]
        classes = quotient_classes(loops, faces[j+1])
        require(0 in classes, "base class")
        # Injection selects class zero, retraction is constant. Its section
        # has zero cokernel precisely when the resulting projection is identity.
        inclusion = {0: 0}
        collapse = {p: 0 for p in classes}
        require(collapse[inclusion[0]] == 0 and
                (all(inclusion[collapse[p]] == p for p in classes) ==
                 (set(inclusion.values()) == classes)), "fixed classes and surjectivity")
        section = [[int(p == 0)] for p in classes]
        require(elimination(section)[0] == 1 and sum(x[0] for x in section) == 1,
                "rank or retraction")
        profile.append(len(classes))
    return profile


def cutoff_trials():
    # The transfer step needs a lift of the joining cell in degree d+1.
    # On the dimension-d slice take Y=S={0,1}, X=R={0}, and vertical
    # identities. Enumerate reflexive directed joins downstairs and every
    # subset of their nonidentity joins retained upstairs.
    trials = 0
    units = {(0, 0), (1, 1)}
    arrows = ((0, 1), (1, 0))
    def good(links):
        return all((0, y) in links for y in (0, 1))

    for choices in product(range(3), repeat=2):
        above = units | {edge for edge, flag in zip(arrows, choices) if flag == 2}
        below = units | {edge for edge, flag in zip(arrows, choices) if flag}
        if good(below) and above == below:
            require(good(above), "boundary lift")
            trials += 1
    require(trials == 2, "nonvacuous transfer cases")
    require(good(units | {(0, 1)}), "lower witness")
    rejected(lambda: require(good(units), "missing joining cell"), "drop upper lift")
    # A fixed cutoff chosen from n alone misses large d. Both d+1 and n
    # must fit, even when d=0 or n=0.
    for n, d in product(range(25), range(31)):
        q = max(n, d+1)
        require(d < q and n <= q, "cutoff too small")
    rejected(lambda: require(13+1 <= max(2, 13), "off by one"), "use d for d+1")


def grothendieck_tests():
    cutoff_trials()
    for n in range(12):
        x = globular_profile(n, False, False)
        y = globular_profile(n, True, False)
        joined = globular_profile(n, True, True)
        require(x == [1]*(n+5) and joined == x, "joining restores quotient")
        require(y == [1]*(n+2)+[2, 1, 1], "first unsupplied homotopy degree")
        rejected(lambda: require(x == y, "higher class"), "split implies bijective")
    require(quotient_classes(range(3), [(1, 0), (1, 2)]) == {1}, "zigzag quotient")
    return "truncations=12 first_extra_degree=n+2 restored_by_join=12 mutations=14"


# Live theorem headers copied from openai/math, excluding the proof placeholders.
# Keeping their tokens here makes comparison meaningful even in a detached copy.
HEADERS = {
    "FormulaHitting": (
        "NCHitting",
        "23f279f5ed50b1a8a86df490c0157866e120a279b552489f1ae180e7dd3f01bd",
        """theorem universal_hitting (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (F : Type u_2) [Field F] [CharZero F] (f : Formula F n)
    (hsize : f.size ≤ s) (hf : ∃ w, f.coeff w ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension n s)))
      (fun i r q => (generator n s i r q : F)) ≠ 0 := by"""),
    "ProjectionVolume": (
        "Paper092",
        "877aba27508a77a7654082a4f12a5ba15159b0ddfd69d3c9e8cfdd58d3bf5e40",
        """theorem product_counterexample :
    (IsCompact productWitness ∧ Convex ℝ productWitness ∧
      (interior productWitness).Nonempty) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (121 * (Nat.choose 20 10 : ℝ)) / (21 * (2 : ℝ) ^ 20) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 ∧
    1 < normalizedProjectionVolume productWitness / simplexConstant 20 ∧
    (volume (projectionBody productWitness)).toReal >
      simplexConstant 20 * (volume productWitness).toReal ^ 19 := by"""),
    "EuclideanRamseySpherical": (
        "EuclideanRamsey",
        "399d877ea645bc6eff835c592f970fa6432238f729f9131559a335c2a6fa41e2",
        """theorem ramsey_cospherical {s d : ℕ} (a : Fin s → Space d)
    (ha : Function.Injective a) (hR : Ramsey a) :
    EuclideanGeometry.Cospherical (Set.range a) := by"""),
    "GrothendieckElementaryExpansion": (
        "Grothendieck",
        "9b2e52c8286079d5bea2dcc70cf382e4f6de44e324780e665d38377129553056",
        """theorem elementary_expansion (C : GlobularTheory.{v}) (hC : C.IsCoherator)
    (X : C.Model) (hX : X.IsCellular) (n : ℕ)
    (a : GlobularTheory.Model.disk C n ⟶ X)
    (Y : C.Model) (i : X ⟶ Y)
    (b : GlobularTheory.Model.disk C (n + 1) ⟶ Y)
    (square : IsPushout a (GlobularTheory.Model.J C n) i b) :
    GlobularTheory.Model.WeakEquivalence hC i := by"""),
}


# This scanner handles the fragment used by the submitted files. Reject new
# quoting, syntax extensions and code generation instead of guessing their AST.
TOKEN = re.compile(r"[\w][\w'!?]*|:=|=>|->|<-|<;>|\S")
UNSAFE = set("""
sorry sorryAx admit axiom axioms native_decide unsafe partial opaque extern constant
elab elab_rules macro macro_rules syntax run_tac run_cmd run_elab eval_expr
initialize builtin_initialize implemented_by compile_inductive compiler
notation infix infixl infixr prefix postfix alias export mutual deriving
exact? apply? simp? decide_cbv mkSorry mkSyntheticSorry ofReduceBool
ofReduceNat trustCompiler proof_wanted stop_processing
""".split())
PAIRS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄", "⌊": "⌋", "⌈": "⌉",
         "⟪": "⟫", "⟦": "⟧"}
SCOPES = re.compile(r"^(?:(?:noncomputable )?section|namespace|end)(?:\s+([.\w']+))?$")
OPTIONS = re.compile(r"set_option (?:maxHeartbeats|maxRecDepth) [0-9]+(?: in)?$")
IMPORT = re.compile(r"import ([.\w]+)$")


def strip_comments(source):
    out = list(source)
    depth = 0
    pos = 0
    while pos < len(source):
        pair = source[pos:pos+2]
        if pair == "/-" or (depth and pair == "-/"):
            depth += 1 if pair == "/-" else -1
            out[pos:pos+2] = "  "
            pos += 2
        elif depth:
            if source[pos] != "\n":
                out[pos] = " "
            pos += 1
        elif pair == "-/":
            raise Failure("unexpected end of comment")
        elif pair == "--":
            end = source.find("\n", pos)
            end = len(source) if end < 0 else end
            out[pos:end] = " "*(end-pos)
            pos = end
        else:
            ch = source[pos]
            require(ch not in '"`«»#' and (ch in "\n\t" or unicodedata.category(ch)[0] != "C"),
                    "unreviewed literal, command or control character")
            pos += 1
    require(depth == 0, "unterminated block comment")
    return "".join(out)


def syntax(source):
    """Return a command outline with locations, keeping active scopes for each theorem."""
    clean = strip_comments(source)
    tokens = TOKEN.findall(clean)
    bad = UNSAFE.intersection(tokens)
    require(not bad, "forbidden proof tokens " + repr(sorted(bad)))
    stack = []
    for token in tokens:
        if token in PAIRS:
            stack.append(PAIRS[token])
        elif token in PAIRS.values():
            require(stack and stack.pop() == token, "delimiter mismatch")
    require(not stack, "unfinished delimiter")
    scopes, imports, universes, decls = [], [], [], []
    count = 0
    preamble = True
    for number, raw in enumerate(clean.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        fields = line.split()
        if fields[0] == "import":
            require(preamble and IMPORT.fullmatch(line), f"bad import line {number}")
            imports.append(fields[1])
        else:
            preamble = False
        if fields[0] in ("universe", "universes"):
            universes.extend(fields[1:])
        if fields[0] == "set_option":
            require(OPTIONS.fullmatch(line), f"unexpected option line {number}")
        if fields[0] in {"namespace", "section", "end"} or line.startswith("noncomputable section"):
            match = SCOPES.fullmatch(line)
            require(match, f"malformed scope line {number}")
            name = match[1]
            if fields[0] == "end":
                require(scopes and scopes.pop() == name, f"mismatched end line {number}")
            else:
                scopes.append(name)
        if fields[0] == "theorem":
            require(len(fields) > 1, "nameless theorem")
            decls.append((fields[1], count, tuple(x for x in scopes if x), number))
        count += len(TOKEN.findall(line))
    require(not scopes and count == len(tokens), "scope or line mismatch")
    require(tokens.count("import") == len(imports), "hidden import")
    require(tokens.count("set_option") == len(re.findall(r"(?m)^\s*set_option\b", clean)),
            "hidden option")
    return tokens, imports, universes, decls


def header_check(module, source, original=False):
    scope, _, header = HEADERS[module]
    key = TOKEN.findall(header)
    name = key[1]
    if original:
        # Replace just the upstream proof hole before checking the real declaration.
        source, n = re.subn(r"(?m)^  sorry$", "  skip", source)
        require(n == 1, "unexpected reference layout")
    else:
        require("uncompiled_source" in source, "missing source status")
    tokens, imports, universes, decls = syntax(source)
    found = [d for d in decls if d[0] == name]
    require(len(found) == 1 and tokens.count(name) == 1, "missing, repeated or recursive " + name)
    _, loc, path, line = found[0]
    require(path == ("OAI", scope), "target namespace")
    require(tokens[loc:loc+len(key)] == key, "target signature " + name)
    require(tokens[loc+len(key)] not in ("end", "theorem", "skip") or original, "empty proof")
    expected = {"FormulaHitting": ["u_2"], "GrothendieckElementaryExpansion": ["u", "v", "w"]}
    require(universes == expected.get(module, []), "universe list")
    base = ["Mathlib.Data.Matrix.Basic", "Mathlib.Data.Rat.Defs"] if module == "FormulaHitting" else ["Mathlib"]
    require(imports[:len(base)] == base, "missing upstream imports")
    if original:
        require(imports == base, "reference imports changed")
    return imports, line, tokens[loc:loc+len(key)]


def hygiene():
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source)
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "optimization-sensitive test")
        if isinstance(node, ast.Constant):
            require(not isinstance(node.value, (float, complex)), "inexact literal")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            require(node.func.id not in {"float", "complex", "eval", "exec", "__import__"},
                    "dynamic or inexact operation")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            stems = [node.module] if isinstance(node, ast.ImportFrom) else [a.name for a in node.names]
            require(all(m in sys.stdlib_module_names for m in stems), "foreign import")
    require(strip_comments("x/- a /- b -/ c -/y -- z").split() == ["x", "y"], "nested comments")
    for text in ("-/", "⟪x, y", "constant P : False", "axiom h : True", "by /- /- -/ -/ admit", "exact Lean.sorryAx _ true",
                 "by sorry", "by native_decide", "by /- unclosed", "(⟨)⟩", "namespace X\nend Y"):
        rejected(lambda: syntax(text), "unsafe source")


def dependency_check():
    # The bundled modules are part of the trust boundary. Check imports
    # from source, independently of any externally generated manifest.
    files = sorted((ROOT / "OAI").rglob("*.lean"))
    require(len(files) == 106, "incomplete or unexpected support tree")
    graph, fingerprint = {}, sha256()
    names = {TOKEN.findall(h)[1] for _, _, h in HEADERS.values()}
    for path in files:
        rel = path.relative_to(ROOT)
        module = ".".join(rel.with_suffix("").parts)
        raw = path.read_bytes()
        text = raw.decode("utf-8")
        require("uncompiled_source" in text, "untagged " + module)
        tokens, imports, _, _ = syntax(text)
        require(not names.intersection(tokens), "target reference inside " + module)
        graph[module] = imports
        fingerprint.update(f"{rel.as_posix()} {sha256(raw).hexdigest()}\n".encode())
    done, visiting = set(), set()

    def traverse(node):
        if node == "Mathlib" or node.startswith(("Mathlib.", "Lean.")):
            return
        require(node in graph, "unknown dependency " + node)
        require(node not in visiting, "cycle at " + node)
        if node not in done:
            visiting.add(node)
            for dep in graph[node]:
                traverse(dep)
            visiting.remove(node)
            done.add(node)

    counts = []
    for module in HEADERS:
        proof = ROOT / (module + "Proof.lean")
        _, imports, _, _ = syntax(proof.read_text(encoding="utf-8"))
        before = len(done)
        for dep in imports:
            traverse(dep)
        counts.append(len(done)-before)
    require(done == graph.keys(), "unused module in support tree")
    require(fingerprint.hexdigest() ==
            "f986d3c55f8ab83d6a47b1f8f139203bf3e46574c5e76babc98e2311089bad99",
            "bundled support changed since comparison with openai/math")
    print("support=106 acyclic added=" + ",".join(map(str, counts)) + " target_references=0")


def inspect_module(module):
    _, digest, header = HEADERS[module]
    filename = module + "Proof.lean"
    path = ROOT / filename
    require(path.is_file(), "missing " + filename)
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    imports, line, signature = header_check(module, text)
    if (ROOT / "refs").exists():
        upstream = REFS / (module + ".lean")
        require(upstream.is_file(), "missing reference " + module)
        blob = upstream.read_bytes()
        require(sha256(blob).hexdigest() == digest, "reference changed " + module)
        require(signature == header_check(module, blob.decode("utf-8"), True)[2], "header drift")
    # Keep these tests separate from the file fingerprint. They must fail on
    # the merits of the altered declaration even if the manifest is refreshed.
    before, after = {
        "FormulaHitting": ("[CharZero F]", "[Nontrivial F]"),
        "ProjectionVolume": ("22020096", "22020095"),
        "EuclideanRamseySpherical": ("{s d : ℕ}", "(s d : ℕ)"),
        "GrothendieckElementaryExpansion": ("(hX : X.IsCellular)", "(hX : True)")
    }[module]
    pos = text.index("theorem " + signature[1])
    tail = text[pos:]
    require(before in tail, "mutation anchor")
    for changed in (tail.replace(before, after, 1), "/- " + tail + " -/",
                    tail.replace(":= by", ":= by\n  admit", 1),
                    tail.replace(":= by", ":= by\n  exact " + signature[1], 1)):
        rejected(lambda: header_check(module, text[:pos]+changed), "target mutation " + module)
    require(sha256(raw).hexdigest() == REVIEWED[module], "changed since line review " + filename)
    return f"{filename}:{line} target={signature[1]} imports={len(imports)} mutations=4"


REVIEWED = {
    "EuclideanRamseySpherical": "1e7a25c25ec82bd0d31ee1f0c72368521f86e06788c6e46a06250f7ec4f753cc",
    "FormulaHitting": "5a5c1e5f217cc2b32bd8fabc90f20666a8e960d21e9aa2e0fbfb4b67a40e2e32",
    "GrothendieckElementaryExpansion": "f2a67b9be2cf3d00bfd877afd68dfb97bfd700dd4fd3f309019bffefb05b16db",
    "ProjectionVolume": "471481b48e84ac3e2ec2467630f50f116df961a357b2c6cf13c921103935d2da",
}


def main():
    hygiene()
    print("uncompiled_source | static inventory and exact finite checks only")
    print("references=" + ("live+pinned" if (ROOT / "refs").exists() else "pinned (live comparison skipped)"))
    for module, test in zip(HEADERS, (formula_tests, projection_tests, ramsey_tests,
                                     grothendieck_tests), strict=True):
        print(module, test())
    for module in HEADERS:
        print(inspect_module(module))
    dependency_check()
    print("PASS | 4 signatures | 0 forbidden proof tokens | no elaboration or kernel check")


if __name__ == "__main__":
    try:
        main()
    except (Failure, OSError, UnicodeError, ValueError, IndexError, KeyError) as exc:
        print("FAIL |", exc)
        sys.exit(1)
