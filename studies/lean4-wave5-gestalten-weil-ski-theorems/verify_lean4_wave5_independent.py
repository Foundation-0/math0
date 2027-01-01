#!/usr/bin/env python3
"""Independent exact checks for the three reviewed Lean sources. No elaboration."""
import ast
import hashlib
import itertools
import math
from fractions import Fraction as Q
from pathlib import Path
import re
import sys
import unicodedata


ROOT = Path(__file__).resolve().parent
GEOMETRY = "IntegralSpectralGestalten"
SPECTRAL = "WeilLiPolyaObstructions"
CUBE = "NonErasingSKICube"

# Pin the entire review, including layout, separately from the release manifest.
REVIEW = {
    GEOMETRY: "095c05be5e3057f8860cdbac80a8d0b05afb95ddd50f0637934fabf5b28c4f85",
    SPECTRAL: "edace045bbd25cd806e99884fb93c6d39bd190a703b796e4d3075049477164b7",
    CUBE: "154fd0098c60ae6b3e31b306f959784ac58dad066ff33aa07d7dbb0fa3cd28d2",
}


class Rejected(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


def reject_case(check, expected):
    """A mutation must fail for the intended reason, including under -O."""
    try:
        check()
    except Rejected as exc:
        if str(exc) == expected:
            return
        raise
    raise Rejected("accepted mutation of " + expected)


def uncomment(src):
    # Deliberately restricted syntax. Quoted tokens and strings are unnecessary
    # in these modules. Keep newlines and never join tokens across a comment.
    depth = 0
    chunks = []
    i = 0
    while i < len(src):
        pair = src[i:i + 2]
        if pair == "/-":
            depth += 1
            chunks.append(" ")
            i += 2
        elif pair == "-/":
            require(depth > 0, "unmatched comment")
            depth -= 1
            i += 2
        elif not depth and pair == "--":
            i = src.find("\n", i)
            if i < 0:
                break
        else:
            if not depth or src[i] == "\n":
                chunks.append(src[i])
            i += 1
    require(depth == 0, "unclosed comment")
    return "".join(chunks)


FORBIDDEN = frozenset("""
    sorry sorryAx admit axiom axioms native_decide unsafe partial implemented_by
    instance opaque extern nonrec initialize builtin_initialize set_option macro
    syntax elab run_tac run_cmd command_elab term_elab tactic_elab attribute
    register_option importModules addDecl ofReduceBool ofReduceNat
""".split())


def inspect(name, src):
    require("uncompiled_source" in src, "source status")
    require(all(c == "\n" or unicodedata.category(c)[0] != "C" for c in src),
            "control character")
    code = uncomment(src)
    require(not any(c in code for c in '«»"`#'), "unsupported syntax")
    words = re.findall(r"[\w']+", code)
    require(not FORBIDDEN.intersection(words), "forbidden token")
    require(code.lstrip().splitlines()[:1] == ["import Mathlib"] and
            words.count("import") == 1 and "prelude" not in words, "import")
    require(re.findall(r"(?m)^namespace +(\w+) *$", code) == [name] and
            code.rstrip().endswith("end " + name), "namespace")
    declarations = re.findall(r"(?m)^(?:private )?(?:theorem|lemma) +([\w']+)", code)
    require(declarations and len(set(declarations)) == len(declarations), "declarations")
    return code, len(declarations)


def pin(name, src):
    require(hashlib.sha256(src.encode("utf-8")).hexdigest() == REVIEW[name], "source pin")


def evaluate(p, x):
    result = Q(0)
    for a in reversed(p):
        result = result * x + a
    return result


def sturm_count(p):
    """Distinct real roots by sign variations at both infinities, low term first."""
    chain = [list(map(Q, p)), [Q(k * p[k]) for k in range(1, len(p))]]
    while True:
        a, b = chain[-2:]
        r = a.copy()
        while len(r) >= len(b):
            factor = r[-1] / b[-1]
            for j in range(1, len(b) + 1):
                r[-j] -= b[-j] * factor
            while r and not r[-1]:
                r.pop()
        if not r:
            break
        chain.append([-x for x in r])

    def changes(sign):
        leads = [f[-1] * sign ** (len(f) - 1) for f in chain]
        return sum(x * y < 0 for x, y in zip(leads, leads[1:]))

    return changes(-1) - changes(1)


def discriminant(p):
    # The Sylvester resultant via rational Gaussian elimination.
    n = len(p) - 1
    a = list(map(Q, reversed(p)))
    b = [a[j] * (n - j) for j in range(n)]
    rows = []
    for coeffs, count in [(a, n - 1), (b, n)]:
        for j in range(count):
            rows.append([0] * j + coeffs + [0] * (count - 1 - j))
    det = Q((-1) ** (n * (n - 1) // 2), a[0])
    for j, row in enumerate(rows):
        if row[j] == 0:
            k = next((k for k in range(j + 1, len(rows)) if rows[k][j]), None)
            if k is None:
                return Q(0)
            rows[j], rows[k] = rows[k], rows[j]
            row = rows[j]
            det = -det
        det *= row[j]
        for other in rows[j + 1:]:
            factor = Q(other[j]) / row[j]
            for k in range(j, len(row)):
                other[k] -= factor * row[k]
    return det


def windows(sequence):
    expected = {1: [1] * 4, 2: [2] * 3, 3: [3, 3], 4: [2]}
    polys = {}
    for d in range(1, 5):
        row = [tuple(math.comb(d, j) * sequence[i + j] for j in range(d + 1))
               for i in range(5 - d)]
        require([sturm_count(p) for p in row] == expected[d], "real root counts")
        polys[d] = row
    for d, target in [(2, [1224, 864, 1224]), (3, [1670868] * 2), (4, [-17375440896])]:
        require(list(map(discriminant, polys[d])) == target, "Jensen discriminants")
    return polys


def li_split(alpha, beta):
    q = Q(4)
    require(alpha * beta == q, "reciprocal pair")
    z = [r * r / q for r in (alpha, beta)]
    require(z[0] > 1 > z[1] > 0, "split")
    rho, sigma = [1 / (1 - t) for t in z]
    require((rho, sigma) == (Q(-100, 21), Q(121, 21)), "Li coordinates")
    lam = 1 / rho + 1 / sigma
    delta = 4 * q - (alpha + beta) ** 2
    require(delta == Q(-441, 3025) and delta == q * lam, "Weil minor")
    require(lam == Q(-441, 12100) < 0, "Li sign")
    return lam


def width(m):
    require(m > 0, "empty fibre")
    return (m - 1).bit_length()


def check_capacity(m, b):
    require(2 ** b >= m and (b == 0 or 2 ** (b - 1) < m), "minimal width")


def check_fibres():
    # Enumerate all observations X -> {0,1,2} with up to five originals.
    # For each observation, try every assignment of labels one bit too short.
    total = 0
    for n in range(1, 6):
        for obs in itertools.product(range(3), repeat=n):
            sizes = [obs.count(y) for y in set(obs)]
            b = width(max(sizes))
            ranks = [obs[:i].count(y) for i, y in enumerate(obs)]
            require(max(ranks) < 2 ** b and len(set(zip(obs, ranks))) == n, "recovery")
            if b:
                require(not any(len(set(zip(obs, code))) == n
                                for code in itertools.product(range(2 ** (b - 1)), repeat=n)),
                        "short code")
            total += 1
    for m in [*range(1, 258), 2 ** 60 - 1, 2 ** 60, 2 ** 60 + 1]:
        check_capacity(m, width(m))
    for k, bits in [(1, 2), (3, 5)]:
        erased = list(itertools.product(range(3), repeat=k))
        codes = {sum(x * 3 ** i for i, x in enumerate(xs)) for xs in erased}
        require(codes == set(range(3 ** k)), "ternary ranking")
        check_capacity(len(codes), bits)
    return total


def jumps(p, q):
    """Recover the multiset via mixed differences of two flag ranks."""
    def dim(i, j):
        return sum(x >= i and y >= j for x, y in zip(p, q))

    values = []
    for i in set(p):
        for j in set(q):
            m = dim(i, j) - dim(i + 1, j) - dim(i, j + 1) + dim(i + 1, j + 1)
            values.extend([j - i] * m)
    require(len(values) == len(q) == len(p), "rank")
    return tuple(sorted(values))


def check_path(path):
    legs = [jumps(p, q) for p, q in zip(path, path[1:])]
    require(sum(map(sum, legs)) == sum(path[-1]) - sum(path[0]), "defect")
    return legs


def check_flags():
    path = ((0, 0), (1, 1), (0, 2), (0, 0))
    require(check_path(path) == [(1, 1), (-1, 1), (-2, 0)], "flag witness")
    require(check_path([(0,), (1,)]) == [(1,)], "open leg")
    states = list(itertools.product(range(-1, 2), repeat=2))
    edges = {(p, q): sum(jumps(p, q)) for p, q in itertools.product(states, repeat=2)}
    for path in itertools.product(states, repeat=4):
        total = sum(edges[p, q] for p, q in zip(path, path[1:]))
        require(total == sum(path[-1]) - sum(path[0]), "four states")
    return len(states) ** 4


def transpose(x):
    return tuple(zip(*x))


def matmul(x, y):
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) for col in transpose(y))
                 for row in x)


def pairing(x, y):
    prod = matmul(transpose(x), y)
    return sum(row[i] for i, row in enumerate(prod))


def check_adjoints(dual):
    # The two identities are trilinear. Evaluate all coefficients on matrix units.
    units = [tuple(tuple(Q(i == r and j == c) for j in range(2)) for i in range(2))
             for r, c in itertools.product(range(2), repeat=2)]
    for u, x, y in itertools.product(units, repeat=3):
        require(pairing(matmul(u, x), y) == pairing(x, matmul(dual(u), y)), "left adjoint")
        require(pairing(matmul(x, u), y) == pairing(x, matmul(y, dual(u))), "right adjoint")
    for x, y in itertools.product(units, repeat=2):
        require(pairing(x, y) == int(x == y), "Gram matrix")
    neg = -pairing(((Q(1),),), ((Q(1),),))
    require(neg == -1 < 0, "negative normalisation")
    j = ((0, -1), (1, 0))
    require(matmul(j, j) == ((-1, 0), (0, -1)) and pairing(j, j) == 2, "transpose test")
    return len(units) ** 3


def block(code, kind, name):
    match = re.search(r"(?m)^" + kind + " " + name + r"\b.*?(?=\n\S|\Z)", code, re.S)
    require(match, "missing " + name)
    return " ".join(match[0].split())


def formula(src):
    """Read the small arithmetic fragment used for the witnesses, without eval."""
    src = src.replace(" : ℚ", "").replace("^", "**")
    expr = ast.parse(src.strip(), mode="eval").body

    def value(node, env):
        if isinstance(node, ast.Name):
            return Q(env[node.id])
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return Q(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -value(node.operand, env)
        if isinstance(node, ast.BinOp):
            x, y = value(node.left, env), value(node.right, env)
            if isinstance(node.op, ast.Add):
                return x + y
            if isinstance(node.op, ast.Sub):
                return x - y
            if isinstance(node.op, ast.Mult):
                return x * y
            if isinstance(node.op, ast.Div):
                require(y != 0, "denominator")
                return x / y
            if isinstance(node.op, ast.Pow) and y.denominator == 1 and 0 <= y <= 4:
                return x ** int(y)
        raise Rejected("arithmetic syntax")

    return lambda **env: value(expr, env)


def check_weil(code):
    one = formula(block(code, "def", "weilOne").split(":=")[1])
    two = formula(block(code, "def", "weilTwo").split(":=")[1].replace("weilOne q a x y", "w"))
    # Degree at most two separately in q,a,x,y,z. A tensor grid of three
    # points per variable suffices to compare the rational polynomials.
    data = [Q(-2), Q(1, 3), Q(5)]
    vectors = list(itertools.product(data, repeat=3)) + [(5, 3, 1)]
    parameters = list(itertools.product(data, repeat=2)) + [(5, -3), (5, 2), (4, 4)]
    for q, a in parameters:
        sums = (2, a, a * a - 2 * q)
        matrix = [[q ** min(i, j) * sums[abs(i - j)] for j in range(3)] for i in range(3)]
        for v in vectors:
            x, y, z = v
            w = one(q=q, a=a, x=x, y=y)
            ext = two(q=q, a=a, x=x, y=y, z=z, w=w)
            require(2 * w == (2 * x + a * y) ** 2 + (4 * q - a * a) * y * y, "Weil square")
            require(ext == sum(matrix[i][j] * v[i] * v[j] for i in range(3) for j in range(3)),
                    "Weil coefficients")
            require(ext == one(q=q, a=a, x=x - q * z, y=y + a * z), "Weil reduction")
            if a * a <= 4 * q:
                require(ext >= 0, "positive semidefinite")
        require((one(q=q, a=a, x=-a, y=2) >= 0) == (a * a <= 4 * q), "PSD converse")
        if q == 5 and a == -3:
            require([sum(c * k for c, k in zip(row, (5, 3, 1))) for row in matrix] == [0] * 3,
                    "Weil kernel")
    return len(parameters) * len(vectors)


def check_li(code):
    rho = formula(block(code, "def", "rho").split(":=")[1])
    expr = block(code, "def", "liPair").split(":=")[1]
    pair = formula(expr.replace("rho q α", "r").replace("rho q β", "s"))
    theorem = block(code, "theorem", "off_line_pair").split(" : ", 1)[1].split(" := by")[0]
    claims = theorem.split(" ∧ ")
    require(len(claims) == 8, "Li claims")
    q, alpha, beta = Q(4), Q(11, 5), Q(20, 11)
    lam = li_split(alpha, beta)
    r, s = rho(q=q, α=alpha), rho(q=q, α=beta)
    require((r, s, pair(r=r, s=s, n=1)) == (Q(-100, 21), Q(121, 21), lam), "Li definition")
    for claim in claims:
        claim = claim.replace("liPair 4 (11 / 5) (20 / 11) 1", "v")
        claim = claim.replace("rho 4 (11 / 5)", "r").replace("rho 4 (20 / 11)", "s")
        lhs, op, rhs = re.split(" (=|<) ", claim)
        x, y = (formula(part)(r=r, s=s, v=lam) for part in (lhs, rhs))
        require(x == y if op == "=" else x < y, "Li witness")
    return lam


def check_jensen(code):
    multiplier = block(code, "theorem", "multiplier_obstruction").split("¬ Hyperbolic")[1]
    seq = tuple(map(int, re.findall(r"(?:=> | \+ )(\d+) \*", multiplier.split(" := by")[0])))
    require(seq == (11, 25, 29, 25, 11), "multiplier")
    polys = windows(seq)
    turan = block(code, "theorem", "turan_differences").split(" : ", 1)[1].split(" := by")[0]
    for test, p in zip(turan.split(" ∧ "), polys[2], strict=True):
        lhs, rhs = test.split(" = ")
        require(formula(lhs)() == int(rhs) == p[1] ** 2 // 4 - p[0] * p[2], "Turan")
    cubics = block(code, "theorem", "cubic_windows")
    calls = re.findall(r"have h := cubic_signs (.*?) \(by norm_num\)", cubics)
    signs = []
    for call, poly in zip(calls, polys[3], strict=True):
        args = [formula(t)() for t in re.findall(r"\([^()]+\)|\d+", call)]
        points = args[4:]
        require(tuple(args[:4]) == poly and len(points) == 4 and
                all(x < y for x, y in zip(points, points[1:])), "cubic arguments")
        vals = tuple(evaluate(poly, x) for x in points)
        require(all(v * (-1) ** (i + 1) > 0 for i, v in enumerate(vals)), "cubic signs")
        signs.append(vals)
    quartic = block(code, "theorem", "quartic_failure")
    targets = re.findall(r"Hyperbolic \(fun z => ([\d z*+^]+)\)", cubics + " " + quartic)
    for src, p in zip(targets, polys[3] + polys[4], strict=True):
        f = formula(src)
        require(all(f(z=z) == evaluate(p, z) for z in range(-2, 3)), "Jensen polynomial")
    g = formula(quartic.split("fun u => ")[1].split(" have hf")[0])
    require(g(u=-2) == -4 and g(u=0) == 152, "quartic interval")
    for u, z in itertools.product(range(-1, 2), range(-2, 3)):
        product = (z*z - u*z + 1) * (11*z*z + (100 + 11*u)*z + 11)
        require(product + z*z*g(u=u) == evaluate(polys[4][0], z), "quartic factor")
    return signs


def check_geometry(code):
    require("Equiv.sum_comp e Q" in block(code, "theorem", "degree_matching"), "permutation API")
    src = block(code, "def", "threeCuts")
    entries = re.findall(r"\| (\d+|_) => !\[(-?\d+), (-?\d+)\]", src)
    table = {key: (int(x), int(y)) for key, x, y in entries}
    path = [table.get(str(i), table["_"]) for i in range(4)]
    require(path == [(0, 0), (1, 1), (0, 2), (0, 0)], "three cuts")
    legs = check_path(path)
    require(list(map(sum, legs)) == [2, 0, -2], "leg degrees")
    for perm in itertools.product([False, True], repeat=3):
        matched = [jumps(p, q[::-1] if flip else q)
                   for p, q, flip in zip(path, path[1:], perm)]
        require(sum(map(sum, matched)) == 0, "matched legs")
    require(check_path([(), ()]) == [()] and not check_path([()]), "empty cases")
    for name, target in [("unit11", ((1, 0), (0, 0))), ("rotation", ((0, -1), (1, 0)))]:
        vals = block(code, "def", name).split("⟨")[1].split("⟩")[0]
        require(tuple(map(Q, vals.split(", "))) == target[0] + target[1], "matrix entries")
    neg = formula(block(code, "def", "negativePair").split(":=")[1])
    require(neg(x=1, y=1) == -1, "scalar sign")
    for u, x, y in itertools.product([Q(-2, 3), Q(0), Q(1)], repeat=3):
        require(neg(x=u*x, y=y) == neg(x=x, y=u*y) == neg(x=x*u, y=y) == neg(x=x, y=y*u),
                "scalar adjoints")
        diag = ((-u, 0), (0, u))
        require(sum(diag[i][i] for i in (0, 1)) == 0 and pairing(diag, diag) == 2*u*u,
                "balanced height")
    return check_flags(), check_adjoints(transpose)


def tree_parser(s):
    """Decode only the first-order constructors used by Step and undo."""
    tokens = iter(re.findall(r"\.\w+|\w+|[()]", s))

    def term():
        token = next(tokens)
        if token == "(":
            t = term()
            require(next(tokens) == ")", "parenthesis")
            return t
        if token == ".app":
            return term(), term()
        return token

    return term, tokens


def fill(tree, env):
    if isinstance(tree, tuple):
        return tuple(fill(child, env) for child in tree)
    return env.get(tree, tree)


def match_tree(pattern, tree, env):
    if isinstance(pattern, tuple):
        require(isinstance(tree, tuple), "inverse shape")
        for subtree, child in zip(pattern, tree):
            match_tree(subtree, child, env)
    elif pattern != "_":
        require(env.setdefault(pattern, tree) == tree, "inverse variable")


def leaves(t):
    if isinstance(t, tuple):
        return leaves(t[0]) + leaves(t[1])
    return [t]


def check_cube(code):
    steps = block(code, "inductive", "Step")
    forward = {}
    for rule, body in re.findall(r"Step \.fire([A-Z]) (.*?)(?= \| )", steps):
        read, tokens = tree_parser(body)
        old, new = read(), read()
        copied = tuple(tokens)
        require(copied == (("(", "some", "x", ")") if rule in "WS" else ("none",)),
                "copy witness")
        forward[rule] = old, new
    reverse = {}
    for rule, output, source in re.findall(r"\.fire([A-Z]), (.*?) => (.*?) \|",
                                           block(code, "def", "undo")):
        reverse[rule] = tree_parser(output)[0](), tree_parser(source)[0]()
    # Independent input arities and output ports, before identifying equal data.
    ports = {"I": ("x", "x"), "B": ("fgx", ("f", ("g", "x"))),
             "C": ("fgx", (("f", "x"), "g")), "W": ("fx", (("f", "x"), "x")),
             "S": ("fgx", (("f", "x"), ("g", "x")))}
    require(forward.keys() == reverse.keys() == ports.keys(), "rule coverage")

    def undo(t, rule, path):
        if path:
            i = path[0]
            child = undo(t[i], rule, path[1:])
            return (t[0], child) if i else (child, t[1])
        pattern, result = reverse[rule]
        bindings = {}
        match_tree(pattern, t, bindings)
        return fill(result, bindings)

    def context(t, path):
        for i in reversed(path):
            t = ((0, ".K"), t) if i else (t, (".B", 1))
        return t

    def check(old, new, extra, commands):
        xs, ys = leaves(old), leaves(new)
        require(len(ys) + len(commands) == len(xs) + len(extra), "leaf balance")
        for a in (0, 1):
            require(ys.count(a) == xs.count(a) + extra.count(a), "atom balance")
        for rule, path in reversed(commands):
            new = undo(new, rule, path)
        require(old == new, "undo order")

    cases = 0
    for rule, (args, contractum) in ports.items():
        redex = "." + rule
        for arg in args:
            redex = redex, arg
        require(forward[rule] == (redex, contractum), "redex")
        for values in itertools.product([0, 1, (0, 1), (".I", (1, 1))], repeat=len(args)):
            env = dict(zip(args, values))
            old, new = (fill(t, env) for t in forward[rule])
            extra = leaves(env["x"]) if rule in "SW" else []
            for length in range(3):
                for path in itertools.product(range(2), repeat=length):
                    check(context(old, path), context(new, path), extra, [(rule, path)])
                    cases += 1

    # W I (I 0) -> I (I 0) (I 0) -> I 0 (I 0) -> I 0 0 -> 0 0.
    commands = [("W", ()), ("I", (0,)), ("I", (1,)), ("I", (0,))]
    check(((".W", ".I"), (".I", 0)), (0, 0), [".I", 0], commands)
    require(leaves(((".K", 1), 0)).count(0) == 1 and leaves(1).count(0) == 0, "erasure")
    for m in (0, 1, 2, 3, 27):
        for b in range(7):
            sources = [((".K", 1), i) for i in range(m)]
            codes = {(t[0][1], t[1] % (2 ** b)) for t in sources}
            require((len(codes) == m) == (m <= 2 ** b), "K width")
    return cases, check_fibres()


def mutations(sources, clean):
    tested = 0
    for name, src in sources.items():
        for word in ("sorry", "sorryAx", "admit", "axiom", "native_decide", "unsafe",
                     "implemented_by", "partial", "local instance", "run_tac", "set_option"):
            altered = src + "\n/- nested /- safe -/ -/ " + word + "\n"
            reject_case(lambda: inspect(name, altered), "forbidden token")
            tested += 1
        for original, replacement, reason in [
            ("import Mathlib", "import Std", "import"),
            ("import Mathlib", "import Mathlib\nimport Lean", "import"),
            ("uncompiled_source", "compiled", "source status"),
            ("namespace ", "namespace Other", "namespace"),
            ("end ", "\u202eend ", "control character"),
            ("import Mathlib", "import Mathlib /-", "unclosed comment"),
            ("theorem ", "theorem «trick» ", "unsupported syntax"),
        ]:
            changed = src.replace(original, replacement, 1)
            reject_case(lambda: inspect(name, changed), reason)
            tested += 1
        changed = src.replace(":= by", ":= by\n  skip", 1)
        inspect(name, changed)
        reject_case(lambda: pin(name, changed), "source pin")
        tested += 1

    # Run arithmetic and structural mutations without consulting the byte pins.
    for name, check, old, new, reason in [
        (GEOMETRY, check_geometry, "Equiv.sum_comp e Q", "e.sum_comp Q", "permutation API"),
        (GEOMETRY, check_geometry, "![0, 2]", "![1, 2]", "three cuts"),
        (GEOMETRY, check_geometry, "-(x * y)", "(x * y)", "scalar sign"),
        (SPECTRAL, check_weil, "2 * q * a * y * z", "q * a * y * z", "Weil coefficients"),
        (SPECTRAL, check_li, "-441 / 12100", "441 / 12100", "Li witness"),
        (SPECTRAL, check_li, "121 / 21", "121 / 20", "Li witness"),
        (SPECTRAL, check_jensen, "(-1 / 2) 0", "(-1 / 4) 0", "cubic signs"),
        (SPECTRAL, check_jensen, "174 * z", "175 * z", "Jensen polynomial"),
        (SPECTRAL, check_jensen, "+ 152", "+ 153", "quartic interval"),
        (CUBE, check_cube, "(some x)", "none", "copy witness"),
        (CUBE, check_cube, "(.app (.app f x) g) none", "(.app (.app f g) x) none", "redex"),
        (CUBE, check_cube, ".fireI, x => .app .I x", ".fireI, x => .app .B x", "undo order"),
    ]:
        changed = clean[name].replace(old, new, 1)
        require(changed != clean[name], "missing mutation target")
        reject_case(lambda: check(changed), reason)
        tested += 1
    reject_case(lambda: check_adjoints(lambda u: u), "right adjoint")
    reject_case(lambda: windows([1] * 5), "real root counts")
    reject_case(lambda: li_split(Q(11, 5), Q(20, 13)), "reciprocal pair")
    for m, bits in [(3, 1), (27, 4), (27, 6)]:
        reject_case(lambda: check_capacity(m, bits), "minimal width")
    return tested + 6


def main():
    sources, code, counts = {}, {}, {}
    for name in REVIEW:
        src = (ROOT / (name + ".lean")).read_bytes().decode("utf-8")
        sources[name] = src
        code[name], counts[name] = inspect(name, src)
        pin(name, src)

    paths, triples = check_geometry(code[GEOMETRY])
    vectors = check_weil(code[SPECTRAL])
    lam = check_li(code[SPECTRAL])
    signs = check_jensen(code[SPECTRAL])
    steps, maps = check_cube(code[CUBE])
    rejected = mutations(sources, code)
    print("PASS uncompiled_source | Mathlib | NO_FORCED_LINK")
    for name, count in counts.items():
        print(f"{name} | {count} theorems | source pinned")
    print(f"Filtrations {paths} paths | trace {triples} basis triples | both rank-one failures")
    print(f"Weil {vectors} tests | Li(1) {lam} | W1 determinant -441/3025")
    print("Cubics", " / ".join(" ".join(map(str, row)) for row in signs))
    print("Jensen real roots 3,3,2 | discriminants 1670868,1670868,-17375440896")
    print(f"SKI {steps} contextual steps | {maps} observations | widths 3->2 and 27->5")
    print(f"Rejected {rejected} mutations | static checks only")


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, ValueError, SyntaxError, ArithmeticError,
            IndexError, KeyError, StopIteration) as exc:
        print("FAIL", type(exc).__name__, str(exc))
        sys.exit(1)
