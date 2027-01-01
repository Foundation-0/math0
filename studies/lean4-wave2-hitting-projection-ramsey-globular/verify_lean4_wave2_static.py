"""Static checks and exact regressions for uncompiled_source. No Lean invocation."""
import ast
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
REF = ROOT / "refs" / "openai_math" / "lean" / "ComparatorChallenges"
TARGETS = {
    "FormulaHitting": ("NCHitting", "universal_hitting", 57, 61, "u_2",
                       ("Mathlib.Data.Matrix.Basic", "Mathlib.Data.Rat.Defs"),
                       "OAI.Algebra.FormulaHitting",
                       "Multiplicity DimensionBound SystemOutput SeriesFaithfulness JetMatrix"),
    "ProjectionVolume": ("Paper092", "product_counterexample", 45, 54, "",
                         ("Mathlib",), "OAI.Geometry.ProjectionVolume",
                         "Arithmetic ProductBrightness ProductZonotope ProjectionReconstruction"),
    "EuclideanRamseySpherical": ("EuclideanRamsey", "ramsey_cospherical", 19, 21, "",
                                 ("Mathlib",), "", ""),
    "GrothendieckElementaryExpansion": ("Grothendieck", "elementary_expansion", 465, 471,
                                       "u v w", ("Mathlib",), "OAI.CategoryTheory.Globular",
                                       "CutoffExpansion"),
}
PINS = {
    "FormulaHitting": "7a5867ac41a1ae183f2459dbf9b3d21dbabfe6b90dabb599e74b53a74a143df0",
    "ProjectionVolume": "ae67e734f61cadf068a6ab1f895233c7aaf9a3ed115f65fee07e2cababa711e0",
    "EuclideanRamseySpherical": "c39db1013b13577743c47727a31046c15c5565f1ca80e2a5a05b9e98fb423be9",
    "GrothendieckElementaryExpansion": "d8c11a7a83c8c74108f3db696e8e184ab8e1a04fdf8a88b5072f7fda9367e9c1",
}
SUPPORT = "d00ded20e082830f713a501fc85039e5dcb6f4b3a7cce2dac2d5cfc9ced4d553"
REVIEWED = {
    "EuclideanRamseySphericalProof.lean": "1e7a25c25ec82bd0d31ee1f0c72368521f86e06788c6e46a06250f7ec4f753cc",
    "FormulaHittingProof.lean": "5a5c1e5f217cc2b32bd8fabc90f20666a8e960d21e9aa2e0fbfb4b67a40e2e32",
    "GrothendieckElementaryExpansionProof.lean": "f2a67b9be2cf3d00bfd877afd68dfb97bfd700dd4fd3f309019bffefb05b16db",
    "ProjectionVolumeProof.lean": "471481b48e84ac3e2ec2467630f50f116df961a357b2c6cf13c921103935d2da",
}
FORBIDDEN = set("sorry sorryAx admit axiom axioms unsafe native_decide constant opaque".split())
TOKEN = re.compile(r"[\w']+|:=|=>|->|←|→|\S")
PAIRS = dict(zip("([{⟨⟪⌊⌈⟦", ")]}⟩⟫⌋⌉⟧", strict=True))
counts = {}


class Invalid(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Invalid(what)


def reject(test, tag):
    try:
        test()
    except Invalid:
        counts[tag] = counts.get(tag, 0) + 1
        return
    raise Invalid("accepted negative control " + tag)


def digest(s):
    return sha256(s.encode("utf-8")).hexdigest()


def source(s):
    """Replace nested comments and string contents with whitespace, keeping line breaks."""
    chars = list(s)
    i = level = 0
    quoted = False
    while i < len(s):
        if not quoted and s.startswith("/-", i):
            level += 1
            width = 2
        elif not quoted and s.startswith("-/", i):
            need(level > 0, "stray comment close")
            level -= 1
            width = 2
        elif level:
            width = 1
        elif not quoted and s.startswith("--", i):
            stop = s.find("\n", i)
            width = (len(s) if stop < 0 else stop) - i
        elif s[i] == '"':
            quoted = not quoted
            width = 1
        elif quoted:
            width = 2 if s[i] == chr(92) else 1
        else:
            i += 1
            continue
        for j in range(i, min(i + width, len(s))):
            if s[j] != "\n":
                chars[j] = " "
        i += width
    need(not level and not quoted, "unclosed comment or string")
    return "".join(chars)


def parse(raw, target=None):
    body = source(raw)
    tokens = TOKEN.findall(body)
    need(not FORBIDDEN.intersection(tokens), "forbidden declaration or tactic")
    need(not re.search(r"(?m)^\s*(?:#|macro\b|elab\b|syntax\b|run_cmd\b)", body),
         "unreviewed metaprogram")
    pending = []
    for t in tokens:
        if t in PAIRS:
            pending.append(PAIRS[t])
        elif t in PAIRS.values():
            need(pending and pending.pop() == t, "delimiter mismatch")
    need(not pending, "unclosed delimiters")
    deps, universes, scopes, seen = [], [], [], []
    for lineno, line in enumerate(body.splitlines(), 1):
        fields = line.strip().split()
        if not fields:
            continue
        if fields[:2] == ["noncomputable", "section"]:
            fields = fields[1:]
        op = fields[0]
        if op == "import":
            need(len(fields) == 2 and not scopes, "import syntax or order")
            deps.append(fields[1])
        if op == "universe":
            universes += fields[1:]
        if op in ("namespace", "section"):
            need(len(fields) in (1, 2), "scope syntax")
            scopes.append((op, fields[1] if len(fields) == 2 else ""))
        if op == "end":
            need(scopes and fields[1:] == scopes.pop()[1].split(), "mismatched end")
        if target and fields[:2] == ["theorem", target]:
            seen.append((lineno, [v for k, v in scopes if k == "namespace"]))
    need(not scopes, "unclosed namespace or section")
    if target:
        need(len(seen) == 1 and tokens.count(target) == 1, "missing, repeated or recursive target")
        start = tokens.index(target) - 1
        stop = tokens.index(":=", start)
        need(tokens[start] == "theorem" and tokens[stop + 1] == "by", "expected proof")
        need(tokens[stop + 2] != "end", "empty proof")
        signature = tokens[start:stop + 2]
        return deps, universes, *seen[0], signature
    return deps, tokens


def inspect(name, raw, live):
    ns, thm, first, last, univ, base, root, children = TARGETS[name]
    need("uncompiled_source" in raw, "missing status")
    deps, u, line, path, signature = parse(raw, thm)
    need(path == ["OAI", ns] and u == univ.split(), name + " scope drift")
    extra = [root + "." + x for x in children.split()]
    need(deps == list(base) + extra, name + " imports changed")
    need(digest(" ".join(signature)) == PINS[name], name + " signature drift")
    if live:
        ref = (REF / (name + ".lean")).read_text(encoding="utf-8")
        expected = TOKEN.findall("\n".join(ref.splitlines()[first - 1:last]))
        need(expected == signature, name + " signature vs reference")
        need(re.findall(r"(?m)^import (\S+)", ref) == list(base), name + " upstream imports")
        need(re.findall(r"(?m)^universe (.+)$", ref) == ([univ] if univ else []),
             name + " upstream universes")
        need("namespace " + ns in ref, "upstream namespace")
    return line, deps


def inventory():
    me = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for expr in ast.walk(me):
        need(not isinstance(expr, ast.Assert), "bare assertion")
        if isinstance(expr, ast.Constant):
            need(not isinstance(expr.value, (float, complex)), "inexact literal")
        if isinstance(expr, (ast.Import, ast.ImportFrom)):
            modules = [expr.module] if isinstance(expr, ast.ImportFrom) else [x.name for x in expr.names]
            need(all(m in sys.stdlib_module_names for m in modules), "nonstandard import")
    live = (ROOT / "refs").exists()
    print("uncompiled_source | upstream comparison", "live and pinned" if live else "skipped, pinned tokens only")
    for flaw in ["sorry", "axiom x : True", "admit", "native_decide", "Lean.sorryAx",
                 "(⟨)⟩", "namespace N\nend M", "/- /- -/", "section", "-/"]:
        reject(lambda: parse(flaw), "syntax")
    need(source("a/-x/-y-/z-/b").split() == ["a", "b"], "nested comments")
    roots = []
    for name, (_, target, *_) in TARGETS.items():
        raw = (ROOT / (name + "Proof.lean")).read_text(encoding="utf-8")
        line, deps = inspect(name, raw, live)
        need(digest(raw) == REVIEWED[name + "Proof.lean"], name + " source changed")
        roots += deps
        mark = "theorem " + target
        front, rest = raw.split(mark)
        for mutation in [mark + " (extra : True)" + rest, mark + "_other" + rest,
                         "/- " + mark + rest + " -/", mark + rest.replace(":= by", ":= by\n  sorry", 1),
                         mark + rest.replace(":= by", ":= by\n  exact " + target, 1)]:
            reject(lambda: inspect(name, front + mutation, False), "signature")
        print(name, "line", line, target, "signature OK, additional imports", len(deps)-len(TARGETS[name][5]))
    graph, manifest = {}, []
    names = {value[1] for value in TARGETS.values()}
    for p in sorted((ROOT / "OAI").rglob("*.lean")):
        rel = p.relative_to(ROOT)
        module = ".".join(rel.with_suffix("").parts)
        raw = p.read_text(encoding="utf-8")
        need(raw.startswith("-- uncompiled_source | openai/math, lean/" + str(rel)), str(rel))
        try:
            deps, tokens = parse(raw)
        except Invalid as e:
            raise Invalid(f"{rel} {e}") from e
        need(not names.intersection(tokens), "target found in support")
        graph[module] = deps
        manifest.append(str(rel) + "=" + digest(raw))
    seen = set()

    def visit(m, chain):
        if m == "Mathlib" or m.startswith(("Mathlib.", "Lean.")):
            return
        need(m in graph and m not in chain, "missing or circular " + m)
        if m not in seen:
            for d in graph[m]:
                visit(d, chain | {m})
            seen.add(m)

    for m in roots:
        visit(m, set())
    need(seen == set(graph) and digest("\n".join(manifest)) == SUPPORT, "support inventory")
    print("acyclic support closure", len(seen), "modules, zero target references")


def order_check(n, s, m, h):
    need(n >= 1 and s >= 1 and 1 <= m <= s + 1, "state bound")
    need(s * (s + 1) == 2 * comb(s + 1, 2) <= 2 * s**2, "choose estimate")
    need(h < (n-1)*comb(m, 2)+m, "multiplicity")
    need(h <= (n-1)*s**2 + s <= n*s**2 < 2*n*s**2, "order or truncation")


def jet(letter, x):
    return [sum((Q((-1)**(r-q-1), r * letter**(r-q)) * x[q] for q in range(r)), Q(0))
            for r in range(len(x))]


def hit(x, h, value):
    need(len(x) > h and not any(x[:h]) and x[h] == value != 0, "wrong first nonzero row")


def formula():
    # Count all ordered binary formula shapes by scalar leaves, variables and states.
    trees = {1: {(1, 1): 1, (0, 2): 1}}
    for leaves in range(2, 15):
        result = {}
        for a in range(1, leaves):
            for (l, m), p in trees[a].items():
                for (t, r), q in trees[leaves-a].items():
                    key = l+t, m+r
                    result[key] = result.get(key, 0) + 2*p*q
        trees[leaves] = result
    for l, cases in trees.items():
        size = 2*l-1
        for (scalar, m), c in cases.items():
            need(m + scalar == size + 1 and (size <= 1) == (l == 1), "leaf count")
            need(c == comb(2*l-2, l-1)//l * 2**(l-1) * comb(l, scalar), "tree count")
    reject(lambda: need(2 + 1 == 1 + 1, "wrong scalar cost"), "formula")
    for a in (-5, -1, 1, 7):
        need(a * 1 != 0, "exceptional scalar")
    reject(lambda: hit([0], 0, 1), "formula")
    trials = 0
    for n, s in product(range(1, 25), range(1, 65)):
        for m in range(1, s+2):
            h = (n-1)*comb(m, 2) + m - 1
            order_check(n, s, m, h)
            trials += 1
            if (n, s) != (1, 1):
                need(2 <= n*s and 2*n*s**2 == 2*(n*s**2), "ordinary branch")
    reject(lambda: order_check(1, 1, 2, 2), "formula")
    reject(lambda: order_check(2, 1, 3, 4), "formula")
    for a, q in product(range(1, 7), range(10)):
        x = [int(j == q) for j in range(13)]
        y = jet(a, x)
        need(y[0] == 0 and all(a*r*y[r] + (r-1)*y[r-1] == x[r-1] for r in range(1, 13)),
             "letter derivative")
    x = [1] + [0]*11
    linear = [u-2*v for u, v in zip(jet(1, x), jet(2, x))]
    comm = [u-v for u, v in zip(jet(1, jet(2, x)), jet(2, jet(1, x)))]
    hit(linear, 2, Q(-1, 4))
    hit(comm, 3, Q(-1, 24))
    reject(lambda: hit(comm, 3, Q(1, 24)), "formula")
    reject(lambda: hit(linear[:2], 2, Q(-1, 4)), "formula")
    for n in range(1, 11):
        poles = range(1, n+1)
        coeff = [Q((-i)**(n-1), prod(j-i for j in poles if j != i)) for i in poles]
        col = [sum(c*v for c, v in zip(coeff, row)) for row in zip(*(jet(i, x) for i in poles))]
        hit(col, n, Q(1, n*factorial(n)))
    print("hitting", trials, "order bounds, trees through 14 leaves, 60 jets, 10 sharp examples")


def ratio(d, exponent):
    f, g = factorial(d), factorial(d-1)
    K, B = Q(1, f*f), Q((d+1)**2, (f*g)**(2*d))
    C = Q((2*d+1)*(2*d)**(2*d), factorial(2*d))
    R = B / (K**exponent * C)
    need(R == Q((d+1)**2 * comb(2*d, d), (2*d+1)*2**(2*d)), "normalization")
    need(C > 0 and K > 0 and (R > 1) == (B > C*K**exponent), "clear denominators")
    return R


def support(v):
    return sum(max(0, -x) for x in v) + max(0, sum(v))


def projection():
    for d in range(1, 19):
        ratio(d, 2*d-1)
    r = ratio(10, 19)
    need(comb(20, 10) == 184756 and 121*184756 == 22355476 and 21*2**20 == 22020096,
         "projection integers")
    need(22355476-22020096 == 335380 and r == Q(22355476, 22020096) > 1, "gap")
    need(ratio(9, 17) == Q(4862000, 4980736) < 1, "dimension control")
    reject(lambda: ratio(10, 20), "projection")
    reject(lambda: need(ratio(9, 17) > 1, "dimension"), "projection")
    reject(lambda: need(r == Q(22355475, 22020096), "off by one"), "projection")
    for d in range(1, 5):
        vertices = [tuple(x+t for x in z) for z in product((-1, 0), repeat=d) for t in (0, 1)]
        for v in product(range(-2, 3), repeat=d):
            dot = max(sum(a*b for a, b in zip(v, u)) for u in vertices)
            need(dot == support(v) and 2*dot == sum(map(abs, v))+abs(sum(v)), "support")
        for u in product(range(-3, 4), repeat=d):
            # Half-integer grid in B_d including cell overlaps.
            feasible = min(u) >= -2 and max(u) <= 2 and max(u)-min(u) <= 2
            cells = int(-2 <= min(u) and max(u) <= 0)
            cells += sum(0 <= t <= 2 and t-2 <= min(u) and max(u) <= t for t in u)
            need(feasible == (cells > 0), "tile cover")
            need(cells <= 1 or 0 in u or len(set(u)) < d, "tile overlap")
    reject(lambda: need(support((1, -2)) == 2+abs(1-2), "slope sign"), "projection")
    print("projection 22355476/22020096 > 1, gap 335380, support and tile grids through d=4")


def fract(x):
    return x - (x // 1)


def sqnorm(v):
    return sum(t*t for t in v)


def color(w, p, bins, divisor):
    return tuple((bins*fract(Q(a*sqnorm(p), divisor))) // 1 for a in w)


def distinguish(w, copy, bins, divisor):
    labels = [color(w, v, bins, divisor) for v in copy]
    need(len(set(labels)) > 1, "monochromatic copy")


def ramsey():
    trials = 0
    for s in range(1, 26):
        m = 2*s + 1
        need(m**s >= 2 and Q(s, m) < Q(1, 2), "color budget")
        for z in range(-2*s, 2*s+1):
            need(abs(m*(Q(1, 2)-z)) > s, "integer separation")
        for t in range(-4*m, 4*m+1):
            x = Q(t, 2*m)
            y = x + Q(1, 4*m) - 3
            a, b = fract(x), fract(y)
            need(0 <= a < 1 and 0 <= b < 1, "fractional part")
            need(0 <= (m*a)//1 == (m*b)//1 < m and abs(m*(a-b)) < 1, "bin diameter")
        if s <= 4:
            codes = {sum(x*m**i for i, x in enumerate(v))
                     for v in product(range(m), repeat=s)}
            need(len(codes) == m**s and max(codes) == m**s-1, "color encoding")
    for s in range(3, 10):
        w = (Q(1, 2), -1, Q(1, 2)) + (0,)*(s-3)
        for p, q, u in product(range(-4, 5), range(-3, 4), [(3, 4, 5), (-5, 12, 13), (1, 0, 1)]):
            a, b, c = u
            copy = [(Q(p, 3)+Q(i*a, c), Q(q, 2)+Q(i*b, c)) for i in range(s)]
            need(sum(w) == 0 and all(sum(x*y for x, y in zip(w, col)) == 0
                                      for col in zip(*copy)), "affine dependence")
            need(sum(x*sqnorm(z) for x, z in zip(w, copy)) == 1, "normalized weights")
            for j, v in enumerate(copy):
                ds = [sqnorm(tuple(t-k for t, k in zip(z, v))) for z in copy]
                need(ds == [(i-j)**2 for i in range(s)], "congruence")
                need(sum(x*d for x, d in zip(w, ds)) == 1, "transport")
            xs = [x*sqnorm(z)/Q(2) for x, z in zip(w, copy)]
            ys = [x*sqnorm(copy[0])/Q(2) for x in w]
            N = sum(x//1-y//1 for x, y in zip(xs, ys))
            need(sum(fract(x)-fract(y) for x, y in zip(xs, ys)) == Q(1, 2)-N, "floor sum")
            distinguish(w, copy, 2*s+1, 2)
            trials += 1
    w = (Q(1, 2), -1, Q(1, 2))
    shifted = [(Q(i, 2),) for i in (1, 3, 5)]
    distinguish(w, shifted, 7, 2)
    reject(lambda: distinguish(w, shifted, 7, 1), "ramsey")
    reject(lambda: distinguish(w, shifted, 1, 2), "ramsey")
    reject(lambda: need(Q(3, 6) < Q(1, 2), "weak margin"), "ramsey")
    reject(lambda: distinguish((1, 1, 1), [(0,), (1,), (2,)], 7, 1), "ramsey")
    print("ramsey", trials, "congruent copies, 25 half-integer bounds, negative floors")


def rank(cols):
    # Column reduction in a sparse rational basis, indexed by pivot row.
    basis = {}
    for col in cols:
        v = {j: Q(c) for j, c in enumerate(col) if c}
        while v:
            j = min(v)
            if j not in basis:
                basis[j] = {k: c / v[j] for k, c in v.items()}
                break
            scale = v[j]
            for k, c in basis[j].items():
                v[k] = v.get(k, Q(0)) - scale*c
                if not v[k]:
                    del v[k]
    return len(basis)


def split_sequence(a, b, shear, corrupt=False):
    # Columns of i, r and p for 0 -> A -> A+B -> B -> 0.
    std = [tuple(int(i == j) for i in range(a+b)) for j in range(a+b)]
    columns = [v[:a] + tuple((i+j+1)*shear for j in range(b)) for i, v in enumerate(std[:a])]
    r = lambda v: v[:a]
    p = lambda v: tuple(v[a+j]-sum(v[i]*columns[i][a+j] for i in range(a)) for j in range(b))
    if corrupt:
        columns[0] = std[a]
    need(all(r(v) == std[i][:a] and not any(p(v)) for i, v in enumerate(columns)), "split")
    need(rank(columns) == a and rank(map(p, std)) == b and rank(columns)+rank(map(p, std)) == a+b,
         "exactness ranks")


def cutoff(n, d, q):
    need(n <= q and d <= q and d+1 <= q, "cutoff misses a joining cell")


def globular():
    for n, d in product(range(41), repeat=2):
        cutoff(n, d, max(n, d+1))
        need((d+1 <= n+1) == (d <= n), "loop shift")
    reject(lambda: cutoff(2, 5, 5), "globular")
    reject(lambda: cutoff(7, 1, 2), "globular")
    for a, b, s in product(range(7), range(6), (-2, 0, 3)):
        split_sequence(a, b, s)
    reject(lambda: split_sequence(2, 1, 1, True), "globular")
    # Finite square transfer on a single boundary fiber. The maps of d-cells
    # and (d+1)-cells commute with both faces. Copy labels give the quotient.
    for size, mult in product(range(1, 8), range(1, 5)):
        xs = range(size)
        ys = list(product(xs, range(mult)))
        inc = lambda x: (x, 0)
        ret = lambda y: y[0]
        alpha = lambda x: size-1-x
        beta = lambda y: (alpha(y[0]), mult-1-y[1])
        j = lambda x: (x, mult-1)
        need(all(ret(inc(x)) == x and beta(inc(x)) == j(alpha(x)) for x in xs), "square")
        joins = [(u, v) for u in ys for v in ys if ret(u) == ret(v)]
        above = {(beta(u), beta(v)): (u, v) for u, v in joins}
        need(len(above) == len(joins), "join lift")
        for y in ys:
            z = beta(y)
            w = ret(z)
            x = alpha(w)
            need(above[(j(w), z)] == (inc(x), y) and ret(y) == x, "endpoint reflection")
        need({ret(u) for u in ys} == {ret(inc(x)) for x in xs}, "quotient surjectivity")
    # A new class at the first untested degree is killed by r but fixed by no i r.
    for n in range(7):
        for d in range(n+3):
            domain = tuple(range(2))
            codomain = tuple(range(2 + int(d == n+2)))
            incl = lambda j: j
            retr = lambda j: j % 2
            need(all(retr(incl(j)) == j for j in domain), "left inverse")
            def right_inverse():
                need(all(incl(retr(j)) == j for j in codomain), "right inverse")
            if d <= n+1:
                right_inverse()
            else:
                reject(right_inverse, "globular")
    print("globular 1681 cutoffs, 126 split rational sequences, 28 finite fiber squares")


def main():
    inventory()
    formula()
    projection()
    ramsey()
    globular()
    print("rejected", sum(counts.values()), "mutations", *[f"{k}={v}" for k, v in sorted(counts.items())])
    print("PASS static and finite checks only | no elaboration or kernel check")


if __name__ == "__main__":
    try:
        main()
    except (Invalid, OSError, ValueError, IndexError) as error:
        sys.exit("FAIL " + str(error))
