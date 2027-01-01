#!/usr/bin/env python3
"""Static source audit and independent exact finite calculations. No Lean invocation."""
import ast
import hashlib
import io
import math
import re
import tokenize
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from typing import NamedTuple


ROOT = Path(__file__).resolve().parent
FIL = "IntegralSpectralGestalten"
WEIL = "WeilLiPolyaObstructions"
SKI = "NonErasingSKICube"
DIGESTS = {
    FIL: "095c05be5e3057f8860cdbac80a8d0b05afb95ddd50f0637934fabf5b28c4f85",
    WEIL: "edace045bbd25cd806e99884fb93c6d39bd190a703b796e4d3075049477164b7",
    SKI: "154fd0098c60ae6b3e31b306f959784ac58dad066ff33aa07d7dbb0fa3cd28d2",
}


class Failure(ValueError):
    pass


def check(ok, label):
    if not ok:
        raise Failure(label)


def python_syntax(raw):
    """Check this verifier's stdlib imports, tokens and optimisation independence."""
    items = list(tokenize.tokenize(io.BytesIO(raw).readline))
    check(not any(t.type == tokenize.ERRORTOKEN for t in items), "Python tokens")
    tree = ast.parse(raw)
    expected = {"ast", "hashlib", "io", "math", "re", "tokenize",
                "fractions", "itertools", "pathlib", "typing"}
    imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports.extend(a.name for a in node.names)
        if isinstance(node, ast.ImportFrom):
            check(node.level == 0, "relative import")
            imports.append(node.module)
        check(not isinstance(node, ast.Assert), "optimisation removes assertion")
        if isinstance(node, ast.Name):
            check(node.id not in {"__debug__", "eval", "exec", "compile", "__import__"},
                  "dynamic code or mode dependency")
        if isinstance(node, ast.Constant):
            check(type(node.value) not in (float, complex), "inexact Python literal")
    check(len(imports) == len(expected) and set(imports) == expected, "Python imports")


# Restricted grammar for these three files, including only full-line comments.
# Parse command boundaries and nested token groups. Leave term elaboration to Lean.
WORD = re.compile(r"[A-Za-z_αβℂℕℚℝℤ][A-Za-z_0-9'₁₂]*|[0-9]+|<;>|:=|=>|"
                  r"[(){}\[\]⟨⟩,.?!:;+*/^|<>=¬·←→↔∀∃∈∑∘∧∨≠≤⊢-]")
BAN = set("""sorry sorryAx admit axiom axioms constant constants native_decide
    unsafe partial implemented_by local instance opaque extern proof_wanted
    set_option macro syntax elab run_tac run_cmd run_elab initialize
    builtin_initialize meta noncomputable deriving attribute include
    notation scoped command tactic exact? by_cases?""".split())
COMMANDS = {"def", "abbrev", "inductive", "structure", "theorem"}
CLOSE = dict(zip("([{⟨", ")]}⟩"))


class Decl(NamedTuple):
    kind: str
    head: tuple
    body: tuple
    source: str


def lex(line):
    off = 0
    while off < len(line):
        if line[off] == " ":
            off += 1
            continue
        m = WORD.match(line, off)
        check(m is not None, "unsupported token in " + line)
        token = m.group()
        check(token not in BAN, "forbidden token " + token)
        yield token
        off = m.end()


def grouped(tokens):
    stack = [("", [])]
    for token in tokens:
        if token in CLOSE:
            stack.append((token, []))
        elif token in CLOSE.values():
            check(len(stack) > 1 and CLOSE[stack[-1][0]] == token, "closing delimiter")
            left, children = stack.pop()
            stack[-1][1].append((left, tuple(children), token))
        else:
            stack[-1][1].append(token)
    check(len(stack) == 1, "open delimiter")
    return tuple(stack[0][1])


def parse(name, raw):
    source = raw.decode("utf-8")
    check(source.startswith("-- uncompiled_source\n-- NO_FORCED_LINK."), "status")
    check(not any(x in source for x in ("\r", "\t", "/-", "-/", "/" + "home/", "\u2013", "\u2014")),
          "source hygiene")
    blocks = []
    for line in source.split("\n"):
        if not line or line.startswith("--"):
            continue
        check("--" not in line, "inline comment")
        if not line.startswith(" "):
            blocks.append([])
        check(blocks, "orphan line")
        blocks[-1].append(line)
    check(blocks[:2] == [["import Mathlib"], ["namespace " + name]]
          and blocks[-1:] == [["end " + name]], "module header or end")
    decls = {}
    for block in blocks[2:-1]:
        tokens = [t for line in block for t in lex(line)]
        check(len(tokens) > 2 and tokens[0] in COMMANDS, "command")
        kind, ident = tokens[:2]
        check(ident not in decls and re.fullmatch("[A-Za-z][A-Za-z0-9_]*", ident),
              "declaration name")
        check(not set(tokens[1:]) & (COMMANDS | {"namespace", "end", "import"}), "nested command")
        terms = grouped(tokens[2:])
        sep = next((i for i, t in enumerate(terms) if t in (":=", "where", "|")), -1)
        check(sep >= 0 and sep + 1 < len(terms), "empty declaration")
        head, body = terms[:sep], terms[sep:]
        if kind == "theorem":
            check(":" in head and body[:2] == (":=", "by") and len(body) > 2,
                  "proof body " + ident)
        if kind in {"structure", "inductive"}:
            check(body[0] == "where", "constructor list")
        decls[ident] = Decl(kind, head, body, "\n".join(block))
    return decls


def audited(name, raw):
    decls = parse(name, raw)
    check(hashlib.sha256(raw).hexdigest() == DIGESTS[name], "source changed " + name)
    return decls


def values(pattern, text):
    return [Q(s.replace(" ", "")) for s in re.findall(pattern, text)]


def formula(expression):
    """Read the scalar arithmetic subset, with rational division and natural powers."""
    tree = ast.parse(" ".join(expression.split()).replace("^", "**"), mode="eval")

    def scalar(node, env):
        if isinstance(node, ast.Name) and node.id in env:
            return Q(env[node.id])
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return Q(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -scalar(node.operand, env)
        if isinstance(node, ast.BinOp):
            a, b = scalar(node.left, env), scalar(node.right, env)
            if isinstance(node.op, ast.Add):
                return a+b
            if isinstance(node.op, ast.Sub):
                return a-b
            if isinstance(node.op, ast.Mult):
                return a*b
            if isinstance(node.op, ast.Div):
                check(b != 0, "zero denominator")
                return a/b
            if isinstance(node.op, ast.Pow):
                check(b.denominator == 1 and 0 <= b <= 4, "power outside test range")
                return a**int(b)
        raise Failure("unsupported arithmetic")
    return lambda **env: scalar(tree.body, env)


def rhs(d, name):
    return d[name].source.split(":=", 1)[1].strip()


def filtration(d):
    rows = re.findall(r"!\[([0-9]+), ([0-9]+)\]", d["threeCuts"].source)
    mid, pole, zero = [tuple(map(int, row)) for row in rows]
    loop = [zero, mid, pole, zero]
    jumps = []
    for p, q in zip(loop, loop[1:]):
        def rank(i, j):
            return sum(a >= i and b >= j for a, b in zip(p, q))
        legs = []
        for i, j in product(range(3), repeat=2):
            count = rank(i, j) - rank(i + 1, j) - rank(i, j + 1) + rank(i + 1, j + 1)
            check(count == list(zip(p, q)).count((i, j)), "mixed difference")
            legs.extend([j - i] * count)
        jumps.append(sorted(legs))
        for order in (q, q[::-1]):
            check(sum(b - a for a, b in zip(p, order)) == sum(legs), "matching")
    check(jumps == [[1, 1], [-1, 1], [-2, 0]], "leg positions")
    degrees = list(map(sum, jumps))
    check(degrees + [sum(degrees)] == [2, 0, -2, 0]
          == values(r" = (-?\d+)", d["three_cut_degrees"].source), "closed loop")
    check(sum([1]) - sum([0]) == 1 and "defect openLeg 1 = 1" in d["open_leg_failure"].source,
          "open leg")
    check(sum([]) == 0 and "no_cuts" in d and "no_lines" in d, "minimality")

    def matrix(name):
        return tuple(values(r"-?\d+", d[name].source.split("⟨")[1]))

    def transpose(x):
        return x[0], x[2], x[1], x[3]

    def mul(x, y):
        return tuple(sum(x[2*i+k]*y[2*k+j] for k in range(2))
                     for i, j in product(range(2), repeat=2))

    def tr(x):
        return x[0] + x[3]

    def pair(x, y):
        return tr(mul(transpose(x), y))

    unit, rot = matrix("unit11"), matrix("rotation")
    check(unit == (1, 0, 0, 0) and pair(unit, unit) == 1, "normalisation")
    check(rot == (0, -1, 1, 0) and (tr(mul(rot, rot)), pair(rot, rot)) == (-2, 2),
          "transpose control")
    sample = [unit, rot, (Q(-1, 3), Q(5, 7), Q(2), Q(0))]
    for u, x, y in product(sample, repeat=3):
        check(pair(mul(u, x), y) == pair(x, mul(transpose(u), y)), "left adjoint")
        check(pair(mul(x, u), y) == pair(x, mul(y, transpose(u))), "right adjoint")
        check(pair(x, x) == sum(s*s for s in x) >= 0, "trace squares")
    for e in (Q(0), Q(1), Q(2), Q(-1, 2)):
        diag = (-e, 0, 0, e)
        check(tr(diag) == 0 and pair(diag, diag) == 2*e**2, "height")
    neg = formula(rhs(d, "negativePair"))
    check(neg(x=1, y=1) == -1 < 0 and "negativePair 1 1 = -1" in d["negative_unit"].source,
          "negative normalisation")
    for u, x, y in product((Q(-1, 3), Q(0), Q(1)), repeat=3):
        check(neg(x=u*x, y=y) == neg(x=x, y=u*y) and neg(x=x*u, y=y) == neg(x=x, y=y*u), "scalar adjoints")


def real_roots(coeffs):
    """Sturm variations at the two infinities, in increasing coefficient order."""
    poly = list(map(Q, coeffs))
    chain = [poly, [i * poly[i] for i in range(1, len(poly))]]
    while True:
        rem, div = chain[-2][:], chain[-1]
        while len(rem) >= len(div):
            k, factor = len(rem)-len(div), rem[-1]/div[-1]
            for i, c in enumerate(div):
                rem[i+k] -= factor*c
            while rem and not rem[-1]:
                rem.pop()
        if not rem:
            break
        chain.append([-x for x in rem])

    def variations(side):
        signs = [p[-1] * side**(len(p)-1) > 0 for p in chain]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    check(len(chain[-1]) == 1, "unexpected repeated root")
    return variations(-1)-variations(1)


def spectral(d):
    def weil(q, a, v):
        power = (2, a, a*a-2*q)
        return sum(x*y*q**min(i, j)*power[abs(i-j)]
                   for i, x in enumerate(v) for j, y in enumerate(v))

    first_form = formula(rhs(d, "weilOne"))
    second_form = formula(rhs(d, "weilTwo").replace("weilOne q a x y", "prior"))

    def test(q, a, v):
        x, y, z = v
        u, w = x-q*z, y+a*z
        full = weil(q, a, v)
        given = first_form(q=q, a=a, x=x, y=y)
        check(given == weil(q, a, (x, y)), "first form source")
        check(second_form(q=q, a=a, x=x, y=y, z=z, prior=given) == full, "second form source")
        check(full == weil(q, a, [u, w]), "Weil reduction")
        check(2*full == (2*u+a*w)**2+(4*q-a*a)*w*w, "Weil squares")
        check(weil(q, a, [-a, 2]) == 2*(4*q-a*a), "Weil converse")
        return full

    check("weilTwo 5 (-3) 5 3 1 = 0" in d["curve_tests"].source and
          test(5, -3, (5, 3, 1)) == 0, "Weil kernel")
    for vec in product([Q(-3), Q(-1, 2), Q(0), Q(1), Q(2), Q(5)], repeat=3):
        first, second = test(5, -3, vec), test(5, 2, vec)
        check(min(first, second, first+second) >= 0, "curve positivity")

    text = d["off_line_pair"].source
    q, alpha, beta = Q(4), Q(11, 5), Q(20, 11)
    check(alpha*beta == q and beta**2 < q < alpha**2, "reciprocal split")
    r, s = (1/(1-x*x/q) for x in (alpha, beta))
    rho = formula(rhs(d, "rho"))
    li = formula(rhs(d, "liPair").replace("rho q α", "r").replace("rho q β", "s"))
    check(rho(q=q, α=alpha) == r and rho(q=q, α=beta) == s, "transformed coordinates")
    check(r+s == 1 and r < Q(1, 2) < s, "reflection")
    det = 4*q-(alpha+beta)**2
    lam = sum(1-(1-1/t)**1 for t in (r, s))
    check(li(r=r, s=s, n=1) == lam, "Li definition")
    check(lam == 2-(alpha**2+beta**2)/q == det/q < 0, "Li sign")
    check(test(q, alpha+beta, (-(alpha+beta), 2, 0)) == 2*det < 0, "negative Weil test")
    check([r, s, det, lam] == values(r" = (-?\d+ / \d+)", text)
          == [Q(-100, 21), Q(121, 21), Q(-441, 3025), Q(-441, 12100)], "Li fractions")

    seq = [11, 25, 29, 25, 11]
    gaps = [b*b-a*c for a, b, c in zip(seq, seq[1:], seq[2:])]
    check(gaps == [306, 216, 306] == values(r" = (\d+)", d["turan_differences"].source),
          "Turan gaps")

    def window(n, i):
        return [math.comb(n, j)*seq[i+j] for j in range(n+1)]

    def evaluate(p, x):
        return sum(c*x**i for i, c in enumerate(p))

    brackets = re.findall(r"have h := cubic_signs (.*)", d["cubic_windows"].source)
    check(len(brackets) == 2, "cubic windows")
    polys = re.findall(r"fun z => ([^)]*)", d["cubic_windows"].source)
    check(len(polys) == 2, "two cubics")
    expected = [[-106, 9, -2, 11], [-4345, 90, Q(-9, 8), 25]]
    for j, row in enumerate(brackets):
        inputs = values(r"-?\d+(?: / \d+)?", row)
        coeffs, endpoints = inputs[:4], inputs[4:]
        check(coeffs == window(3, j) and real_roots(coeffs) == 3, "cubic roots")
        check(all(x < y for x, y in zip(endpoints, endpoints[1:])), "interval order")
        signs = [evaluate(coeffs, x) for x in endpoints]
        given = formula(polys[j])
        check([given(z=x) for x in endpoints] == signs, "cubic source")
        check(signs == expected[j] and all(a*b < 0 for a, b in zip(signs, signs[1:])),
              "cubic endpoint signs")
    quartic = window(4, 0)
    check(quartic == [11, 100, 174, 100, 11] and real_roots(quartic) == 2, "quartic")
    reduced = [quartic[2]-2*quartic[4], quartic[3], quartic[4]]
    check(reduced == [152, 100, 11] and [evaluate(reduced, t) for t in (-2, 0)] == [-4, 152],
          "reciprocal quadratic")
    raw_poly = d["quartic_failure"].source.split("fun z => ", 1)[1].split(") := by", 1)[0]
    weighted = d["multiplier_obstruction"].source.rsplit("fun z => ", 1)[1].split(") := by", 1)[0]
    fourth, transformed = formula(raw_poly), formula(weighted)
    for x in (Q(-3), Q(-1), Q(1, 3), Q(1), Q(2)):
        check(fourth(z=x) == transformed(z=x) == evaluate(quartic, x), "quartic source")
        check(evaluate(quartic, x) == x*x*evaluate(reduced, x+1/x), "reciprocal substitution")
        check(evaluate([1, 4, 6, 4, 1], x) == (1+x)**4, "multiplier input")


def ski(d):
    # A pair denotes application. Data are integers, heads are letters.
    def leaves(t):
        return leaves(t[0])+leaves(t[1]) if isinstance(t, tuple) else [t]

    def app(*args):
        t = args[0]
        for arg in args[1:]:
            t = (t, arg)
        return t

    def recover(rule, y):
        if rule == "I":
            return app(rule, y)
        if rule == "B":
            return app(rule, y[0], y[1][0], y[1][1])
        if rule == "C":
            return app(rule, y[0][0], y[1], y[0][1])
        if rule == "W":
            return app(rule, y[0][0], y[0][1])
        return app(rule, y[0][0], y[1][0], y[0][1])

    check("I_undo ps t = x" in d["conservation_cube"].source, "undo law")
    for f, g, x in product([0, 1, (0, 1), ("I", 1)], repeat=3):
        for rule, args, out in (
            ("I", [x], x), ("B", [f, g, x], (f, (g, x))),
            ("C", [f, g, x], app(f, x, g)), ("W", [f, x], app(f, x, x)),
            ("S", [f, g, x], ((f, x), (g, x))),
        ):
            src = app(rule, *args)
            extra = leaves(x) if rule in "WS" else []
            check(recover(rule, out) == src, "inverse " + rule)
            for ctx in (lambda t: t, lambda t: (t, 1), lambda t: (0, t)):
                left, right = leaves(ctx(src)), leaves(ctx(out))
                check(len(right)+1 == len(left)+len(extra), "leaf balance")
                for a in (0, 1):
                    check(right.count(a) == left.count(a)+extra.count(a), "atom balance")
    check(leaves(app("K", 1, 0)).count(0) == 1 and leaves(1).count(0) == 0, "lost atom")
    cases = re.findall(r"kSource f (\d+) i\)\) (\d+)", d["ternary_widths"].source)
    check(cases == [("3", "1"), ("3", "2"), ("27", "4"), ("27", "5")], "K cases")
    for m in [0, 1, 2, 3, 4, 5, 8, 27, 32, 33]:
        states = {app("K", 1, x) for x in range(m)}
        check(len(states) == m and len({s[0][1] for s in states}) == min(m, 1), "K fibre")
        for b in range(7):
            codes = {(s[0][1], s[1] % (2**b)) for s in states}
            reconstructed = {app("K", f, v) for f, v in codes}
            check((len(codes) == m) == (m <= 2**b) == (reconstructed == states), "bit width")
    check((3-1).bit_length() == 2 and (27-1).bit_length() == 5, "minimal widths")


def mutations(files):
    count = 0

    def reject(f, *args):
        nonlocal count
        try:
            f(*args)
        except Failure:
            count += 1
            return
        raise Failure("accepted mutation " + f.__name__)

    for name, raw in files.items():
        for token in ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
                      "partial", "local instance", "sorryAx", "set_option", "run_tac"):
            reject(parse, name, raw.replace(b":= by", b":= by " + token.encode(), 1))
        reject(parse, name, raw.replace(b"import Mathlib", b"import Std"))
        reject(parse, name, raw.replace(b"import Mathlib", b"import Mathlib\nimport Std"))
        reject(parse, name, raw.replace(b"uncompiled_source", b"compiled"))
        reject(parse, name, raw.replace(b":= by", b":= by (", 1))
        reject(audited, name, raw + b"\n")
    for name, old, new, calc in [
        (FIL, "![0, 2]", "![0, 3]", filtration),
        (FIL, "0, -1, 1, 0", "0, -2, 1, 0", filtration),
        (WEIL, "-441 / 12100", "441 / 12100", spectral),
        (WEIL, "75 87 25", "76 87 25", spectral),
        (WEIL, "2 * q * a * y", "3 * q * a * y", spectral),
        (WEIL, "174 * z", "175 * z", spectral),
        (SKI, "27 i)) 4", "27 i)) 5", ski),
    ]:
        edit = files[name].replace(old.encode(), new.encode(), 1)
        check(edit != files[name], "mutation target")
        reject(audited, name, edit)
        reject(calc, parse(name, edit))
    reject(python_syntax, Path(__file__).read_bytes()+b"\nassert True\n")
    return count


def main():
    python_syntax(Path(__file__).read_bytes())
    files = {n: (ROOT/(n+".lean")).read_bytes() for n in DIGESTS}
    for name, verify in ((FIL, filtration), (WEIL, spectral), (SKI, ski)):
        decls = audited(name, files[name])
        verify(decls)
        proofs = sum(x.kind == "theorem" for x in decls.values())
        print(f"{name} PASS declarations={len(decls)} theorems={proofs} import=Mathlib")
    print("PASS degrees=2,0,-2 open=1 negative=-1 rotation=-2,2")
    print("PASS Weil kernel=(5,3,1) Li=-441/12100 real_roots=3,3,2")
    print("PASS I,B,C,W,S contexts K widths=2,5")
    print(f"PASS rejected_mutations={mutations(files)} uncompiled_source NO_FORCED_LINK")


if __name__ == "__main__":
    try:
        main()
    except (Failure, OSError, UnicodeError, SyntaxError) as err:
        print("FAIL", err)
        raise SystemExit(1) from None
