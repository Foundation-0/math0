#!/usr/bin/env python3
"""Static contract checks and finite arithmetic tests for uncompiled_source.

Run directly from any directory. The optional local openai/math references
provide a second comparison against the pinned contract immediately below.
No parser in this script performs Lean elaboration or checks a proof term.
"""

import ast
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, product
from math import factorial, isqrt
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
REFERENCES = ROOT.joinpath("refs", "openai_math", "lean", "ComparatorChallenges")
HAD, PERM, HIL, TRACE, DIRECT = (
    "HadamardCubeFiber", "PartialPermutation", "HilbertCrouzeix",
    "TraceIdealTransportSupport", "DirectCrouzeix",
)
FILES = (HAD, PERM, HIL, TRACE)
# Comparator file, SHA-256 of source, SHA-256 of the scoped interface,
# declaration names in source order (stars mark the target statements).
CONTRACTS = {
    'HadamardCubeFiber': (
        "9f412781be8b38c88a6efb3a4528d4c990071a233cd931612d4710213d6366a1",
        "aad5be6d541546a2cebc2353fc15ef6fb62da48379b67ba136ff0d3b483418ce",
        "OAI.HadamardSix.Index "
        "OAI.HadamardSix.Matrix6 "
        "OAI.HadamardSix.Unimodular "
        "OAI.HadamardSix.IsComplexHadamard "
        "OAI.HadamardSix.entrywiseSquare "
        "OAI.HadamardSix.cubeFiber "
        "OAI.HadamardSix.rowRatio "
        "*OAI.HadamardSix.rowRatio_cubeFiber_sum_zero ",
        ['open scoped BigOperators Matrix'],
    ),
    'PartialPermutation': (
        "b4a79c0885d12cac3b96953267880e30366e7a0d99b29aadd05e45b00805431f",
        "3e544f7d49fffeada67d3357b206d307c98dcc4b3adaf27f389c52ac2b3124c3",
        "OAI.PartialPermutation.IsUnitary "
        "OAI.PartialPermutation.hsNormSq "
        "OAI.PartialPermutation.complexFourier "
        "OAI.PartialPermutation.componentSimple "
        "OAI.PartialPermutation.components_finite "
        "OAI.PartialPermutation.regularRep "
        "OAI.PartialPermutation.IrreducibleIndex "
        "OAI.PartialPermutation.irreducibleIndex_fintype "
        "OAI.PartialPermutation.irreducibleSpace "
        "OAI.PartialPermutation.irreducibleDegree "
        "OAI.PartialPermutation.mass "
        "OAI.PartialPermutation.LeftCosetCap "
        "OAI.PartialPermutation.blockSubgroup "
        "OAI.PartialPermutation.inverseDegreeSum "
        "OAI.PartialPermutation.symmetricInverseDegreeSum "
        "OAI.PartialPermutation.symmetricDegreeConstant "
        "OAI.PartialPermutation.ComplementaryCosetsFiniteStatement "
        "*OAI.PartialPermutation.complementaryCosets_finite ",
        ['open scoped Classical BigOperators ComplexConjugate MonoidAlgebra'],
    ),
    'HilbertCrouzeix': (
        "23841ffc513082acb9bb26c50733c4efa852c41f94ec018d8271c0a74feae099",
        "62b340bb5f65486a40cdccadcd86de1ab8004e267b63b42321af88e6acc6b5eb",
        "OAI.HilbertCrouzeix.Coeff "
        "OAI.HilbertCrouzeix.CoeffSpace "
        "OAI.HilbertCrouzeix.numericalRange "
        "OAI.HilbertCrouzeix.numericalClosure "
        "OAI.HilbertCrouzeix.Amplification "
        "OAI.HilbertCrouzeix.tensorOp "
        "OAI.HilbertCrouzeix.matrixPolynomial "
        "OAI.HilbertCrouzeix.polynomialEval "
        "OAI.HilbertCrouzeix.normSup "
        "OAI.HilbertCrouzeix.contourIntegral "
        "OAI.HilbertCrouzeix.contourIndex "
        "OAI.HilbertCrouzeix.IsCauchyContour "
        "OAI.HilbertCrouzeix.chosenContour "
        "OAI.HilbertCrouzeix.dunfordIntegral "
        "OAI.HilbertCrouzeix.holomorphicCalculus "
        "OAI.HilbertCrouzeix.matrixUnit "
        "OAI.HilbertCrouzeix.holomorphicEval "
        "OAI.HilbertCrouzeix.RationalMatrix "
        "OAI.HilbertCrouzeix.poleFreeSet "
        "OAI.HilbertCrouzeix.rationalFunction "
        "OAI.HilbertCrouzeix.rationalCalculus "
        "OAI.HilbertCrouzeix.rationalEval "
        "OAI.HilbertCrouzeix.ZeroConclusion "
        "OAI.HilbertCrouzeix.compression "
        "OAI.HilbertCrouzeix.completedIsometry "
        "OAI.HilbertCrouzeix.tensorInclusion "
        "*OAI.HilbertCrouzeix.numericalClosure_geometry "
        "*OAI.HilbertCrouzeix.exists_finite_compression "
        "*OAI.HilbertCrouzeix.rational_denominator_isUnit "
        "*OAI.HilbertCrouzeix.zeroConclusion ",
        ['open Complex Set', 'open scoped TensorProduct Matrix.Norms.L2Operator Classical ComplexConjugate'],
    ),
    'TraceIdealTransportSupport': (
        "d6c228b57bb7df92e03b09d12d23e0d3d9dda330a165e986fecfc2aabd4a2b05",
        "929e1d19373fb93a0ebf2a5960ef894243bb3e75d240a67178b87d7d72a463e1",
        "OAI.TraceConeClassification.Positive "
        "OAI.TraceConeClassification.Positive.zero "
        "OAI.TraceConeClassification.Positive.add "
        "OAI.TraceConeClassification.Positive.scale "
        "OAI.TraceConeClassification.Positive.starMul "
        "OAI.TraceConeClassification.Positive.mulStar "
        "OAI.TraceConeClassification.Positive.cut "
        "OAI.TraceConeClassification.ExtendedTrace "
        "OAI.TraceConeClassification.instance_CoeFun "
        "OAI.TraceConeClassification.CanonicalConvergence "
        "OAI.TraceConeClassification.ExtendedTrace.scale "
        "*OAI.TraceConeClassification.closed_ideal_weight_exists "
        "OAI.TraceConeClassification.ExtendedTrace.finiteSquareSet "
        "*OAI.TraceConeClassification.ExtendedTrace.zero_mem_finiteSquareSet "
        "*OAI.TraceConeClassification.ExtendedTrace.star_mem_finiteSquareSet "
        "*OAI.TraceConeClassification.ExtendedTrace.smul_mem_finiteSquareSet "
        "*OAI.TraceConeClassification.ExtendedTrace.add_mem_finiteSquareSet "
        "*OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteSquareSet_left "
        "OAI.TraceConeClassification.ExtendedTrace.finiteSquareAlgebra "
        "OAI.TraceConeClassification.ExtendedTrace.finiteIdeal "
        "*OAI.TraceConeClassification.ExtendedTrace.isClosed_finiteIdeal "
        "*OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteIdeal_left "
        "*OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteIdeal_right "
        "OAI.TraceConeClassification.ExtendedTrace.add "
        "OAI.TraceConeClassification.ExtendedTrace.zero "
        "OAI.TraceConeClassification.ClosedIdeal "
        "OAI.TraceConeClassification.ExtendedTrace.finIdeal "
        "*OAI.TraceConeClassification.ExtendedTrace.lowerSemicontinuous_supportWeight "
        "OAI.TraceConeClassification.ExtendedTrace.supportWeight "
        "OAI.TraceConeClassification.ExtendedTrace.zeroIdeal "
        "OAI.TraceConeClassification.ClosedIdeal.instance_PartialOrder "
        "OAI.TraceConeClassification.ClosedIdeal.weight "
        "*OAI.TraceConeClassification.ClosedIdeal.weight_idempotent "
        "*OAI.TraceConeClassification.ClosedIdeal.finiteIdeal_weight "
        "*OAI.TraceConeClassification.ClosedIdeal.le_iff_add_weight "
        "*OAI.TraceConeClassification.ExtendedTrace.idempotent_eq_weight "
        "OAI.TraceConeClassification.IdempotentTrace "
        "OAI.TraceConeClassification.closedIdealEquivIdempotent "
        "OAI.TraceConeClassification.idempotentTraceEquiv "
        "OAI.TraceConeClassification.closedIdealEquivOfAdditive "
        "*OAI.TraceConeClassification.closedIdealEquivOfAdditive_weight "
        "OAI.TraceConeClassification.closedIdealOrderEquivOfAdditive "
        "OAI.TraceConeClassification.PreservesCanonicalConvergence "
        "OAI.TraceConeClassification.TraceConeEquiv "
        "OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso "
        "*OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_finIdeal "
        "*OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_zeroIdeal ",
        ['open Filter Topology Classical', 'open scoped NNReal ENNReal'],
    ),
    'DirectCrouzeix': (
        "6aff79e03dee428cf5a677dba39da0fe14fe3d9a989a7e6d4bc0f3bf2a148d22",
        "54b235771a5aa758a71c53a0c6f447783c330803fa0416baef310a4072b2bec1",
        "OAI.DirectCrouzeix.numericalRange "
        "OAI.DirectCrouzeix.polynomialValue "
        "OAI.DirectCrouzeix.tensorEvaluation "
        "OAI.DirectCrouzeix.rangeMaximum "
        "OAI.DirectCrouzeix.UniversalBound "
        "*OAI.DirectCrouzeix.uniform_sharpness ",
        ['open scoped Matrix Matrix.Norms.L2Operator Kronecker'],
    ),
}
# Byte pins cover helper declarations, tactics, whitespace and layout too.
PROOFS = {
    'HadamardCubeFiber': "1e362c201773c82c67f9a96602cf5412d8b8c8fd795e27ab074ee687bb88cc94",
    'PartialPermutation': "71eafa4b936c78e81e49c8958ddd3a5d3522c19f2f4b74ea4ba4efea4449799d",
    'HilbertCrouzeix': "d0aae8983d7048753a16b9bd82a2e6e669cf104509c69794e7195727d84cda2b",
    'TraceIdealTransportSupport': "f2623db9014395bad9a97599d2fa0d16a897f3e944328d5f7692f755c92861f2",
}


class Failure(Exception):
    """A failed invariant or negative control."""


def check(condition, detail):
    if not condition:
        raise Failure(detail)


def digest(value):
    return sha256(value.encode("utf-8")).hexdigest()


def rejected(reason, action):
    try:
        action()
    except Failure as exc:
        check(reason in str(exc), f"unexpected rejection for {reason}, got {exc}")
        return
    raise Failure(f"mutation escaped detection ({reason})")


def uncomment(source):
    """Preserve line and column positions, including across nested comments."""
    out = list(source)
    i = depth = 0
    while i < len(source):
        pair = source[i:i+2]
        if not depth and pair == "--":
            j = source.find("\n", i)
            if j < 0:
                j = len(source)
            out[i:j] = " " * (j-i)
            i = j
        elif pair in ("/-", "-/"):
            depth += 1 if pair == "/-" else -1
            check(depth >= 0, "stray comment close")
            out[i:i+2] = "  "
            i += 2
        else:
            if depth and source[i] != "\n":
                out[i] = " "
            i += 1
    check(depth == 0, "unfinished comment")
    return "".join(out)


PAIRS = dict(zip("([{⟨⟪⟦⦃⌊⌈", ")]}⟩⟫⟧⦄⌋⌉"))
FORBIDDEN = re.compile(
    r"(?<![\w'])"
    r"(?:sorry|sorryAx|admit|admitAx|axiom|axioms|constant|constants|unsafe|opaque|"
    r"native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|run_tac|run_cmd|"
    r"macro|elab|syntax|initialize|set_option|exact\?|apply\?|complete_crouzeix)"
    r"(?![\w'])"
)


def check_tokens(code):
    bad = FORBIDDEN.search(code)
    check(bad is None, f"forbidden token {bad and bad.group()}")
    check(not any(x in code for x in ('"', '`', "«", "»", "#", "\x00")),
          "unsupported metaprogram or quotation")
    check(not re.search(r"\bUniversalBound\s*\(?\s*2\b", code), "upper bound")
    stack = []
    for i, c in enumerate(code):
        if c in PAIRS:
            stack.append(PAIRS[c])
        elif c in PAIRS.values():
            check(stack and stack.pop() == c, f"delimiter at offset {i}")
    check(not stack and code.count("‖") % 2 == 0, "unclosed delimiter")


def space(s):
    return " ".join(s.split())


DECL = re.compile(
    r"(?:@\[[^\]]+\]\s*)?(?:(?:private|noncomputable|protected)\s+)*"
    r"(def|abbrev|structure|theorem|lemma|instance)\s+([^\s:({\[]*)"
)


def parse(source, reference=False):
    code = uncomment(source)
    if not reference:
        check_tokens(code)
        check("uncompiled_source" in source[:800], "missing status")
        check("openai/math" in source[:800], "missing provenance")
        check(not re.search(r"[\u2013\u2014]|/ho" + r"me/", source), "source hygiene")
    starts = [m.start() for m in re.finditer(r"(?m)^\S", code)] + [len(code)]
    scopes, names, context, pending, imports, decls, opens = [], [], [], [], [], {}, []
    for i, j in zip(starts, starts[1:]):
        cmd = space(code[i:j])
        first = cmd.split()[0]
        if first == "import":
            imports.append(cmd)
        elif first == "namespace" or re.match(r"(?:noncomputable )?section(?: |$)", cmd):
            name = cmd.split("section", 1)[1].strip() if first != "namespace" else cmd.split()[1]
            scopes.append((name, len(names), len(context)))
            if first == "namespace":
                names.append(name)
        elif first == "end":
            check(scopes, f"scope underflow {cmd}")
            name, n, c = scopes.pop()
            check(cmd == ("end " + name).strip(), f"scope mismatch {cmd}, {name}")
            del names[n:]
            del context[c:]
        elif first in ("variable", "universe", "include", "omit"):
            if cmd.endswith(" in"):
                pending.append(cmd)
            else:
                context.append(cmd)
        elif first == "open":
            opens.append(cmd)
        elif cmd == "attribute [local instance] Classical.propDecidable":
            continue
        else:
            match = DECL.match(cmd)
            check(match is not None, f"unrecognized command {cmd[:80]}")
            kind, short = match.groups()
            if not short:
                check(kind == "instance", f"unnamed {kind}")
                if cmd.startswith("instance :"):
                    short = "instance_" + cmd.split()[2]
                else:
                    short = "instance_" + digest(cmd)[:16]
            key = ".".join(names + [short])
            check(key not in decls, f"duplicate {key}")
            theorem = kind in ("lemma", "theorem")
            declaration, body = cmd, ""
            if theorem:
                # Target declarations end with this introducer. An earlier
                # 'letI ... := ...' in the compression signature is preserved.
                split = re.search(r":= by\b", cmd)
                if split:
                    declaration, body = cmd[:split.end()], cmd[split.end():].strip()
                    check(body, f"empty proof {key}")
            if reference and key.endswith(".complete_crouzeix"):
                continue
            decls[key] = (tuple(context + pending), declaration, body, theorem)
            pending.clear()
    check(not scopes and not pending, "scope not closed")
    check(imports == ["import Mathlib"], "imports")
    return decls, opens


def extract(decls, keys, reference=False):
    rows = []
    for marked in keys:
        key = marked.lstrip("*")
        check(key in decls, f"missing contract declaration {key}")
        ctx, declaration, body, theorem = decls[key]
        check(theorem == marked.startswith("*"), f"kind of {key}")
        if theorem:
            check(declaration.endswith(":= by") and body, f"proof form {key}")
            if reference:
                check(body == "sorry", f"unexpected upstream target {key}")
            else:
                name = key.rsplit(".", 1)[1]
                check(not re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", body),
                      f"circular target {key}")
        rows.append("\n".join((key, *ctx, declaration)))
    return "\n\n".join(rows)


def interface(name, decls, opens):
    expected_ref, expected_sig, key_string, required_opens = CONTRACTS[name]
    keys = key_string.split()
    check(set(required_opens) <= set(opens), f"open commands {name}")
    actual = extract(decls, keys)
    check(digest(actual) == expected_sig, f"contract drift {name}")
    if REFERENCES.is_dir():
        raw = REFERENCES.joinpath(name + ".lean").read_bytes()
        check(sha256(raw).hexdigest() == expected_ref, f"reference drift {name}")
        ref, _ = parse(raw.decode(), True)
        check(extract(ref, keys, True) == actual, f"reference mismatch {name}")
    return sum(k.startswith("*") for k in keys)


def proof_file(name, raw):
    decls, opens = parse(raw.decode())
    targets = interface(name, decls, opens)
    if name == HIL:
        targets += interface(DIRECT, decls, opens)
    check(sha256(raw).hexdigest() == PROOFS[name], f"proof bytes {name}")
    return len(decls), targets


def static_tests():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Assert), "optimization-sensitive assertion")
        if isinstance(node, ast.Constant):
            check(not isinstance(node.value, (float, complex)), "inexact literal")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise Failure("use explicit rational arithmetic")
    check(not REFERENCES.parent.parent.parent.exists() or REFERENCES.is_dir(),
          "incomplete reference directory")
    totals = []
    sources = {}
    for name in FILES:
        raw = ROOT.joinpath(name + "Proof.lean").read_bytes()
        sources[name] = raw.decode()
        totals.append(proof_file(name, raw))
    check([t for _, t in totals] == [1, 1, 5, 17], "target counts")
    # Probe failure stages before the final byte comparison.
    s = sources[HAD]
    for token in ("sorry", "admit", "axiom", "sorryAx", "native_decide", "unsafe"):
        rejected("forbidden token", lambda: parse(s + "\n" + token))
    check(uncomment("/- -- /- nested -/ -/\n-- text\nx").strip() == "x", "nested comment")
    for tail, reason in [("([)]", "delimiter"), ("⟨", "delimiter"), ("/-", "unfinished"),
                         ("-/", "stray"), ("end", "scope"), ("namespace X", "scope"),
                         ("import Other", "imports"), ("theorem complete_crouzeix", "forbidden"),
                         ("theorem fake : UniversalBound 2 := by trivial", "upper bound")]:
        rejected(reason, lambda: parse(s + "\n" + tail))
    for name, old, new in [
        (HAD, "Index := Fin 6", "Index := Fin 7"),
        (HAD, "(hne : a ≠ b)\n    (hab : ∀ k, rowRatio", "(hne : a = b)\n    (hab : ∀ k, rowRatio"),
        (PERM, "f (g * h)", "f (h * g)"),
        (HIL, "omit [CompleteSpace H] in", ""),
        (HIL, "universe u\n", "universe v\n"),
        (HIL, "(hc : UniversalBound c)", "(hc : UniversalBound (c + 1))"),
        (TRACE, "(F : TraceConeEquiv A B)", "(F : TraceConeEquiv B A)"),
        (TRACE, "F.idealOrderIso τ.zeroIdeal =", "F.idealOrderIso τ.finIdeal ="),
    ]:
        check(old in sources[name], f"mutation anchor {old}")
        mutant = sources[name].replace(old, new, 1).encode()
        rejected("contract drift", lambda: proof_file(name, mutant))
    rejected("proof bytes", lambda: proof_file(HAD, s.replace("h2, hconj", "h1, hconj").encode()))
    rejected("circular", lambda: proof_file(HAD, s.replace("exact filter_two_moments",
             "exact rowRatio_cubeFiber_sum_zero").encode()))
    return sum(n for n, _ in totals)


# In Z[zeta_6], zeta_6^2 = zeta_6 - 1. Represent powers by their exponents.
ROOTS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
ZERO = (0, 0)


def root_sum(word, k=1):
    a = b = 0
    for e in word:
        x, y = ROOTS[(k * e) % 6]
        a += x
        b += y
    return a, b


def gram_ok(exponents, k):
    columns = tuple(zip(*exponents))
    return all(root_sum((a - b for a, b in zip(x, y)), k) ==
               ((6, 0) if i == j else ZERO)
               for i, x in enumerate(columns) for j, y in enumerate(columns))


def fibers():
    counts = Counter()
    for word in product(range(6), repeat=6):
        a, b = root_sum(word)
        c, d = root_sum(word, 2)
        plus = [x for x in word if x % 2 == 0]
        p, q = root_sum(plus)
        # S2 + conjugate(S1) = 2 conjugate(sum over the +1 cube).
        check((c + a + b, d - b) == (2 * (p + q), -2 * q), "two moments")
        if (a, b, c, d) == (0, 0, 0, 0):
            check((p, q) == ZERO, "fibre sum")
            counts[len(plus)] += 1
    check(counts == {0: 90, 3: 720, 6: 90}, "fibre counts")
    tao = [[2 * int(c) for c in row] for row in
           ("000000", "001122", "010221", "012012", "022101", "021210")]
    check(gram_ok(tao, 1) and gram_ok(tao, 2), "two column Grams")
    for x, y in permutations(tao, 2):
        word = [a - b for a, b in zip(x, y)]
        check(all(root_sum(word, k) == ZERO for k in (1, 2)), "two row Grams")
    f = [[i * j for j in range(6)] for i in range(6)]
    check(gram_ok(f, 1) and not gram_ok(f, 2), "missing square Gram")
    check(root_sum(e for e in f[3] if e % 2 == 0) == (3, 0), "Fourier mutation")
    tao[0][0] += 3
    check(not gram_ok(tao, 1) and gram_ok(tao, 2), "missing first Gram")
    check(root_sum(a-b for a, b in zip(tao[0], tao[1]) if (a-b) % 2) == (-1, 0),
          "sign mutation")
    check(root_sum([0] * 6) != ZERO, "equal rows mutation")
    return sum(counts.values())


def partitions(n, limit):
    if not n:
        yield ()
    else:
        for r in range(min(n, limit), 0, -1):
            for tail in partitions(n-r, r):
                yield (r,) + tail


@lru_cache(maxsize=None)
def fillings(shape):
    if not shape:
        return 1
    return sum(fillings(shape[:i] + ((r-1,) if r > 1 else ()) + shape[i+1:])
               for i, r in enumerate(shape)
               if i+1 == len(shape) or r > shape[i+1])


def diagrams():
    sizes = []
    for n in range(19):
        rows = list(partitions(n, n))
        sizes.append(len(rows))
        counts, codes, reduced = Counter(), set(), set()
        square_sum = 0
        for shape in rows:
            width = max(shape, default=0)
            cols = tuple(sum(r > j for r in shape) for j in range(width))
            m = isqrt(n)
            code = (shape[:m], cols[:m])
            check(code not in codes, "short code collision")
            codes.add(code)
            k = n - max(width, len(shape))
            counts[k] += 1
            oriented = width >= len(shape)
            key = (oriented, (shape if oriented else cols)[1:])
            check(key not in reduced, "long side deletion")
            reduced.add(key)
            layers = Counter()
            hook = 1
            for i, r in enumerate(shape):
                for j in range(r):
                    layers[i+j] += 1
                    hook *= r - j + cols[j] - i - 1
            lower = 1
            for length in layers.values():
                lower *= factorial(length)
            d = fillings(shape)
            check(d * hook == factorial(n), "hook product versus corner recursion")
            check(d >= lower and lower**2 >= 2**k, "antidiagonal estimate")
            check(d >= 2**(k//8), "tableau tail estimate")
            square_sum += d*d
        check(square_sum == factorial(n), "regular dimension sum")
        check(len(rows) <= (n+1)**(2*isqrt(n)), "short code count")
        check(all(counts[k] <= 2*sizes[k] for k in counts), "deficit multiplicities")
    check(fillings((3, 1)) != 1, "discarding a corner")
    check(2**(2-1) > fillings((2,)), "layer size used as index")
    return sum(sizes)


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def transpose(a):
    return tuple(zip(*a))


def hs(a):
    return sum(x*x for row in a for x in row)


def compose(g, h):
    return tuple(g[i] for i in h)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def transform(group, f):
    # The standard representation extended by zero on the constant line.
    n = len(group[0])
    return tuple(tuple(sum(f.get(g, 0) * (int(g[j] == i) - Q(1, n))
                           for g in group) for j in range(n)) for i in range(n))


def projection():
    group = tuple(permutations(range(4)))
    block = tuple(h for h in group if h[3] == 3)
    e = {h: Q(1, 3) if h in ((0, 1, 2, 3), (1, 2, 0, 3), (2, 0, 1, 3))
         else 0 for h in block}
    for t in block:
        check(e[inverse(t)] == e[t], "self adjoint kernel")
        check(sum(e[h]*e[compose(inverse(h), t)] for h in block) == e[t],
              "kernel convolution")
    g0 = (3, 1, 2, 0)
    f = {compose(g0, h): Q(w, 6) for h, w in
         zip((h for h in block if e[h]), (3, 2, 1))}
    left = max(sum(f.get(compose(g, h), 0) for h in block) for g in group)
    right = max(sum(f.get(compose(h, g), 0) for h in block) for g in group)
    check((left, right) == (1, Q(1, 2)), "left versus right cosets")
    cap = 4*left

    def project(v):
        return {g: sum(e[h]*v.get(compose(g, inverse(h)), 0) for h in block)
                for g in group}

    q = project(f)
    p, t, tq = (transform(group, v) for v in (e, f, q))
    check(project(q) == q and matmul(p, p) == p == transpose(p), "projection laws")
    check(tq == matmul(t, p) != matmul(p, t), "projection side mutation")
    energy = sum(x*x for x in q.values())
    check(energy == sum(f[g]*q[g] for g in f) == Q(cap*2, 24), "cap energy")
    check(Q(3, 24)*hs(tq) <= energy and 3*hs(tq) <= cap*2, "Fourier bound")
    # A global matrix coefficient equality can be tested on a point mass
    # only after accounting for the other irreducibles. Use S3 for rank one.
    small = tuple(permutations(range(3)))
    g, s = (1, 2, 0), (1, 0, 2)
    a = transform(small, {g: Q(1, 2), compose(g, s): Q(1, 2)})
    gram = matmul(transpose(a), a)
    check(hs(a) == 1 and gram == matmul(gram, gram) != matmul(a, transpose(a)),
          "non-normal equality case")
    check(hs(((2,),)) > 2, "dropping the mass constraint at local degree one")
    return energy


# Gaussian pairs over the rationals for Hilbert-space identities.
def times(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def star(z):
    return z[0], -z[1]


def length_sq(z):
    return times(star(z), z)[0]


def geometry():
    grid = tuple(product(range(-2, 3), repeat=2))
    cases = 0
    for p, q in product(grid, repeat=2):
        # The phase need not be normalized to check realness and sign.
        # For nonzero c the omitted divisor is its positive real norm.
        w = (p[0] - q[0], p[1] + q[1])
        for g in ((0, 0), (1, 0), (Q(-3, 5), Q(4, 5))):
            c = star(w) if w != ZERO else (1, 0)
            if times(c, g)[0] < 0:
                c = (-c[0], -c[1])
            check(length_sq(c) > 0 and times(c, g)[0] >= 0, "segment overlap")
            check(times(c, p)[1] + times(star(c), q)[1] == 0, "phase cancellation")
            check(times(c, w)[1] == 0 and length_sq(c) >= times(c, g)[0]**2,
                  "unit phase")
            cases += 1
    check(times((0, 1), (1, 0))[1] + times((0, 1), (1, 0))[1] != 0,
          "wrong conjugation")
    for j in range(17):
        t = Q(j, 16)
        check((1-t)**2 + t**2 >= Q(1, 2), "segment lower bound")
    check(Q(1, 2)**2 + Q(1, 2)**2 - Q(1, 2) == 0, "antipodal segment")
    # Squared inequalities for arbitrary homogeneous coordinates.
    ratios = []
    for u, v in product(grid, repeat=2):
        n = length_sq(u) + length_sq(v)
        if n:
            ratios.append(Q(4 * length_sq(times(star(u), v)), n*n))
    check(max(ratios) == 1, "numerical radius of twice the matrix unit")
    a = ((0, 2), (0, 0))
    check(matmul(a, a) == ((0, 0), (0, 0)) and hs(matmul(a, ((0,), (1,)))) == 4,
          "spectral radius cannot replace norm")
    check(4 > Q(15, 8)**2 * max(ratios), "constant below two")
    # p(z) = z^2 + 3z + 5 is nonvanishing for |z| <= 1 by 1 + 3 < 5.
    eye = ((1, 0), (0, 1))
    a2 = matmul(a, a)
    p = tuple(tuple(a2[i][j] + 3*a[i][j] + 5*eye[i][j] for j in range(2))
              for i in range(2))
    inv = ((Q(1, 5), Q(-6, 25)), (0, Q(1, 5)))
    check(matmul(inv, p) == eye == matmul(p, inv), "denominator inverse")
    check(a[0][0]*a[1][1] == a[0][1]*a[1][0], "forbidden zero of denominator X")
    check(sum(()) == 0 and not any(x*x == 1 for x in (0,)), "zero-space branch")
    return cases


def compression():
    # Algebraic tensor with two summands and a seven-dimensional truncated shift.
    coeff = (((1, 2), (-1, 1)), ((2, 0), (3, 1)), ((0, 1), (1, 0)))
    seeds = ((0, (1, 2)), (3, (-2, 3)))
    ambient = set(range(7))

    def evaluate(keep, degree):
        out = [0]*14
        for seed, vector in seeds:
            for k in range(degree+1):
                if seed+k not in keep:
                    break
                for i, row in enumerate(coeff[k]):
                    out[2*(seed+k)+i] += sum(x*y for x, y in zip(row, vector))
        return out

    for d in range(3):
        keep = {i+k for i, _ in seeds for k in range(d+1)}
        check(evaluate(keep, d) == evaluate(ambient, d), "compressed polynomial")
        check(evaluate(keep - {3+d}, d) != evaluate(ambient, d), "missing endpoint")
        check(3+d+1 in ambient - keep, "extra iterate need not be in span")
    return len(coeff)


# None represents the top of the extended nonnegative line.
TOP = None


def extended_add(x, y):
    return TOP if x is TOP or y is TOP else x+y


def scale(r, x):
    return 0 if not r else TOP if x is TOP else r*x


def add_trace(t, s):
    return tuple(extended_add(x, y) for x, y in zip(t, s))


def value(t, a):
    out = 0
    for x, y in zip(t, a):
        out = extended_add(out, scale(y, x))
    return out


def ideal(t, zero=False):
    return frozenset(i for i, x in enumerate(t) if (x == 0 if zero else x is not TOP))


def weight(indices):
    return tuple(0 if i in indices else TOP for i in range(3))


def traces():
    ideals = [frozenset(i for i in range(3) if mask & (1 << i)) for mask in range(8)]
    coefficients = tuple(product((0, 1, Q(3, 2), TOP), repeat=3))
    positives = tuple(product((0, 1, 2), repeat=3))
    idempotents = set()
    for i, j in product(ideals, repeat=2):
        w, v = weight(i), weight(j)
        check(ideal(w) == i and add_trace(w, w) == w, "ideal recovery")
        check((add_trace(w, v) == w) == (i <= j), "ideal order")
    for t in coefficients:
        f, z = ideal(t), ideal(t, True)
        support = tuple(0 if x == 0 else TOP for x in t)
        check(ideal(support) == z <= f, "support weight")
        if add_trace(t, t) == t:
            check(t == weight(f), "idempotent classification")
            idempotents.add(t)
        for i in ideals:
            w = weight(i)
            check((add_trace(t, w) == t) == (f <= i), "finite absorption")
            check((add_trace(t, w) == w) == (i <= z), "zero absorption")
        for perm in permutations(range(3)):
            transported = tuple(t[perm[i]] for i in range(3))
            for zero in (False, True):
                source = ideal(t, zero)
                target = frozenset(i for i in range(3) if perm[i] in source)
                check(ideal(transported, zero) == target, "ideal transport")
                check(tuple(weight(source)[i] for i in perm) == weight(target),
                      "weight transport")
        for a in positives:
            v = value(t, a)
            occupied = {i for i, x in enumerate(a) if x}
            check((v is not TOP) == (occupied <= f) and (v == 0) == (occupied <= z),
                  "coordinate ideals")
            check(value(weight(f), a) == (TOP if v is TOP else 0), "small scalar limit")
            check(value(weight(z), a) == (0 if v == 0 else TOP), "large scalar limit")
            for r in (0, Q(1, 3), 5):
                check(value(tuple(scale(r, x) for x in t), a) == scale(r, v), "scaling")
            for b in ((1, 2, 0), (0, 0, 2)):
                check(value(t, tuple(x+y for x, y in zip(a, b))) ==
                      extended_add(v, value(t, b)), "positive additivity")
    check(len(idempotents) == 8, "idempotent count")
    mixed = (0, 1, TOP)
    check(ideal(mixed) == {0, 1} and ideal(mixed, True) == {0}, "swapped ideals")
    check(add_trace(weight(set()), weight({0})) != weight({0}), "reversed order")
    check(scale(0, TOP) == 0 and scale(Q(1, 100), TOP) is TOP, "zero versus limit")
    for x, y in product(range(-4, 5), repeat=2):
        check(2*(x*x + y*y) - (x+y)**2 == (x-y)**2, "parallelogram")
        check((x*y)**2 == x*x*(y*y), "multiplication bound")
        b = x*x + y*y
        for j in range(-4, 5):
            e = Q(j, 4)
            check((x-x*e)**2 <= b*(1-e)**2 <= 2*abs(b-e*b), "approximate unit")
    check((2-2*0)**2 > 2*abs(1-0), "missing domination")
    for t, delta in product(range(7), range(1, 7)):
        square = Q(max(t-delta, 0), max(t, delta))
        check(0 <= square <= 1 and t*square == max(t-delta, 0), "cut transfer")
    for a in product((-1, 0, 1), repeat=4):
        x = (a[:2], a[2:])
        gram, dual = matmul(transpose(x), x), matmul(x, transpose(x))
        check(gram[0][0]+gram[1][1] == dual[0][0]+dual[1][1] == hs(x), "traciality")
    return len(coefficients), len(idempotents)


def main():
    count = static_tests()
    print(f"PASS uncompiled_source | 4 files | {count} declarations | 23 primary + 1 sharpness")
    print("PASS scoped contracts, proof pins, delimiters, prohibited tokens, 25 static mutations")
    print(f"PASS Hadamard | 46656 words | {fibers()} with both moments zero")
    print(f"PASS PartialPermutation | {diagrams()} diagrams through n=18 | S4 energy {projection()}")
    print(f"PASS Hilbert | {geometry()} phase cases | {compression()} compression degrees | sharpness")
    n, i = traces()
    print(f"PASS Trace | {n} traces | {i} idempotents | 6 transports each")
    print("PASS finite controls only | elaboration and kernel verification pending")


if __name__ == "__main__":
    main()
