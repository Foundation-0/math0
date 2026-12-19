"""Run each algebraic change against the same tests as its original."""

from fractions import Fraction
from math import lcm


def signed_test(env):
    for n, u in [(2, 1), (3, 1), (4, 1), (5, 1), (9, 0), (25, 1), (27, 1)]:
        word = env["signed"](n, u)
        if (word is None) != (n > 4 and u != 0):
            raise AssertionError("unit cases")
        if word is not None and sum(Fraction(v, j) for j, v in enumerate(word, 1)) != Fraction(u, lcm(*range(1, n+1))):
            raise AssertionError("wrong sign")
    for y in (3, 5, 9, 11):
        for u in range(-3, 4):
            word = env["smooth"](y, u)
            if sum(Fraction(v, j) for j, v in enumerate(word, 1)) != Fraction(u, lcm(*range(1, y+1))):
                raise AssertionError("bad carry")
    if env["_top"](5, 1, 4) != (-1,):
        raise AssertionError("missing negative choice")


def event_test(env):
    events = dict(env["changes"](81))
    scale = 1
    for n in range(1, 82):
        scale *= events.get(n, 1)
        if scale != lcm(*range(1, n + 1)):
            raise AssertionError("wrong valuation")


def gap_test(env):
    examples = [
        (2, 3, 2, (), (2, 3), False),
        (3, 6, 3, (3, 6), (), True),
        (2, 6, 2, (4,), (), False),
        (9, 18, 3, (9, 15, 18), (), False),
        (6, 19, 3, (6, 15, 19), (), True),
        (5, 10, 5, (5,), (), False),
        (6, 8, 3, (), (7,), False),
    ]
    for a, b, p, yes, no, expected in examples:
        if env["layer"](a, b, p, yes, no) != expected:
            raise AssertionError("invalid projection")
    if env["exceptions"](2, reduced=True) != [3]:
        raise AssertionError("spurious factor")
    if list(map(len, env["small_sieve"]())) != [11369, 0]:
        raise AssertionError("bad pair coverage")


def link_test(env):
    if env["large"]((173, 1)) != (347, 934):
        raise AssertionError("power endpoint")
    if env["small"]((5, 11, 14)) != (11, 14):
        raise AssertionError("prime endpoint")
    for fn, args in [("extend", (9, (11, 14))), ("large", ((143, 1),)),
                     ("large", ((139, 1),)), ("small", ((5, 13, 14),))]:
        try:
            env[fn](*args)
        except AssertionError:
            continue
        raise AssertionError("accepted invalid link")


def run(root):
    groups = [
        ("signed", signed_test, [
            ("drop negative", "for s in (1, -1)", "for s in (1,)"),
            ("prime power tie", "while q * p <= n", "while q * p < n"),
            ("reverse subtraction", "residual -= signs[t]", "residual += signs[t]"),
            ("omit digit reflection", "p - j, -1", "p - j, 1"),
            ("wrong dyadic sign", "1 if residual > 0 else -1", "-1 if residual > 0 else 1"),
        ]),
        ("intervals", event_test, [
            ("drop last power", "while power <= hi", "while power < hi"),
            ("square base", "higher.append((power, p))", "higher.append((power, p*p))"),
            ("skip exponent", "power *= p", "power *= p*p"),
        ]),
        ("gaps", gap_test, [
            ("span tie", "cap * p <= b - a", "cap * p < b - a"),
            ("early lifting", "free < p - 1", "free < p - 2"),
            ("drop forced terms", "if m in yes else", "if m in no else"),
            ("collapse carry", "modulus = cap // low", "modulus = p"),
            ("lose common factor", "v //= gcd(v, common)", "v //= 1"),
            ("extra multiple", "2 * q - 1", "2 * q"),
            ("suppress pairs", "if depth == 2 and p > 3", "if depth == 1 and p > 3"),
        ]),
        ("chains", link_test, [
            ("gap in chain", "lo > end + 1", "lo > end + 2"),
            ("pair distance", "abs(q - 2 * p) != 1", "abs(q - 2 * p) > 3"),
            ("excess harmonic range", "27 * h // 5", "28 * h // 5"),
            ("wrong order", "pow(w, q, p)", "pow(w, q - 1, p)"),
        ]),
    ]
    killed = []
    for name, test, edits in groups:
        path = root / (name + ".py")
        source = path.read_text()
        for label, before, after in [("original", "", ""), *edits]:
            if before and before not in source:
                raise AssertionError(("missing target", label))
            env = {"__name__": "candidate"}
            exec(compile(source.replace(before, after, 1), str(path), "exec"), env)
            try:
                test(env)
            except AssertionError:
                if not before:
                    raise
                killed.append(label)
            else:
                if before:
                    raise AssertionError(("survived", label))
    return killed
