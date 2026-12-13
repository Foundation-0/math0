"""Targeted single-edit verifier mutants, each paired with an exact public probe."""

import inspect
from fractions import Fraction as Q

from positivity import algebra as alg, dispersion as eft, polynomial as poly
from positivity.classics import classics
from positivity.spectra import spectra


def _linear():
    yield alg.ldl, lambda: alg.ldl([[4, 2], [2, 1]]).psd, True, [
        ("r[i][i] < 0", "r[i][i] <= 0"),
        ("row[i] / p", "row[i] * p"),
        ("pivots.append(p)", "pivots.append(-p)"),
        ("r[j][k] -=", "r[j][k] +="),
        ("p * c[j] * c[k]", "c[j] * c[k]"),
    ]
    yield alg.ldl, lambda: alg.ldl([[0, 2], [2, 0]]).psd, False, [
        ("if r[j][k])", "if r[j][k] < 0)"),
        ("r[j][k] > 0", "r[j][k] < 0"),
    ]
    yield alg.ldl, lambda: alg.ldl([[2, 3], [3, 4]]).psd, False, [
        ("witness[j] -=", "witness[j] +="),
        ("witness[i] = Q(1)", "witness[i] = Q(0)"),
    ]
    yield alg.dot, lambda: alg.dot((1, 2), (2, 4)), 10, [
        ("x * y", "x + y"), ("x * y", "x - y"),
    ]
    yield alg.quadratic, lambda: alg.quadratic([[1, 2], [2, 1]], [1, 2]), 13, [
        ("dot(x,", "dot(reversed(x),"),
    ]
    a = [[0, 2, 1], [3, 1, 4], [1, 2, 0]]
    yield alg.determinant, lambda: alg.determinant(a), 13, [
        ("det = -det", "det = det"),
        ("det *= p", "det += p"),
        ("row[i] / p", "row[i] * p"),
        ("row[j] -=", "row[j] +="),
        ("if f:", "if not f:"),
    ]
    yield alg.determinant, lambda: alg.determinant([[1, 1], [1, 1]]), 0, [
        ("return Q(0)", "return Q(1)"),
    ]
    yield alg.minors, lambda: tuple(d for _, _, d in alg.minors([[0, 1], [2, 3]])), (
        0, 1, 2, 3, -2
    ), [
        ("range(1,", "range(2,"),
        ("len(a) + 1", "len(a)"),
        ("for jj in indices", "for jj in (ii,)"),
        ("a[i][j]", "a[j][i]"),
    ]


def _polynomials():
    basis = [(0,), (1,)]
    target = {(0,): 1, (1,): -4, (2,): 4}

    def gram():
        return poly.gram(1, target, basis, [[1, -2], [-2, 4]])

    yield poly.add_exp, gram, True, [("i + j", "i - j"), ("i + j", "i * j")]
    yield poly.accumulate, gram, True, [
        ("+ c", "- c"), ("p.get(e, Q(0)) + c", "c"),
    ]
    yield poly.gram_map, gram, True, [
        ("a[i][j]", "a[i][i]"), ("add_exp(e, f)", "add_exp(e, e)"),
    ]
    identity = [[1, 0], [0, 1]]
    for b, old in [([(0,), (0,)], " or len(set(b)) != len(b)"),
                   ([(0,)], "len(b) != len(a) or ")]:
        def malformed(b=b):
            return poly.gram_map(1, b, identity)

        yield poly.gram_map, malformed, "malformed Gram basis", [(old, "")]
    yield poly.gram, gram, True, [("== p", "!= p"), ("a == tuple", "a != tuple")]
    yield poly.gram, lambda: poly.gram(1, {(2,): -1}, basis, [[0, 0], [0, -1]]), False, [
        ("ldl(a).psd and ", ""),
    ]
    yield poly.moment_matrix, lambda: poly.moment_matrix(1, 1, {(2,): 3}), (
        (0, 0), (0, 3)
    ), [
        ("add_exp(e, f)", "add_exp(e, e)"),
        ("Q(0)", "Q(1)"),
        ("monomials(n, d)", "monomials(n, d-1)"),
    ]
    cases = classics()
    for name, edits in [
        ("motzkin", [("a * y.get", "abs(a) * y.get")]),
        ("robinson", [("a * y.get", "-a * y.get")]),
        ("choi-lam", [("a * y.get", "a + y.get")]),
    ]:
        p, y, _, _ = cases[name]
        expected = -3 if name == "robinson" else -1
        yield poly.pairing, lambda p=p, y=y: poly.pairing(p, y), expected, edits
    p, y, _, _ = cases["choi-lam"]
    yield poly.separator, lambda: poly.separator(3, 2, p, y), True, [
        ("< 0 and", "> 0 and"), ("and ldl(a).psd", "and not ldl(a).psd"),
    ]
    yield poly.separator, lambda: poly.separator(1, 1, {(0,): 1}, {}), False, [
        ("< 0 and", "<= 0 and"),
    ]
    yield poly.separator, lambda: poly.separator(1, 1, {(2,): 1}, {(2,): -1}), False, [
        (" and ldl(a).psd", ""),
    ]

    yield poly.separator, lambda: poly.separator(1, 1, {(3,): 1}, {}), (
        "polynomial outside truncation"
    ), [("> 2*d", "> 2*d+1")]
    yield poly.moment_matrix, lambda: poly.moment_matrix(1, 1, {(3,): 1}), (
        "moment outside truncation"
    ), [("> 2*d", "> 2*d+1")]

    def constrained():
        gs = [{(1,): 1}, {(0,): 1, (1,): -1}]
        q = {(0,): 1, (1,): 1}
        return poly.preordering(1, {(1,): 2, (2,): 2, (3,): -2, (4,): -2}, gs, [(2, 3, q)])

    yield poly.multiply, constrained, True, [
        ("a * b", "a + b"), ("add_exp(e, f)", "add_exp(e, e)"),
    ]
    yield poly.preordering, constrained, True, [
        ("multiply(q, q)", "q"),
        ("mask &", "mask =="),
        ("multiply(term, g)", "g"),
        ("w * c", "c"),
        ("total == p", "total != p"),
    ]
    yield poly.preordering, lambda: poly.preordering(1, {}, (), [(0, 0, {(0,): 1})]), (
        "invalid weight or subset"
    ), [("w <= 0", "w < 0")]

    def lifted(name):
        p, _, r, squares = cases[name]
        return poly.lift(len(next(iter(p))), p, r, squares)

    yield poly.norm, lambda: lifted("motzkin"), True, [
        ("2 * (i == j)", "1 * (i == j)"), ("n: 1,", "n: -1,"),
    ]
    yield poly.lift, lambda: lifted("robinson"), True, [
        ("range(natural(r))", "range(natural(r)+1)"),
        ("range(natural(r))", "range(natural(r)-1)"),
    ]
    yield poly.lift, lambda: lifted("choi-lam"), True, [
        ("(w, 0, q)", "(1, 0, q)"), ("multiply(target, norm(n))", "norm(n)"),
    ]
    squares = [(Q(1, 2), {(0,): 1, (1,): 2})]
    yield poly.square_gram, lambda: poly.square_gram(1, squares)[1], [[Q(1, 2), 1], [1, 2]], [
        ("w * q.get", "q.get"), ("q.get(f, 0)", "q.get(e, 0)"),
    ]


def _dispersion():
    yield eft.hankel, lambda: eft.hankel(range(4), 1), ((1, 2), (2, 3)), [
        ("i+j+shift", "i+j"), ("i+j+shift", "i+i+shift"), ("len(s) + 1", "len(s)"),
    ]
    yield eft.stieltjes, lambda: eft.stieltjes((1, 1, 1, 0)), False, [
        ("(0, 1)", "(0,)"),
    ]
    yield eft.stieltjes, lambda: eft.stieltjes((1, 2, 1, 2)), False, [
        ("(0, 1)", "(1,)"),
    ]
    yield eft.stieltjes, lambda: eft.stieltjes((1, 1, 1, 1)), True, [
        ("d < 0", "d <= 0"), ("not ldl(h).psd", "ldl(h).psd"),
    ]

    def second_edge():
        return tuple(eft.facets(4, True))[1]

    edge = (Q(1, 64), Q(-5, 16), 1)
    yield eft._product, second_edge, edge, [
        ("+= a * b", "-= a * b"), ("+= a * b", "+= a + b"), ("out[i+j]", "out[i]"),
    ]
    yield eft.facets, second_edge, edge, [
        ("2 if projected else 1", "1"), ("(-v, 1)", "(v, 1)"),
    ]
    yield eft.facets, lambda: len(tuple(eft.facets(4))), 5, [
        ("i + 1 < j", "i + 1 <= j"), ("adjacent[1:-1]", "adjacent[1:]"),
    ]
    yield eft.facets, lambda: len(tuple(eft.facets(4, True))), 5, [
        ("range(grid + 1)", "range(grid)"),
    ]
    yield eft.facets, lambda: tuple(eft.facets(4, True))[-1], (0, 1, -1), [
        ("(0, 1, -1)", "(0, 1, 1)"),
    ]
    cases = spectra()

    def report(name):
        _, grid, h, a = cases[name]
        return eft.check_moments(h, a, grid)

    yield eft.check_moments, lambda: report("scalar").ok, True, [
        ("value < 0", "value <= 0"),
        ("1 + (-1)**i", "1 - (-1)**i"),
        ("dot(u, h) + dot(v, a)", "dot(u, h) - dot(v, a)"),
    ]
    for name, test, old, new in [
        ("crossing-odd", "crossing-3", "sign = 1 if", "sign = 1 if not"),
        ("crossing-even", "crossing-6", "for i in range(5):", "for i in range(4):"),
        ("leading", "leading", '"leading", (1,', '"leading", (-1,'),
        ("slope", "slope", '"slope", (0, 1,', '"slope", (0, -1,'),
        ("gap", "gap", '"gap", (1, -1,', '"gap", (1, 1,'),
        ("gap", "third-difference", "(0, 0, 1, -1, 0)", "(0, 0, 1, 1, 0)"),
        ("gap", "fourth-difference", "(0, 0, 0, 1, -1)", "(0, 0, 0, 1, 1)"),
        ("hankel", "hankel", '"hankel", base, (1,)', '"hankel", base, (-1,)'),
        ("shift", "shift", '"shift", shift, (0, 1)', '"shift", shift, (0, -1)'),
        ("localizer", "localizer", "(0, 1, -1)))", "(0, 1, 1)))"),
        ("grid", "crossed-facet", "(f[0], 0, f[1],", "(f[0], 0, abs(f[1]),"),
        ("full-grid", "facet", 'check("facet", f)', 'check("facet", _ZERO)'),
    ]:
        def detects(name=name, test=test):
            return any(v.test == test for v in report("bad-" + name).violations)

        yield eft.check_moments, detects, True, [(old, new)]

    yield eft.check_moments, lambda: report("continuum").determinants, (
        Q(1, 72), Q(1, 43200), Q(1, 240), Q(1, 3600)
    ), [
        ("- h[1]**2", "+ h[1]**2"),
        ("determinant(base)", "determinant(shift)"),
        ("determinant(shift)", "determinant(local)"),
        ("determinant(local)", "determinant(base)"),
    ]
    right = tuple(Q(1, 2**j) for j in range(5))
    crossed = (2, 0, Q(1, 2), 0, Q(1, 8))
    yield eft.wilson, lambda: eft.wilson(0, right, crossed), "mass gap must be positive", [
        ("gap <= 0", "gap < 0"),
    ]
    yield eft.check_moments, lambda: eft.check_moments(right, crossed, 16).ok, True, [
        ("grid > 16", "grid >= 16"),
    ]
    yield eft.wilson, lambda: eft.wilson(2, right, crossed).moments, (1,) * 5, [
        ("gap**i", "gap**(i+1)"), ("* gap**i", "/ gap**i"),
    ]


def _outcome(probe):
    # No syntax failures, accidental exceptions or crashes qualify as kills.
    try:
        return probe()
    except (ValueError, ArithmeticError) as exc:
        if (type(exc), str(exc)) not in {
            (ValueError, "invalid weight or subset"),
            (ValueError, "malformed Gram basis"),
            (ValueError, "moment outside truncation"),
            (ValueError, "polynomial outside truncation"),
            (ValueError, "mass gap must be positive"),
            (ValueError, "grid must be zero or 4 through 16"),
            (ArithmeticError, "factorization residual"),
            (ArithmeticError, "invalid negative direction"),
            (ArithmeticError, "minor and compact moment tests disagree"),
        }:
            raise
        return str(exc)


def run():
    """Patch one function at a time so imported references execute the changed code."""
    seen = set()
    for groups in (_linear, _polynomials, _dispersion):
        for function, probe, expected, edits in groups():
            original = function.__code__
            source = inspect.getsource(function)
            if _outcome(probe) != expected:
                raise RuntimeError(f"baseline failed for {function.__name__}")
            for old, new in edits:
                label = f"{function.__name__} {old!r} -> {new!r}"
                if source.count(old) != 1:
                    raise RuntimeError(f"ambiguous or missing edit {label}")
                namespace = {}
                changed = source.replace(old, new)
                exec(compile(changed, "<mutant>", "exec"), function.__globals__, namespace)
                code = namespace[function.__name__].__code__
                if code in seen:
                    raise RuntimeError(f"duplicate mutant {label}")
                seen.add(code)
                try:
                    function.__code__ = code
                    if _outcome(probe) == expected:
                        raise RuntimeError(f"survived {label}")
                finally:
                    function.__code__ = original
    if len(seen) < 100:
        raise RuntimeError("insufficient mutation coverage")
    return len(seen)


if __name__ == "__main__":
    print(run())
