"""Rational primal-dual certificates, exposed faces and a Laurent limit proof."""

import sys
from fractions import Fraction as F
from pathlib import Path

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.exact import check, decode, encode, ldl, square, verify_ldl


def matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def inner(a, b):
    return sum(x*y for row, col in zip(a, b) for x, y in zip(row, col))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def slack(a, c, y):
    return matrix(len(c), lambda i, j: c[i][j] - sum(
        u * t[i][j] for t, u in zip(a, y)))


def restrict(t, support):
    return [[t[i][j] for j in support] for i in support]


def _symmetric(t, n):
    square(t, n)
    check(all(type(t[i][j]) in (int, F) and t[i][j] == t[j][i]
              for i in range(n) for j in range(n)), "expected a rational symmetric matrix")


def verify_pair(a, b, c, x, y, x_ldl, s_ldl, primal, dual, *, optimal=True):
    """Check feasibility, both objectives and (by default) full optimality.

    The supplied factors are pairs (unit lower matrix, diagonal vector).
    Pass optimal=False only for a feasible pair with separate bound proofs.
    """
    check(type(optimal) is bool, "expected Boolean mode")
    n = len(c)
    check(len(a) == len(b) == len(y), "affine dimension mismatch")
    for t in [c, x, *a]:
        _symmetric(t, n)
    for lower, diag in (x_ldl, s_ldl):
        square(lower, n)
        check(all(type(z) in (int, F) for row in lower + [diag] for z in row),
              "expected rational factors")
    check(all(type(z) in (int, F) for z in [*b, *y, primal, dual]), "non-rational data")
    s = slack(a, c, y)
    verify_ldl(x, *x_ldl)
    verify_ldl(s, *s_ldl)
    check([inner(t, x) for t in a] == list(b), "primal infeasibility")
    check(primal == inner(c, x) and dual == dot(b, y), "wrong objective")
    check(primal - dual == inner(x, s) >= 0, "invalid gap")
    if optimal:
        check(all(dot(row, col) == 0 for row in x for col in zip(*s)),
              "nonzero complementary product")
        check(primal == dual, "nonzero gap")


def _raw_problem(name):
    if name == "fixed-diagonal":
        return ([[[1, 0], [0, 0]], [[0, 0], [0, 1]]], [4, 9],
                [[0, F(-1, 2)], [F(-1, 2), 0]])
    if name == "trace-projector":
        v = [1, 2, -2]
        return ([matrix(3, lambda i, j: int(i == j))], [1],
                matrix(3, lambda i, j: v[i]*v[j] + F(int(i == j), 3)))
    if name == "rank-one":
        t = [[0, 0, 0], [0, 1, 1], [0, 1, 1]]
        return [t], [1], matrix(3, lambda i, j: F(2, 5)*t[i][j] + int(i == j == 0))
    if name in ("finite-gap", "reduced-face"):
        return ([[[1, 0, 0], [0, 0, 0], [0, 0, 0]],
                 [[0, 0, 1], [0, 1, 0], [1, 0, 0]]],
                [0, 1], [[0, 0, 0], [0, 1, 0], [0, 0, 0]])
    check(name == "unattained", "unknown problem")
    return [[[0, F(1, 2)], [F(1, 2), 0]]], [1], [[1, 0], [0, 0]]


def _entries(t, fn):
    check(type(t) is list and all(type(row) is list for row in t), "expected matrix rows")
    return [[fn(z) for z in row] for row in t]


def _vector(t):
    check(type(t) is list, "expected vector")
    return list(map(decode, t))


def _problem(name):
    a, b, c = _raw_problem(name)
    return [_entries(t, F) for t in a], list(map(F, b)), _entries(c, F)


def pack_factor(t):
    lower, d = ldl(t)
    return {"L": _entries(lower, encode), "d": list(map(encode, d))}


def factor(w):
    check(type(w) is dict and w.keys() == {"L", "d"}, "bad factor keys")
    return _entries(w["L"], decode), _vector(w["d"])


def _base(name):
    a, b, c = _problem(name)
    return {"id": name, "kind": "sdp", "a": [_entries(t, encode) for t in a],
            "b": list(map(encode, b)), "c": _entries(c, encode)}


def _pair(name, x, y, **proof):
    a, b, c = _problem(name)
    if name == "reduced-face":
        a = [restrict(t, proof["support"]) for t in a]
        c = restrict(c, proof["support"])
    return dict(_base(name), **proof, x=_entries(x, encode), y=list(map(encode, y)),
                x_ldl=pack_factor(x), s_ldl=pack_factor(slack(a, c, y)),
                primal=encode(inner(c, x)), dual=encode(dot(b, y)))


def examples():
    u = [1, 2, -2]
    p = matrix(3, lambda i, j: F(int(i == j), 2) - F(u[i]*u[j], 18))
    x = matrix(3, lambda i, j: F(int(i > 0 and j > 0), 4))
    limit = dict(_base("unattained"), y=["0"], s_ldl=pack_factor([[1, 0], [0, 0]]),
                 infimum="0", excluded_minor="-1",
                 # Matrix coefficients at k^-1, 1, k, in that order.
                 path=[[["1", "0"], ["0", "0"]], [["0", "1"], ["1", "0"]],
                       [["0", "0"], ["0", "1"]]],
                 interior=[["2", "1"], ["1", "2"]], interior_ldl=pack_factor([[2, 1], [1, 2]]))
    return [
        _pair("fixed-diagonal", [[4, 6], [6, 9]], [F(-3, 4), F(-1, 3)]),
        _pair("trace-projector", p, [F(1, 3)]),
        _pair("rank-one", x, [F(2, 5)]),
        _pair("finite-gap", [[0, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0],
              primal_zero_row=0, dual_zero_row=2),
        _pair("reduced-face", [[1, 0], [0, 1]], [0, 1], exposer=["1", "0"], support=[1, 2]),
        limit,
    ]


def _gap(r, a, b, c):
    i, j = r["primal_zero_row"], r["dual_zero_row"]
    check(type(i) is int and type(j) is int and (i, j) == (0, 2), "wrong zero rows")
    # E_ii • X = 0 forces row i to vanish by every 2x2 principal minor there.
    check(a[0] == matrix(3, lambda h, k: int(h == k == i)) and b[0] == 0, "no exposed row")
    keep = [h for h in range(3) if h != i]
    check(restrict(c, keep) == restrict(a[1], keep) and b[1] == decode(r["primal"]) == 1,
          "primal objective not forced")
    # The affine identities S_jj = 0 and S_ij = -bᵀy hold for every y.
    check(all(t[j][j] == 0 for t in a + [c]), "no dual zero row")
    check(c[i][j] == 0 and [t[i][j] for t in a] == b and decode(r["dual"]) == 0,
          "dual objective not forced")


def _face(r, a, b, c):
    z = _vector(r["exposer"])
    keep = r["support"]
    check(len(z) == len(a) and dot(b, z) == 0, "wrong exposing functional")
    e = matrix(3, lambda i, j: sum(z[k]*t[i][j] for k, t in enumerate(a)))
    check(e == [[1, 0, 0], [0, 0, 0], [0, 0, 0]], "wrong exposing matrix")
    check(keep == [1, 2] and all(type(i) is int for i in keep), "wrong kernel basis")
    # X is supported on ker(e). Compression and zero padding are inverse
    # on the face, preserving both the constraints and the objective.
    return [restrict(t, keep) for t in a], restrict(c, keep)


def _limit(r, a, b, c):
    y = _vector(r["y"])
    check(len(y) == 1 and dot(b, y) == decode(r["infimum"]) == 0, "wrong lower bound")
    verify_ldl(slack(a, c, y), *factor(r["s_ldl"]))
    check(c[1][1] == a[0][1][1] == 0, "dual may have interior")
    strict = _entries(r["interior"], decode)
    _symmetric(strict, 2)
    strict_factor = factor(r["interior_ldl"])
    verify_ldl(strict, *strict_factor)
    check(all(d > 0 for d in strict_factor[1]) and inner(a[0], strict) == b[0],
          "invalid strict primal point")

    check(type(r["path"]) is list, "bad path")
    path = [_entries(t, decode) for t in r["path"]]
    check(len(path) == 3, "expected Laurent powers -1, 0, 1")
    for t in path:
        _symmetric(t, 2)
    check([inner(a[0], t) for t in path] == [0, b[0], 0], "infeasible path")
    check([inner(c, t) for t in path] == [1, 0, 0], "objective is not 1/k")
    # Verify the identity k X(k) = (1,k)ᵀ(1,k) coefficient by coefficient.
    # Equivalently L21=k and d=(1/k,0) for every positive k.
    for power, t in enumerate(path):
        check(t == matrix(2, lambda i, j: int(i+j == power)), "invalid path factorization")
    check(c == [[1, 0], [0, 0]] and a[0][0][0] == a[0][1][1] == 0, "wrong limit model")
    off = b[0] / (2*a[0][0][1])
    check(decode(r["excluded_minor"]) == -off*off < 0, "no obstruction at zero")


def unpack_pair(r):
    """Read a fixed benchmark, projecting it only after checking the exposer."""
    a, b, c = _problem(r["id"])
    if r["id"] == "reduced-face":
        a, c = _face(r, a, b, c)
    return (a, b, c, _entries(r["x"], decode), _vector(r["y"]),
            factor(r["x_ldl"]), factor(r["s_ldl"]), decode(r["primal"]), decode(r["dual"]))


def verify(r):
    name = r["id"]
    base = _base(name)
    check(all(r[k] == v for k, v in base.items()), "changed problem data")
    a, b, c = _problem(name)
    keys = set(base) | {"y", "s_ldl"}
    if name == "unattained":
        check(r.keys() == keys | {"path", "infimum", "excluded_minor", "interior", "interior_ldl"},
              "wrong limit fields")
        _limit(r, a, b, c)
        return
    keys.update(("primal", "dual", "x", "x_ldl"))
    if name == "finite-gap":
        keys.update(("primal_zero_row", "dual_zero_row"))
        _gap(r, a, b, c)
    if name == "reduced-face":
        keys.update(("support", "exposer"))
    check(r.keys() == keys, "wrong pair fields")
    args = unpack_pair(r)
    verify_pair(*args, optimal=name != "finite-gap")
    if name == "reduced-face":
        check(all(d > 0 for d in args[5][1]), "missing relative interior point")


if __name__ == "__main__":
    for witness in examples():
        verify(witness)
        print(witness["id"], "verified")
