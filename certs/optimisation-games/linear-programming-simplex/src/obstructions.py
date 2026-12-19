"""Counterexamples with explicit failure conditions, including rounded arithmetic."""

import struct
from fractions import Fraction as Q
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from exact import Rejected, dot, dual, fields, primal, problem, rational, require, vector
from exact import verify as verify_lp
from examples import encode


def _forgeries():
    gap = encode("optimal", "slack", [[1]], [2], [1], x=[1], y=[2], value=1)
    yield gap, "duality-gap"
    for name, a, b, y, bound, failure in (
        ("wrong-bound", [[1], [-1]], [1, 0], [1, 1], 1, "farkas-bound"),
        ("zero-bound", [[1], [-1]], [1, -1], [1, 1], 0, "farkas-bound"),
        ("negative-weight", [[-1]], [1], [-1], -1, "negative-farkas"),
        ("negative-column", [[-1]], [-1], [1], -1, "farkas-column"),
    ):
        yield encode("infeasible", name, a, b, [1], y=y, contradiction=bound), failure


def _instance(bits, mode):
    scale = 2 ** {32: 24, 64: 53}[bits]
    name = f"{mode}-{bits}"
    if mode == "collapse":
        a = [[scale, 1], [scale + 1, 1]]
        b = [scale, scale]
        c = [1, 0]
        z = Q(scale, scale + 1)
        return encode("optimal", name, a, b, c, x=[z, 0],
                      y=[0, Q(1, scale + 1)], value=z)
    return encode("optimal", name, [[1, 1], [0, 1]], [scale, 1], [1, 1],
                  x=[scale - 1, 1], y=[1, 0], value=scale)


def _trial(reference, bits, mode):
    """Run the small rounded solver/checker on these two specific families."""
    def fl(v):
        if bits == 32:
            return struct.unpack(">f", struct.pack(">f", v))[0]
        return float(v)

    def inner(u, v):
        acc = fl(0)
        for i, j in zip(u, v, strict=True):
            acc = fl(acc + fl(i * j))
        return acc

    a, b, c = problem(reference)
    fa = [list(map(fl, row)) for row in a]
    fb, fc = list(map(fl, b)), list(map(fl, c))
    if mode == "collapse":
        # With c=(1,0) and positive second column, x2=0 maximizes
        # the allowable x1. Choose the tighter intercept, first on ties.
        intercepts = [fl(fb[i] / fa[i][0]) for i in range(2)]
        active = intercepts.index(min(intercepts))
        x = [intercepts[active], fl(0)]
        y = [fl(0), fl(0)]
        y[active] = fl(1 / fa[active][0])
    else:
        # The second candidate tests a rounded sum with exact input entries.
        x, y = [fb[0], fb[1]], [fl(1), fl(0)]
    p = [fl(t - inner(row, x)) for t, row in zip(fb, fa, strict=True)]
    q = [fl(inner(col, y) - t) for col, t in zip(zip(*fa), fc, strict=True)]
    require(min(x + y + p + q) >= 0, "rounded-infeasible")
    require(inner(y, p) == 0 and inner(x, q) == 0, "rounded-slackness")
    require(inner(fc, x) == inner(fb, y), "rounded-gap")
    det = a[0][0] * a[1][1] - a[1][0] * a[0][1]
    rounded = fl(fl(fa[0][0] * fa[1][1]) - fl(fa[1][0] * fa[0][1]))
    if mode == "collapse":
        require(det == -1 and rounded == 0, "basis-collapse")
    point = list(map(Q, x))
    slacks = [t - dot(row, point) for t, row in zip(b, a, strict=True)]
    require(min(point) >= 0 and min(slacks) == -1, "missing-violation")
    require(dot(c, point) > rational(reference["value"]), "objective")
    return dict(x=list(map(str, point)), y=[str(Q(v)) for v in y],
                rounded_slack=[str(Q(v)) for v in p], exact_slack=list(map(str, slacks)),
                determinant=str(det), rounded_determinant=str(Q(rounded)),
                rounded_value=str(Q(inner(fc, x))), exact_value=str(dot(c, point)))


def records():
    result = [dict(kind="forgery", name="forged-" + candidate["name"],
                   candidate=candidate, failure=failure)
              for candidate, failure in _forgeries()]
    for bits in (32, 64):
        for mode in ("collapse", "addition"):
            reference = _instance(bits, mode)
            result.append(dict(kind="drift", name=reference["name"], reference=reference,
                               bits=bits, mode=mode, trial=_trial(reference, bits, mode)))
    return result


def verify(record):
    if record["kind"] == "forgery":
        fields(record, "kind", "name", "candidate", "failure")
        candidate, failure = record["candidate"], record["failure"]
        require(any(candidate == r and failure == reason for r, reason in _forgeries()), "forgery")
        require(record["name"] == "forged-" + candidate["name"], "name")
        if failure == "duality-gap":
            a, b, c = problem(candidate)
            x, y = vector(candidate["x"], len(c)), vector(candidate["y"], len(b))
            p, q = primal(a, b, x), dual(a, c, y)
            require(dot(b, y) - dot(c, x) == dot(y, p) + dot(x, q) == 3, "gap")
            require(dot(y, p) > 0 and dot(x, q) > 0, "slackness")
        try:
            verify_lp(candidate)
        except Rejected as exc:
            require(str(exc) == failure, "wrong-rejection")
            return
        raise Rejected("accepted-forgery")

    fields(record, "kind", "name", "bits", "mode", "reference", "trial")
    bits, mode = record["bits"], record["mode"]
    require(record["kind"] == "drift" and type(bits) is int and bits in (32, 64), "precision")
    require(mode in ("collapse", "addition"), "mode")
    reference = record["reference"]
    require(reference == _instance(bits, mode) and record["name"] == reference["name"], "instance")
    verify_lp(reference)
    require(record["trial"] == _trial(reference, bits, mode), "trial")


if __name__ == "__main__":
    for certificate in records():
        verify(certificate)
        print(certificate["name"], certificate["kind"])
