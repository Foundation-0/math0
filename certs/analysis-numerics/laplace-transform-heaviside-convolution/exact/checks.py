"""Independent comparisons of symbolic results. Every failure is unconditional."""

from fractions import Fraction as Q

from . import cancellation
from . import time_domain as time
from .matching import match
from .rational import (
    RF,
    ZERO,
    cover,
    derivative_image,
    division,
    factored,
    image,
    initial_jet,
    scale,
)
from .systems import admissible, bibo, hurwitz, values


class Rejected(ValueError):
    """A certificate disagreed with an independent computation."""


def equal(actual, expected, context):
    if actual != expected:
        raise Rejected(f"{context} (got {actual!r}, expected {expected!r})")


def cross(pair, h, context):
    """Form every coefficient of A D - B C directly, with no gcd reduction."""
    a, b = pair
    if not b or not any(b):
        raise Rejected("zero transform denominator")
    residual = [Q(0)] * (max(len(a) + len(h.den), len(b) + len(h.num)) - 1)
    for sign, p, q in ((1, a, h.den), (-1, b, h.num)):
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                residual[i + j] += sign * x * y
    equal(residual, [0] * len(residual), context)


def laws(row):
    f, n, a, m = (row[k] for k in ("signal", "order", "shift", "power"))
    h = image(f)
    equal((h.num, h.den), (row["num"], row["den"]), "transform table")
    cross(time.laplace(f), h, "integration by parts")
    jets = tuple(time.initial(f, j) for j in range(n + 1))
    equal(row["jets"], jets, "initial derivatives")
    laurent = tuple(initial_jet(f, j) for j in range(n + 1))
    equal(jets, laurent, "Laurent expansion")
    equal(values(h)[0], jets[0], "initial value")
    for k in sorted({0, 1, n}):
        cross(
            time.laplace(time.derivative(f, k)), derivative_image(h, laurent[:k]), f"derivative {k}"
        )
    cross(time.laplace(time.shift(f, a)), h.shifted(a), "shift")
    cross(
        time.laplace(time.times_power(f, m)),
        RF(((-1) ** m,)) * h.differentiated(m),
        "time multiplication",
    )


def convolutions(row):
    f, g, result = (row[k] for k in ("f", "g", "result"))
    equal(result, time.convolve(g, f), "convolution commutativity")
    if len(f) == len(g) == 1 and f[0][1] == g[0][1]:
        c, a, m = f[0]
        d, _, n = g[0]
        equal(result, ((c * d, a, m + n + 1),) if c * d else (), "resonance")
    cross(time.laplace(result), image(f) * image(g), "product")
    equal(time.initial(result), 0, "convolution endpoint")


def _endpoints(row, h, iv, fv, stable):
    equal(row["minors"], hurwitz(h.den), "Hurwitz minors")
    equal(row["fvt_minors"], hurwitz((RF((0, 1)) * h).den), "sF minors")
    equal((row["bibo"], bibo(h)), (stable, stable), "BIBO")
    equal((row["fvt"], admissible(h)), (fv is not None,) * 2, "FVT pole condition")
    equal((row["initial"], row["final"]), (iv, fv), "endpoint data")
    equal(values(h), (iv, fv), "companion endpoints")


def fractions(row):
    n, d = row["num"], row["den"]
    poles = dict(row["factors"])
    equal(len(poles), len(row["factors"]), "duplicate pole")
    residues = {(a, k): r for a, k, r in row["residues"]}
    equal(len(residues), len(row["residues"]), "duplicate residue")
    equal(len(residues), len(d) - 1, "number of Laurent coefficients")
    equal(residues, match(n, d, poles), "coefficient matching")
    equal(residues, cover(n, d, poles), "Taylor cover-up")
    f = tuple((r, a, k - 1) for (a, k), r in residues.items() if r)
    h = RF(n, d)
    cross(time.laplace(f), h, "inverse transform")
    rebuilt = image(f)
    cross((n, d), rebuilt, "unreduced rational reconstruction")
    stable = all(a < 0 for _, a, _ in f)
    converges = all(a < 0 or (a == 0 and m == 0) for _, a, m in f)
    fv = sum((r for r, a, m in f if a == m == 0), Q(0)) if converges else None
    _endpoints(row, h, time.initial(f), fv, stable)


def nonsplit(row):
    # Known factors independently determine the root signs and the residue
    # at zero, even when the quadratic has no rational roots.
    p, z, cancel = row["damping"], row["zeros"], row["cancel"]
    if p * p >= 8:
        raise Rejected("quadratic must have a nonreal pair")
    equal(row["den"], (0,) * z + (6, 2 + 3 * p, 3 + p, 1), "quadratic times linear")
    equal(row["num"], (2, p, 1) if cancel else (1, -2, 3), "quadratic input")
    decays = cancel or p > 0
    iv = 0 if z else (1 if cancel else 3)
    fv = None
    if decays and z <= 1:
        fv = (Q(1, 3) if cancel else Q(1, 6)) if z else Q(0)
    _endpoints(row, RF(row["num"], row["den"]), iv, fv, decays and z == 0)


def odes(row):
    y, u, d, n = (row[k] for k in ("solution", "u", "den", "num"))
    poles = dict(row["factors"])
    equal(len(poles), len(row["factors"]), "duplicate ODE factor")
    equal(scale(factored(poles), d[-1]), d, "ODE denominator")
    equal(len(row["initials"]), len(d) - 1, "ODE order")
    equal(time.operator(y, d), time.operator(u, n), "ODE coefficients")
    jets = tuple(time.initial(y, j) for j in range(len(d) - 1 + 12))
    equal(jets[: len(d) - 1], row["initials"], "ODE initial data")
    equal(jets, row["jets"], "discrete derivative recurrence")

    # Check the transformed equation again, term by term, including input jets.
    def transformed(signal, coefficients):
        h = image(signal)
        boundary = []
        out = RF(ZERO)
        for k, c in enumerate(coefficients):
            out += RF((c,)) * derivative_image(h, boundary)
            boundary.append(time.initial(signal, k))
        return out

    equal(transformed(y, d), transformed(u, n), "transformed ODE")


def _reject_fvt(h, naive):
    sh = RF((0, 1)) * h
    equal((bibo(h), admissible(h), values(h)[1]), (False, False, None), "unstable system")
    equal(sh.num[0] / sh.den[0], naive, "blind substitution")
    equal(naive, 0, "spurious finite answer")


def obstructions(row):
    kind = row["kind"]
    if kind == "binary32":
        witness = row["witness"]
        cancellation.verify(witness)
        gap = Q(witness["gap"])
        poles = {-1: 1, -1 - gap: 1}
        r = match((1,), (1 + gap, 2 + gap, 1), poles)
        equal([str(r[-1, 1]), str(r[-1 - gap, 1])], witness["residues"], "close poles")
        equal(
            (
                witness["common_exp_bits"],
                witness["naive_bits"],
                witness["correct_bits"],
                witness["taylor_bits"],
            ),
            ("3f7fc008", "00000000", "3a7fc008", "3a7fc008"),
            "rounding",
        )
        return
    h = RF(row["num"], row["den"])
    if kind == "growth":
        equal(row["inverse"], ((1, 1, 0),), "growing mode")
        cross(time.laplace(row["inverse"]), h, "unstable inverse")
        _reject_fvt(h, row["naive"])
    elif kind == "oscillation":
        w = row["omega"]
        if w <= 0:
            raise Rejected("frequency must be positive")
        # The unique solution of y'' + w^2 y = 0 with jets (0, w) is sin(wt).
        equal(RF((w * w, 0, 1)) * h, RF((w,)), "oscillator initial data")
        equal(row["phases"], (Q(1, 2), Q(3, 2)), "phases in units of pi")
        cycle = (0, 1, 0, -1)
        samples = tuple(cycle[int(2 * p) % 4] for p in row["phases"])
        equal(row["values"], samples, "quarter-period subsequences")
        if samples[0] == samples[1]:
            raise Rejected("subsequences have the same value")
        _reject_fvt(h, row["naive"])
    elif kind == "feedthrough":
        direct, remainder = division(row["num"], row["den"])
        equal((direct, row["impulse"]), ((1,), 1), "impulse weight")
        equal(row["regular"], ((1, -1, 0),), "regular part")
        cross(time.laplace(row["regular"]), RF(remainder, h.den), "regular part")
        equal(time.initial(row["regular"]), row["right"], "regular right limit")
        sh = RF((0, 1)) * h
        if h.strictly_proper() or len(sh.num) <= len(sh.den) or sh.num[-1] <= 0:
            raise Rejected("expected positive unbounded sF")
        equal(row["limit"], "+infinity", "improper IVT")
        try:
            values(h)
        except ValueError:
            return
        raise Rejected("improper IVT accepted")
    else:
        raise Rejected("unknown obstruction")
