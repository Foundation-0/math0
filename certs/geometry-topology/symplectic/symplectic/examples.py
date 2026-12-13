"""Reproducible certificate producer. No verifier imports this module."""

from fractions import Fraction as Q

from . import flow, quantum, spectrum
from .matrix import (J, bareiss, diag, eye, inverse, matrix, mul, omega,
                     projection_area_sq, scale, transpose)


def _line(*fields):
    return " ".join(map(str, fields)) + "\n"


def _flat(a):
    return tuple(x for row in a for x in row)


def _shear(a, b):
    i, z = eye(len(a)), scale(0, a)
    return mul(flow.blocks(i, a, z, i), flow.blocks(i, z, b, i))


def dense():
    """Three full shears so every coordinate contributes to the pullback."""
    a = matrix(((2, 1, 3), (1, 4, 2), (3, 2, 1)))
    b = matrix(((1, 2, 2), (2, 3, 1), (2, 1, 4)))
    return mul(_shear(a, b), _shear(b, scale(0, a)))


def group(name, s):
    d = len(s)
    u = tuple(Q(i+1, i+2) for i in range(d))
    v = tuple((-1)**i * (i+3) for i in range(d))
    areas = [projection_area_sq(s, i) for i in range(d//2)]
    return _line("S", name, d, *_flat(s), *u, *v, bareiss(s), omega(u, v), *areas)


def williamson(name, v, basis=None, nu=(), bits=8):
    p = spectrum.characteristic(v)
    intervals = spectrum.isolate(p, bits)
    extra = () if basis is None else (*_flat(basis), *nu)
    return _line("W", name, len(v), *_flat(v), *p, len(intervals), *_flat(intervals),
                 int(basis is not None), *extra)


def _decision(v):
    p = spectrum.characteristic(v)
    return (*p, spectrum.sturm_count(p, 0, Q(1, 2)), int(quantum.physical(v)))


def gaussian(name, v, a=0, b=0, w=()):
    claim = _decision(v)
    if len(v) == 4 and claim[-1]:
        pt = quantum.partial_transpose(v)
        claim += _decision(pt)
        if not claim[-1]:
            w = w or quantum.negative_witness(pt)
            claim += (*_flat(w), quantum.witness(pt, w))
    return _line("Q", name, len(v), *_flat(v), a, b, *claim)


def orbit(name, method, k, h, steps=0):
    t, d, positive = flow.step(method, k, h)
    trace = sum(row[i] for i, row in enumerate(t))
    extra = ()
    if steps:
        start = (1, 2) if len(t) == 2 else (1, -2, 3, 1)
        end, before, after = flow.replay(method, t, d, start, steps)
        extra = (*start, *end, before, after)
    return _line("F", name, method, len(k), *_flat(k), h, *_flat(t), bareiss(t), trace,
                 int(positive), *_flat(d), steps, *extra)


def frame(lines):
    lines = list(lines)
    return (_line("SC1", len(lines)) + "".join(lines)).encode("ascii")


def records():
    half = Q(1, 2)
    shear = _shear(matrix(((half, -1), (-1, 2))), matrix(((1, 2), (2, 0))))
    yield group("dense", dense())
    yield group("fourier", J(1))
    yield group("shears", shear)
    yield group("rescale", diag((2, 3, half, Q(1, 3))))
    yield group("four_modes", J(4))

    nu = (half, Q(3, 2))
    v = mul(transpose(shear), mul(diag(nu+nu), shear))
    yield williamson("rational_pair", v, inverse(shear), nu)
    yield williamson("irrational_pair", diag((2, 3, 1, 1)), bits=12)
    yield williamson("rational_obstruction", diag((3, Q(1, 3))))
    yield williamson("repeated", quantum.tmsv(5, 3),
                     flow.blocks(matrix(((Q(5, 4), Q(-3, 4)), (Q(-3, 4), Q(5, 4)))),
                                 scale(0, eye(2)), scale(0, eye(2)),
                                 matrix(((Q(5, 4), Q(3, 4)), (Q(3, 4), Q(5, 4))))),
                     (half, half))
    modes = (half, 1, 1, 2)
    yield williamson("degenerate", diag(modes*2), J(4), modes, bits=5)
    # Same spectrum under a non-orthogonal rational change of coordinates.
    yield gaussian("global_shear", v)
    yield gaussian("coherent", scale(half, eye(4)))
    yield gaussian("thermal", diag((Q(3, 4), Q(7, 5))*2))
    for a, b in ((2, 1), (5, 3), (7, -2), (3, 0)):
        sign = -1 if b > 0 else 1
        w = ((1, 0), (sign, 0), (0, 1), (0, sign))
        yield gaussian("squeeze_" + str(a), quantum.tmsv(a, b), a, b, w)
    for suffix, epsilon in (("at", 0), ("below", Q(1, 10**7)), ("above", Q(-1, 10**7))):
        x = half - epsilon
        yield gaussian("single_" + suffix, diag((x, x)))
        c, s = (1+x)/2, (1-x)/2
        mixed = matrix(((c, s, 0, 0), (s, c, 0, 0), (0, 0, c, -s), (0, 0, -s, c)))
        yield gaussian("ppt_" + suffix, mixed, w=((1, 0), (-1, 0), (0, 1), (0, -1)))
    yield gaussian("two_violations", diag((Q(1, 3), Q(1, 4))*2))
    yield gaussian("multiple_modes", diag(modes*2))
    yield gaussian("zero_pivot_coupling", matrix(((1, 0, 0, 0), (0, 1, 0, 0),
                                                (0, 0, Q(1, 4), Q(1, 8)), (0, 0, Q(1, 8), 1))))

    unit, coupled = matrix(((1,),)), matrix(((2, 1), (1, 2)))
    for name, k in (("single", unit), ("coupled", coupled)):
        yield orbit("euler_" + name, flow.EULER, k, 1, 24)
        yield orbit("verlet_" + name, flow.VERLET, k, 1, 100000)
        yield orbit("midpoint_" + name, flow.MIDPOINT, k, 2, 100000)
        yield orbit("fourth_" + name, flow.RATIONAL_FOURTH, k, 1 if k == unit else 3)
    yield orbit("verlet_fractional", flow.VERLET, unit, half, 16)
    yield orbit("midpoint_fractional", flow.MIDPOINT, unit, 1, 24)
    for name, h in (("inside", Q(1999, 1000)), ("edge", 2), ("outside", Q(2001, 1000))):
        yield orbit("verlet_" + name, flow.VERLET, unit, h, 19 if h == 2 else 2)
        yield orbit("midpoint_" + name, flow.MIDPOINT, unit, h)
    for name, n, h in (("full", 1, 1), ("half", 1, half), ("coupled", 2, half)):
        t, d = flow.yoshida(h, n)
        yield _line("Y", "yoshida_" + name, n, h, *_flat(t), *_flat(d))
