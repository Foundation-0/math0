"""Deterministic examples. All nonintegral parameters are rational."""

from fractions import Fraction as Q
from itertools import product

from . import cancellation
from . import time_domain as time
from .rational import RF, cover, factored, image, initial_jet, mul, poly, scale
from .systems import admissible, bibo, hurwitz, recurrence, solve, values


def _basis():
    return [((Q((-1) ** m * (m + 1), 3), a, m),) for a, m in product((-2, 0, Q(1, 3)), range(4))]


def _mixtures():
    basis = _basis()
    for i, f in enumerate(basis):
        yield f + basis[(i + 1) % 12] + basis[(i + 6) % 12]
    yield ((1, -1, 0), (-1, -1, 0), (1, 0, 2), (0, 7, 5))
    yield ((1, -1, 0), (Q(-3, 7), Q(-1, 2), 1), (Q(-2, 3), -1, 4))
    yield ((1, 0, 0), (-1, 0, 0))
    yield ()


def laws():
    signals = _basis() + list(_mixtures()) + [((1, Q(-3, 2), 9),)]
    for i, f in enumerate(signals):
        h = image(f)
        n = 1 + i % 7
        yield {
            "signal": f,
            "num": h.num,
            "den": h.den,
            "order": n,
            "jets": tuple(initial_jet(f, k) for k in range(n + 1)),
            "shift": Q(i % 7 - 3, 5),
            "power": i % 5,
        }


def convolutions():
    basis = _basis()
    mixtures = list(_mixtures())
    pairs = list(product(basis, repeat=2)) + list(zip(mixtures, reversed(mixtures)))
    pairs += [
        (((0, 2, 1),), ((1, 2, 0),)),
        (((1, -2, 5),), ((1, -2, 6),)),
        (((1, -1, 0),), ((1, Q(-100001, 100000), 0),)),
    ]
    for f, g in pairs:
        yield {"f": f, "g": g, "result": time.convolve(f, g)}


def _factored_cases():
    for a, m in product((-2, Q(-1, 2), 0, Q(1, 3)), range(1, 5)):
        yield {a: m}, (1,), 1
        yield {a: m, -3: 2}, (2, -1, Q(2, 3)), Q(-3, 2)
    yield {-1: 1, Q(-100001, 100000): 1}, (1,), 1
    yield {-2: 1, -1: 1, 0: 1}, (2, 3, 5), 1
    yield {-1: 4, -3: 3, 0: 1}, (1, 2, 3, 4, 5, 6, 7, 8), 1
    yield {Q(-2, 3): 12}, (3, -1, 2), -5
    yield {-3: 1, 0: 2, 1: 1}, (0, -1, 1), 1
    yield {1: 2, -1: 1}, (1, -2, 1), 1
    yield {0: 3, 2: 2}, (0,), 1


def fractions():
    for poles, num, leading in _factored_cases():
        den = scale(factored(poles), leading)
        h = RF(num, den)
        parts = cover(num, den, poles)
        iv, fv = values(h)
        yield {
            "num": num,
            "den": den,
            "factors": tuple(sorted(poles.items())),
            "residues": tuple((a, k, r) for (a, k), r in sorted(parts.items())),
            "initial": iv,
            "final": fv,
            "bibo": bibo(h),
            "fvt": admissible(h),
            "minors": hurwitz(h.den),
            "fvt_minors": hurwitz((RF((0, 1)) * h).den),
        }


def nonsplit():
    # Real quadratic factors have negative discriminant. Include a cancelled
    # unstable pair and both single and repeated zero factors.
    for damping, zeros, cancel in product((-1, 0, Q(1, 2), 2), range(3), (False, True)):
        pair = poly((2, damping, 1))
        rest = (Q(0),) * zeros + poly((3, 1))
        d = mul(pair, rest)
        n = pair if cancel else poly((1, -2, 3))
        h = RF(n, d)
        iv, fv = values(h)
        yield {
            "num": n,
            "den": d,
            "damping": damping,
            "zeros": zeros,
            "cancel": cancel,
            "minors": hurwitz(h.den),
            "fvt_minors": hurwitz((RF((0, 1)) * h).den),
            "initial": iv,
            "final": fv,
            "bibo": bibo(h),
            "fvt": admissible(h),
        }


def odes():
    problems = [
        ({-1: 1}, (1,), ((1, 0, 0),), (0,)),
        ({-1: 2}, (1,), ((1, -1, 0),), (0, 0)),
        ({-1: 2}, (0, 1), ((2, -1, 1), (1, 0, 0)), (1, -2)),
        ({1: 1, -1: 1}, (1, 1), ((1, 1, 0),), (0, 3)),
        ({0: 3}, (1, 2, 1), ((2, 0, 2), (-1, 0, 0)), (1, 2, 3)),
        ({-2: 2, -3: 1}, (0,), (), (2, 1, -1)),
        (
            {Q(-2, 3): 2, 0: 1},
            (3, Q(1, 2), -1),
            ((1, Q(-2, 3), 2), (Q(1, 3), -1, 0)),
            (0, 1, Q(-2, 7)),
        ),
        (
            {-3: 1, -2: 2, 0: 1},
            (2, -1, 1, 3),
            ((1, -1, 0), (2, -1, 1), (-1, -1, 1), (1, -3, 2)),
            (3, 1, -2, 4),
        ),
    ]
    for i, (poles, n, u, y0) in enumerate(problems):
        d = scale(factored(poles), (1, Q(-2, 3))[i % 2])
        yield {
            "den": d,
            "num": n,
            "factors": tuple(sorted(poles.items())),
            "u": u,
            "initials": y0,
            "solution": solve(d, n, poles, iter(u), y0),
            "jets": recurrence(d, n, iter(u), y0, 12),
        }


def obstructions():
    yield {"kind": "growth", "num": (1,), "den": (-1, 1), "naive": 0, "inverse": ((1, 1, 0),)}
    for w in (1, Q(5, 3)):
        yield {
            "kind": "oscillation",
            "omega": w,
            "num": (w,),
            "den": (w * w, 0, 1),
            "naive": 0,
            "phases": (Q(1, 2), Q(3, 2)),
            "values": (1, -1),
        }
    yield {
        "kind": "feedthrough",
        "num": (2, 1),
        "den": (1, 1),
        "impulse": 1,
        "regular": ((1, -1, 0),),
        "right": 1,
        "limit": "+infinity",
    }
    yield {"kind": "binary32", "witness": cancellation.certificate()}
