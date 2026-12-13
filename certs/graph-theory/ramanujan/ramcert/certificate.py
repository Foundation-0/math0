"""Canonical evidence and independent recomputation from the embedded graph."""
from dataclasses import dataclass
from itertools import chain

from .graphs import edges, from_edges, validate
from .incidence import Kernel, kernel
from .lifts import census, lift
from .spectral import bass, bounds, charpoly, count_leq, divexact, jury, product, squarefree


@dataclass(frozen=True)
class Analysis:
    degree: int
    incidence: Kernel
    characteristic: tuple[int, ...]
    nontrivial: tuple[int, ...]
    counts: tuple[int, int, int, int]
    ramanujan: bool
    graph_rh: bool | None
    gap: bool | None


def analyze(g):
    """Decide the inclusive bound, removing all component-trivial roots."""
    d = validate(g)
    ker = kernel(g)
    p = f = charpoly(g)
    for _ in range(ker.components):
        f = divexact(f, (1, -d))
    if d:
        for _ in ker.basis:
            f = divexact(f, (1, d))
    if d < 2:
        if f != (1,):
            raise ArithmeticError("unexpected forest spectrum")
        return Analysis(d, ker, p, f, (0, 0, 0, 0), True, None, None)
    counts = bounds(f, d)
    ram = not (counts[0] or counts[3])
    rh = jury(f, d)
    if ram != rh:
        raise ArithmeticError("Sturm and Jury disagree")
    # Q's spectrum is d + lambda, including the component-trivial roots.
    gap = d == 2 or (not ker.basis and counts[0] == 0)
    return Analysis(d, ker, p, f, counts, ram, rh, gap)


def _line(tag, *values):
    return " ".join([tag, *map(str, values)]) + "\n"


def _record(g, with_lift):
    a = analyze(g)
    n, d, ker = len(g), a.degree, a.incidence
    if not (n <= 180 and 2 <= d <= 32):
        raise ValueError("graph outside the exchange format")
    m = n*d//2
    if with_lift and not (4 <= n <= 14 and d >= 3 and m <= 21 and
                          m-n+1 <= 10 and ker.components == 1 and a.ramanujan):
        raise ValueError("unsupported lift base")
    blocks = tuple(squarefree(a.nontrivial))
    yield _line("graph", n, d, m, int(with_lift))
    yield _line("edges", *chain.from_iterable(edges(g)))
    yield _line("incidence", ker.components, len(ker.basis), ker.rank)
    for v in ker.basis:
        yield _line("kernel", *v)
    yield _line("blocks", len(blocks))
    for mult, p in blocks:
        if len(p) > 33:
            raise ValueError("factor outside the exchange format")
        yield _line("factor", mult, len(p)-1, *p)
        yield _line("sturm", *bounds(p, d))
        yield _line("bass", *bass(p, d))
        yield _line("jury", int(jury(p, d)))
    yield _line("verdict", m-n, int(a.ramanujan), int(a.graph_rh),
                int(not ker.basis), int(a.gap))
    if d >= 3 and a.gap:
        # Strictly below the algebraic gap. Count Q roots at or below this
        # positive rational cut by a second, purely rational Sturm test.
        num, den = (d-2)**2, 2*d
        count = count_leq(a.characteristic, num - d*den, den)
        if count:
            raise ArithmeticError("signless coercivity test failed")
        yield _line("floor", num, den, count)
    if with_lift:
        c = census(g)
        cover = lift(g, c.mask)
        if product(a.characteristic, c.signed) != charpoly(cover):
            raise ArithmeticError("double cover does not split")
        yield _line("signing", c.total, c.upper, c.both, c.mask, *c.matching,
                    *c.signed, *bounds(c.signed, d), *chain.from_iterable(c.path))
        yield from _record(cover, False)


def encode(g, with_lift=False):
    if type(with_lift) is not bool:
        raise ValueError("lift option must be boolean")
    return "".join(_record(g, with_lift)).encode("ascii")


def verify(data):
    """Validate a complete canonical byte string. Return its graph and mode."""
    if type(data) is not bytes or len(data) > 1 << 20:
        raise ValueError("invalid certificate size or type")
    head, edge_row, _ = data.split(b"\n", 2)
    tag, order, degree, size, mode = head.split(b" ")
    n, d, m = int(order), int(degree), int(size)
    if not (tag == b"graph" and mode in (b"0", b"1") and
            3 <= n <= 180 and 2 <= d <= 32 and 2*m == d*n):
        raise ValueError("invalid header")
    label, *items = edge_row.split(b" ")
    if label != b"edges" or len(items) != 2*m:
        raise ValueError("invalid edge list")
    endpoints = iter(map(int, items))
    g = from_edges(n, zip(endpoints, endpoints))
    if validate(g) != d or encode(g, mode == b"1") != data:
        raise ValueError("certificate does not match canonical recomputation")
    return g, mode == b"1"
