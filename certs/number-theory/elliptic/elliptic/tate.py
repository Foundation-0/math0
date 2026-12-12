"""Tate's local algorithm for long integral Weierstrass equations."""

from typing import NamedTuple

from .cm import CM_MODELS
from .models import CURVES, invariants, require


class Reduction(NamedTuple):
    symbol: str
    splitting: str
    valuation: int
    minimal_valuation: int
    tamagawa: int
    components: int
    conductor_exponent: int


def _valuation(n, p):
    require(n != 0, "singular equation")
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def _translate(a, r=0, s=0, t=0):
    """Substitute x = X + r and y = Y + sX + t."""
    b, c, d, e, h = a
    return (b + 2*s, c + 3*r - s*(b+s), d + r*b + 2*t,
            e + 2*r*c + 3*r*r - t*b - s*(d + r*b + 2*t),
            h + r*(e + r*(c+r)) - t*(d + r*b + t))


def _singularity(a, p):
    b, _, d, _, _ = a
    if p == 2:
        for x in range(p):
            for y in range(p):
                if all(u % p == 0 for u in _translate(a, x, t=y)[2:]):
                    return x, y
        raise ValueError("missing singular point")

    # Completing the square gives 4X^3 + b2 X^2 + 2 b4 X + b6.
    # For a cubic A X^3 + B X^2 + C X + D with a double root,
    # that root equals (9AD - BC) / (2(B^2 - 3AC)).
    inv = invariants(a)
    B, C, D = inv.b2, 2*inv.b4, inv.b6
    den = 2*(B*B - 12*C)
    if den % p:
        x = (36*D - B*C)*pow(den, -1, p) % p
    elif p != 3:
        x = -B*pow(12, -1, p) % p
    else:
        x = -D % 3
    return x, -(b*x + d)*pow(2, -1, p) % p


def _quadratic(A, B, C, p):
    """Return splitting and, for a double root, the translation to use."""
    require(A % p != 0, "degree drop")
    if p == 2:
        if B % 2 == 0:
            return "-", C % 2
        return ("split" if C % 2 == 0 else "nonsplit"), None
    disc = (B*B - 4*A*C) % p
    if disc == 0:
        return "-", -B*pow(2*A, -1, p) % p
    return ("split" if pow(disc, (p-1)//2, p) == 1 else "nonsplit"), None


def _star(a, p, v):
    """Continue after a double, non-triple root of the auxiliary cubic."""
    for n in range(1, v-5):
        _, c, d, e, h = a
        q = p**((n+3)//2)
        if n % 2:
            split, root = _quadratic(1, d//q, -h//(q*q), p)
        else:
            split, root = _quadratic(c//p, e//(p*q), h//(p*q*q), p)
        if root is None:
            return f"I{n}*", split, 4 if split == "split" else 2, n+5
        a = _translate(a, t=q*root) if n % 2 else _translate(a, r=q*root)
    raise ValueError("I_n* exceeds the discriminant bound")


def _step(a, p, v):
    """Return (symbol, splitting, c, m), or a smaller integral equation."""
    if v == 0:
        return "I0", "-", 1, 1
    x, y = _singularity(a, p)
    a = _translate(a, x, t=y)
    b, c, d, e, h = a
    require(d % p == e % p == h % p == 0, "singularity translation")
    inv = invariants(a)
    split, slope = _quadratic(1, b, -c, p)
    if slope is None:
        return f"I{v}", split, v if split == "split" else 2-v%2, v
    if h % p**2:
        return "II", "-", 1, 1
    if inv.b8 % p**3:
        return "III", "-", 2, 2
    split, lift = _quadratic(1, d//p, -h//p**2, p)
    if lift is None:
        return "IV", split, 3 if split == "split" else 1, 3

    a = _translate(a, s=slope, t=p*lift)
    b, c, d, e, h = a
    require(all(z % p**k == 0 for z, k in zip(a, (1, 1, 2, 2, 3))), "cubic lift")
    B, C, D = c//p, e//p**2, h//p**3
    roots = [x for x in range(p) if ((x+B)*x*x + C*x + D) % p == 0]
    repeated = next((x for x in roots if (3*x*x+2*B*x+C) % p == 0), None)
    if repeated is None:
        return "I0*", f"roots{len(roots)}", 1+len(roots), 5

    a = _translate(a, r=p*repeated)
    if (B+3*repeated) % p:
        return _star(a, p, v)
    _, _, d, _, h = a
    split, lift = _quadratic(1, d//p**2, -h//p**4, p)
    if lift is None:
        return "IV*", split, 3 if split == "split" else 1, 7
    a = _translate(a, t=p**2*lift)
    if a[3] % p**4:
        return "III*", "-", 2, 8
    if a[4] % p**6:
        return "II*", "-", 1, 9
    weights = (1, 2, 3, 4, 6)
    require(all(z % p**k == 0 for z, k in zip(a, weights)), "bad rescaling")
    return tuple(z//p**k for z, k in zip(a, weights))


def reduce_at(a, p):
    """Compute the local record, including any required scale changes."""
    require(type(p) is int and p >= 2, "invalid prime")
    q = 2
    while q*q <= p:
        require(p % q != 0, "composite modulus")
        q += 1
    require(len(a) == 5 and all(type(i) is int for i in a), "invalid model")
    delta = invariants(a).delta
    v = initial = _valuation(delta, p)
    while True:
        result = _step(a, p, v)
        if len(result) == 4:
            symbol, split, cp, m = result
            f = v+1-m
            if symbol == f"I{v}":
                require(f == int(v > 0), "semistable conductor")
            else:
                require(f >= 2, "additive conductor")
            return Reduction(symbol, split, initial, v, cp, m, f)
        a = result
        v -= 12
        delta //= p**12
        require(v >= 0 and delta == invariants(a).delta, "discriminant scaling")


# Further tests at 5. Include the three possible root counts of the
# separable cubic and several passes around the I_n* loop.
EXAMPLES = (
    ("smooth", (0, 0, 0, -1, 0)),
    ("node-a", (0, 1, 0, 0, 25)),
    ("node-b", (0, 2, 0, 0, 25)),
    ("cusp", (0, 0, 0, 0, 5)),
    ("tangent", (0, 0, 0, 5, 0)),
    ("triple-a", (0, 0, 0, 0, 25)),
    ("triple-b", (0, 0, 0, 0, 50)),
    ("cubic-a", (0, 0, 0, 25, 125)),
    ("cubic-b", (0, 0, 0, -50, 0)),
    ("cubic-c", (0, 0, 0, -25, 0)),
    ("fork-a", (0, 20, 0, 125, 875)),
    ("fork-b", (0, 5, 0, 0, 6250)),
    ("fork-c", (0, 5, 0, 0, 31250)),
    ("fork-d", (0, 5, 0, 0, 78125)),
    ("dual-a", (0, 0, 0, 0, 625)),
    ("dual-b", (0, 0, 0, 0, 1250)),
    ("dual-c", (0, 0, 0, 125, 0)),
    ("dual-d", (0, 0, 0, 0, 3125)),
    ("scaled", _translate((0, 0, 0, -625, 0), r=2, s=3, t=4)),
)


def _bad_primes(a):
    d = abs(invariants(a).delta)
    require(d != 0, "singular equation")
    p = 2
    while p*p <= d:
        if d % p == 0:
            yield p
            while d % p == 0:
                d //= p
        p += 1
    if d > 1:
        yield d


def _row(name, a, p, local):
    return " ".join(map(str, ("tate", name, p, *a, *local)))


def catalogue():
    yield from CURVES.items()
    for d, A, B in CM_MODELS:
        a = (0, 0, 0, A, B)
        if a not in CURVES.values():
            yield f"cm-{d}", a


def rows():
    for name, a in catalogue():
        conductor = 1
        for p in _bad_primes(a):
            local = reduce_at(a, p)
            require(local.valuation == local.minimal_valuation, "nonminimal catalogue")
            conductor *= p**local.conductor_exponent
            yield _row(name, a, p, local)
        if name in CURVES:
            require(conductor == int(name.split("a")[0]), "conductor mismatch")
    for name, a in EXAMPLES:
        yield _row(name, a, 5, reduce_at(a, 5))
