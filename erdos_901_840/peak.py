"""A carry-free integer square and a one-dimensional minimax certificate."""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path

DIGEST = "1a95b6b204ae61634c749944ced10ccb40c1238b0737e5a3df26c1811727b815"
DEN = 10**14
LIMIT = Fraction(1502664611731, 10**12)


def need(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    data = Path(path).read_bytes().replace(b"\r\n", b"\n")
    need(sha256(data).hexdigest() == DIGEST, "seed digest")
    a = tuple(map(int, data.splitlines()[1:]))
    need(len(a) == 524288 and min(a) >= 0, "seed shape")
    return a


def square(a):
    # Each dot product is at most ||a||_2^2, including at the endpoints.
    width = (sum(x*x for x in a).bit_length() + 7) // 8
    packed = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in a), "little")
    raw = (packed * packed).to_bytes((2*len(a)-1)*width, "little")
    c = [int.from_bytes(raw[i:i+width], "little") for i in range(0, len(raw), width)]
    need(sum(c) == sum(a)**2, "square mass")
    return c


def modify(a, patch, tilt):
    need(type(tilt) is int and 0 <= tilt <= 10**8, "tilt")
    b = list(a)
    prev = -1
    for i, change in patch:
        need(type(i) is type(change) is int and prev < i < len(b), "patch order")
        b[i] += change
        prev = i
    need(min(b) >= 0, "negative cell")
    return [x + (i*tilt*x + 5*10**22)//10**23 for i, x in enumerate(b)]


def crossing(c, sign, den):
    """First nonnegative crossing, rounded down on the split grid."""
    m = max(c)
    floor, witness = den, -1
    for k in range(len(c)+1):
        x = c[k] if k < len(c) else 0
        y = c[k-1] if k else 0
        if sign < 0:
            x, y = y, x
        # If this pair has not caught the odd peak by floor, it cannot improve it.
        if (den+floor)**2*x + (den-floor)**2*y >= 2*(den*den-floor*floor)*m:
            root = (den*(y-x) + isqrt(4*den*den*(m*m-x*y))) // (2*m+x+y)
            if root < floor:
                floor, witness = root, k
    return [sign, floor, witness]


def knots(c, u, den):
    left, right = (den+u)**2, (den-u)**2
    middle = 2*(den**2-u**2)
    last = 0
    for x in c:
        yield left*x + right*last
        yield middle*x
        last = x
    yield right*last


def optimum(c, den=DEN):
    cuts = [crossing(c, s, den) for s in (1, -1)]
    candidates = {s*v for s, h, _ in cuts for v in (h, h+1) if v <= den}
    return min((max(knots(c, u, den)), u) for u in candidates), cuts


def build(b, c):
    (maximum, u), cuts = optimum(c)
    mass = 2*DEN*sum(b)
    index = next(i for i, x in enumerate(knots(c, u, DEN)) if x == maximum)
    score = Fraction(4*len(b)*maximum, mass**2)
    need(score < LIMIT, "target missed")
    return dict(mass=mass, maximum=maximum, index=index, ratio=str(score),
                split=u, crossings=cuts, parent_peak=max(c), parent_mass=sum(b))


@lru_cache(maxsize=1)
def replay(seed, edits, tilt):
    b = modify(seed, edits, tilt)
    return build(b, square(b))


def verify(plan, seed):
    expected = replay(seed, tuple(map(tuple, plan["patch"])), plan["tilt"])
    need(plan == dict(expected, patch=plan["patch"], tilt=plan["tilt"]), "peak mismatch")
    return 1
