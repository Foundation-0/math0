"""Local invariance under integral substitutions and powers of a uniformizer."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from elliptic.models import invariants, require
from elliptic.tate import EXAMPLES, catalogue, _bad_primes, reduce_at


def _recode(a, u, r, s, t):
    """Recover the transformed coefficients by polynomial interpolation."""
    def evaluate(X, Y):
        x, y = X + r, Y + s*X + t
        b, c, d, e, h = a
        return (x**3 + c*u**2*x**2 + e*u**4*x + h*u**6
                - y**2 - (b*u*x + d*u**3)*y)

    h = evaluate(0, 0)
    d = h - evaluate(0, 1) - 1
    right, left = evaluate(1, 0), evaluate(-1, 0)
    b = right - evaluate(1, 1) - 1 - d
    c = (right + left)//2 - h
    e = (right - left)//2 - 1
    return b, c, d, e, h


def _models():
    for _, a in catalogue():
        for p in _bad_primes(a):
            yield a, p
    for _, a in EXAMPLES:
        yield a, 5
    for a in product(range(-2, 3), repeat=5):
        try:
            d = invariants(a).delta
        except ValueError as exc:
            if str(exc) != "singular model":
                raise
            continue
        for p in (2, 3, 5, 7):
            if d % p == 0:
                yield a, p


def test():
    count = 0
    for a, p in _models():
        baseline = reduce_at(a, p)
        for k in range(3):
            count += 1
            b = _recode(a, p**k, 11-3*count, count+1, 7*count-9)
            require(invariants(b).delta == p**(12*k)*invariants(a).delta,
                    "interpolation discriminant")
            expected = baseline._replace(valuation=baseline.valuation+12*k)
            require(reduce_at(b, p) == expected, f"changed reduction for {a} at {p}")
    require(count == 10560, "local test coverage")
    print(f"{count} integral changes of variables preserve local reduction")


if __name__ == "__main__":
    test()
