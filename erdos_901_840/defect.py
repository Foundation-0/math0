"""An exact primal and dual for a prescribed point distribution."""

from fractions import Fraction as F
from itertools import combinations


def make_certificate():
    # On [0,1], the pair density a=4x increases from zero to four.
    # Endpoints are stored as (a, density of singles, density of triples).
    return {"vertices": [[0, 0, 0], [1, 1, 0], [3, 0, 1], [4, 0, 1]],
            "prices": [["0", "1"], ["1/2", "1/2"], ["2", "0"]],
            "objective": "11/4"}


def verify(cert):
    path = cert["vertices"]
    prices = cert["prices"]
    if path[0][0] != 0 or path[-1][0] != 4 or len(prices) != len(path)-1:
        raise ValueError("Dual domain")
    value = F(0)
    for l, r, price in zip(path, path[1:], prices):
        p, q = map(F, price)
        if min(p, q) < 0 or p+q < 1 or p+3*q < 2 or l[0] >= r[0]:
            raise ValueError("Dual feasibility")
        for a, x, y in (l, r):
            if min(x, y) < 0 or x+y > 1 or x+3*y > a or x+2*y != p+q*a:
                raise ValueError("Primal feasibility or duality gap")
        value += F(r[0]-l[0], 4)*(2*p+q*(l[0]+r[0]))
    if value != F(cert["objective"]) or value != F(11, 4):
        raise ValueError("Dual objective")
    return 3*len(prices)+2


def crosscheck(cert):
    # Intersect the four primal boundary lines and enumerate their feasible
    # vertices. Integrate by midpoints where the optimal basis is fixed.
    total = F(0)
    for numerator in (1, 3, 5, 7):
        density = F(numerator, 2)
        lines = [(1, 0, 0), (0, 1, 0), (1, 1, 1), (1, 3, density)]
        costs = []
        for (u, v, r), (s, t, k) in combinations(lines, 2):
            det = u*t - s*v
            x, y = F(t*r-v*k, det), F(u*k-s*r, det)
            if x >= 0 and y >= 0 and x+y <= 1 and x+3*y <= density:
                costs.append(x+2*y)
        total += F(max(costs), 2)
    if str(total) != cert["objective"]:
        raise ValueError("Vertex enumeration")
    return 1
