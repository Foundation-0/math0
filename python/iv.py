"""Binary IV certificates and an exact basis search for generating examples."""

from fractions import Fraction
from itertools import combinations, product
from functools import cache

from common import Reader, fmt, require


def _row(rx, ry, z):
    x = (rx >> z) & 1
    y = (ry >> x) & 1
    return 4 * z + 2 * x + y


# Each column has two ones. Store their locations and the ACE coefficient.
_COLUMNS = tuple(
    (_row(rx, ry, 0), _row(rx, ry, 1), (ry >> 1) - (ry & 1))
    for rx, ry in product(range(4), repeat=2)
)
_BOUNDS = ("partial", "positive", "point")
_FALSE = ("falsify-00", "falsify-01", "falsify-10", "falsify-11")


def _pairing(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def _read_endpoint(reader, b, lower):
    value = reader.rat()
    masses = [reader.rat() for _ in range(16)]
    prices = [reader.rat() for _ in range(8)]

    require(min(masses) >= 0 and sum(masses) == 1, "IV response simplex")
    predicted = [0] * 8
    effect = 0
    for q, (i, j, c) in zip(masses, _COLUMNS, strict=True):
        predicted[i] += q
        predicted[j] += q
        effect += c * q
        dual = prices[i] + prices[j]
        require(dual <= c if lower else dual >= c, "IV dual infeasible")
    require(predicted == b, "IV conditional mismatch")
    require(effect == value, "IV endpoint mismatch")
    require(_pairing(prices, b) == effect, "IV duality gap")
    return value


def verify_iv(name: str, reader: Reader):
    """Check primal attainability and weak-duality bounds, or a separating ray."""
    b = [reader.rat() for _ in range(8)]
    require(min(b) >= 0 and sum(b[:4]) == sum(b[4:]) == 1, "IV conditionals")
    if name in _BOUNDS:
        low = _read_endpoint(reader, b, True)
        high = _read_endpoint(reader, b, False)
        if name == "partial":
            require(low < 0 < high, "IV ambiguous sign")
        elif name == "positive":
            require(0 < low < high, "IV positive interval")
        else:
            require(low == high, "IV point identification")
    else:
        require(name in _FALSE, "unknown IV example")
        i = _FALSE.index(name)
        excess = reader.rat()
        ray = [reader.rat() for _ in range(8)]
        require(b[i] + b[4 + (i ^ 1)] == 1 + excess and excess > 0,
                "IV instrumental inequality")
        for u, v, _ in _COLUMNS:
            require(ray[u] + ray[v] >= 0, "IV Farkas column")
        require(_pairing(ray, b) < 0, "IV Farkas pairing")


# Generation only. Root a seven-edge tree on the eight observation rows.
# Tight dual equalities determine all prices once price[7] is fixed at zero.
def _dual_bases():
    for chosen in combinations(range(16), 7):
        adj = [[] for _ in range(8)]
        for k in chosen:
            u, v, _ = _COLUMNS[k]
            adj[u].append((v, k))
            adj[v].append((u, k))
        price = {7: 0}
        edges = []
        queue = [7]
        for parent in queue:
            for child, k in adj[parent]:
                if child not in price:
                    price[child] = _COLUMNS[k][2] - price[parent]
                    queue.append(child)
                    edges.append((child, parent, k))
        if len(price) != 8:
            continue
        differences = [price[i] + price[j] - c for i, j, c in _COLUMNS]
        if max(differences) <= 0 or min(differences) >= 0:
            yield max(differences) <= 0, edges, [price[i] for i in range(8)]


@cache
def _bases():
    # Basis eligibility depends only on A and c, never on the observed data.
    return tuple(_dual_bases())


def solve_iv(b):
    """Return exact endpoints with their two witnesses for feasible binary IV data."""
    require(len(b) == 8 and min(b) >= 0 and sum(b[:4]) == sum(b[4:]) == 1,
            "invalid IV conditionals")
    found = {}
    for lower, edges, price in _bases():
        if lower in found:
            continue
        residual = list(b)
        q = [0] * 16
        # Peel leaves in reverse traversal order to solve A q = b.
        for child, parent, k in reversed(edges):
            if residual[child] < 0:
                break
            q[k] = residual[child]
            residual[parent] -= q[k]
        else:
            require(residual[7] == 0, "IV tree mass imbalance")
            found[lower] = (_pairing(price, b), q, price)
            if len(found) == 2:
                return found[True], found[False]
    raise ValueError("no feasible IV basis")


def iv_records():
    counts = (
        (10, 3, 3, 4, 4, 9, 4, 3),
        (13, 4, 1, 2, 2, 1, 4, 13),
        (11, 9, 0, 0, 0, 0, 6, 14),
    )
    for name, cells in zip(_BOUNDS, counts, strict=True):
        b = [Fraction(cell, 20) for cell in cells]
        payload = list(b)
        for value, masses, prices in solve_iv(b):
            payload.extend([value, *masses, *prices])
        yield " ".join(["IV", name, *map(fmt, payload)])
    for i, name in enumerate(_FALSE):
        j = 4 + (i ^ 1)
        b = [Fraction(1, 8)] * 8
        b[i] = b[j] = Fraction(5, 8)
        ray = [1] * 4 + [0] * 4
        ray[i], ray[j] = 0, -1
        yield " ".join(["IV", name, *map(fmt, [*b, b[i] + b[j] - 1, *ray])])
