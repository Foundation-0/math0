"""Exact three- and four-player nucleolus certificates.

Compute the prenucleolus by successive minimax problems. A separate check
uses only the supplied allocation, its excess levels and positive balances.
The allocation must be individually rational to certify the nucleolus here.
"""

from copy import deepcopy
from fractions import Fraction
from functools import cache
from itertools import combinations


def _dimension(v):
    if (len(v) not in (8, 16) or v[0] != 0
            or any(type(z) not in (int, Fraction) for z in v)):
        raise ValueError("expected an exact normalized game with 3 or 4 players")
    return len(v).bit_length() - 1


def _reduce(rows):
    """Reduce a consistent affine system, keeping an independent row basis."""
    a = [list(map(Fraction, row)) for row in rows]
    rank = 0
    for col in range(len(a[0]) - 1):
        pivot = next((r for r in range(rank, len(a)) if a[r][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        scale = a[rank][col]
        a[rank] = [x / scale for x in a[rank]]
        for r in range(len(a)):
            if r != rank and a[r][col]:
                m = a[r][col]
                a[r] = [x - m * y for x, y in zip(a[r], a[rank])]
        rank += 1
    return a[:rank]


def _solve(rows):
    """Solve a square system, skipping singular candidate bases."""
    basis = _reduce(rows)
    if len(basis) == len(rows):
        return tuple(row[-1] for row in basis)
    return None


def _minimax(v, n):
    # Minimize t with x(S) + t >= v(S) for each remaining S.
    # Fixed rows constrain only x, starting with efficiency.
    fixed = [[1] * n + [v[-1]]]
    free = {s: [(s >> i) & 1 for i in range(n)] for s in range(1, len(v) - 1)}
    while len(fixed) < n:
        rows = [r[:-1] + [0, r[-1]] for r in fixed]
        best = None
        for active in combinations(free, n + 1 - len(fixed)):
            vertex = _solve(rows + [free[s] + [1, v[s]] for s in active])
            if vertex is None or (best is not None and vertex[-1] > best):
                continue
            x, t = vertex[:-1], vertex[-1]
            tight = set()
            for s, incidence in free.items():
                paid = sum(xi for xi, member in zip(x, incidence) if member)
                if paid + t < v[s]:
                    break
                if paid + t == v[s]:
                    tight.add(s)
            else:
                if best is None or t < best:
                    best, universal = t, tight
                else:
                    universal.intersection_update(tight)
        if best is None or not universal:
            raise ValueError("missing optimal face")
        # The optimal face is bounded by the singleton constraints. Only
        # equalities tight at *every* optimal vertex can be frozen safely.
        for s in sorted(universal):
            fixed.append(free.pop(s) + [v[s] - best])
        fixed = _reduce(fixed)
    return tuple(row[-1] for row in fixed)


@cache
def _basic_balances(n):
    """Enumerate vertices of the nonnegative fractional exact cover polytope.

    The singleton columns span the row space, so even smaller independent
    supports can be completed to a basis with zero coefficients.
    """
    balances = {}
    for masks in combinations(range(1, (1 << n) - 1), n):
        rows = [[(s >> i) & 1 for s in masks] + [1] for i in range(n)]
        sol = _solve(rows)
        if sol is not None and min(sol) >= 0:
            support = tuple((s, w) for s, w in zip(masks, sol) if w)
            balances[support] = None
    return tuple(balances)


def _positive_weights(masks, n):
    # A positive cover exists exactly when basic covers within this family
    # collectively touch every member. Average a covering subfamily.
    total = dict.fromkeys(masks, Fraction(0))
    count = 0
    for basis in _basic_balances(n):
        if all(s in total for s, _ in basis) and any(not total[s] for s, _ in basis):
            count += 1
            for s, w in basis:
                total[s] += w
            if all(total.values()):
                return [str(w / count) for w in total.values()]
    raise ValueError("no strictly positive balance")


def compute(v):
    """Return a JSON-ready certificate for an individually rational prenucleolus."""
    n = _dimension(v)
    x = _minimax(v, n)
    floors = [v[1 << i] for i in range(n)]
    if any(xi < floor for xi, floor in zip(x, floors)):
        raise ValueError("prenucleolus fails individual rationality")

    excess = {}
    for s in range(1, len(v) - 1):
        excess[s] = v[s] - sum(x[i] for i in range(n) if s & (1 << i))
    levels = []
    for alpha in sorted(set(excess.values()), reverse=True):
        masks = [s for s in excess if excess[s] >= alpha]
        levels.append({"alpha": str(alpha), "masks": masks,
                       "weights": _positive_weights(masks, n)})

    # A distinct efficient witness, individually rational whenever there is
    # more than one imputation.
    other = list(x)
    donor = max(range(n), key=lambda i: x[i] - floors[i])
    transfer = (x[donor] - floors[donor]) / 2 or Fraction(1)
    other[donor] -= transfer
    other[(donor + 1) % n] += transfer
    return {"x": list(map(str, x)), "levels": levels, "competitor": list(map(str, other))}


def _vector(raw, size):
    if type(raw) is not list or len(raw) != size or any(type(z) is not str for z in raw):
        raise ValueError("malformed rational vector")
    try:
        result = tuple(map(Fraction, raw))
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational number") from exc
    if list(map(str, result)) != raw:
        raise ValueError("noncanonical rational number")
    return result


def _excesses(v, point):
    # Accumulate payments by player, independently of the minimax search.
    e = list(v)
    for i, share in enumerate(point):
        for s in range(1, len(e) - 1):
            if (s >> i) & 1:
                e[s] -= share
    return e[1:-1]


def verify(v, cert):
    """Check Kohlberg balances without invoking the optimizer.

    Given another efficient allocation, consider the highest excess level
    with a changed payment. Earlier levels have zero change. Positive balance
    on this prefix makes the weighted payment change zero by efficiency.
    Some payment at this level therefore falls, pushing its excess above
    the level while all higher levels remain. The descending excess list
    strictly worsens. Singletons guarantee a change for any distinct point.
    """
    n = _dimension(v)
    if type(cert) is not dict or set(cert) != {"x", "levels", "competitor"}:
        raise ValueError("malformed nucleolus certificate")
    x = _vector(cert["x"], n)
    if sum(x) != v[-1] or any(x[i] < v[1 << i] for i in range(n)):
        raise ValueError("candidate is not an imputation")
    e = _excesses(v, x)
    thresholds = sorted(set(e), reverse=True)
    levels = cert["levels"]
    if type(levels) is not list or len(levels) != len(thresholds):
        raise ValueError("incomplete excess levels")
    for row, alpha in zip(levels, thresholds):
        if type(row) is not dict or set(row) != {"alpha", "masks", "weights"}:
            raise ValueError("malformed excess level")
        masks = [s for s, z in enumerate(e, 1) if z >= alpha]
        if (row["alpha"] != str(alpha) or type(row["masks"]) is not list
                or any(type(s) is not int for s in row["masks"]) or row["masks"] != masks):
            raise ValueError("incorrect threshold or coalition membership")
        weights = _vector(row["weights"], len(masks))
        if min(weights) <= 0:
            raise ValueError("strictly positive weights required")
        for i in range(n):
            if sum(w for s, w in zip(masks, weights) if s & (1 << i)) != 1:
                raise ValueError("unbalanced threshold")

    other = _vector(cert["competitor"], n)
    if sum(other) != v[-1] or other == x:
        raise ValueError("expected a distinct efficient competitor")
    if sorted(e, reverse=True) >= sorted(_excesses(v, other), reverse=True):
        raise ValueError("no strict lexicographic improvement")


def test_mutations(v, cert):
    """Inject independent faults, including a balanced cover with zero entries."""
    verify(v, cert)
    faults = [
        (("x", 0), "0/1"),
        (("x", 0), str(Fraction(cert["x"][0]) + 1)),
        (("levels",), cert["levels"][:-1]),
        (("levels", 0, "alpha"), str(Fraction(cert["levels"][0]["alpha"]) + 1)),
        (("levels", 0, "masks", 0), 0),
        (("levels", 0, "weights", 0), "-1"),
        (("levels", 0, "weights", 0), "1000000000001/1000000000000"),
        (("levels", -1, "weights"), [str(int(s.bit_count() == 1)) for s in range(1, len(v) - 1)]),
        (("competitor",), cert["x"]),
    ]
    for path, replacement in faults:
        mutated = deepcopy(cert)
        target = mutated
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = replacement
        try:
            verify(v, mutated)
        except ValueError:
            continue
        raise RuntimeError(f"accepted damaged nucleolus certificate at {path}")
    return len(faults)
