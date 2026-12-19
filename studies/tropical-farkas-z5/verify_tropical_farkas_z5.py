"""One-sided min-plus alternative over v5(Z5). None denotes infinity."""

from itertools import product
from random import Random


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def v5(n):
    if not n:
        return None
    d = 0
    while n % 5 == 0:
        n //= 5
        d += 1
    return d


def gaussian(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def order(z, sign):
    # Repeated exact division by 2 + sign*i.
    require(z != (0, 0), "zero")
    e = 0
    while True:
        a, b = gaussian(z, (2, -sign))
        if a % 5 or b % 5:
            return e, z
        t = a // 5, b // 5
        require(gaussian(t, (2, sign)) == z, "Gaussian quotient")
        z = t
        e += 1


def lift():
    require(gaussian((2, 1), (2, -1)) == (5, 0), "split")
    r, mod = 0, 1
    roots = []
    for k in range(1, 17):
        candidates = [x for x in range(r, 5 * mod, mod) if (x * x + 1) % (5 * mod) == 0]
        require(len(candidates) == (2 if k == 1 else 1), "unique digit")
        r = candidates[0]
        mod *= 5
        roots.append(r)
        require(r % 5 == 2 and (r * r + 1) % mod == 0 and ((mod - r) ** 2 + 1) % mod == 0, "lift")
        e = v5(r * r + 1)
        for t in (1, -1):
            z = r, t
            val = tuple(order(z, s)[0] for s in (1, -1))
            require(val == ((e, 0) if t == 1 else (0, e)), "Gaussian order")
        require(gaussian((r, 1), (r, -1)) == (r * r + 1, 0), "norm")
    x = roots[7]
    require(x == roots[8] == 280182 and x * x + 1 == 40193 * 5**9 and 40193 % 5 != 0, "extra digit")
    require((v5(x - r), v5(x + r)) == (9, 0) and v5(r * r + 1) >= 16, "embedding")
    require(v5(x * x) == v5(1) == 0 and v5(x * x + 1) == 9, "additive tie")
    print("2 branch, k=1..16", roots)
    print("r+i divided by (2+i)^9:", order((x, 1), 1)[1], "embedding orders (r-i,r+i) = 9,0")


def plus(a, b):
    return None if a is None or b is None else a + b


def above(a, b):
    return a is None or (b is not None and a >= b)


def primal(A, c, d, x):
    for j, y in enumerate(c):
        terms = [plus(a[j], u) for a, u in zip(A, x)]
        if not all(above(z, y) for z in terms) or (y is not None and terms.count(y) < d):
            return False
    return True


def solve(A, c, d):
    """Return a primal or a deficient column and row-by-row blocking constraints."""
    x, block = [], []
    for row in A:
        active = [k for k, a in enumerate(row) if a is not None]
        off = next((k for k in active if c[k] is None), None)
        if off is not None:
            x.append(None)
            block.append(off)
        else:
            val, k = max([(0, -1)] + [(c[k] - row[k], k) for k in active])
            x.append(val)
            block.append(k)
    for j, y in enumerate(c):
        if y is not None:
            hits = [i for i, a in enumerate(A) if plus(a[j], x[i]) == y]
            if len(hits) < d:
                return False, (j, tuple(None if i in hits else k for i, k in enumerate(block)))
    return True, tuple(x)


def dual(A, c, d, cert):
    # Independent refutation: a hit would force x_i=c_j-A_ij.
    j, blocked = cert
    if not (
        0 <= j < len(c) and c[j] is not None and len(blocked) == len(A) and blocked.count(None) < d
    ):
        return False
    for row, k in zip(A, blocked):
        if k is None or row[j] is None:
            continue
        x = c[j] - row[j]
        if k == -1:
            if x >= 0:
                return False
        elif not (0 <= k < len(c) and not above(plus(x, row[k]), c[k])):
            return False
    return True


def audit(A, c, d):
    ok, w = solve(A, c, d)
    require(primal(A, c, d, w) if ok else dual(A, c, d, w), "invalid witness")
    # Any component above all finite targets may be set to infinity.
    cap = max((x for x in c if x is not None), default=0)
    found = any(primal(A, c, d, u) for u in product((*range(cap + 1), None), repeat=len(A)))
    require(found == ok, "enumeration disagreement")
    return ok


def image(M):
    return tuple(tuple(map(v5, r)) for r in M)


def linear(M, x):
    return tuple(sum(u * a for u, a in zip(x, col)) for col in zip(*M))


def trials():
    counts = [0, 0]
    for data in product((0, 1, None), repeat=6):
        for d in (1, 2):
            counts[audit((data[:2], data[2:4]), data[4:], d)] += 1
    print("exhaustive 2x2 [no, yes]", counts)
    rng = Random(280182)
    counts = [0, 0]
    cancels = 0
    for _ in range(128):
        n, m = rng.randrange(2, 5), rng.randrange(2, 5)

        def sample():
            return rng.choice((0, -1, 1, 2, 3, 4)) * 5 ** rng.randrange(3)

        M = tuple(tuple(sample() for _ in range(m)) for _ in range(n))
        x = tuple(sample() for _ in M)
        A = image(M)
        b = linear(M, x)
        for col, rhs in zip(zip(*M), b):
            terms = [u * a for u, a in zip(x, col)] + [-rhs]
            vals = [v5(z) for z in terms if z]
            require(not vals or vals.count(min(vals)) >= 2, "augmented bend")
            if vals and v5(rhs) != min(vals):
                cancels += 1
        for c in (tuple(map(v5, b)), tuple(v5(sample()) for _ in range(m))):
            for d in (1, 2):
                counts[audit(A, c, d)] += 1
        # Same coefficients, change only the second RHS from 1 to 5.
        same = tuple((rng.randrange(1, 5),) * 2 for _ in M)
        for d in (1, 2):
            require(audit(image(same), (0, 0), d) and not audit(image(same), (0, 1), d), "matched")
    require(cancels > 0 and all(counts), "coverage")
    print("random [no, yes]", counts, "strict cancellations", cancels, "matched pairs", 256)
    A = image(((1, 1), (1, 5)))
    require(audit(A, (0, 0), 1) and not audit(A, (0, 0), 2), "one versus two")
    require(not dual(A, (0, 0), 2, (1, (None, None))), "forged separator")
    # Equal valuations and ties can hide inconsistent ordinary equations.
    M = ((1, 1), (1, 1))
    require(audit(image(M), (0, 0), 2) and linear(M, (2, -1)) == (1, 1), "lift")
    require(
        all(tuple(z % 5 for z in linear(M, u)) != (1, 2) for u in product(range(5), repeat=2)),
        "residue obstruction",
    )
    # Conversely, cancellation raises a target even for an exact solution.
    M = ((1, 1), (1, 5))
    require(linear(M, (4, 1)) == (5, 9) and not audit(image(M), (1, 0), 1), "cancellation")
    print("PASS: ordinary solvability and fixed-target tropical feasibility differ both ways")


if __name__ == "__main__":
    lift()
    trials()
