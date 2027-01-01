"""Exact equilibrium equations over the prime field of order 65537."""
from itertools import combinations
from random import Random
from struct import pack, unpack

P = 65537


def triangular(x):
    return x*(x+1)//2 if x > 0 else 0


def predict(d, parts):
    a, c, *tail = parts
    m = sum(parts)-d-1
    if m < a:
        return ("simplex" if m <= 0 else "cut"), 0, 0, False, False
    b = m-a
    mu = sum(triangular(x-1) for x in parts)-triangular(m)
    star = sum(max(0, triangular(x-b)-x) for x in parts[1:])-a
    triangle = -1
    if tail:
        e = tail[0]
        t = 2*m-a-c-e
        triangle = (triangular(c-b)+triangular(e-b)+triangular(c+e-m)
                    - triangular(-t)-a-c-e)
    delta = max(0, mu, star, triangle)
    s = delta-mu
    exception = bool(s and b == 1 and star == delta and tail and tail[0] >= 3)
    counter = mu < 0 and max(star, triangle) == 0 and not exception
    if not s:
        label, rank = "zero", 0
    elif max(mu, star, triangle) < 0:
        label, rank = "full", m
    elif triangle == delta and c+tail[0] >= m:
        label, rank = ("odd" if t % 2 else "even"), 4*(t//2)
    else:
        label, rank = "star", 2*b
    return label, s, rank, exception, counter


def lanes(row):
    return int.from_bytes(pack(f"<{len(row)}Q", *row), "little")


def echelon(matrix):
    # Each lane accumulates at most one product below P^2 per pivot.
    # No carry can cross a 64-bit boundary before normalisation.
    width = len(matrix[0])
    if (width+1)*P**2 >= 2**64:
        raise ValueError("system too wide for packed elimination")
    rows = [lanes(row) for row in matrix]
    pivots = {}
    for j in range(width):
        shift = 64*j
        factors = [((r >> shift) & (2**64-1)) % P for r in rows]
        i = next((k for k, x in enumerate(factors) if x), None)
        if i is None:
            continue
        inv = pow(factors.pop(i), -1, P)
        raw = rows.pop(i).to_bytes(8*width, "little")
        pivot = [v*inv % P for v in unpack(f"<{width}Q", raw)]
        pivots[j] = pivot
        unit = lanes(pivot)
        rows = [r+(P-x)*unit if x else r for x, r in zip(factors, rows)]
    return pivots


def solve(pivots, x):
    for j, row in reversed(pivots.items()):
        x[j] = -sum(u*v for u, v in zip(row, x)) % P
    return x


def check(d, parts, expected=None):
    label, s, rho, exception, counter = predict(d, parts)
    rng = Random(9047+d)
    group = [i for i, size in enumerate(parts) for _ in range(size)]
    n = len(group)
    points = [[rng.randrange(P) for _ in range(d)] for _ in group]
    edges = [(i, j) for i, j in combinations(range(n), 2) if group[i] != group[j]]
    system = [[0]*len(edges) for _ in range(n*d)]
    for k, (i, j) in enumerate(edges):
        for h in range(d):
            value = points[i][h]-points[j][h]
            system[d*i+h][k] = value % P
            system[d*j+h][k] = -value % P
    pivots = echelon(system)
    free = [j for j in range(len(edges)) if j not in pivots]
    if len(free) != s:
        raise ValueError((d, parts, "nullity", len(free), s))
    best, missing = 0, set(range(len(edges)))
    for _ in range(2 if s else 0):
        weights = solve(pivots, [0 if j in pivots else rng.randrange(P)
                                 for j in range(len(edges))])
        omega = [[0]*n for _ in group]
        for k, (i, j) in enumerate(edges):
            w = weights[k]
            if w:
                missing.discard(k)
            omega[i][j] = omega[j][i] = -w % P
            omega[i][i] = (omega[i][i]+w) % P
            omega[j][j] = (omega[j][j]+w) % P
        for row in omega:
            for column in zip(*(point+[1] for point in points)):
                if sum(a*b for a, b in zip(row, column)) % P:
                    raise RuntimeError("equilibrium failed")
        best = max(best, len(echelon(omega)))
    # Resolve every remaining zero on the entire kernel.
    if s and missing:
        for f in free:
            x = [0]*len(edges)
            x[f] = 1
            solve(pivots, x)
            missing = {j for j in missing if not x[j]}
    predicted = {k for k, (i, j) in enumerate(edges)
                 if not s or (exception and group[i] > 0 and parts[group[j]] >= 3)}
    observed = (n-parts[0] > d and len(pivots) == d*n-d*(d+1)//2
                and not missing and best < n-d-1)
    result = s, best, len(missing), observed
    if (best, missing, observed) != (rho, predicted, counter):
        raise ValueError((parts, d, result, rho, counter))
    if expected is not None:
        if result != expected:
            raise ValueError((parts, result, expected))
        print(d, parts, label, *result)
    return label


def partitions(n, cap):
    if n == 0:
        yield ()
    for x in range(min(n, cap), 0, -1):
        for rest in partitions(n-x, x):
            yield (x,) + rest


def main():
    cases = [
        (3, (5,5), (1,2,0,True)),
        (4, (5,5,1), (1,2,0,True)),
        (5, (5,5,1,1), (1,2,0,True)),
        (6, (9,6,2), (3,2,0,True)),
        (7, (9,6,3), (1,2,18,False)),
        (13, (10,10,10), (1,4,0,True)),
        (13, (12,9,6,2), (2,4,0,True)),
        (15, (16,12,9), (10,8,0,False)),
        (19, (16,12,9,5), (21,22,0,False)),
        (20, (16,12,9,5), (0,0,629,False)),
        (20, (21,18,12), (42,18,0,False)),
    ]
    print("d parts branch stress-dimension rank coloops counterexample")
    seen = {check(*case) for case in cases}
    count = 0
    for n in range(2, 11):
        for parts in partitions(n, n-1):
            for d in range(1, n+1):
                seen.add(check(d, parts))
                count += 1
    if len(seen) != 7:
        raise RuntimeError(sorted(seen))
    print("PASS", count, "grid checks and", len(cases), "named checks over", P)


if __name__ == "__main__":
    main()

