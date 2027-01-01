"""Independent checks of sparse exponent lifts and single-carry multiplicities."""
from math import comb, gcd, isqrt
from pathlib import Path


def verify(condition, context):
    if not condition:
        raise ArithmeticError(context)


def templates(k, modulus):
    if k == 4:
        return [(0, 0, 0, 1)]
    half = modulus // 2
    return [(0, 0, 1, 1), (0, 1, half, half+1), (1, half, half, half+1)]


def children(parent, old, new, prefix=()):
    """Equal parent entries lift in increasing order with ties allowed."""
    i = len(prefix)
    if i == len(parent):
        yield tuple(sorted(prefix))
        return
    start = prefix[-1] if i and parent[i-1] == parent[i] else parent[i]
    for a in range(start, new, old):
        yield from children(parent, old, new, prefix+(a,))


def level(k, old, new, primes):
    verify(new > old and new % old == 0 and primes, (k, old, new))
    tests = []
    for p in primes:
        verify(p > 3 and p % 2 and all(p % d for d in range(3, isqrt(p)+1, 2)), p)
        verify(pow(12, new, p) == 1, (new, p))
        tests.append((p, (p-1)//gcd(k, p-1), {}))

    # Each candidate has exactly one parent by reduction and sorting.
    survivors = []
    total = 0
    for row in templates(k, old):
        expected = 1
        for v in set(row):
            r = row.count(v)
            expected *= comb(new//old+r-1, r)
        count = 0
        for child in children(row, old, new):
            count += 1
            for p, e, cache in tests:
                z = 1
                for i in child:
                    if i not in cache:
                        cache[i] = pow(12, i, p)
                    z += cache[i]
                if z % p and pow(z, e, p) != 1:
                    break
            else:
                survivors.append(child)
        verify(count == expected, (k, new, row, count, expected))
        total += count
    verify(sorted(survivors) == templates(k, new), (k, new, sorted(survivors)[:8]))
    print("Power", k, "period", new, "children", total, "survivors", len(survivors))


def check_periods():
    periods = {3: 1080, 4: 2160}
    path = Path(__file__).with_name("sparse_periods.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        k, m, *ps = map(int, line.split())
        verify(k in periods, k)
        level(k, periods[k], m, ps)
        periods[k] = m
    verify(periods == {3: 522882672492838007750400000,
                       4: 119217249328367065767091200000}, periods)


def check_lengths(b):
    # Multiply the geometric series for 1, b, b^2, ... up to each target.
    size = 3*b*b
    counts = [[0]*(size+1) for _ in range(2*b-1)]
    counts[0][0] = 1
    coin = 1
    while coin <= size:
        for length in range(1, len(counts)):
            prev, curr = counts[length-1], counts[length]
            for n in range(coin, size+1):
                curr[n] += prev[n-coin]
        coin *= b
    for n in range(1, size+1):
        t, weight = divmod(n, b)
        splittable = 0
        while t:
            t, d = divmod(t, b)
            splittable += int(d > 0)
            weight += d
        for length in range(1, len(counts)):
            predicted = 1 if length == weight else 0
            if length == weight+b-1:
                predicted = splittable
            verify(counts[length][n] == predicted, (b, length, n, predicted))
    print("Base", b, "maximum value", size, "maximum length", 2*b-2)


if __name__ == "__main__":
    check_periods()
    for base in (2, 3, 4, 5, 6, 10, 12, 15, 18, 20, 24, 30, 36, 48):
        check_lengths(base)
    print("PASS")
