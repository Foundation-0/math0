"""Standalone ceiling-arithmetic checker of the p <= 70000 obstruction."""
from math import gcd

N = 70000
SCALE = 10**15
RATES = {5: 11, 7: 16, 11: 59, 13: 84, 17: 158, 19: 231, 23: 394}


def up(n, d):
    return -(-n // d)


def layers():
    # The four early stages are mod 4, mod 3, higher binary digits,
    # higher ternary digits. All later stages have their prime as key.
    prime = bytearray([1]) * (N + 1)
    largest = [0] * N
    for p in range(2, N + 1):
        if prime[p]:
            prime[p*p::p] = bytes(len(prime[p*p::p]))
            for m in range(p, N, p):
                largest[m] = p
    out = {}
    for m in range(4, N, 2):
        if not prime[m + 1]:
            continue
        q = largest[m]
        if q >= 5:
            d = m
            while d % q == 0:
                d //= q
        elif m % 9 == 0:
            q, d = 4, m
            while d % 9 == 0:
                d //= 3
        elif m % 8 == 0:
            q, d = 3, gcd(12, m)
        elif m % 3 == 0:
            q, d = 2, m // 3
        else:
            q, d = 1, 1
        out.setdefault(q, []).append((d, m // d))
    return out


def rate(q):
    if q <= 4:
        return (1, 4) if q == 3 else (0, 1)
    if q in RATES:
        return RATES[q], q * q
    return 4*q // 5, q


def loss(q, entries):
    a, b = rate(q)
    Q = max(w for d, w in entries)
    terms = [(d, b * (Q // w)) for d, w in entries]
    target = a * Q
    if sum(weight for d, weight in terms) <= target:
        return 0
    # P(s^k divides the virtual integer), in numerator-denominator form.
    def survival(s, power):
        if power == 1 or s == 3 or (s == 2 and power < 8):
            return 1, power
        if s == 2:
            return 4, 3 * power
        u, v = rate(s)
        return v, (v - u) * power

    limit = max(d for d, weight in terms)
    least = list(range(limit + 1))
    for i in range(limit, 1, -1):
        for j in range(i, limit+1, i):
            least[j] = i

    def evaluate(data, gap):
        # Upper bound on SCALE E[(sum of active weights - gap)_+].
        if sum(weight for d, weight in data) <= gap:
            return 0
        if gap <= 0:
            total = -gap * SCALE
            for d, weight in data:
                mul, div = weight * SCALE, 1
                while d > 1:
                    s = least[d]
                    r = 1
                    while d % s == 0:
                        r *= s
                        d //= s
                    x, y = survival(s, r)
                    mul *= x
                    div *= y
                total += up(mul, div)
            return total
        s = min(least[d] for d, weight in data if d > 1)
        blocks = {1: []}
        for d, weight in data:
            r = 1
            while d % s == 0:
                r *= s
                d //= s
            blocks.setdefault(r, []).append((d, weight))
        tail = []
        result = 0
        x, y = 1, 1
        for r, group in sorted(blocks.items()):
            if r != 1:
                u, v = survival(s, r)
                result += up(evaluate(tail, gap) * (x*v - y*u), y*v)
                x, y = u, v
            for d, weight in group:
                if d == 1:
                    gap -= weight
                else:
                    tail.append((d, weight))
        return result + up(evaluate(tail, gap) * x, y)

    return up(evaluate(terms, target), (b-a) * Q)


def main():
    groups = layers()
    total = 0
    print("stage terms loss_up cumulative_up")
    for q, pairs in sorted(groups.items()):
        value = loss(q, pairs)
        total += value
        if value:
            print(q, len(pairs), value, total, flush=True)
    print("terms", sum(map(len, groups.values())))
    if total >= SCALE:
        raise SystemExit("Insufficient bound")
    print("PASS", total, "<", SCALE)


if __name__ == "__main__":
    main()
