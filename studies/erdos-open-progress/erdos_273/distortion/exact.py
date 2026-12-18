"""Second implementation. Integrate the monomial distribution exactly."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import isqrt, lcm

# Ratios are given as retained fractions 1-delta.
def keep(r):
    if r in (-4, -3, -1):
        return Fraction(1)
    return {
        -2: Fraction(3, 4), 5: Fraction(14, 25), 7: Fraction(33, 49),
        11: Fraction(62, 121), 13: Fraction(85, 169),
        17: Fraction(131, 289), 19: Fraction(130, 361), 23: Fraction(135, 529),
    }.get(r, Fraction(-(-r // 5), r))


def catalog():
    # Record each modulus by its successive CRT digit-block sizes.
    pools = defaultdict(list)
    for p in range(5, 70001, 2):
        if any(p % j == 0 for j in range(3, isqrt(p)+1, 2)):
            continue
        f = {}
        left = p - 1
        for key, prime in ((-4, 2), (-4, 2), (-3, 3)):
            if left % prime == 0:
                f[key] = f.get(key, 1) * prime
                left //= prime
        divisor = 2
        while left != 1:
            key = {2: -2, 3: -1}.get(divisor, divisor)
            while left % divisor == 0:
                f[key] = f.get(key, 1) * divisor
                left //= divisor
            divisor += 1
            if left > 3 and divisor * divisor > left:
                f[left] = left
                break
        stage = max(f)
        final = f.pop(stage)
        pools[stage].append((final, tuple(sorted(f.items()))))
    return pools


def integral(stage, pool):
    units = lcm(*(w for w, condition in pool))
    retain = keep(stage)
    scale = units * retain.denominator
    limit = scale - units * retain.numerator
    initial = tuple((test, scale // w) for w, test in pool)
    if sum(weight for test, weight in initial) <= limit:
        return Fraction()
    # Assign an exact common denominator to each coordinate's distribution.
    # Eliminate dense variables first. The residual thresholds
    # and active monomials then often give identical subproblems.
    axes = defaultdict(set)
    for test, weight in initial:
        for axis, power in test:
            axes[axis].add(power)
    order = sorted(axes)
    table = []
    denominator = 1
    for axis in order:
        powers = [1] + sorted(axes[axis])
        mass = [Fraction(1)] + [1 / (keep(axis)*power) for power in powers[1:]] + [Fraction()]
        den = lcm(*(a.denominator for a in mass))
        freq = [(power, int(den*(x-y))) for power, x, y in zip(powers, mass, mass[1:])]
        if min(c for power, c in freq) < 0 or sum(c for power, c in freq) != den:
            raise ArithmeticError("valuation probabilities")
        denominator *= den
        table.append(freq)

    @lru_cache(None)
    def integrate(level, state, balance):
        if balance >= sum(weight for test, weight in state):
            return 0
        if level == len(order):
            return max(-balance, 0)
        current = order[level]
        unaffected = []
        dependent = []
        for test, weight in state:
            if test[0][0] == current:
                dependent.append((test[0][1], test[1:], weight))
            else:
                unaffected.append((test, weight))
        acc = 0
        for power, count in table[level]:
            next_state = unaffected.copy()
            gap = balance
            for need, test, weight in dependent:
                if power >= need:
                    if test:
                        next_state.append((test, weight))
                    else:
                        gap -= weight
            acc += count * integrate(level+1, tuple(next_state), gap)
        return acc

    value = integrate(0, tuple((t, w) for t, w in initial if t),
                      limit - sum(w for t, w in initial if not t))
    integrate.cache_clear()
    return Fraction(value, denominator * units * retain.numerator)


if __name__ == "__main__":
    pools = catalog()
    print("moduli", sum(len(v) for v in pools.values()))
    answer = Fraction()
    for stage in sorted(pools):
        result = integral(stage, pools[stage])
        if result:
            print(stage, len(pools[stage]), result, flush=True)
        answer += result
    if answer >= 1:
        raise ArithmeticError("loss too high")
    print("PASS", answer, "< 1")
