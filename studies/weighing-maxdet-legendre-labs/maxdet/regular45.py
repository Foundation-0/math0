"""Integer part of the regular order-45 obstruction. See REGULAR45.md for the proof."""
from functools import lru_cache
from itertools import combinations
from math import isqrt

RECORD = 11803187987795941461612556860247769088


def check(condition):
    if not condition:
        raise ArithmeticError("regular order-45 certificate failed")


def spectral():
    # AM-GM leaves |s| = 5,7,9. For 5 or 7 use the variance correction.
    check([s for s in range(1, 46, 2)
           if s*s*(2025-s*s)**44 >= RECORD**2*44**44] == [5, 7, 9])
    for s in [5, 7]:
        k = (s*s - 89)//4
        # variance V on 1^perp is at least 8/3
        check(3*16*(44*45*abs(k) - 45*k*k)*44 >= 8*(2025-s*s)**2)
        # exp(12/19) > 1 + t + t^2/2
        check((2*19**2 + 2*12*19 + 12**2)*RECORD**2*44**44 >
              2*19**2*s*s*(2025-s*s)**44)
    # For s^2 = 81, exp(46/121) strictly exceeds its fourth partial sum.
    polynomial = sum(c * 46**i * 121**(4-i) for i, c in enumerate([24, 24, 12, 4, 1]))
    check(36 * RECORD**2 * polynomial > 81 * 44**45 * 24 * 121**4)
    # For excess E >= 76 the squared inequality is increasing.
    check((33*(76-2))**2 > 184**2*(90+76))
    check(2*33**2*(76-2) > 184**2)
    for e in range(4, 76, 4):
        for p in range(e + 1):
            for t in range(min(p, e-p)+1):
                bound = isqrt(p**3)+1 + 3*(isqrt(p*(4*t + 2*t*(e-p) + (e-p)**2))+1)
                check(184*bound < 33*(e-2)*(90+e))


def cycles():
    # det(44I - 4A(C_m)) via successive power sums of roots of x^2-44x+16
    powers = [2, 44]
    for _ in range(2, 46):
        powers.append(44*powers[-1] - 16*powers[-2])
    factors = [v-2*4**m for m, v in enumerate(powers)]

    def visit(n, lo, prod, parts):
        if n == 0:
            if 81*prod >= 36*RECORD**2:
                yield (parts, 81*prod == 36*RECORD**2)
        for m in range(lo, n+1):
            yield from visit(n-m, m, prod*factors[m], parts+(m,))

    candidates = list(visit(45, 3, 1, ()))
    check(candidates == [((15, 15, 15), True)]
          + [((m, 45-m), False) for m in range(15, 23)] + [((45,), False)])


def compressed(d):
    limit = 45//d
    reps = set()

    def visit(x, left, squares):
        k = d-len(x)
        if k == 0:
            if left or squares:
                return
            for h in range(1, 1+d//2):
                if sum(a*b for a, b in zip(x, x[h:]+x[:h])) != 7*limit-(h == 1):
                    return
            orientations = [x, x[::-1]] if d == 9 else [x]
            reps.add(min(y[i:]+y[:i] for y in orientations for i in range(d)))
            return
        if left < 0 or left > limit*k or squares*k < left*left or squares > left*limit:
            return
        for j in range(min(left, limit)+1):
            visit(x+(j,), left-j, squares-j*j)

    visit((), 18, 11+7*limit)
    return sorted(reps)


def cyclic():
    reps9, reps5 = compressed(9), compressed(5)
    check(len(reps9) == len(reps5) == 2)
    counts = []
    for row in reps9:
        @lru_cache(None)
        def options(i, col):
            out = []
            for js in combinations([j for j in range(5) if col[j]], row[i]):
                rem = tuple(b-int(j in js) for j, b in enumerate(col))
                if max(rem) <= 8-i:
                    out.append((rem, sum(1 << ((10*i-9*j) % 45) for j in js)))
            return out

        def visit(i, col, x):
            if i == 9:
                y = x | (x << 45)
                for j in range(1, 23):
                    if (x & (y >> j)).bit_count() != 7-(j == 1):
                        return 1
                raise ArithmeticError(f"cyclic counterexample {x}")
            return sum(visit(i+1, rem, x | mask) for rem, mask in options(i, col))

        counts.extend(visit(0, col, 0) for col in reps5)
    check(sorted(counts) == [38208, 38208, 50782, 50782])
    return sum(counts)


if __name__ == "__main__":
    spectral()
    cycles()
    print("OBSTRUCTION regular order 45", RECORD, "CRT leaves", cyclic())
