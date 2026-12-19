"""Exact checks of the residue criterion, fork tests and displacement minors."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, prod


counts = Counter()


def check(group, condition, detail):
    if not condition:
        raise AssertionError((group, detail))
    counts[group] += 1


# Coefficients are in ascending order. Divided differences use synthetic
# division. The residue test below uses binomial translation independently.
def trim(f):
    end = len(f)
    while end and not f[end - 1]:
        end -= 1
    return tuple(f[:end])


def plus(f, g, p):
    n = max(len(f), len(g))
    return trim([(x + y) % p for x, y in
                 zip(f + (0,) * (n - len(f)), g + (0,) * (n - len(g)))])


def mul(f, g, p):
    out = [0] * (len(f) + len(g))
    right = [(j, b) for j, b in enumerate(g) if b]
    for i, a in enumerate(f):
        if a:
            for j, b in right:
                out[i + j] += a * b
    return trim([v % p for v in out])


def power(f, n, p):
    r = (1,)
    for _ in range(n):
        r = mul(r, f, p)
    return r


def mon(d, a=1):
    return (0,) * d + (a,)


def fork(f, g, p):
    return mul(tuple(i * a % p for i, a in enumerate(f) if i), g, p)


def value(f, a, modulus):
    z = 0
    for c in reversed(f):
        z = z * a + c
        if modulus:
            z %= modulus
    return z


def divide(f, a, p):
    q = list(f[1:])
    for i in range(len(q) - 2, -1, -1):
        q[i] = (q[i] + a * q[i + 1]) % p
    return tuple(q)


def dd(f, nodes, p):
    for x in nodes[:-1]:
        f = divide(f, x % p, p)
    return value(f, nodes[-1], p)


@lru_cache(maxsize=65536)
def good(f, d, p, start=0):
    if len(f) <= d:
        return False
    if len(f) == d + 1:
        return f[d] != 0
    if d == 0:
        return all(value(f, a, p) for a in range(start, p))
    return all(good(divide(f, a, p), d - 1, p, a)
               for a in range(start, p))


def jet(f, a, n, p):
    return tuple(sum(comb(i, j) * pow(a, i - j, p) * f[i]
                     for i in range(j, len(f)) if f[i]) % p
                 for j in range(n))


def leaf_test(f, d, p):
    # The d zero nodes retain the low coefficients. The last node is 1.
    if len(f) <= d:
        return False
    top = sum(f[d:]) % p
    if not top:
        return False
    core = f[:d] + (top,)
    for a in range(p):
        js = jet(f, a, d + 1, p)
        if not js[d] or js[:d] != jet(core, a, d, p):
            return False
    return True


def criterion(alphabet, d, p):
    for f in alphabet:
        if d % p or not leaf_test(f, d, p) or not f[1]:
            return False
        for a in range(p):
            js = jet(f, a, d + p, p)
            if js[1] != f[1] or any(j * js[j] % p for j in range(2, d + 1)):
                return False
            if any(value(g, a, p) for g in alphabet) and any(js[d + 1:]):
                return False
    return True


def probes(alphabet, d, p):
    for f, g in product(alphabet, repeat=2):
        left = f
        for i in range(p - 1):
            right = g
            for n in range(p):
                if not good(right, d, p):
                    return False
                if n < p - 1:
                    right = fork(left, right, p)
            if i < p - 2:
                left = fork(left, g, p)
    return True


def exhaustive():
    # Includes all coefficients through degree 11 at (2,4), a full set
    # of representatives modulo (X^2-X)^6, hence all relevant local data.
    for p, d, length in ((2, 2, 8), (2, 3, 10), (2, 4, 12), (2, 5, 11),
                         (2, 6, 12), (3, 2, 7), (3, 3, 8), (3, 4, 7),
                         (3, 5, 7), (3, 6, 8), (5, 3, 6), (5, 5, 6)):
        pool = []
        for coefficients in product(range(p), repeat=length):
            f = trim(coefficients)
            detail = (p, d, f)
            check("leaf", good(f, d, p) == leaf_test(f, d, p), detail)
            if d >= 3:
                ans = criterion((f,), d, p)
                check("singleton", probes((f,), d, p) == ans, detail)
                if ans:
                    pool.append(f)
                if d % p and good(f, d, p):
                    check("two_trees", not good(fork(f, f, p), d, p), detail)
        for f, g in combinations_with_replacement(pool, 2):
            check("pairs", probes((f, g), d, p) == criterion((f, g), d, p),
                  (p, d, f, g))
        good.cache_clear()


def base(d, p, offset=1, slope=1):
    return plus((offset, slope), mon(d), p)


def perturb(d, p, j, sign):
    # (X-X^p)^(d+j) times a factor supported at zero on the residue field.
    q = plus((0, 1), mon(p, p - 1), p)
    mask = plus((1,), mon(p * (p - 1), p - 1), p)
    return mul((sign % p,), mul(mask, power(q, d + j, p), p), p)


def boundaries():
    for p, d in ((2, 4), (2, 8), (3, 3), (3, 6), (5, 5)):
        f = base(d, p)
        zero = base(d, p, 0)
        check("controls", criterion((f,), d, p) and probes((f,), d, p), (p, d))
        for j in range(1, p):
            defect = perturb(d, p, j, -1)
            bad = plus(f, defect, p)
            allowed = plus(zero, defect, p)
            note = (p, d, j)
            check("controls", good(bad, d, p) and not criterion((bad,), d, p)
                  and not probes((bad,), d, p), note)
            check("controls", criterion((allowed,), d, p)
                  and probes((allowed,), d, p), note)
            check("controls", not criterion((allowed, f), d, p)
                  and not probes((allowed, f), d, p), note)
            if j == p - 1:
                left = bad
                for i in range(p - 1):
                    right = bad
                    for n in range(p):
                        want = (i, n) != (p - 2, p - 1)
                        check("last_probe", good(right, d, p) == want, (note, i, n))
                        if not want:
                            check("controls", dd(right, (0,) * (d + 1), p) == 0, note)
                        right = fork(left, right, p)
                    left = fork(left, bad, p)
        high = plus(f, perturb(d, p, p, 1), p)
        check("controls", probes((high,), d, p) and criterion((high,), d, p), (p, d))
        lost = plus(f, perturb(d, p, 0, -1), p)
        check("controls", not good(lost, d, p) and dd(lost, (0,) * (d + 1), p) == 0,
              (p, d))
        # A zero slope makes the first fork vanish even for a monic leaf.
        flat = base(d, p, 1, 0)
        check("controls", good(flat, d, p) and not good(fork(flat, flat, p), d, p),
              (p, d))
        good.cache_clear()


def local_fork(x, y, p):
    # The last derivative would use coefficient d+p, whose multiplier
    # is zero. This permits an exhaustive test in the truncated local ring.
    n = len(x)
    return tuple(sum(j * x[j] * y[k - j + 1] for j in range(1, min(n, k + 2)))
                 % p for k in range(n))


def local_sweep():
    for p, d in ((2, 4), (3, 3), (5, 5)):
        for a, c, z in product(range(p), range(1, p), range(1, p)):
            for tail in product(range(p), repeat=p - 1):
                x = (a, c) + (0,) * (d - 2) + (z,) + tail
                left = x
                passes = True
                for _ in range(p - 1):
                    right = x
                    for _ in range(p - 1):
                        right = local_fork(left, right, p)
                        if not right[d]:
                            passes = False
                            break
                    if not passes:
                        break
                    left = local_fork(left, x, p)
                check("local", passes == (not a or not any(tail)), (p, d, x))


# Check actual displacement values with a fraction-free determinant.
# Small cases use the entire integer orbit. For larger counts we retain
# exactly the modulus that decides the next digit after the claimed weight.
def determinant(matrix):
    m = [row[:] for row in matrix]
    sign, last = 1, 1
    for k in range(len(m) - 1):
        if not m[k][k]:
            row = next((i for i in range(k + 1, len(m)) if m[i][k]), None)
            if row is None:
                return 0
            m[row], m[k] = m[k], m[row]
            sign = -sign
        pivot = m[k][k]
        for i in range(k + 1, len(m)):
            for j in range(k + 1, len(m)):
                num = pivot * m[i][j] - m[i][k] * m[k][j]
                q, r = divmod(num, last)
                if r:
                    raise ArithmeticError((k, i, j, num, last))
                m[i][j] = q
        last = pivot
    return sign * m[-1][-1]


def displacement(t, x, p, s, modulus):
    if len(t) == 3:
        f, k, e = t
        y = x
        for _ in range(k * p**e):
            y += p**s * value(f, y, modulus)
            if modulus:
                y %= modulus
        return y - x
    left, right = t
    y = x + displacement(right, x, p, s, modulus)
    return (displacement(left, y, p, s, modulus)
            - displacement(left, x, p, s, modulus))


def symbol(t, p, s):
    if len(t) == 3:
        f, k, e = t
        if p == 2 and s == 1 and e:
            f = plus(f, fork(f, f, p), p)
        return s + e, mul((k,), f, p)
    r, f = symbol(t[0], p, s)
    w, g = symbol(t[1], p, s)
    return r + w, fork(f, g, p)


def minor_test(t, nodes, p, s, exact, want):
    d = len(nodes) - 1
    w, f = symbol(t, p, s)
    v = prod(x - y for i, x in enumerate(nodes) for y in nodes[:i])
    if not v:
        raise ArithmeticError("Repeated node")
    scale = p**w * v
    modulus = p
    while scale % modulus == 0:
        modulus *= p
    rows = [[x**i for i in range(d)] +
            [displacement(t, x, p, s, 0 if exact else modulus)] for x in nodes]
    m = determinant(rows)
    detail = (p, d, s, w, nodes)
    check("integer_minor" if exact else "modular_minor",
          (m - scale * dd(f, nodes, p)) % modulus == 0, detail)
    if exact:
        check("vandermonde", m % scale == 0, detail)
    check("valuation", bool(m % modulus) == want, detail)


def actual_trees():
    for p, d in ((2, 4), (2, 6), (2, 8), (3, 3), (3, 6), (5, 5),
                 (7, 7), (11, 11), (13, 13), (17, 17)):
        f, g = base(d, p), base(d, p, 0, p - 1)
        x, y = (f, 1, 0), (g, 1, 0)
        v, u = (f, 1, 1), (g, p + 1 if p <= 7 else 2, 2)
        cases = ((x, True), ((x, y), True), ((x, (y, x)), True),
                 (((x, y), (y, x)), True), (v, False), ((v, y), False),
                 ((x, v), False), ((x, (v, y)), False), ((u, x), False),
                 (((v, x), (x, u)), False))
        for s in (1, 2, 4):
            for j, (t, units) in enumerate(cases):
                want = units or s >= 2 or p > 2
                for r in range(4):
                    nodes = tuple((i - d // 2) * p**r - s for i in range(d + 1))
                    minor_test(t, nodes, p, s, r == 0 and j < 3 and d <= 8, want)
        # Nonconstant higher coefficients and two independent leaf labels.
        noise = tuple(p * ((i * i + 3) % 7 - 3) for i in range(d + 7))
        noisy = tuple(a + b for a, b in zip(f + (0,) * 6, noise))
        for s in (1, 2):
            for r in range(12):
                nodes = tuple((i - 3) * (r + 1) - 10**20 + i**3 for i in range(d + 1))
                t = (((noisy, p + 1, 0), y), (x, (noisy, 1, r % 3)))
                minor_test(t, nodes, p, s, False, p > 2 or s > 1 or r % 3 == 0)


def counterexamples():
    for p, d in ((2, 3), (2, 5), (3, 4), (3, 5), (5, 3), (5, 4), (7, 4)):
        f = base(d, p)
        k = fork(f, f, p)
        x = (f, 1, 0)
        roots = next(xs for xs in combinations_with_replacement(range(p), d + 1)
                     if not dd(k, xs, p))
        nodes = tuple(a + p * i for i, a in enumerate(roots))
        minor_test(x, nodes, p, 2, True, True)
        minor_test((x, x), nodes, p, 2, True, False)
    for p, d in ((2, 4), (3, 3), (5, 5)):
        f = plus(base(d, p), perturb(d, p, p - 1, -1), p)
        leaf = (f, 1, 0)
        left = leaf
        for _ in range(p - 2):
            left = (left, leaf)
        right = leaf
        for n in range(p):
            nodes = tuple(i * p for i in range(d + 1))
            minor_test(right, nodes, p, 2, False, n < p - 1)
            right = (left, right)
    # The order-one map X preserves the law at every regular prime step.
    for p in (2, 3, 5, 7):
        x = ((0, 1), 1, 0)
        minor_test((x, (x, x)), (-p, p * p), p, 2, True, True)


def main():
    exhaustive()
    boundaries()
    local_sweep()
    actual_trees()
    counterexamples()
    for label in sorted(counts):
        print(label, counts[label])
    print("ALL_PASS", sum(counts.values()))


if __name__ == "__main__":
    main()
