#!/usr/bin/env python3
"""Exact verifier for the cube-tiling peaks of the interval-weighted
Davenport constant.

D_q(C_n^R) is the least length at which every sequence in (Z/n)^R has a
nonempty zero sum with weights in {+-1, ..., +-(q-1)}.  A sequence is free
when it has no such zero sum, which is the same as injectivity of the digit
map {0..q-1}^k -> (Z/n)^R.

Claims checked here, all with integers only:
  1. witness   at n = m^(R+1), q = m^R the sequence e_1..e_R, (m, ..., m^R)
               is free, by the digit map itself and by its kernel;
  2. volume    a free sequence of length k needs q^k <= n^R, which rules out
               length R+2 at the peak and length R+1 just below it;
  3. cliff     for R >= 2 no sequence of length R+1 is free at
               n = m^(R+1) + 1 (finite cases by search, plus the arithmetic
               of the general proof);
  4. left      in rank two the value at n = m^3 - 1 is m^2 - 1;
  5. rank one  the cliff is absent there, and every count in its proof is an
               equality.
Two searches are used and compared: one over matrices of columns, one over
cyclic kernels.  Controls that must fail are run at the end.
Standard library only.  Exit status 0 and a final sentinel line mean success.
"""
import sys
from itertools import combinations_with_replacement, product

SENTINEL = "DAVENPORT_CUBE_TILING_PEAK_ALL_CHECKS_PASSED"
checks = 0


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def ok(cond, msg):
    global checks
    if not cond:
        fail(msg)
    checks += 1


def centred(x, n):
    x %= n
    return x if 2 * x <= n else n - x


def prime_divisors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def iroot_floor(x, k):
    r = 0
    while (r + 1) ** k <= x:
        r += 1
    return r


# ---- route one: the definition, on columns -------------------------------

def is_free(n, q, cols):
    """Digit map {0..q-1}^k -> (Z/n)^R injective, by full enumeration."""
    rank = len(cols[0])
    seen = set()
    for digits in product(range(q), repeat=len(cols)):
        image = tuple(sum(d * c[i] for d, c in zip(digits, cols)) % n for i in range(rank))
        if image in seen:
            return False
        seen.add(image)
    return True


def shortest_kernel(n, cols, cap):
    """Least sup norm of a nonzero integer kernel vector, searched up to cap."""
    rank = len(cols[0])
    best = cap + 1
    for a in product(range(-cap, cap + 1), repeat=len(cols)):
        size = max(abs(x) for x in a)
        if size == 0 or size >= best:
            continue
        if all(sum(x * c[i] for x, c in zip(a, cols)) % n == 0 for i in range(rank)):
            best = size
    return best


def mu_columns_rank2(n):
    """max over 2 x 3 matrices of the shortest kernel vector, first column (d, 0), d | n."""
    cap = iroot_floor(n * n, 3)
    best = 0
    for d in [x for x in range(1, n + 1) if n % x == 0]:
        for c2 in product(range(n), repeat=2):
            for c3 in product(range(n), repeat=2):
                s = shortest_kernel(n, [(d % n, 0), c2, c3], cap)
                if s > best:
                    best = s
    return best


# ---- route two: cyclic kernels --------------------------------------------

def distance(n, c):
    best = n
    for j in range(1, n):
        v = max(centred(j * x, n) for x in c)
        if v and v < best:
            best = v
    return best


def mu(n, k):
    """Best distance of a cyclic kernel of order n in (Z/n)^k."""
    ps = prime_divisors(n)
    best = 0
    for c in combinations_with_replacement(range(n // 2 + 1), k):
        if any(all(x % p == 0 for x in c) for p in ps):
            continue
        d = distance(n, c)
        if d > best:
            best = d
    return best


def witness(m, R):
    cols = []
    for i in range(R):
        cols.append(tuple(1 if j == i else 0 for j in range(R)))
    cols.append(tuple(m ** (i + 1) for i in range(R)))
    return cols


# 0. The two routes agree where both are cheap.
for n in range(2, 10):
    ok(mu_columns_rank2(n) == mu(n, 3), "routes disagree at n=%d" % n)

# 1. Witness.
for R, m in ((1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (3, 2)):
    n, q = m ** (R + 1), m ** R
    ok(is_free(n, q, witness(m, R)), "witness not free at R=%d m=%d" % (R, m))
for R, ms in ((1, range(2, 13)), (2, range(2, 11)), (3, range(2, 6)), (4, (2, 3)), (5, (2,))):
    for m in ms:
        n, q = m ** (R + 1), m ** R
        gen = tuple(-(m ** i) for i in range(1, R + 1)) + (1,)
        ok(distance(n, gen) == q, "kernel distance at R=%d m=%d" % (R, m))
for m in (2, 3):
    n, t = m ** 3, m * m
    cells = set()
    for j in range(n):
        base = ((-m * j) % n, (-m * m * j) % n, j)
        for dx in range(t):
            for dy in range(t):
                for dz in range(t):
                    cells.add(((base[0] + dx) % n, (base[1] + dy) % n, (base[2] + dz) % n))
    ok(len(cells) == n ** 3 and n * t ** 3 == n ** 3, "cubes do not tile at m=%d" % m)

# 2. Volume bound: length R+2 at the peak, length R+1 just below it.
for R in range(1, 7):
    for m in range(2, 13):
        n, q = m ** (R + 1), m ** R
        ok(q ** (R + 2) > n ** R, "length R+2 not excluded at R=%d m=%d" % (R, m))
        ok(q ** (R + 1) > (n - 1) ** R, "left side not excluded at R=%d m=%d" % (R, m))
        ok(q ** (R + 1) == n ** R, "peak is not a tiling at R=%d m=%d" % (R, m))
for m in (2, 3):
    for n in range(m * m, m ** 3):
        ok(mu(n, 3) < m * m, "a free triple below the peak at n=%d" % n)
    ok(mu(m ** 3, 3) == m * m, "peak value at m=%d" % m)

# 3. Cliff.
CLIFF = {(2, 2): 3, (2, 3): 8, (2, 4): 14, (2, 5): 23, (3, 2): 7, (4, 2): 11}
for (R, m), value in sorted(CLIFF.items()):
    n = m ** (R + 1) + 1
    got = mu(n, R + 1)
    ok(got == value and got < m ** R, "cliff at R=%d m=%d" % (R, m))
ok(mu_columns_rank2(9) == 3, "cliff at n=9 by the column route")
ok(not is_free(9, 4, [(1, 0), (0, 1), (2, 4)]), "(2,4) is free at n=9")
for R in range(1, 11):
    for m in range(2, 61):
        t = m ** R
        n = m * t + 1
        needed = (m - 1) * (t ** R - (m - 1) * n ** (R - 1))
        available = (t - t // m) * (t - 1) ** (R - 1)
        X = m ** (R + 1)
        lhs, rhs = (m - 1) * (X + 1) ** (R - 1) + (X - m) ** (R - 1), m * X ** (R - 1)
        ok((needed - available) == (m - 1) * (rhs - lhs), "two forms differ at R=%d m=%d" % (R, m))
        if R == 1:
            ok(available == needed, "rank one is not an equality at m=%d" % m)
        else:
            ok(0 < available < needed, "no contradiction at R=%d m=%d" % (R, m))
        count = m
        for d in range(2, R + 1):
            count = (n * count) // t
        ok(count == t, "slicing bound at R=%d m=%d" % (R, m))
        ok((m * t) % n == n - 1, "m*t is not -1 at R=%d m=%d" % (R, m))

# 4. Left neighbour in rank two.
for m in range(2, 13):
    n = m ** 3 - 1
    ok(distance(n, (1, m, m * m)) == m * m - 1, "left kernel at m=%d" % m)
    ok(iroot_floor(n * n, 3) == m * m - 1, "left volume bound at m=%d" % m)
for m in (2, 3, 4):
    ok(mu(m ** 3 - 1, 3) == m * m - 1, "left value at m=%d" % m)
ok(is_free(7, 3, [(1, 0), (0, 1), (5, 3)]), "left witness at m=2")
ok(is_free(26, 8, [(1, 0), (0, 1), (23, 17)]), "left witness at m=3")

# 5. Rank one: no cliff, and the counts of the proof are equalities.
for m in range(2, 9):
    t, n = m, m * m + 1
    ok(mu(n, 2) == m, "rank-one value at m=%d" % m)
    classes = {}
    for x in range(n):
        for y in range(t):
            classes.setdefault((y - m * x) % n, []).append(x)
    full = all(len(v) == m for v in classes.values())
    pairs = 0
    for xs in classes.values():
        xs = sorted(xs)
        pairs += sum(1 for i in range(len(xs)) if (xs[(i + 1) % len(xs)] - xs[i]) % n == t)
    ok(len(classes) == n and full and pairs == n * (m - 1), "rank-one counts at m=%d" % m)

# Controls that must fail.
ok(not is_free(8, 4, [(1, 0), (0, 1), (2, 5)]), "control: a perturbed witness is free")
ok(not is_free(8, 5, witness(2, 2)), "control: the witness is free with q = 5")
ok(not is_free(8, 4, witness(2, 2) + [(1, 1)]), "control: a fourth term keeps it free")
ok(distance(26, (1, 3, 10)) < 8, "control: a perturbed left kernel keeps its distance")
ok(mu(10, 3) == 4, "control: the cliff test also fires at n=10")
t_, n_ = 4, 9
ok((t_ - 1) ** 2 >= (2 - 1) * (t_ ** 2 - (2 - 1) * n_), "control: step 4 of the proof is not needed")

print("checks=%d" % checks)
print(SENTINEL)
