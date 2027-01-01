#!/usr/bin/env python3
"""Depth-two peel of the cube-tiling family: why the value drops after it.

Notation: m >= 2, R >= 1, t = m^R, k = R + 1.  mu(n, R) is the best minimum
sup-norm distance of a cyclic subgroup of order n in (Z/n)^k.

Theorem (cliff).  For R >= 2, mu(m^(R+1) + 1, R) < m^R.
Proof outline, with n = m*t + 1 and a code C = <c> of distance >= t assumed:
  1. Elements whose last coordinate lies in a window of t consecutive values
     project to disjoint cubes of side t in the torus (Z/n)^R.  Slicing gives
     at most m^R = t such cubes.  Every window therefore holds exactly t
     elements, the count per value is periodic with period t, and since
     gcd(t, n) = 1 every coordinate of c is a unit.  Take c = (1, a_1..a_R).
  2. The box [0,n) x [0,t)^R has n*t^R points in n^R classes modulo the
     kernel lattice.  In a class the first digits are at cyclic distance
     >= t, so a class holds at most m points, and a full class has m - 1
     gaps equal to t.  At most m*n^R - n*t^R classes are not full.
  3. A gap of exactly t joins two points that differ by t*c, the only
     element with first coordinate t.  Write eta_i for the centred value of
     t*a_i.  The number of such pairs is n * prod(t - |eta_i|).
  4. eta_i != 0, and since m*t = -1 the element -c = m*(t*c) has norm >= t,
     which forces some |eta_i| >= t/m.
  5. So (m-1) * (t^R - (m-1)*n^(R-1)) <= (t - t/m) * (t-1)^(R-1).  With
     X = m^(R+1) this reads m*X^(R-1) <= (m-1)*(X+1)^(R-1) + (X-m)^(R-1),
     which is false for R >= 2 and an equality for R = 1.

Theorem (left neighbour, rank two).  mu(m^3 - 1, 2) = m^2 - 1, attained by
(1, m, m^2): modulo m^3 - 1 its coordinates are the three rotations of the
base-m digits of j.

This file checks the arithmetic of both proofs exactly, runs the rank-one
case as a positive control where every count is an equality, and tests one
out-of-sample prediction about which q are free at n = m*q.
Standard library only.
"""
import sys
from itertools import combinations_with_replacement

checks = 0


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def centred(x, n):
    x %= n
    return x if 2 * x <= n else n - x


def signed(x, n):
    x %= n
    return x if 2 * x <= n else x - n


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


def distance(n, c):
    best = n
    for j in range(1, n):
        v = max(centred(j * x, n) for x in c)
        if v and v < best:
            best = v
    return best


def mu(n, k):
    ps = prime_divisors(n)
    best = 0
    for c in combinations_with_replacement(range(n // 2 + 1), k):
        if any(all(x % p == 0 for x in c) for p in ps):
            continue
        d = distance(n, c)
        if d > best:
            best = d
    return best


def iroot_floor(x, k):
    r = 0
    while (r + 1) ** k <= x:
        r += 1
    return r


# 1. The final inequality of the cliff proof, in both of its forms.
for R in range(1, 9):
    for m in range(2, 41):
        t = m ** R
        n = m * t + 1
        X = m ** (R + 1)
        needed = (m - 1) * (t ** R - (m - 1) * n ** (R - 1))
        available = (t - t // m) * (t - 1) ** (R - 1)
        lhs = (m - 1) * (X + 1) ** (R - 1) + (X - m) ** (R - 1)
        rhs = m * X ** (R - 1)
        # the two forms are the same statement
        if (available < needed) != (lhs < rhs) or (available == needed) != (lhs == rhs):
            fail("the two forms disagree at R=%d m=%d" % (R, m))
        if R == 1:
            if available != needed:
                fail("rank one should be an equality at m=%d" % m)
        else:
            if not (0 < available < needed):
                fail("no contradiction at R=%d m=%d" % (R, m))
        checks += 2

# 2. The slicing bound of step 1: at most m^d disjoint cubes for d <= R.
for R in range(2, 7):
    for m in range(2, 13):
        t = m ** R
        n = m * t + 1
        count = m
        for d in range(2, R + 1):
            count = (n * count) // t
            if count != m ** d:
                fail("slicing bound at R=%d m=%d d=%d" % (R, m, d))
        if (t * n) != n * count:
            fail("window equality at R=%d m=%d" % (R, m))
        checks += 1

# 3. Step 4 needs gcd(t, n) = 1 and m*t = -1 modulo n.
for R in range(1, 7):
    for m in range(2, 13):
        t = m ** R
        n = m * t + 1
        g, h = t, n
        while h:
            g, h = h, g % h
        if g != 1 or (m * t) % n != n - 1:
            fail("unit facts at R=%d m=%d" % (R, m))
        checks += 1

# 4. Positive control: in rank one the code (1, m) exists at n = m^2 + 1 and
#    every count in steps 2 and 3 is an equality.
for m in range(2, 9):
    t, n = m, m * m + 1
    a = m
    if distance(n, (1, a)) != t:
        fail("rank-one code at m=%d" % m)
    classes = {}
    for x in range(n):
        for y in range(t):
            classes.setdefault((y - a * x) % n, []).append((x, y))
    if len(classes) != n or any(len(v) != m for v in classes.values()):
        fail("rank-one classes are not all full at m=%d" % m)
    pairs = 0
    for pts in classes.values():
        xs = sorted(p[0] for p in pts)
        gaps = [(xs[(i + 1) % m] - xs[i]) % n for i in range(m)]
        if sorted(gaps) != [t] * (m - 1) + [t + 1]:
            fail("rank-one gap pattern at m=%d" % m)
        pairs += gaps.count(t)
    eta = signed(t * a, n)
    if abs(eta) != 1 or pairs != n * (t - abs(eta)) or pairs != n * (m - 1):
        fail("rank-one pair count at m=%d" % m)
    checks += 1

# 5. The cliff itself, by exhaustive search, in the smallest cases.
for R, m in ((2, 2), (2, 3), (2, 4), (3, 2), (4, 2)):
    if mu(m ** (R + 1) + 1, R + 1) >= m ** R:
        fail("cliff at R=%d m=%d" % (R, m))
    checks += 1

# 6. Left neighbour in rank two.
for m in range(2, 13):
    n = m ** 3 - 1
    if distance(n, (1, m, m * m)) != m * m - 1:
        fail("left generator at m=%d" % m)
    if iroot_floor(n * n, 3) != m * m - 1:
        fail("left volume bound at m=%d" % m)
    checks += 2
for m in (2, 3, 4, 5):
    if mu(m ** 3 - 1, 3) != m * m - 1:
        fail("mu(m^3-1) at m=%d" % m)
    checks += 1
print("rank two around the cube: mu(m^3-1) = m^2-1, mu(m^3) = m^2, mu(m^3+1) < m^2")

# 7. Which q are free at n = m*q in rank two?  Seen for m = 2, 3, 4 in the
#    table of the previous probe: exactly q <= (m-1)*m and q = m^2.  The same
#    rule was then predicted for m = 5 and is tested here.
for m in (2, 3, 4, 5):
    free = [q for q in range(2, m * m + 1) if mu(m * q, 3) >= q]
    rule = [q for q in range(2, m * m + 1) if q <= (m - 1) * m or q == m * m]
    print("m=%d: q free at n=m*q: %s" % (m, free))
    if free != rule:
        fail("q rule at m=%d" % m)
    checks += 1

# 8. A failed prediction, kept on record.  The rank-two rule of item 7 was
#    guessed to hold in higher rank as "q <= (m-1)*m^(R-1) or q = m^R".  It
#    does not.  The values below are what the search finds.
RECORDED = {
    (3, 2): [2, 4, 8],
    (4, 2): [2, 4, 8, 16],
    (3, 3): [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 27],
}
for (R, m), want in sorted(RECORDED.items()):
    free = [q for q in range(2, m ** R + 1) if mu(m * q, R + 1) >= q]
    guess = [q for q in range(2, m ** R + 1) if q <= (m - 1) * m ** (R - 1) or q == m ** R]
    print("R=%d m=%d: q free at n=m*q: %s" % (R, m, free))
    if free != want:
        fail("recorded values at R=%d m=%d" % (R, m))
    if free == guess:
        fail("the guessed higher-rank rule was expected to fail at R=%d m=%d" % (R, m))
    checks += 1
# The left neighbour does not attain the volume bound in rank three.
for m, want in ((2, 5), (3, 22)):
    n = m ** 4 - 1
    if mu(n, 4) != want or want >= iroot_floor(n ** 3, 4):
        fail("left neighbour in rank three at m=%d" % m)
    checks += 1

# Controls that must fail.
# a. Without step 4 (using only eta != 0) the count gives no contradiction.
for R, m in ((2, 2), (2, 5), (3, 3)):
    t = m ** R
    n = m * t + 1
    needed = (m - 1) * (t ** R - (m - 1) * n ** (R - 1))
    if (t - 1) ** R < needed:
        fail("control a: step 4 is not needed at R=%d m=%d" % (R, m))
    checks += 1
# b. A perturbed left generator loses the distance.
for m in (3, 4, 5):
    if distance(m ** 3 - 1, (1, m, m * m + 1)) >= m * m - 1:
        fail("control b at m=%d" % m)
    checks += 1
# c. The q rule without the isolated point q = m^2 is wrong.
if mu(27, 3) < 9:
    fail("control c")
checks += 1

print("PASS checks=%d" % checks)
