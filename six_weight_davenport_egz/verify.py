from math import gcd

A = (-5, -4, -1, 1, 4, 5)

def check(ok, data):
    if not ok:
        raise RuntimeError(data)

def free(n, k, weights=A):
    sums = {0}
    x = 1
    for _ in range(k):
        more = {(s + a*x) % n for s in sums for a in weights}
        if 0 in more:
            return False
        sums |= more
        x = 3*x % n
    return True

def counterexample(n, left, start=0, sums=frozenset({0})):
    if left == 0:
        return True
    for x in range(start, n):
        terms = {a*x % n for a in A}
        if any((-y) % n in sums for y in terms):
            continue
        nxt = sums | {(s+y) % n for s in sums for y in terms}
        if counterexample(n, left-1, x, nxt):
            return True
    return False

def predicted(n, k):
    while k and n % 3 == 0:
        n //= 3
        k -= 1
    return 2*n > 5*(3**k - 1)

for n in range(1, 301):
    for k in range(7):
        check(free(n, k) == predicted(n, k), ("spectrum", n, k))

for t in range(3, 7):
    for j in range(3):
        n = 3**j * (3**(t+1) - 10)
        k = t+j
        check(gcd(n, 10) == 1 and free(n, k), ("lower", n, k))
        check(not free(n, k+1), ("longer", n, k))

for n, k in [(7, 1), (21, 2), (23, 2), (63, 3), (67, 3), (71, 3)]:
    check(free(n, k), ("witness", n))
    check(not counterexample(n, k+1), ("upper", n))

for k in range(1, 7):
    check(free(3**(k+1), k+1), ("upper endpoint", k))
for n, k in [(19, 2), (61, 3), (199, 4)]:
    check(not free(n, k), ("below", n))
check(not free(71, 3, A + (-3, 3)), "extra weights")
print("OK")
