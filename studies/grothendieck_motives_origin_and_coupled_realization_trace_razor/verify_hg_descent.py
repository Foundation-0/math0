"""Finite arithmetic for the two Weil restrictions in MOTIVES_DESCENT.md."""
from itertools import combinations, permutations, product
from math import comb

count = 0


def check(ok):
    global count
    if not ok:
        raise ArithmeticError(("failed check", count + 1))
    count += 1


def eval_poly(x, b, constant, modulus):
    # Gaussian pair in the inert case. Split places use just the real slot.
    r, s = x
    u, v = r*r - s*s, 2*r*s
    return ((u*u - v*v + b*r + constant[0]) % modulus,
            (2*u*v + b*s + constant[1]) % modulus)


def lift(start, p, b, constant, end):
    x = start
    check(eval_poly(x, b, constant, p) == (0, 0))
    for n in range(1, end):
        m = p**n
        lifts = [(x[0]+a*m, x[1]+c*m)
                 for a in range(p) for c in range(p if p == 7 else 1)]
        solutions = [y for y in lifts if eval_poly(y, b, constant, m*p) == (0, 0)]
        check(len(solutions) == 1)
        x = solutions[0]
    return x


def quartics():
    for p in (3, 5, 7, 13, 29, 53):
        check(all(p % d for d in range(2, p)))
        roots_i = [i for i in range(p) if (i*i+1) % p == 0]
        check(len(roots_i) == (0 if p in (3, 7) else 2))
    for b, norm in ((0, 104), (1365, 117)):
        check(b % 3 == 0 and 456 % 3 == 0 and 456 % 9 != 0)
        check((1 - b*350**3 - 456*350**4) % 169 == norm)
        for p in (5, 7, 13):
            starts = [(a, c) for a in range(p) for c in range(p if p == 7 else 1)
                      if eval_poly((a, c), b, (-456, 0), p) == (0, 0)]
            check(len(starts) == 4)
            for start in starts:
                x, y = lift(start, p, b, (-456, 0), 4)
                alpha = 1 + 350*x, 350*y
                if p == 13:
                    check((alpha[0] % p == 0) == (start == (1, 0)))
                    check(alpha[0] % (p*p) != 0)
                else:
                    lift((1, 0), p, 0, (-alpha[0], -alpha[1]), 4)
        print("b, Norm(alpha) mod 169, levels", b, norm, 4)
    for p, expected in ((29, [15]), (53, [16, 32])):
        roots = [x for x in range(p) if (x**4+1365*x-456) % p == 0]
        check(roots == expected)
        for x in roots:
            check((4*x**3+1365) % p != 0)
        print("S4 prime, simple roots", p, roots)


def images():
    indices = tuple(range(4))
    pairs = list(combinations(indices, 2))
    opposite = frozenset({(0, 2), (1, 3)})
    for name, group, ranks, index in (
        ("C4", [tuple((a+i) % 4 for i in indices) for a in indices], [1,1,2,1,1], 1),
        ("S4", list(permutations(indices)), [1,1,1,1,1], 3)
    ):
        for j in range(5):
            subsets = list(combinations(indices, j))
            orbits = {frozenset(tuple(sorted(g[i] for i in s)) for g in group) for s in subsets}
            check(len(orbits) == ranks[j])
            check(sum(map(len, orbits)) == len(subsets))
        orbit = {frozenset(tuple(sorted(g[i] for i in s)) for s in opposite) for g in group}
        check(len(orbit) == index)
        for s in pairs:
            for t in pairs:
                check((set(s).isdisjoint(t)) == (tuple(i for i in indices if i not in s) == t))
        print(name, "ranks", ranks, "marked orbit", index)
    # Diagonal sign average on exterior basis, before taking permutations.
    fixed = [0]*5
    for mask in product((0,1), repeat=8):
        deg = [mask[i]+mask[i+1] for i in range(0,8,2)]
        trace = sum((-1)**sum(x*y for x,y in zip(deg,a)) for a in product((0,1), repeat=4))
        check(trace == (16 if 1 not in deg else 0))
        if trace:
            fixed[sum(deg)//2] += 1
    check(fixed == [1,4,6,4,1])
    for p, expected in ((5, -2), (7, 0)):
        points = 1 + sum((y*y-x**3+x) % p == 0 for x,y in product(range(p), repeat=2))
        check(p+1-points == expected)
    # At 5 the two Frobenius eigenvalues have different valuations at 2+i.
    for j in range(5):
        balanced = sum(sum(mask) == 2*j and sum(mask[:4]) == j
                       for mask in product((0,1), repeat=8))
        check(balanced == comb(4,j)**2)
    print("H4 ranks at 5 and 7", comb(4,2)**2, comb(8,4))


quartics()
images()
print("PASS", count)
