"""Finite check of unit products on subsets of {0,...,5}, by integer norms.

A polynomial is a tuple in ascending coefficient order. Common roots are
encoded as a bit set indexed by residue, one such integer per prime in order.
No external files or packages are inputs.
"""

from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod


class BadRecord(ValueError):
    """Raised for invalid input or failure of a tested property."""


def demand(ok, reason):
    if not ok:
        raise BadRecord(reason)


def eval_at(poly, x):
    return sum(a * x**i for i, a in enumerate(poly))


def residue(poly, monic):
    """Remainder, padded to degree strictly below deg(monic)."""
    d = len(monic) - 1
    demand(d > 0 and monic[d] == 1, "invalid monic modulus")
    row = list(poly)
    while len(row) > d:
        top = row.pop()
        if top:
            for i in range(d):
                row[len(row) - d + i] -= top * monic[i]
    return tuple(row + [0] * (d - len(row)))


def rule_out_factors(f, nodes):
    """Look for an integer monic factor of degree e <= deg(f)/2.

    Each candidate takes values in {-1,1} where f takes value -1. Given
    the leading term, e distinct samples determine all lower coefficients.
    Interpolate by successively adding multiples of the product of previously
    used linear factors. An integral candidate differs from each partial
    interpolant by an integral multiple of this monic product.
    """
    d = len(f) - 1
    demand(f[-1] == 1 and len(nodes) == len(set(nodes)) == d, "degree mismatch")
    demand(all(eval_at(f, t) == -1 for t in nodes), "invalid sample node")
    for e in range(1, d // 2 + 1):
        for signs in product((-1, 1), repeat=e):
            g = [0] * e + [1]
            basis = [1]
            for x, y in zip(nodes, signs):
                k, rem = divmod(y - eval_at(g, x), eval_at(basis, x))
                if rem:
                    break
                for j, a in enumerate(basis):
                    g[j] += k * a
                basis = [a - x * b for a, b in zip([0] + basis, basis + [0])]
            else:
                demand(any(residue(f, g)), "proper factor found")


@cache
def offsets(m):
    return tuple(t for t in range(m.bit_length()) if m & (1 << t))


@cache
def polynomial(m):
    s = offsets(m)
    # Coefficients via the elementary symmetric sums.
    a = [sum(map(prod, combinations(s, j))) for j in range(len(s), -1, -1)]
    a[0] -= 1
    f = tuple(a)
    rule_out_factors(f, tuple(-t for t in s))
    return f


@cache
def signed_perms(d):
    def signed(perm):
        inversions = sum(a > b for a, b in combinations(perm, 2))
        return perm, (-1)**inversions

    return tuple(map(signed, permutations(range(d))))


def norm(f, g):
    """det(multiplication by g on Z[X]/(f)), by the Leibniz formula."""
    d = len(f) - 1
    columns = [residue((0,) * i + g, f) for i in range(d)]
    return sum(sign * prod(columns[j][r] for j, r in enumerate(perm))
               for perm, sign in signed_perms(d))


# Sieve the integers through 97, including both endpoints.
composites = {a * b for a in range(2, 10) for b in range(a, 98 // a + 1)}
primes = tuple(sorted(set(range(2, 98)) - composites))


@cache
def zeros(m, p):
    s = offsets(m)
    return sum(1 << x for x in range(p) if prod(x + t for t in s) % p == 1)


def check(m, n, integer, common):
    demand(type(m) is type(n) is int and 1 <= m < n <= 63, "bad mask pair")
    demand(type(integer) is int and integer != 0, "zero or malformed resultant")
    demand(type(common) is tuple and len(common) == len(primes), "prime coverage")
    u = offsets(m | n)
    bound = ((u[-1] - u[0] + 1)**n.bit_count() + 1)**m.bit_count()
    demand(abs(integer) <= bound, "size bound")
    hits = total = 0
    for p, bits in zip(primes, common):
        demand(type(bits) is int and 0 <= bits < 1 << p, "bad root set")
        demand(bits == zeros(m, p) & zeros(n, p), "incorrect common roots")
        count = bits.bit_count()
        if count:
            demand(integer % p == 0, "common prime does not divide")
            demand(integer % (p**count) == 0, "insufficient valuation")
            hits += 1
            total += count
    demand(integer == norm(polynomial(m), polynomial(n)), "wrong signed norm")
    return hits, total


def record(m, n):
    # Form the claimed norm in reverse order, using the symmetry sign.
    value = (-1)**(m.bit_count() * n.bit_count()) * norm(polynomial(n), polynomial(m))
    # Construct roots here by coefficient evaluation rather than offset products.
    common = tuple(polynomial_zeros(m, p) & polynomial_zeros(n, p) for p in primes)
    return m, n, value, common


@cache
def polynomial_zeros(m, p):
    f = polynomial(m)
    return sum(1 << x for x in range(p) if eval_at(f, x) % p == 0)


def controls(examples):
    """Insist on the intended rejection reason for every mutation."""
    denied = 0

    def reject(reason, *claim):
        nonlocal denied
        try:
            check(*claim)
        except BadRecord as exc:
            if str(exc) != reason:
                raise
            denied += 1
        else:
            raise RuntimeError("accepted mutation: " + reason)

    m, n, value, roots = examples[0]
    for a, b in ((0, n), (-1, n), (m, m), (n, m), (m, 64), (True, n)):
        reject("bad mask pair", a, b, value, roots)
    for forged in (0, True, str(value)):
        reject("zero or malformed resultant", m, n, forged, roots)
    for short in (roots[:-1], roots + (0,)):
        reject("prime coverage", m, n, value, short)
    for entry in (-1, 1 << primes[0], False):
        reject("bad root set", m, n, value, (entry,) + roots[1:])
    reject("size bound", m, n, 1 << 256, roots)
    for a, b, val, bits in examples[:4]:
        reject("wrong signed norm", a, b, -val, bits)
        j = next(i for i, z in enumerate(bits) if z)
        reject("incorrect common roots", a, b, val, bits[:j] + (0,) + bits[j + 1:])
        z = bits[j]
        reject("incorrect common roots", a, b, val, bits[:j] + (z | (z + 1),) + bits[j + 1:])
        reject("common prime does not divide", a, b, 1, bits)
    a, b, val, bits = examples[-1]
    reduced = prod(p for p, z in zip(primes, bits) if z)
    reject("insufficient valuation", a, b, reduced, bits)
    demand(denied == 32, "control count")
    return denied


def interval_checks():
    # Independently detect unit blocks and multiply prime contributions by gap pair.
    from math import gcd
    found = 0
    for a in range(1,12):
        for b in range(1,13-a):
            first = polynomial((1 << a)-1)
            second = polynomial(((1 << b)-1) << a)
            amount = 1
            for p in primes:
                for x in range(2,p+1-a-b):
                    if eval_at(first,x)%p or eval_at(second,x)%p:
                        continue
                    amount *= p
                    found += 1
            demand((norm(first,second) if a<=b else norm(second,first))%amount==0,'unfunded triple')
            if a==3 and b==5:
                demand(norm(first,second)%17==0 and amount%17!=0,'extension test')
    groups = 0
    for p in primes[1:]:
        h = (p-1)//2
        rising = 1
        sets = {}
        odd = [1]
        for d in range(1,h+1):
            rising = rising*(h+d)%p
            odd.append(odd[-1]*(2*d-1))
            sets.setdefault(rising,[]).append(d)
        for unit,ds in sets.items():
            if len(ds)<=1:
                continue
            scale = prod(range(2,2*ds[-1]+1))
            param = next(i for i in range(p) if (1+i*scale)%p==unit)
            demand(param<odd[ds[-1]],'parameter too large')
            common = 0
            for d in ds:
                common = gcd(common,odd[d]-2**d*(1+param*scale))
            demand(common>1 and not common%p and gcd(scale,common)==1,'bad inverse gcd')
            groups += 1
    print("triples=%d gcd_fibres=%d" % (found,groups))

def main():
    interval_checks()
    demand(len(primes) == 25 and primes[-1] == 97, "bad sieve")
    digest = sha256()
    pairs = hits = total = 0
    examples = []
    repeated = None
    for m, n in combinations(range(1, 64), 2):
        claim = record(m, n)
        active, count = check(*claim)
        pairs += 1
        hits += active
        total += count
        digest.update((str(claim[2]) + "\n").encode("ascii"))
        if active and len(examples) < 4:
            examples.append(claim)
        if count > active and repeated is None:
            repeated = claim
    demand(pairs == 1953 and len(examples) == 4 and repeated is not None, "coverage")
    rejected = controls(examples + [repeated])
    print(f"pairs={pairs}")
    print(f"prime_pairs={hits}")
    print(f"root_total={total}")
    print(f"sha256={digest.hexdigest()}")
    print(f"negative_controls={rejected}/{rejected}")


if __name__ == "__main__":
    main()
