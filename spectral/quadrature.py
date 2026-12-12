"""Quadrature certificates in Q[x] and in the node algebra Q[x]/(D)."""

from fractions import Fraction as Q

from .poly import (ONE, ZERO, add, derivative, divide, integral, mul, reject,
                   require, scale, weight)
from .recurrence import family

# The endpoint factors are (1-x)^a and (1+x)^b.
RULES = (("Gauss", 0, 0), ("Radau-left", 0, 1),
         ("Radau-right", 1, 0), ("Lobatto", 1, 1))


def moment(k):
    return Q(0) if k % 2 else Q(2, k+1)


def inverse(d, p):
    """Invert p modulo d. A nonconstant gcd would disprove simplicity."""
    old, cur = d, p
    v, w = ZERO, ONE
    while cur != ZERO:
        quotient, remainder = divide(old, cur)
        old, cur = cur, remainder
        v, w = w, add(v, scale(mul(quotient, w), -1))
    require(len(old) == 1 and old[0], "repeated quadrature node")
    return scale(v, Q(1, old[0]))


def weights(d):
    # At each root t, W(t) = integral D(x) / ((x-t) D'(t)) dx.
    # The numerator polynomial integrates (D(x) - D(t)) / (x-t) in x.
    n = len(d)-1
    numerator = tuple(sum(d[k]*moment(k-1-j) for k in range(j+1, n+1))
                      for j in range(n))
    dp = derivative(d)
    _, w = divide(mul(numerator, inverse(d, dp)), d)
    require(divide(mul(w, dp), d)[1] == numerator, "invalid weight polynomial")
    return w


def power_sums(d, degree):
    """Newton sums over all roots, with each root counted once."""
    n = len(d)-1
    a = tuple(Q(c, d[-1]) for c in reversed(d))
    sums = [Q(n)]
    for k in range(1, degree+1):
        total = k*a[k] if k <= n else Q(0)
        total += sum(a[i]*sums[k-i] for i in range(1, min(k, n+1)))
        sums.append(-total)
    return sums


def trace(w, sums, k):
    return sum(c*sums[k+i] for i, c in enumerate(w))


def basis_check(k, d, w, sums):
    monomial = (0,)*k + ONE
    q, r = divide(monomial, d)
    require(add(mul(q, d), r) == monomial and len(r) < len(d), "division")
    require(integral(mul(q, d)) == 0, "nonzero quotient integral")
    exact = moment(k)
    require(integral(r) == exact == trace(w, sums, k), f"moment {k}")
    return exact


def obstruction(witness, d, w, sums):
    require(divide(witness, d)[1] == ZERO, "witness misses a node")
    require(sum(c*trace(w, sums, j) for j, c in enumerate(witness)) == 0,
            "nonzero quadrature on obstruction")
    positive = integral(witness)
    require(positive > 0, "nonpositive obstruction")
    return positive


def small_rules():
    # Each triple (u,v,c) denotes the node u + v sqrt(3) with weight c.
    for label, n, rule in (
        ("Gauss", 1, ((0, 0, 2),)),
        ("Gauss", 2, ((0, -Q(1, 3), 1), (0, Q(1, 3), 1))),
        ("Radau-left", 1, ((-1, 0, 2),)),
        ("Radau-right", 1, ((1, 0, 2),)),
        ("Radau-left", 2, ((-1, 0, Q(1, 2)), (Q(1, 3), 0, Q(3, 2)))),
        ("Radau-right", 2, ((1, 0, Q(1, 2)), (-Q(1, 3), 0, Q(3, 2)))),
        ("Lobatto", 2, ((-1, 0, 1), (1, 0, 1))),
        ("Lobatto", 3, ((-1, 0, Q(1, 3)), (0, 0, Q(4, 3)), (1, 0, Q(1, 3)))),
    ):
        yield (label, n), rule


def radical_value(p, u, v):
    a = b = Q(0)
    for c in reversed(p):
        a, b = a*u + 3*b*v + c, a*v + b*u
    return a, b


def small_check(rule, d, w, limit):
    require(len({(u, v) for u, v, _ in rule}) == len(d)-1, "missing small node")
    for u, v, c in rule:
        require(radical_value(d, u, v) == (0, 0), "explicit node")
        require(radical_value(w, u, v) == (c, 0) and c > 0, "explicit weight")
    for k in range(limit+1):
        terms = [radical_value((0,)*k + (c,), u, v) for u, v, c in rule]
        require(tuple(map(sum, zip(*terms))) == (moment(k), 0), "explicit moment")


def records():
    explicit = dict(small_rules())
    for label, a, b in RULES:
        e = a+b
        for n in range(max(1, e), 17):
            interior = family("J" if e else "P", n-e, a, b)[-1]
            d = mul(weight(a, b), interior)
            limit = 2*n-e-1
            w = weights(d)
            sums = power_sums(d, limit+n)
            moments = [basis_check(k, d, w, sums) for k in range(limit+1)]
            witness = mul(d, interior)
            positive = obstruction(witness, d, w, sums)
            require(len(witness) == limit+2, "obstruction degree")
            if not e:
                require(positive == Q(2, 2*n+1), "Legendre square norm")
            first_miss = trace(w, sums, limit+1)
            require((moment(limit+1)-first_miss)*witness[-1] == positive,
                    "first failed monomial")
            rule = explicit.get((label, n))
            if rule:
                small_check(rule, d, w, limit)
            yield dict(rule=label, n=n, through=limit, nodes_polynomial=d,
                       weight_polynomial=w, explicit=rule, moments=moments,
                       obstruction=witness, obstruction_integral=positive,
                       first_missed_value=first_miss)


def mutations():
    count = 0
    for label, a, b in RULES:
        interior = family("J" if a+b else "P", 2-a-b, a, b)[-1]
        d = mul(weight(a, b), interior)
        w = weights(d)
        sums = power_sums(d, 6)
        count += reject(inverse, mul(d, d), derivative(mul(d, d)))
        count += reject(basis_check, 0, d, add(w, ONE), sums)
        count += reject(basis_check, 4-a-b, d, w, sums)
        count += reject(obstruction, add(mul(d, interior), ONE), d, w, sums)
        count += reject(obstruction, scale(mul(d, interior), -1), d, w, sums)
        first, last = dict(small_rules())[label, 2]
        u, v, c = first
        for wrong in ((u+1, v, c), (u, v+1, c), (u, v, c+1)):
            count += reject(small_check, (wrong, last), d, w, 3-a-b)
    return count
