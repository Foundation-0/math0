"""Verifier A: forward polynomial DP in reciprocal ratio t, exact rational arithmetic.
Usage: python3 -I -B oracle_a.py certificate.json
"""
import json
import sys
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from pathlib import Path

Rat = Fraction
LOW, HIGH = Rat(43, 40), Rat(1077, 1000)
TMIN, TMAX = 1/HIGH, 1/LOW
FORMS = ((1,), (1, -1), (1, 0, -1), (1, -1, -1), (1, -1, 1), (1, 1, -1))
RUNS = ((9, 14), (9, 15), (10, 15), (10, 16))


def need(ok, why):
    if not ok:
        raise ValueError(why)


def bad_token(_):
    raise ValueError('non-integer number')


def object_pairs(kv):
    out = dict(kv)
    need(len(kv) == len(out), 'duplicate key')
    return out


def integer_tree(xs):
    if type(xs) is list:
        for member in xs:
            integer_tree(member)
    else:
        need(type(xs) is int, 'expected integers')


def trim(poly):
    result = list(poly)
    while result and not result[-1]:
        result.pop()
    return result


def plus(*polys):
    return trim(sum(row[i] for row in polys if i < len(row))
                for i in range(max(map(len, polys), default=0)))


def times(poly, multiplier, offset=0):
    return trim([0]*offset + [multiplier*x for x in poly])


def multiply(a, b):
    return plus(*(times(a, c, i) for i, c in enumerate(b)))


def derivative(a):
    return [i*a[i] for i in range(1, len(a))]


def value(a, x):
    return sum(c*x**i for i, c in enumerate(a))


@cache
def positive(a):
    """Certify positivity on [TMIN,TMAX] via direct or homogeneous comparison."""
    if sum(c*(TMIN if c > 0 else TMAX)**i for i, c in enumerate(a)) > 0:
        return True
    # Each coefficient of (1+u)^n a((TMIN+u*TMAX)/(1+u)) is strictly
    # positive, including that at u^n which equals a(TMAX).
    n = len(a)-1
    if n < 0:
        return False
    for k in range(n+1):
        coef = sum(c*comb(i, j)*comb(n-i, k-j)*TMIN**(i-j)*TMAX**j
                   for i, c in enumerate(a)
                   for j in range(max(0, k-n+i), min(k, i)+1))
        if coef <= 0:
            return False
    return True


def cheapest(candidates):
    pick = min(candidates, key=lambda p: value(p, TMIN))
    for candidate in candidates:
        need(candidate == pick or positive(tuple(plus(candidate, times(pick, -1)))),
             'uncertified DP comparison')
    return pick


def zero_forms(x, y, z):
    return [j for j, form in enumerate(FORMS)
            if sum(a*b for a, b in zip(form, (x, y, z))) == 0]


def phase(binary, length, weights):
    """Return min sum t^i * w_j(t) over vanishing forms in this block."""
    prefix = {(0, 0): []}
    for i in range(length):
        choices = {}
        for (y, z), cost in prefix.items():
            for x in ((0, 2) if i < binary else range(4)):
                gain = plus(*(weights[j] for j in zero_forms(x, y, z)))
                trial = plus(cost, times(gain, 1, i))
                choices.setdefault((x, y), []).append(trial)
        prefix = {k: cheapest(v) for k, v in choices.items()}
    return cheapest(prefix.values())


def initial_interval():
    c = Rat(8127, 10000)
    # Pair saving, exclusion of additive equalities, triple bootstrap.
    binary = (0, 2)
    for x, y in product(binary, repeat=2):
        need(x*y*(x-y) == 0, 'pair collision')
        need((x+y) not in binary or x*y == 0, 'summand collision')
    need(c > Rat(3, 4) and 5 < 2*c*(2+HIGH), 'pair bound')

    def saving(x, y, z):
        labels = (0, x, y, z)
        equal = sum(labels[i] == labels[j] for i in range(4) for j in range(i))
        return 2*equal + sum(j >= 3 for j in zero_forms(x, y, z))

    for sets, minimum in [([binary]*3, 6), ([range(4)]*3, 1),
                          ([range(4), binary, binary], 2)]:
        need(min(saving(*t) for t in product(*sets)) >= minimum, 'triple saving')
    need(4*c*(1+HIGH) < Rat(34, 3), 'triple monotonicity')
    need(2*c*LOW**2+(4*c-Rat(34, 3))*LOW+9*c-Rat(1, 2) > 0, 'ratio floor')
    # At (n_{m-1},n_m] binary duration is 9 or 10, the next duration
    # is 5 or 6. The last two checks also bound the total duration.
    need(HIGH**9 < 2 < LOW**10 and HIGH**5 < Rat(3, 2) < LOW**6 and
         HIGH**14 < 3 < LOW**16, 'phase order')


def verify(path):
    contents = json.loads(Path(path).read_bytes(), parse_float=bad_token,
                          parse_constant=bad_token, object_pairs_hook=object_pairs)
    need(type(contents) is dict and set(contents) == {
        'weights', 'phases', 'H', 'G', 'F', 'num', 'den', 'bound', 'bracket'}, 'schema')
    for entry in contents.values():
        need(type(entry) is list, 'field type')
        integer_tree(entry)
    initial_interval()

    # In t=1/q all weights and phase minima are normalized by q^5.
    v = [[3, 6, 6, 6, 3, 4], [3, 7, 3, 3, 4], [2, 4, -2, 4],
         [2, 2, 0, 2], [0, 2, -2, 2], [2, 2, 0, 2]]
    need(contents['weights'] == [trim([0]*(6-len(p))+p[::-1]) for p in v], 'weights')
    need(all(positive(tuple(p)) for p in v), 'weight sign')
    costs = [phase(b, m, v) for b, m in RUNS]
    need(contents['phases'] == [[b, m, trim([0]*(m+5-len(p))+p[::-1])]
                                for (b, m), p in zip(RUNS, costs)], 'phase minima')
    for key in ['F', 'G', 'H']:
        need(contents[key] == trim(contents[key]), 'untrimmed affine polynomial')
    for (b, m), p in zip(RUNS, costs):
        # Identity in q after multiplication by q^m.
        lhs = multiply([0]*(m+6-len(p))+p[::-1], [-1, 1])
        rhs = plus(times(contents['H'], 1, m), times(contents['G'], 1, m-b-1),
                   contents['F'])
        need(lhs == rhs, 'affine identity')

    # Also derive the rate without using H,G,F. Group the exceptional
    # 14- and 16-row strips at consecutive heights. Their coefficients
    # differ by t, so the positive parts combine into a signed difference.
    a, b, c, d = costs
    jump = plus(b, times(a, -1))
    need(plus(c, times(jump, 1, 1)) == d, 'strip cancellation')
    # 6*t^14 times [ b*(1/(2*t^9)-t) + c*(1-1/(2*t^9))
    #               + (d-c)*(1-1/(3*t^15)) ].
    saving = plus(times(b, 3, 5), times(c, -3, 5), times(b, -6, 15),
                  times(d, 6, 14), times(jump, -2))
    num = plus(times(plus(*v), 6, 14), times(saving, -1))
    den = plus(times(v[0], 6, 13), times(v[1], 6, 14), times(plus(*v[2:]), 6, 15))
    need(len(num) == 22 and len(den) <= 22 and not any(num[:14]) and
         not any(den[:13]), 'degree')
    need(contents['num'] == num[14:][::-1] and
         contents['den'] == [0]*(22-len(den))+den[13:][::-1], 'rate polynomial')
    # Work with common factor t^13 removed. The ratio decreases in t.
    num, den = num[13:], den[13:]
    sign = plus(multiply(num, derivative(den)), times(multiply(derivative(num), den), -1))
    need(positive(tuple(den)) and positive(tuple(sign)), 'rate monotonicity')

    need(contents['bound'] == [81272134509199892, 10**17], 'stated upper bound')
    bound = Rat(*contents['bound'])
    need(contents['bracket'] == [10760850752812496849, 10760850752812496850, 10**19],
         'stated bracket')
    x, y, scale = contents['bracket']
    left, right = Rat(x, scale), Rat(y, scale)
    need(LOW < left < right < HIGH, 'bracket range')
    for q, orient in [(left, -1), (right, 1)]:
        pair = Rat(5, 2)/(2+q)
        need(Rat(8127, 10000) < pair < bound < Rat(81272439812448, 10**14),
             'record comparison')
        need(orient*(value(num, 1/q)-pair*value(den, 1/q)) > 0, 'crossing')


if __name__ == '__main__':
    try:
        verify(sys.argv[1])
    except (ArithmeticError, OSError, ValueError, TypeError, IndexError, RecursionError) as err:
        print('REJECT', err, file=sys.stderr)
        sys.exit(1)
    print('PASS')
