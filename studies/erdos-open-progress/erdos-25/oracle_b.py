"""Finite delayed congruences via CRT inclusion-exclusion, with integer weights."""
import json
import sys
from math import gcd, lcm

# Each tested harmonic denominator and each possible period divides UNIT.
UNIT = lcm(*range(1, 601))
WEIGHT = (0,) + tuple(UNIT // n for n in range(1, 601))


def rational(units):
    factor = gcd(units, UNIT)
    return [units // factor, UNIT // factor]


def noninteger(_token):
    raise ValueError("expected integer JSON numerals")


def parse_request(source):
    batch = json.loads(source, parse_float=noninteger, parse_constant=noninteger)
    if type(batch) is not list:
        raise ValueError("expected an array of instances")
    for instance in batch:
        if type(instance) is not list or len(instance) != 4:
            raise ValueError("expected a four-element instance")
        endpoint, quotient, split, rules = instance
        if type(endpoint) is not int or not 1 <= endpoint <= 600:
            raise ValueError("endpoint out of range")
        if type(quotient) is not int or not 1 <= quotient <= 100:
            raise ValueError("quotient bound out of range")
        if type(rules) is not list or len(rules) > 8:
            raise ValueError("expected at most eight rules")
        if type(split) is not int or not 0 <= split <= len(rules):
            raise ValueError("invalid prefix length")
        previous = 0
        for rule in rules:
            if type(rule) is not list or len(rule) != 2:
                raise ValueError("rule must be an ordered pair")
            q, a = rule
            if type(q) is not int or not previous < q <= 30:
                raise ValueError("invalid or nonincreasing modulus")
            if type(a) is not int:
                raise ValueError("residue must be integral")
            previous = q
    return batch


def progression(r, period, lower, upper):
    """Integer weight on [lower, upper] in one residue class."""
    start = lower + (r - lower) % period
    if start > upper:
        return 0
    if start + period > upper:
        return WEIGHT[start]
    return sum(WEIGHT[start : upper + 1 : period])


def smooth_charge(quotient, split, classes):
    """Measure multiples of q outside each admissible earlier divisor event."""
    sieve = lcm(*range(1, quotient + 1))
    charge = 0
    for j in range(split, len(classes)):
        q = classes[j][0]
        # In n=q*t, the forbidden condition q'|n is (q'/gcd(q,q'))|t.
        terms = {q: 1}
        for earlier, _ in classes[:j]:
            residue = earlier // gcd(earlier, q)
            while (part := gcd(residue, sieve)) > 1:
                residue //= part
            if residue != 1:
                continue
            # Multiply the indicator expansion by (1 - 1_{earlier|n}).
            for step, coefficient in list(terms.items()):
                multiple = lcm(step, earlier)
                terms[multiple] = terms.get(multiple, 0) - coefficient
        charge += sum(c * (UNIT // d) for d, c in terms.items())
    return rational(charge)


def evaluate(endpoint, quotient, split, rules):
    classes = [(q, a % q) for q, a in rules]
    density = prefix = delayed = fresh = bounded = 0
    compatible = True

    def descend(pos, r, period, sign, end):
        nonlocal density, prefix, delayed, fresh, bounded, compatible
        for j in range(pos, len(classes)):
            q, a = classes[j]
            # Solve r + period*t = a (mod q).
            g = gcd(period, q)
            if (a - r) % g:
                # An inconsistent subset witnesses a noncoherent system.
                compatible = False
                continue
            factor = q // g
            t = ((a - r) // g * pow(period // g, -1, factor)) % factor
            residue = r + period * t
            step = period * factor
            size = sign * (UNIT // step)
            density += size

            # q is the last and hence largest activation in this subset.
            mass = sign * progression(residue, step, q, endpoint)
            delayed += mass
            limit = end
            if j < split:
                prefix += size
            else:
                # Terms meeting the suffix expand
                # (1 - prefix union) * (suffix union).
                # Only suffix classes receive the upper cutoff.
                fresh += mass
                limit = min(end, (quotient + 1) * q - 1)
                bounded += (mass if limit == endpoint else
                            sign * progression(residue, step, q, limit))
            descend(j + 1, residue, step, -sign, limit)

    descend(0, 0, 1, 1, endpoint)
    cost = sum(WEIGHT[q] for q, _ in classes if q <= endpoint)
    result = [density, prefix, delayed, fresh, bounded, cost]
    correction = smooth_charge(quotient, split, classes) if compatible else None
    return [rational(n) for n in result] + [compatible, correction]


def selftest():
    malformed = [
        "", "null", "{}", "[true]", "[{}]", "[[]]", "[[1,2,0]]",
        "[[1,2,0,[],1]]", "[[0,1,0,[]]]", "[[601,1,0,[]]]",
        "[[true,1,0,[]]]", '[[1,"1",0,[]]]', "[[1,0,0,[]]]",
        "[[1,101,0,[]]]", "[[1,false,0,[]]]", "[[1,1,-1,[]]]",
        "[[1,1,1,[]]]", "[[1,1,false,[]]]", "[[1,1,0,null]]",
        "[[1,1,0,{}]]", "[[1,1,0,[1]]]", "[[1,1,0,[[]]]]",
        "[[1,1,0,[[1]]]]", "[[1,1,0,[[1,0,0]]]]", "[[1,1,0,[[0,0]]]]",
        "[[1,1,0,[[-1,0]]]]", "[[1,1,0,[[31,0]]]]",
        "[[1,1,0,[[true,0]]]]", "[[1,1,0,[[1,null]]]]",
        "[[1,1,0,[[1,true]]]]", '[[1,1,0,[[1,"0"]]]]',
        "[[1,1,0,[[1,NaN]]]]", "[[1,1,0,[[1,Infinity]]]]",
        "[[1,1,0,[[1,1e0]]]]", "[[1,1,0,[[2,0],[2,1]]]]",
        "[[1,1,0,[[3,0],[2,1]]]]", "[[1,1,0,[]],[1,1,2,[[5,4]]]]",
        "[[1,1,0,[[1,0],[2,0],[3,0],[4,0],[5,0],[6,0],[7,0],[8,0],[9,0]]]]",
    ]
    for index, source in enumerate(malformed):
        try:
            parse_request(source)
        except ValueError:
            continue
        raise RuntimeError(f"accepted malformed input {index}")
    z, one = [0, 1], [1, 1]
    examples = [
        ([1, 1, 0, []], [z, z, z, z, z, z, True, z]),
        ([1, 100, 1, [[30, -90]]], [[1, 30], [1, 30], z, z, z, z, True, z]),
        ([6, 1, 1, [[2, 0], [3, -2]]],
         [[2, 3], [1, 2], [11, 12], z, z, [5, 6], True, [1, 3]]),
        ([9, 1, 1, [[2, 0], [4, -1]]],
         [[3, 4], [1, 2], [199, 168], [1, 7], [1, 7], [3, 4], False, None]),
        ([8, 1, 0, [[1, 0], [3, 2]]],
         [one, z, [761, 280], [761, 280], [6, 5], [4, 3], True, one]),
        ([5, 1, 0, [[3, -1], [4, 1]]],
         [[1, 2], z, [1, 5], [1, 5], [1, 5], [7, 12], True, [7, 12]]),
        ([1, 2, 1, [[6, 0], [10, 0], [15, 0]]],
         [[4, 15], [1, 6], z, z, z, z, True, [2, 15]]),
        ([1, 2, 1, [[8, 1], [9, 1]]],
         [[2, 9], [1, 8], z, z, z, z, True, [7, 72]]),
    ]
    for arguments, expected in examples:
        if evaluate(*arguments) != expected:
            raise RuntimeError(f"incorrect result for {arguments}")
    print(json.dumps({"negative_controls": len(malformed), "examples": len(examples)}))


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if sys.argv[1:] == ["--selftest"]:
        selftest()
        return 0
    if len(sys.argv) != 1:
        return 2
    try:
        batch = parse_request(sys.stdin.read())
    except (ValueError, RecursionError) as problem:
        print(problem, file=sys.stderr)
        return 2
    print(json.dumps([evaluate(*item) for item in batch], separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
