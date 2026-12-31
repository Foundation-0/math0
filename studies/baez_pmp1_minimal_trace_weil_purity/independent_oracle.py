"""Check the same certificates by companion matrices, Descartes and Sturm."""

import argparse
import hashlib
import json
import os
import stat
from fractions import Fraction
from itertools import product
from pathlib import Path

FILES = frozenset((
    "README.md", "MANUSCRIPT.md", "verify_weil_purity_hankel.py",
    "independent_oracle.py", "mutate_weil_purity_hankel.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
))


class GuardReject(Exception):
    pass


def walked_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    components = path.parts
    current = Path(components[0])
    positions = (current,) + tuple(Path(*components[:i]) for i in range(2, len(components) + 1))
    for index, current in enumerate(positions):
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise GuardReject("symbolic link in path")
        is_directory = directory or index < len(positions) - 1
        if not (stat.S_ISDIR(mode) if is_directory else stat.S_ISREG(mode)):
            raise GuardReject("unexpected path type")
    return current.resolve(strict=True)


def guard(raw):
    try:
        walked_path(__file__, False)
        root = walked_path(raw, True)
        for name in sorted(FILES):
            walked_path(Path(raw).joinpath(name), False)
        locations = [os.environ[key] for key in ("TMPDIR", "TEMP", "TMP")
                     if key in os.environ]
        if not locations:
            locations.append("/tmp")
        for raw_temp in locations:
            if not raw_temp:
                raise GuardReject("empty temporary directory")
            location = walked_path(raw_temp, True)
            if location == root or root in location.parents:
                raise GuardReject("temporary directory is inside bundle")
        if {entry.name for entry in root.iterdir()} != FILES:
            raise GuardReject("expected exactly nine bundle files")
        return root, walked_path(locations[0], True)
    except (OSError, RuntimeError, ValueError) as error:
        raise GuardReject("unusable bundle or temporary path") from error


class Disagreement(Exception):
    pass


def demand(condition, message):
    if not condition:
        raise Disagreement(message)


def times_power(value, count):
    answer = 1
    while count:
        if count % 2:
            answer *= value
        count //= 2
        value *= value
    return answer


def strip(poly):
    poly = list(poly)
    while poly and not poly[-1]:
        poly.pop()
    return poly


def add(a, b):
    size = max(len(a), len(b))
    a = a + [0] * (size-len(a))
    b = b + [0] * (size-len(b))
    return [x+y for x, y in zip(a, b)]


def multiply(a, b):
    if not a or not b:
        return []
    return [sum(a[j]*b[k-j] for j in range(max(0, k-len(b)+1), min(k+1, len(a))))
            for k in range(len(a)+len(b)-1)]


def divide(a, b):
    rest = strip(a)
    quotient = [0] * max(0, len(rest)-len(b)+1)
    while len(rest) >= len(b):
        d = len(rest)-len(b)
        value = Fraction(rest[-1], b[-1])
        quotient[d] = value
        for k, coefficient in enumerate(b):
            rest[d+k] -= value*coefficient
        rest = strip(rest)
    return strip(quotient), rest


def derivative(p):
    return [k*p[k] for k in range(1, len(p))]


def gcd(a, b):
    while b:
        _, remainder = divide(a, b)
        a, b = b, remainder
    return [Fraction(x, a[-1]) for x in a]


def square_free(p):
    quotient, rest = divide(p, gcd(p, derivative(p)))
    demand(not rest and quotient, "square-free quotient")
    return quotient


def reflect(p):
    return [value if k % 2 == 0 else -value for k, value in enumerate(p)]


def reduced_polynomial(q, p):
    g = len(p) // 2
    demand(all(p[g-k] == times_power(q, k)*p[g+k] for k in range(1, g+1)),
           "reciprocal coefficient identity")
    total = [p[g]]
    prev, current = [2], [0, 1]
    for k in range(1, g+1):
        total = add(total, [p[g+k]*a for a in current])
        prev, current = current, add([0] + current, [-q*a for a in prev])
    return total


def substitute(q, reduced):
    p = [reduced[-1]]
    for k, coefficient in enumerate(reversed(reduced[:-1]), 1):
        p = multiply(p, [q, 0, 1])
        p[k] += coefficient
    return p


def companion_traces(p, limit):
    n = len(p) - 1
    work = [[int(i == j) for j in range(n)] for i in range(n)]
    traces = [n]
    for _ in range(limit):
        # Multiply on the right by the matrix of Y on 1,Y,...,Y^(n-1).
        work = [line[1:] + [-sum(a*b for a, b in zip(line, p[:-1]))] for line in work]
        traces.append(sum(work[i][i] for i in range(n)))
    return traces


def sign(value):
    return int(value > 0) - int(value < 0)


def changes(signs):
    signs = [value for value in signs if value]
    return sum(x*y < 0 for x, y in zip(signs, signs[1:]))


def determinant(matrix):
    rows = [[Fraction(value) for value in line] for line in matrix]
    value = 1
    for j in range(len(rows)):
        i = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if i is None:
            return 0
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            value = -value
        pivot = rows[j][j]
        value *= pivot
        for i in range(j+1, len(rows)):
            factor = Fraction(rows[i][j], pivot)
            for k in range(j+1, len(rows)):
                rows[i][k] -= factor*rows[j][k]
    return value


def characteristic(h):
    n = len(h)
    coefficients = [0]
    for argument in range(n+1):
        value = determinant([[argument*int(i == j)-h[i][j] for j in range(n)] for i in range(n)])
        term = [value]
        for other in range(n+1):
            if other != argument:
                term = multiply(term, [Fraction(-other, argument-other), Fraction(1, argument-other)])
        coefficients = add(coefficients, term)
    demand(coefficients[-1] == 1, "monic characteristic polynomial")
    return coefficients


def spectral_inertia(h):
    c = characteristic(h)
    zeros = next(k for k, value in enumerate(c) if value)
    nonzero = c[zeros:]
    positives = changes(reversed(nonzero))
    negatives = changes(reversed(reflect(nonzero)))
    demand(positives + negatives + zeros == len(h), "real symmetric spectrum")
    return [positives, zeros, negatives]


def sturm(p):
    chain = [p]
    slope = derivative(p)
    if slope:
        chain.append(slope)
    while len(chain) > 1:
        _, residual = divide(chain[-2], chain[-1])
        if not residual:
            break
        chain.append([-value for value in residual])
    return chain


def value_at(p, x):
    result = 0
    for value in reversed(p):
        result = result*x+value
    return result


def radical_sign(p, square, direction):
    a = value_at(p[::2], square)
    b = direction * value_at(p[1::2], square)
    if a*b >= 0:
        return sign(a+b)
    return sign(a) * sign(a*a-square*b*b)


def closed_rational_count(p, left, right):
    chain = sturm(p)
    return (changes(value_at(r, left) for r in chain)
            - changes(value_at(r, right) for r in chain) + int(value_at(p, left) == 0))


def folded(p, bound):
    even = multiply(p, reflect(p))
    demand(not any(even[1::2]), "folded polynomial parity")
    return closed_rational_count(square_free(even[::2]), 0, bound)


def root_counts(reduced, bound):
    distinct = square_free(reduced)
    chain = sturm(distinct)
    at_right = changes(row[-1] for row in chain)
    at_left = changes(reflect(row)[-1] for row in chain)
    real = at_left - at_right
    low = [radical_sign(row, bound, -1) for row in chain]
    high = [radical_sign(row, bound, 1) for row in chain]
    closed = changes(low) - changes(high) + int(low[0] == 0)
    common = gcd(distinct, reflect(distinct))
    twice = folded(common, bound) - int(common[0] == 0)
    demand(closed == folded(distinct, bound) + twice, "folded Sturm count")
    return len(distinct)-1, real, closed, int(low[0] == 0)+int(high[0] == 0)


def classify(name, q, p):
    q = Fraction(q)
    n = len(p)
    g = n // 2
    demand(q > 0 and n == 2*g+1 and g > 0 and p[-1] == 1, "input shape")
    reduced = reduced_polynomial(q, p)
    demand(substitute(q, reduced) == p, "independent substitution")
    s = companion_traces(p, g)[1:]
    u = companion_traces(reduced, 2*g)
    h = [[u[j+k] for k in range(g)] for j in range(g)]
    local = [[4*q*h[j][k] - u[j+k+2] for k in range(g)] for j in range(g)]
    first, second = spectral_inertia(h), spectral_inertia(local)
    distinct, real, closed, endpoints = root_counts(reduced, 4*q)
    pure = first[2] == 0 and second[2] == 0
    demand(first[0]-first[2] == real and first[0]+first[2] == distinct,
           "Hermite signature versus Sturm")
    demand(pure == (distinct == closed), "Descartes versus closed interval")
    complex_pairs = (distinct-real) // 2
    demand(second == [closed-endpoints+complex_pairs, g-distinct+endpoints,
                      real-closed+complex_pairs], "localizing inertia versus Sturm")
    return {"name": name, "q": str(q), "p": list(map(str, p)), "Q": list(map(str, reduced)),
            "s": list(map(str, s)), "u": list(map(str, u)), "inertia": [first, second], "pure": pure}


def has_shared_prefix(a, b, g):
    return (a["q"] == b["q"] and a["pure"] and not b["pure"]
            and all(a["s"][i] == b["s"][i] for i in range(g-1))
            and a["s"][g-1] != b["s"][g-1])


def math_cases():
    specs = [
        ("zero-repeated", 3, [0, 0, 0, 0, 1]),
        ("repeat-interior", 3, multiply(multiply([-1, 1], [-1, 1]), [1, 1])),
        ("square-endpoints", 4, [0, -16, 0, 1]),
        ("nonsquare-endpoints", 3, [0, -12, 0, 1]),
        ("nonsquare-outside", 3, [0, -13, 0, 1]),
        ("repeated-endpoint", 4, multiply([-4, 1], [-4, 1])),
        ("rational-q", Fraction(5, 8), [Fraction(-3, 4), Fraction(1, 2), 1]),
        ("fractional-endpoints", Fraction(1, 16), [Fraction(-1, 4), 0, 1]),
        ("nonreal-repeat", 1, multiply([1, 0, 1], [1, 0, 1])),
        ("complex-squares-positive", 1, [2, -2, 1]),
        ("quartic-escape", 3, [-6, -2, 1]),
    ]
    cases = []
    for name, q, reduced in specs:
        lifted = substitute(q, reduced)
        claim = classify(name, q, lifted)
        demand(claim["Q"] == list(map(str, reduced)), "control Chebyshev reduction")
        g = (len(lifted) - 1) // 2
        demand(recover_curve(q, g, companion_traces(lifted, g)[1:]) == lifted,
               "control trace recovery")
        cases.append(claim)
    demand(spectral_inertia([[0, 2, 3], [2, 0, 4], [3, 4, 0]]) == [1, 0, 2], "off-diagonal pivot")
    demand(spectral_inertia([[0, 0], [0, 0]]) == [0, 2, 0], "two zero eigenvalues")
    try:
        classify("bad-reciprocity", 1, [2, 0, 1])
    except Disagreement:
        pass
    else:
        raise Disagreement("nonpalindromic input")
    for g in range(1, 6):
        if g >= 2:
            sparse = [0] * (2*g+1)
            sparse[0] = sparse[-1] = 1
            pure = classify(f"A{g}-pure", 1, sparse)
            sparse[g] = 3
            bad = classify(f"A{g}-nonreal", 1, sparse)
            demand(has_shared_prefix(pure, bad, g) and bad["inertia"][0][2] > 0
                   and bad["inertia"][0][0] > 0, "nonreal sharpness pair")
            cases.extend((pure, bad))
        product_poly = [1]
        for i in range(g):
            product_poly = multiply([Fraction(i, g)-2, 1], product_poly)
        pure = classify(f"B{g}-pure", 1, substitute(1, product_poly))
        product_poly[0] -= Fraction(times_power(Fraction(1, 3*g), g), 2)
        bad = classify(f"B{g}-escape", 1, substitute(1, product_poly))
        demand(has_shared_prefix(pure, bad, g) and bad["inertia"][0] == [g, 0, 0]
               and bad["inertia"][1] == [g-1, 0, 1], "real escape sharpness pair")
        impostor = dict(bad, s=["999"] + bad["s"][1:]) if g > 1 else dict(bad, q="2")
        demand(not has_shared_prefix(pure, impostor, g), "incorrect sharpness pair")
        cases.extend((pure, bad))
    return cases


def field_remainder(p, mod):
    p = strip([value % 3 for value in p])
    while len(p) >= len(mod):
        offset = len(p) - len(mod)
        scale = p[-1] * mod[-1]
        p = strip(p[:offset] + [(a-scale*b) % 3 for a, b in zip(p[offset:], mod)])
    return p


def field_gcd(a, b):
    while b:
        a, b = b, field_remainder(a, b)
    return a


def places_over_three():
    places = []
    for degree in range(1, 5):
        for tail in product(range(3), repeat=degree):
            candidate = list(tail) + [1]
            if not any(not field_remainder(candidate, divisor)
                       for divisor in places if len(divisor)-1 <= degree//2):
                places.append(candidate)
    demand(len(places) == 32, "closed places")
    return places


def character_at_place(residue, place):
    exponent = (times_power(3, len(place)-1)-1) // 2
    result = [1]
    base = list(residue)
    while exponent:
        if exponent % 2:
            result = field_remainder(multiply(result, base), place)
        base = field_remainder(multiply(base, base), place)
        exponent //= 2
    demand(result in ([], [1], [2]), "quadratic character")
    return 0 if not result else 3-2*result[0]


def recover_curve(q, g, traces):
    # Truncate the product of exp(-s_k T^k/k). Reverse to get P.
    series = [1]
    for k in range(1, g+1):
        factor = [0] * (g+1)
        factor[0] = 1
        for term in range(1, g//k+1):
            factor[k*term] = Fraction(-factor[k*(term-1)]*traces[k-1], k*term)
        series = multiply(series, factor)[:g+1]
    extension = [times_power(q, g-k)*series[k] for k in range(g)]
    return extension + series[::-1]


def arithmetic_cases():
    places = places_over_three()
    candidates = [[0, 2, 0, 1]]
    candidates.extend(list(tail) + [1] for tail in product(range(3), repeat=5))
    candidates.extend(([1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1]))
    output = []
    character_tables = [{} for _ in places]
    polynomials = {}
    for f in candidates:
        slope = strip([value % 3 for value in derivative(f)])
        if len(field_gcd(f, slope)) != 1:
            continue
        sums = [0] * 4
        for place, table in zip(places, character_tables):
            degree = len(place)-1
            residue = tuple(field_remainder(f, place))
            if residue not in table:
                table[residue] = character_at_place(residue, place)
            character = table[residue]
            for k in range(degree, 5, degree):
                sums[k-1] -= degree*times_power(character, k//degree)
        points = [times_power(3, k)+1-trace for k, trace in enumerate(sums, 1)]
        g = (len(f)-2) // 2
        p = recover_curve(3, g, sums)
        demand(all(Fraction(x).denominator == 1 for x in p), "integral Frobenius polynomial")
        demand(companion_traces(p, 4)[1:] == sums, "closed-place held-out counts")
        key = tuple(p)
        if key not in polynomials:
            polynomials[key] = classify("curve", 3, p)
        result = polynomials[key]
        demand(result["pure"], "geometric example")
        output.append({"f": f, "points": points, "result": result})
    demand(len(output) == 165, "smooth curve enumeration")
    return output


def encoded(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=True, sort_keys=True).encode()


def run_stage(root, stage):
    cases = math_cases()
    if stage == "math":
        print("MATH PASS " + hashlib.sha256(encoded(cases)).hexdigest())
        return 0
    computed = encoded({"curves": arithmetic_cases(), "cases": cases, "schema": 1}) + b"\n"
    if root.joinpath("CERTIFICATES.json").read_bytes() != computed:
        print("CERTIFICATE REJECT canonical certificate differs")
        return 21
    print("CERTIFICATE PASS " + hashlib.sha256(computed).hexdigest())
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--stage", choices=("math", "certificate"), default="certificate")
    args = parser.parse_args()
    try:
        root, _ = guard(args.root)
    except GuardReject as error:
        print(f"GUARD REJECT {error}")
        return 22
    try:
        return run_stage(root, args.stage)
    except Disagreement as error:
        print(f"MATH REJECT {error}")
        return 20
    except (OSError, ValueError, TypeError, KeyError, IndexError, RuntimeError) as error:
        print(f"CRASH {args.stage} {type(error).__name__}")
        return 23


if __name__ == "__main__":
    raise SystemExit(main())
