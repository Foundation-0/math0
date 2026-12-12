"""Independent exact checks for the four certificate tables."""

import json
from fractions import Fraction
from itertools import accumulate, product
from math import gcd, isqrt, lcm, prod
from operator import add, neg
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"
LIMIT = 1024
POLYS = 120
PERIODS = 48
INVERSES = 128


class Rejected(ValueError):
    """A specific certificate condition failed."""


def require(test, label):
    if not test:
        raise Rejected(label)


def read_rows(table, size):
    """Enforce canonical bytes, including unique keys and strict integer leaves."""
    path = DATA / (table + ".jsonl")
    lines = path.read_bytes().splitlines(keepends=True)
    require(len(lines) == size, table + " row count")
    rows = []
    for index, line in enumerate(lines, 1):
        row = json.loads(line)
        require(type(row) is dict, table + " object")
        encoded = json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n"
        require(encoded.encode("ascii") == line, f"{table} encoding at {index}")
        for value in row.values():
            leaves = value if type(value) is list else [value]
            require(all(type(i) is int for i in leaves), f"{table} type at {index}")
        rows.append(row)
    return rows


def check_row(label, actual, expected):
    if actual != expected:
        raise Rejected(label)


def certify_rows(table, expected):
    """Flip the low bit of every stored integer in turn, below the hash layer."""
    rows = read_rows(table, len(expected))
    faults = 0
    for i, (row, reference) in enumerate(zip(rows, expected), 1):
        label = f"{table} row {i}"
        check_row(label, row, reference)
        for field, value in row.items():
            obj, keys = (value, range(len(value))) if type(value) is list else (row, [field])
            for key in keys:
                obj[key] ^= 1
                try:
                    check_row(label, row, reference)
                except Rejected:
                    faults += 1
                else:
                    raise RuntimeError(f"accepted mutation in {label} field {field}")
                finally:
                    obj[key] ^= 1
    print(f"{table} rows={len(rows)} mutations_rejected={faults}")
    return faults


def divisor_pairs(limit):
    pairs = [[] for _ in range(limit + 1)]
    for a in range(1, limit + 1):
        for b in range(1, limit // a + 1):
            pairs[a * b].append((a, b))
    return pairs


PAIRS = divisor_pairs(LIMIT)


def convolution(f, g):
    """Sequences are 1-based with a zero sentinel."""
    require(len(f) == len(g) and 1 < len(f) <= len(PAIRS), "convolution domain")
    return [sum(f[a] * g[b] for a, b in pairs) for pairs in PAIRS[:len(f)]]


def inverse(f, *, rational=False):
    """Invert by the finite geometric series in epsilon - f/f(1)."""
    require(1 < len(f) <= len(PAIRS) and f[0] == 0, "inverse domain")
    if rational:
        require(all(type(v) in (int, Fraction) for v in f), "inexact input")
        require(f[1] != 0, "nonunit in Q")
        scale = Fraction(1, 1) / f[1]
    else:
        require(all(type(v) is int for v in f), "nonintegral input")
        require(abs(f[1]) == 1, "nonunit in Z")
        scale = f[1]
    h = [-scale * v for v in f]
    h[1] += 1
    term = [0, scale] + [0] * (len(f) - 2)
    result = term.copy()
    # h^k vanishes below 2^k. The first omitted term vanishes everywhere.
    for _ in range((len(f) - 1).bit_length() - 1):
        term = convolution(term, h)
        result = list(map(add, result, term))
    return result


def arithmetic():
    indices = range(1, LIMIT + 1)
    names = ("epsilon one mu id id2 phi tau sigma sigma2 liouville mangoldt "
             "omega big_omega mertens mu_floor phi_floor tau_sum").split()
    f = {name: [0] * (LIMIT + 1) for name in names}
    f["epsilon"][1] = 1
    f["mu"][1] = 1
    for n in indices:
        f["one"][n] = 1
        f["id"][n] = n
        f["id2"][n] = n * n
        f["mangoldt"][n] = 1
        f["phi"][n] = sum(gcd(j, n) == 1 for j in range(1, n + 1))
        ds = [a for a, _ in PAIRS[n]]
        f["tau"][n] = len(ds)
        f["sigma"][n] = sum(ds)
        f["sigma2"][n] = sum(d*d for d in ds)
        if n > 1:
            f["mu"][n] = -sum(f["mu"][d] for d in ds[:-1])

    for p in indices:
        if f["tau"][p] != 2:
            continue
        power = p
        while power <= LIMIT:
            f["mangoldt"][power] = p
            for n in range(power, LIMIT + 1, power):
                f["big_omega"][n] += 1
                if power == p:
                    f["omega"][n] += 1
            power *= p
    for n in indices:
        f["liouville"][n] = (-1) ** f["big_omega"][n]
        require(prod(f["mangoldt"][d] for d, _ in PAIRS[n]) == n, "exp Lambda")

    f["mertens"] = list(accumulate(f["mu"]))
    f["tau_sum"] = list(accumulate(f["tau"]))
    phi_prefix = list(accumulate(f["phi"]))
    for n in indices:
        # Reverse the order of the lattice sum over k*j <= n.
        f["mu_floor"][n] = sum(f["mertens"][n // j] for j in range(1, n+1))
        f["phi_floor"][n] = sum(phi_prefix[n // j] for j in range(1, n+1))
        root = isqrt(n)
        rectangle = sum(n // k for k in range(1, root + 1))
        require(f["mu_floor"][n] == 1, f"Mobius floor sum {n}")
        require(f["phi_floor"][n] == n*(n+1)//2, f"totient floor sum {n}")
        require(f["tau_sum"][n] == 2*rectangle - root*root, f"hyperbola {n}")
    rows = [dict(n=n, **{key: col[n] for key, col in f.items()}) for n in indices]
    return f, certify_rows("arithmetic", rows)


def rational_inverses():
    indices = range(1, INVERSES + 1)
    rows = [{"n": n} for n in indices]
    unit = [0, 1] + [0] * (INVERSES - 1)
    for name, shift in (("unit", 0), ("negative", -2), ("double", 1),
                        ("minus_three", -4), ("rational", None)):
        f = [0] + [Fraction(n, 2) if shift is None else n + shift for n in indices]
        g = inverse(f, rational=True)
        require(convolution(f, g) == convolution(g, f) == unit, name + " inverse")
        if abs(f[1]) == 1:
            require(inverse(f) == g, name + " integral inverse")
        elif shift is not None:
            reject_inverse(f, rational=False)
            require(g[1].denominator == abs(f[1]), name + " first denominator")
            for n in indices:
                bound = abs(f[1]) ** n.bit_length()
                require(bound % g[n].denominator == 0, name + " denominator bound")
            require(g[128].denominator == abs(f[1])**8, name + " sharp bound")
        for row, value in zip(rows, g[1:]):
            row[name] = [value.numerator, value.denominator]
    return certify_rows("inverses", rows)


def reject_inverse(f, rational):
    try:
        inverse(f, rational=rational)
    except Rejected as error:
        if str(error) != ("nonunit in Q" if rational else "nonunit in Z"):
            raise
        return
    raise RuntimeError("accepted a nonunit")


def small_rings():
    """Exhaust all inputs over a small alphabet, including zero and negative units."""
    cases = faults = 0
    for size in range(1, 6):
        unit = [0, 1] + [0] * (size - 1)
        for values in product(range(-2, 3), repeat=size):
            f = [0, *values]
            for rational in (False, True):
                cases += 1
                is_unit = (f[1] != 0) if rational else (abs(f[1]) == 1)
                if not is_unit:
                    reject_inverse(f, rational)
                    continue
                g = inverse(f, rational=rational)
                require(convolution(f, g) == convolution(g, f) == unit, "small inverse")
                if not rational:
                    require(all(type(v) is int for v in g), "integer closure")
                # Perturb the last coefficient. Only the final entry can change.
                g[size] += 1
                residual = list(map(add, convolution(f, g), map(neg, unit)))
                require(residual == [0] * size + [f[1]], "undetected inverse fault")
                faults += 1
    print(f"small rings cases={cases} inverse_faults_detected={faults}")
    return faults


def ring(f):
    normalized = "epsilon one mu id id2 phi tau sigma sigma2 liouville".split()
    # The exponentiated Mangoldt function is a unit but fails multiplicativity.
    names = normalized + ["mangoldt", "omega"]
    coprime = [(a, b) for pairs in PAIRS for a, b in pairs if gcd(a, b) == 1]

    def multiplicative(x):
        return x[1] == 1 and all(x[a*b] == x[a] * x[b] for a, b in coprime)

    def plus(x, y):
        return list(map(add, x, y))

    zero = [0] * (LIMIT + 1)
    unit = f["epsilon"]
    products = {(a, b): convolution(f[a], f[b]) for a, b in product(names, repeat=2)}
    sums = {(a, b): plus(f[a], f[b]) for a, b in product(names, repeat=2)}
    for a in names:
        x = f[a]
        require(plus(x, zero) == plus(zero, x) == x, "additive identity")
        require(plus(x, map(neg, x)) == zero, "additive inverse")
        require(products[a, "epsilon"] == x, "multiplicative identity")
        require(convolution(x, zero) == zero, "zero absorption")
        require(convolution(products[a, "one"], f["mu"]) == x, "Mobius inversion")
        if x[1]:
            y = inverse(x)
            require(convolution(x, y) == convolution(y, x) == unit, a + " inverse")
            if a in normalized:
                require(multiplicative(x) and multiplicative(y), a + " subgroup")
    for a, b in product(names, repeat=2):
        require(sums[a, b] == sums[b, a], "addition commutativity")
        require(products[a, b] == products[b, a], "convolution commutativity")
        if a in normalized and b in normalized:
            require(multiplicative(products[a, b]), a + " * " + b + " closure")
        for c in names:
            require(plus(sums[a, b], f[c]) == plus(f[a], sums[b, c]), "sum associativity")
            require(convolution(products[a, b], f[c]) == convolution(f[a], products[b, c]),
                    "convolution associativity")
            rhs = plus(products[a, b], products[a, c])
            require(convolution(f[a], sums[b, c]) == rhs, "left distributivity")
            require(convolution(sums[b, c], f[a]) == rhs, "right distributivity")

    for a, b, result in (("mu", "one", "epsilon"), ("mu", "id", "phi"),
                         ("phi", "one", "id"), ("id", "one", "sigma"),
                         ("id2", "one", "sigma2"), ("one", "one", "tau")):
        require(products[a, b] == f[result], a + " * " + b)
    squares = [0] + [int(isqrt(n)**2 == n) for n in range(1, LIMIT + 1)]
    require(products["liouville", "one"] == squares, "Liouville square indicator")
    require(not multiplicative(f["mangoldt"]), "exp Lambda obstruction")
    print(f"ring N={LIMIT} pairs={len(products)} triples={len(names)**3} "
          f"subgroup_pairs={len(normalized)**2} coprime_pairs={len(coprime)} residual=0")


def obstructions(f):
    delta = [0] * LIMIT + [1]
    zero = [0] * (LIMIT + 1)
    for x in (f["omega"], f["big_omega"], [0] + list(range(LIMIT))):
        require(x[1] == 0 and any(x), "zero at one")
        reject_inverse(x, rational=True)
        reject_inverse(x, rational=False)
        require(convolution(x, delta) == zero, "truncated zero divisor")
        require(convolution(x, f["sigma"])[1] == 0, "constant term obstruction")
    for key in ("omega", "big_omega"):
        x = f[key]
        require(all(x[a*b] == x[a] + x[b] for pairs in PAIRS for a, b in pairs
                    if gcd(a, b) == 1), key + " additivity")
        y = convolution(x, f["one"])
        require(x[6] == 2 and y[6] == 4 and x[2]*x[3] == y[2]*y[3] == 1,
                key + " coprime failure")
    for p in range(2, isqrt(LIMIT) + 1):
        if f["tau"][p] == 2:
            require(f["tau"][p*p] == 3 and f["tau"][p]**2 == 4, "complete failure")

    m = f["mertens"]
    require(m[3] == -1 and max(m[2:94]) == 0 and m[94] == 1, "Mertens signs")
    require(all(m[n]**2 < n for n in range(2, LIMIT + 1)), "finite Mertens bound")
    print(f"M(3)={m[3]} M(94)={m[94]} M({LIMIT})={m[LIMIT]} obstructions=PASS")


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def binomial(n):
    return [-1] + [0] * (n - 1) + [1]


def cyclotomic(f):
    polys = {}
    for n in range(1, POLYS + 1):
        known = [1]
        for d, _ in PAIRS[n][:-1]:
            known = multiply(known, polys[d])
        # Solve for coefficients from the constant term up, then check
        # the entire product, including degrees outside the solved range.
        require(abs(known[0]) == 1, "constant coefficient")
        target = binomial(n)
        coeffs = []
        for k in range(n + 2 - len(known)):
            tail = sum(known[j] * coeffs[k-j] for j in range(1, min(k+1, len(known))))
            coeffs.append((target[k] - tail) * known[0])
        require(multiply(known, coeffs) == target, f"factorisation at {n}")
        polys[n] = coeffs

        lhs, rhs = coeffs, [1]
        for d, quotient in PAIRS[n]:
            if f["mu"][quotient] == 1:
                rhs = multiply(rhs, binomial(d))
            elif f["mu"][quotient] == -1:
                lhs = multiply(lhs, binomial(d))
        require(lhs == rhs, f"Mobius product at {n}")
        require(len(coeffs) == f["phi"][n] + 1 and coeffs[-1] == 1, "monic degree")
        require(n == 1 or coeffs == coeffs[::-1], "reciprocity")
        at_one = 0 if n == 1 else f["mangoldt"][n]
        require(sum(coeffs) == at_one, f"value at 1 for {n}")
        height = max(map(abs, coeffs))
        if n < 105:
            require(height == 1, "early non-flat coefficient")
        if n == 105:
            require(height == 2 and coeffs[7] == coeffs[41] == -2, "Phi_105")
    rows = [{"n": n, "coeffs": poly} for n, poly in polys.items()]
    return polys, certify_rows("cyclotomic", rows)


def power_sums(poly, count):
    """Newton sums of the roots of a monic polynomial, in increasing order."""
    degree = len(poly) - 1
    sums = [degree]
    for k in range(1, count + 1):
        tail = sum(poly[-1-j] * sums[k-j] for j in range(1, min(degree+1, k)))
        sums.append(-tail - (k * poly[-1-k] if k <= degree else 0))
    return sums[1:]


def ramanujan(f, polys):
    periods = {}
    for q in range(1, PERIODS + 1):
        values = power_sums(polys[q], q)
        for n, c in enumerate(values, 1):
            formula = sum(d * f["mu"][q // d] for d, _ in PAIRS[gcd(q, n)])
            require(c == formula, f"Ramanujan sum q={q} n={n}")
        periods[q] = values

    def dot(q, r, end):
        return sum(periods[q][i % q] * periods[r][i % r] for i in range(end))

    for q, r in product(periods, repeat=2):
        target = q * f["phi"][q] if q == r else 0
        require(dot(q, r, lcm(q, r)) == target, f"Gram entry {q},{r}")
    require(dot(3, 4, 3) == 2, "short-period counterexample")
    rows = [{"q": q, "values": values} for q, values in periods.items()]
    print(f"Ramanujan ordered_pairs={len(periods)**2} residual=0")
    return certify_rows("ramanujan", rows)


def main():
    f, faults = arithmetic()
    faults += rational_inverses()
    faults += small_rings()
    polys, more = cyclotomic(f)
    faults += more + ramanujan(f, polys)
    obstructions(f)
    ring(f)
    print(f"PASS exact residual=0 mutations_rejected={faults}")


if __name__ == "__main__":
    main()
