"""Check the threshold records by interpolation and exact rounding arithmetic."""

from copy import deepcopy
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


def polynomial(coefficients, x, degree):
    require(len(coefficients) == degree + 1, "wrong polynomial size")
    result = 0
    for c in reversed(coefficients):
        result = result * x + c
    return result


def mass(counts, p):
    require(len(counts) == 4, "wrong bond-count vector")
    a, b, c, d = counts
    q = 1 - p
    return a*q**3 + b*p*q*q + c*p*p*q + d*p**3


# Four distinct points determine each polynomial of degree at most three.
POINTS = tuple(Fraction(i, 3) for i in range(4))


def terminals(laws, identity):
    keys = {"a|b|c", "abc", "ab|c", "ac|b", "a|bc"}
    delta, star = laws["triangle"], laws["star"]
    gap = laws["triangle_minus_star_at_complement"]
    require(set(delta) == set(star) == set(gap) == keys, "terminal labels")
    for p in POINTS:
        q = 1 - p
        # Two or more triangle bonds suffice for full connectivity.
        # A particular isolated pair needs one bond or two spokes.
        many, none = p*p*(1+2*q), q**3
        for key in keys:
            a, b = {"abc": (many, none), "a|b|c": (none, many)}.get(key, (p*q*q, p*q*q))
            require(mass(delta[key], p) == a and mass(star[key], q) == b, "partition law")
            require(polynomial(gap[key], p, 3) == a-b, "partition difference")
        residual = none - many
        require(polynomial(identity["minus_reflected"], q, 3) == -residual, "reflection")
        s = p/2
        require(polynomial(identity["triangle_at_twice_sine"], s, 3)
                == residual == 1 - 2*(3*s - 4*s**3), "triple angle")
    require(identity["root_sum"] == 1, "missing root complement")


def root(row, offset):
    """Check C or H with derivatives 3(x-1)(x+1) or 3x(x-2).

    Both are strictly decreasing on (0,1). With a = 0 or 1, the two
    Sturm divisions have quotients (x-a)/3 and 3x/2+3/4-3a.
    """
    chain = [[Fraction(v) for v in part] for part in row["sturm"]]
    f, derivative, linear, constant = chain
    require(f == row["polynomial"], "Sturm initial term")
    for x in POINTS:
        value = polynomial(f, x, 3)
        slope = polynomial(derivative, x, 2)
        r = polynomial(linear, x, 1)
        c = polynomial(constant, x, 0)
        require(value == x**3 - 3*x**(1+offset) + 1, "critical cubic")
        require(slope == 3*((x-offset)**2-1), "cubic derivative")
        require(value + r == (x-offset)*slope/3, "first division")
        require(slope + c == (3*x/2 + Fraction(3, 4) - 3*offset)*r, "second division")
    require(c > 0, "nonpositive last Sturm term")
    left, right = map(Fraction, row["bracket"])
    require(0 < left < right < 1 and (right-left)*10**15 < 1, "root interval")
    require(polynomial(f, left, 3) > 0 > polynomial(f, right, 3), "root signs")
    # The chain ends with 2x-1 and 9/4. With the derivative negative
    # inside, a positive leading term gives two variations, a negative
    # one gives one. At the endpoints, dropping any zero gives the same.
    require(row["variations_0_lo_hi_1"] == [2, 2, 1, 1], "variation counts")
    return left, right


def branch(row, d):
    require(row["z"] == d+1 and Fraction(row["pc"])*d == 1, "critical mean")
    # Both bivariate identities have degree <= d separately in p and q.
    grid = [Fraction(i, d) for i in range(d+1)]
    for p in grid:
        for q in grid:
            x = p*(1-q)
            f = (1-p+p*q)**d
            require(polynomial(row["one_minus_x_power_d"], x, d) == f, "offspring law")
            g = polynomial(row["geometric_at_one_minus_x"], x, d-1)
            require((1-q)*(1-p*g) == f-q, "fixed-point factorisation")


def extinction(row):
    require(row["z"] == 4 and Fraction(row["p"]) == Fraction(1, 2), "extinction example")
    for x in POINTS:
        factor = polynomial(row["quadratic"], x, 2)
        require((x-1)*factor == (1+x)**3 - 8*x, "wrong extinction polynomial")
        require(factor == (x+2)**2 - 5, "wrong completed square")
    # 4 < 5 < 9, so the positive square root is irrational and lies in (2,3).
    require(row["discriminant"] == 4*5 and row["q"] == "sqrt(5)-2", "wrong root")


def round32(x):
    """Round a nonnegative probability to nearest, ties to even, in rationals."""
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if Fraction(2)**e > x:
        e -= 1
    step = Fraction(2)**max(-149, e-23)
    return step * round(x/step)


def precision(row, p, n):
    require(Fraction(row["p"]) == p and row["length"] == n, "precision inputs")
    base = round32(1-round32(1-p))
    y = Fraction(1)
    for _ in range(n):
        y = round32(y*base)
    require(Fraction(row["rounded_base"]) == base, "rounded input")
    require(Fraction(row["rounded_power"]) == y != p**n == Fraction(row["exact"]),
            "precision witness")


def _review(rows):
    expected = ["star_triangle", "cubic_identities", "triangular_bond", "hexagonal_bond"]
    expected += ["regular_tree"]*5 + ["irrational_extinction", "line", "parity"]
    require([row["kind"] for row in rows] == expected + ["binary32"]*2 + ["bond_surfaces"],
            "record order")
    terminals(rows[0], rows[1])
    lo, hi = root(rows[2], 0)
    require(root(rows[3], 1) == (1-hi, 1-lo), "unpaired brackets")
    for d, row in enumerate(rows[4:9], 1):
        branch(row, d)
    extinction(rows[9])
    line, parity = rows[10:12]
    p, eps, n = Fraction(line["p"]), Fraction(line["epsilon"]), line["length"]
    require(line["pc"] == 1 and 0 < p < 1 and eps > 0 and n > 0, "line inputs")
    require(1+(n-1)*(1/p-1) <= 1/eps < 1+n*(1/p-1), "Bernoulli bound")
    require(Fraction(line["crossing"]) == p**n < eps, "line probability")
    require(parity["even"] == [1, 0, 1] and parity["odd"] == [0, 2, 0]
            and parity["intersection"] == [0, 0, 0], "two-edge parity")
    precision(rows[12], Fraction(99999999, 100000000), 100)
    precision(rows[13], Fraction(1, 2), 150)
    surfaces = rows[14]
    require(surfaces["square"] == [-1, 2] and Fraction(surfaces["square_pc"])*2 == 1,
            "square bond surface")
    for i, name in enumerate(("triangle", "hexagon"), 2):
        require(surfaces[name] == [-a for a in rows[i]["polynomial"]], "critical locus")


def leaves(node, path=()):
    if isinstance(node, (dict, list)):
        for key, child in (node.items() if isinstance(node, dict) else enumerate(node)):
            yield from leaves(child, path + (key,))
    else:
        yield path, node


def review(rows):
    """Raise ValueError on malformed or inconsistent threshold data."""
    try:
        require(all(type(v) in (str, int) for _, v in leaves(rows)), "nonexact data")
        _review(rows)
    except (TypeError, KeyError, IndexError, ArithmeticError) as exc:
        raise ValueError("malformed threshold data") from exc


def mutations(rows):
    """Change each scalar separately, including every partition count."""
    review(rows)
    rejected = 0
    for path, original in leaves(rows):
        trial = deepcopy(rows)
        parent = trial
        for key in path[:-1]:
            parent = parent[key]
        if type(original) is int:
            replacement = original + 1
        else:
            try:
                replacement = str(Fraction(original) + 1)
            except ValueError:
                replacement = original + "?"
        parent[path[-1]] = replacement
        try:
            review(trial)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError(f"unnoticed change at {path}")
    return rejected
