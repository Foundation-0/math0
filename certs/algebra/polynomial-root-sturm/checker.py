"""Independent replay by coefficient identities and integer power sums.

This module reads witnesses. It does not call the producer or its arithmetic.
"""

from bisect import bisect_left
from fractions import Fraction as Q
from math import lcm


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def number(s):
    check(type(s) is str and str(Q(s)) == s, "noncanonical rational")
    return Q(s)


def _convolve(f, g):
    return [sum(f[i] * g[j-i] for i in range(max(0, j-len(g)+1), min(j+1, len(f))))
            for j in range(len(f)+len(g)-1)]


def _multiple(t, d):
    """Recover quotient by formal series at infinity, check every coefficient."""
    q = []
    for i, t_i in enumerate(reversed(t[len(d)-1:])):
        q.append((t_i - sum(v * w for v, w in zip(q[::-1], d[-2::-1]))) / d[-1])
    check(t == _convolve(q[::-1], d), "broken quotient identity")


def _chain(encoded, coefficients, gcd):
    rows = [list(map(number, r)) for r in encoded]
    check(len(rows) >= 2 and all(p and p[-1] for p in rows), "zero leading term")
    check(rows[0] == list(coefficients), "source polynomial")
    check(rows[1] == [i * a for i, a in enumerate(rows[0]) if i], "derivative")
    for i in range(1, len(rows)):
        a, b = rows[i-1], rows[i]
        check(len(a) > len(b), "degree must decrease")
        t = a.copy()
        if i + 1 < len(rows):
            check(len(rows[i+1]) < len(b), "remainder degree")
            for j, c in enumerate(rows[i+1]):
                t[j] += c
        _multiple(t, b)
    check([x / rows[-1][-1] for x in rows[-1]] == gcd, "last monic divisor")
    integers = []
    for row in rows:
        d = lcm(*(v.denominator for v in row))
        integers.append([v.numerator * (d // v.denominator) for v in row])
    return integers


def _sgn(y):
    return 0 if not y else (1 if y > 0 else -1)


def _signs(rows, x):
    powers = [1]
    scales = [1]
    for _ in rows[0][1:]:
        powers.append(powers[-1] * x.numerator)
        scales.append(scales[-1] * x.denominator)
    return [_sgn(sum(c * powers[i] * scales[len(f)-1-i] for i, c in enumerate(f)))
            for f in rows]


def _v(seq):
    nonzero = [x for x in seq if x]
    return sum(a*b < 0 for a, b in zip(nonzero, nonzero[1:]))


def _descartes(record, p, positive, negative):
    expected = []
    for n in (positive, negative):
        v = _v(p)
        check(0 <= n <= v and (v-n) % 2 == 0, "Descartes inequality or parity")
        expected.append([v, n])
        p = [c if i % 2 == 0 else -c for i, c in enumerate(p)]
    check(record == expected, "Descartes counts")


def _bounds(row, p):
    c, f = number(row["cauchy"]), number(row["fujiwara"])
    a, n = abs(p[-1]), len(p)-1
    check(c > 0 and (c.numerator-c.denominator)*a ==
          max(abs(v)*c.denominator for v in p[:-1]), "Cauchy bound")

    def covers(r):
        return all(a * r.numerator**(n-i) * (2 if i == 0 else 1) >=
                   abs(v) * (2*r.denominator)**(n-i) for i, v in enumerate(p[:-1]))

    unit = Q(1, 4096)
    check(f >= 0 and f % unit == 0 and covers(f) and
          (f == 0 or not covers(f-unit)), "Fujiwara bound")
    r = row["radius"]
    check(type(r) is int and r > min(c, f) and r & (r-1) == 0, "invalid radius")
    return r


def roots(row, name, p, bits, expected):
    """Check a full signed remainder chain and each nested half-open split."""
    check(row["name"] == name and row["bits"] == bits, "wrong case")
    check(row["gcd"] == ["1"], "square-free gcd")
    rows = _chain(row["chain"], p, [Q(1)])
    if name.startswith(("T", "P")) and name[1:].isdigit():
        # The differential equation and y(1)=1 determine each polynomial.
        n, k = int(name[1:]), int(name[0] == "P")
        check(len(p) == n+1 and sum(p) == 1, "orthogonal normalization")
        for i in range(n-1):
            check((i+2)*(i+1)*p[i+2] + (n*(n+k)-i*(i+k))*p[i] == 0,
                  "orthogonal differential equation")
        check(p[n-1] == 0, "orthogonal parity")
    r = _bounds(row, rows[0])
    left = _v([f[-1] if len(f) % 2 else -f[-1] for f in rows])
    right = _v(f[-1] for f in rows)
    check(row["infinity"] == [left, right] and left-right == expected, "real count")
    grid = [-r, r]
    values = {x: _v(_signs(rows, x)) for x in grid}
    check((values[-r], values[r]) == (left, right), "outer endpoints")
    for s, v in row["cuts"]:
        x = number(s)
        j = bisect_left(grid, x)
        check(0 < j < len(grid) and 2*x == grid[j-1]+grid[j], "non-bisection")
        signs = _signs(rows, x)
        check(type(v) is int and v == _v(signs), "incorrect variation")
        check(values[grid[j-1]] >= v >= values[grid[j]], "negative child count")
        if not signs[0]:
            check(signs[1] and values[grid[j-1]] > v, "lost midpoint root")
        values[x] = v
        grid.insert(j, x)
    check(len(row["brackets"]) == expected, "incomplete isolation")
    end = -r
    for a, b in row["brackets"]:
        a, b = number(a), number(b)
        check(end <= a < b and (b-a) * 2**bits <= 1, "overlap or width")
        check(a in values and b in values and values[a]-values[b] == 1, "bracket count")
        check(_signs(rows[:1], a)[0] * _signs(rows[:1], b)[0] < 0, "endpoint signs")
        end = b
    at_zero = _v(f[0] for f in rows)
    _descartes(row["descartes"], p, at_zero-right, left-at_zero-int(p[0] == 0))


def repeated(row, name, factors):
    def product(rs):
        result = [Q(1)]
        for r in rs:
            result = _convolve(result, [-r, 1])
        return result

    distinct = sorted(set(factors))
    points = sorted(distinct + [distinct[0]-1, distinct[-1]+1] +
                    [(a+b)*Q(1, 2) for a, b in zip(distinct, distinct[1:])])
    check(row["name"] == name and list(map(number, row["points"])) == points,
          "missing endpoint test")
    p = product(factors)
    g = list(map(number, row["gcd"]))
    q = product(distinct)
    check(_convolve(q, g) == p, "square-free quotient")
    raw = _chain(row["raw"], p, g)
    reduced = _chain(row["reduced"], q, [Q(1)])
    for key, rows in [("raw_signs", raw), ("reduced_signs", reduced)]:
        check(row[key] == [_signs(rows, x) for x in points], "sign table")
    v, w = ([_v(s) for s in row[key]] for key in ("raw_signs", "reduced_signs"))
    for i, x in enumerate(points):
        check(w[i] == sum(x < y for y in distinct), "half-open root count")
        if factors.count(x) > 1:
            check(not any(row["raw_signs"][i]), "expected simultaneous zeros")
        else:
            check(v[i] == w[i], "wrong count off repeated endpoints")
    if len(distinct) == 1:
        t = (-1)**len(factors)
        check(row["raw_signs"] == [[t, -t], [0, 0], [1, 1]], "power signs")
    if name == "endpoint":
        check(v == [2, 0, 1, 0, 0] and w == [2, 1, 1, 0, 0], "endpoint obstruction")
    _descartes(row["descartes"], p, sum(x > 0 for x in factors),
               sum(x < 0 for x in factors))


def _round32(x):
    """Normalize by factors of two, then compare the two adjacent candidates."""
    if not x:
        return Q(0)
    unit = Q(1)
    while unit > abs(x):
        unit /= 2
    while 2*unit <= abs(x):
        unit *= 2
    check(Q(2)**-126 <= unit < 2**128, "outside binary32 test domain")
    step = unit / 2**23
    k, rem = divmod(abs(x), step)
    if 2*rem > step or (2*rem == step and k % 2):
        k += 1
    return _sgn(x) * k * step


def obstruction(record, name, index):
    """Recompute reported effects from already verified roots and variations."""
    check(record["name"] == name, "wrong conditioning case")
    if name == "W20":
        tables = []
        for key in ("W20", "W20-perturbed"):
            chain = [list(map(Q, r)) for r in index[key]["chain"]]
            p = chain[0]
            delta = p[19] + 210
            check(len(p) == 21 and p[-1] == 1 and
                  delta == (0 if key == name else -Q(1, 8388608)), "Wilkinson coefficient")
            for k in range(1, 21):
                check(sum(a*k**i for i, a in enumerate(p)) == delta*k**19, "W20 identity")
            tables.append([_v(_signs(chain, x)) for x in (0, 21)])
        check(record == dict(name=name, delta=str(delta), relative=str(-delta/210),
                             endpoints=[0, 21], variations=tables, lost_real=10, new_pairs=5)
              and tables == [[20, 0], [15, 5]], "Wilkinson variations")
        return

    family, n = name.split("-")
    m, tangent = int(n)//2, family == "tangent"
    row = index[name]
    p = list(map(Q, row["chain"][0]))
    a = number(record["a"])
    check(p == [-1, 2*a, -a*a] + [0]*(2*m-3) + [1], "expanded square")
    i = 2 if tangent else 1
    check(record["pair"] == [i, i+1], "unexpected pair")
    l, u = map(Q, row["brackets"][i])
    v, r = map(Q, row["brackets"][i+1])
    check(0 < l < u < v < r and list(map(number, record["gap_bounds"])) ==
          [v-u, r-l] and number(record["scale"]) * a**(m+1) == 1, "gap enclosure")
    x = number(record["value"])
    check(x == _round32(l) == _round32(r), "different rounded roots")
    word = int(record["binary32"], 16)
    check(0x00800000 <= word < 0x7f800000 and
          (1 + Q(word & 0x7fffff, 2**23)) * Q(2)**((word >> 23)-127) == x,
          "binary32 encoding")
    if tangent:
        check((r-l)*a**(m+1) < 1 and a*l > 1, "near-tangent pair")
        counts = []
        for k in (1, 11):
            rounded = index[f"rounded-{n}-{k}"]
            check([_round32(c*k) for c in p] == list(map(Q, rounded["chain"][0])),
                  "incorrect coefficient rounding")
            start, end = rounded["infinity"]
            counts.append(start-end)
        check(counts == record["rounded_counts"] and counts[1] == 2, "rounded counts")
    else:
        check(a == 1024 and x == 1/a and u < x < v and
              2 < (v-u)*a**(m+1) < (r-l)*a**(m+1) < 3, "central separation")
        check(list(map(number, record["exact_at_center"])) ==
              [x**(2*m), 2*m*x**(2*m-1)], "central evaluation")
        # Both leading terms are absorbed when Horner reaches the negative
        # term, leaving the exact square and its derivative at their zero.
        check(_round32(-a*a + x**(2*m-2)) == -a*a and
              _round32(-2*a*a + 2*m*x**(2*m-2)) == -2*a*a and
              record["horner32_at_center"] == ["0", "0"], "absorption")
