"""Exact Stirling triangles, factorial changes of basis and Bell congruences."""

from math import comb, factorial, prod

LIMIT = 25
PRIMES = (2, 3, 5, 7, 11, 13)
COMPOSITES = (4, 6, 9)
POINTS = range(-12, 14)


def generate():
    """Construct the two triangles by inserting the last element."""
    s = [[1]]
    S = [[1]]
    for n in range(1, LIMIT + 1):
        a, b = s[-1], S[-1]
        s.append([0] + [a[k - 1] - (n - 1) * a[k] for k in range(1, n)] + [1])
        S.append([0] + [b[k - 1] + k * b[k] for k in range(1, n)] + [1])
    c = [list(map(abs, row)) for row in s]
    bell = list(map(sum, S))

    def gap(row, k):
        return row[k] ** 2 - row[k - 1] * row[k + 1]

    def residues(m, n):
        return [m, n, bell[n + m] % m, (bell[n] + bell[n + 1]) % m]

    margins = [[n, k, gap(S[n], k), gap(c[n], k)]
               for n in range(2, LIMIT + 1) for k in range(1, n)]
    valleys = []
    for n in range(4, LIMIT + 1):
        for family, table in (("S", S), ("c", c)):
            # Keep every position, including position zero, strictly positive.
            row = [2, 1, sum(table[n]) - n - 1] + [1] * (n - 2)
            valleys.append([family, n, row])

    return {
        "s": s, "c": c, "S": S, "bell": bell, "margins": margins,
        "touchard": [residues(p, n) for p in PRIMES for n in range(13)],
        "composite": [residues(m, 1) for m in COMPOSITES],
        "valleys": valleys,
    }


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _length(items, size, label):
    _require(type(items) is list and len(items) == size, f"{label} length")


def _integers(items, size, label):
    _length(items, size, label)
    _require(all(type(i) is int for i in items), f"{label} integer type")


def _check_bases(s, c, S):
    """Evaluation on 26 distinct integers determines every polynomial here."""
    def evaluate(row, basis):
        return sum(a * b for a, b in zip(row, basis))

    count = 0
    for x in POINTS:
        powers = [x ** k for k in range(LIMIT + 1)]
        falling = [prod(range(x - k + 1, x + 1)) for k in range(LIMIT + 1)]
        for n in range(LIMIT + 1):
            _require(evaluate(S[n], falling) == powers[n], "ordinary power")
            _require(evaluate(s[n], powers) == falling[n], "falling factorial")
            _require(evaluate(c[n], powers) == prod(range(x, x + n)), "rising factorial")
            count += 3
    return count


def _check_inverses(s, S):
    count = 0
    for left, right in ((s, S), (S, s)):
        for n in range(LIMIT + 1):
            for k in range(n + 1):
                entry = sum(left[n][j] * right[j][k] for j in range(k, n + 1))
                _require(entry == int(n == k), f"inverse entry ({n}, {k})")
                count += 1
    return count


def _newton_gap(row, k):
    """Clear the denominators after dividing each coefficient by binom(n,k)."""
    n = len(row) - 1
    return (k * (n - k) * row[k] ** 2
            - (k + 1) * (n - k + 1) * row[k - 1] * row[k + 1])


def _check_margins(margins, S, c):
    _length(margins, comb(LIMIT, 2), "margins")
    index = 0
    for n in range(2, LIMIT + 1):
        for k in range(1, n):
            record = margins[index]
            _integers(record, 4, "margin record")
            _require(record[:2] == [n, k], "margin indices")
            for row, gap in ((S[n], record[2]), (c[n], record[3])):
                a, b, d = row[k - 1:k + 2]
                _require(gap > 0 and a * d + gap == b * b, "strict log-concavity")
                _require(_newton_gap(row, k) > 0, "strict Newton inequality")
            index += 1
    return 2 * index


def _check_valleys(valleys, S, c):
    _length(valleys, 2 * (LIMIT - 3), "valleys")
    for index, record in enumerate(valleys):
        _length(record, 3, "valley record")
        family, n, row = record
        _require(type(n) is int and n == 4 + index // 2, "valley degree")
        _require(family == ("S", "c")[index % 2], "valley family")
        _integers(row, n + 1, "valley coefficients")
        _require(row[:2] == [2, 1] and row[3:] == [1] * (n - 2), "valley shape")
        reference = S[n] if family == "S" else c[n]
        _require(min(row) > 0 and sum(row) == sum(reference), "positive matched sum")
        # A strict descent followed by a strict ascent rules out every mode.
        a, b, d = row[:3]
        _require(a > b < d and b * b < a * d, "valley at index one")
        _require(_newton_gap(row, 1) < 0, "Newton counterexample")
    return len(valleys)


def _check_congruences(records, pairs, bell, prime):
    _length(records, len(pairs), "congruences")
    for record, (m, n) in zip(records, pairs):
        _integers(record, 4, "congruence record")
        _require(record[:2] == [m, n], "congruence indices")
        a, b = record[2:]
        _require(a == bell[n + m] % m, "left residue")
        _require(b == (bell[n] % m + bell[n + 1] % m) % m, "right residue")
        _require((a == b) == prime, f"congruence at n={n} modulo {m}")
    return len(records)


def verify(data):
    """Check the given coefficients directly, without rerunning the generator."""
    keys = {"s", "c", "S", "bell", "margins", "touchard", "composite", "valleys"}
    _require(type(data) is dict and data.keys() == keys, "Stirling fields")
    for name in ("s", "c", "S"):
        _length(data[name], LIMIT + 1, name)
        for n, row in enumerate(data[name]):
            _integers(row, n + 1, f"{name} row {n}")

    s, c, S, bell = data["s"], data["c"], data["S"], data["bell"]
    _integers(bell, LIMIT + 1, "Bell numbers")
    for n, value in enumerate(bell):
        _require(c[n] == [abs(a) for a in s[n]], "cycle numbers")
        _require(all(a > 0 for a in S[n][1:] + c[n][1:]), "positive support")
        _require(sum(c[n]) == factorial(n), "permutation count")
        _require(sum(S[n]) == value, "partition count")
        # Choose the elements outside the block containing the final element.
        expected = sum(comb(n - 1, k) * bell[k] for k in range(n)) if n else 1
        _require(value == expected, f"Bell recurrence at {n}")

    strict = _check_margins(data["margins"], S, c)
    primes = [(p, n) for p in PRIMES for n in range(13)]
    composites = [(m, 1) for m in COMPOSITES]
    return {
        "inverse_entries": _check_inverses(s, S),
        "factorial_evaluations": _check_bases(s, c, S),
        "strict_log_concavity": strict,
        "strict_newton": strict,
        "valleys": _check_valleys(data["valleys"], S, c),
        "bell": len(bell),
        "touchard": _check_congruences(data["touchard"], primes, bell, True),
        "composite": _check_congruences(data["composite"], composites, bell, False),
    }
