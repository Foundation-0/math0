"""Two nonlinear binary codes attaining exact distance-distribution LP optima."""
from itertools import combinations


def _punctured():
    # The 11 translates of the nonzero squares have weight 5. Add the
    # all-ones word, translate by it, then puncture coordinate 10.
    squares = {x*x % 11 for x in range(1, 11)}
    words = [0]
    for t in range(11):
        support = sum(1 << ((r+t) % 11) for r in squares)
        words.append((2047 ^ support) & 1023)
    return sorted(words)


def _cosets(forms):
    # Bit x records the evaluation at x in F_2^4. Form bits select the
    # products x0*x1, x0*x2, x0*x3, x1*x2, x1*x3, x2*x3 in this order.
    variables = [0xaaaa, 0xcccc, 0xf0f0, 0xff00]
    terms = [a & b for a, b in combinations(variables, 2)]
    affine = [0]
    for generator in [0xffff, *variables]:
        affine += [v ^ generator for v in affine]
    words = []
    for form in forms:
        quadratic = 0
        for bit, term in enumerate(terms):
            if form >> bit & 1:
                quadratic ^= term
        words.extend(quadratic ^ v for v in affine)
    return sorted(words)


def _record(n, d, words, forms):
    # Both examples are distance invariant. Verify every center separately.
    A = [0] * (n + 1)
    for number in words:
        A[number.bit_count()] += 1
    members = set(words)
    pair = next([u, v] for u, v in combinations(words, 2) if (u ^ v) not in members)
    return dict(n=n, d=d, q=2, words=words, A=A, forms=forms, xor_failure=pair)


def build():
    forms = [0, 12, 22, 27, 39, 41, 53, 58]
    return [_record(10, 5, _punctured(), []), _record(16, 6, _cosets(forms), forms)]


def _check_puncture(words):
    # Lift with the parity bit. Recover each weight-5 translate by complement.
    translates = set()
    for word in words[1:]:
        support = {j for j in range(10) if word >> j & 1}
        if len(support) % 2:
            support.add(10)
        translates.add(frozenset(set(range(11)) - support))
    required = {frozenset((a + t) % 11 for a in (1, 3, 4, 5, 9)) for t in range(11)}
    if translates != required:
        raise ValueError("quadratic residue translates")


def _check_cosets(words, forms):
    # Recover algebraic normal forms by subset inversion on each truth table.
    representatives = {}
    counts = {}
    for word in words:
        coefficients = [(word >> x) & 1 for x in range(16)]
        for bit in (1, 2, 4, 8):
            for x in range(16):
                if x & bit:
                    coefficients[x] ^= coefficients[x ^ bit]
        if any(coefficients[x] for x in (7, 11, 13, 14, 15)):
            raise ValueError("word of degree greater than two")
        key = sum(coefficients[x] << j for j, x in enumerate((3, 5, 9, 6, 10, 12)))
        counts[key] = counts.get(key, 0) + 1
        representatives[key] = word
    if (len(forms) != 8 or sorted(counts) != forms or 0 not in counts or
            set(counts.values()) != {32}):
        raise ValueError("incomplete affine cosets")
    # An affine shift permutes Walsh coefficients up to signs. Test every
    # frequency of every pairwise difference on arbitrary representatives.
    for a, b in combinations(representatives.values(), 2):
        for u in range(16):
            walsh = sum((-1) ** (((a ^ b) >> x & 1) + (u & x).bit_count())
                        for x in range(16))
            if abs(walsh) != 4:
                raise ValueError("non-bent difference")


def verify(rows, lp_rows):
    if type(rows) is not list or len(rows) != 2:
        raise ValueError("nonlinear coverage")
    for row, (n, d, size) in zip(rows, ((10, 5, 12), (16, 6, 256))):
        if type(row) is not dict or set(row) != {"n", "d", "q", "words", "A", "forms", "xor_failure"}:
            raise ValueError("nonlinear fields")
        if (any(type(row[key]) is not int for key in ("q", "n", "d"))
                or (row["q"], row["n"], row["d"]) != (2, n, d)):
            raise ValueError("nonlinear parameters")
        for key in ("words", "A", "forms", "xor_failure"):
            if type(row[key]) is not list or any(type(x) is not int for x in row[key]):
                raise ValueError("expected integer array")
        words, A, pair = row["words"], row["A"], row["xor_failure"]
        if (len(words) != size or sorted(set(words)) != words
                or words[0] != 0 or words[-1] >= 2**n):
            raise ValueError("invalid codeword list")
        if len(pair) != 2 or any(x not in words for x in pair) or (pair[0] ^ pair[1]) in words:
            raise ValueError("missing nonlinearity witness")
        if n == 10:
            if row["forms"]:
                raise ValueError("unexpected forms")
            _check_puncture(words)
        else:
            _check_cosets(words, row["forms"])

        # No XOR or population count in this independent distance traversal.
        strings = [format(word, f"0{n}b") for word in words]
        for center in strings:
            counts = [0] * (n + 1)
            for other in strings:
                counts[sum(a != b for a, b in zip(center, other))] += 1
            if counts != A or any(counts[1:d]) or not counts[d]:
                raise ValueError("incorrect distance distribution")
        matches = [r for r in lp_rows if (r["q"], r["n"], r["d"]) == (2, n, d)]
        if (len(matches) != 1 or matches[0]["bound"] != str(size)
                or matches[0]["primal"] != list(map(str, A))):
            raise ValueError("LP attainment")


def mutations(rows, lp_rows):
    words = rows[0]["words"]
    faults = [
        (0, "words", words[:-1]),
        (0, "words", [0] + words[:-1]),
        (0, "words", words[:-1] + [1024]),
        (0, "words", words[:-1] + [1023]),
        (0, "xor_failure", words[:2]),
        (0, "A", [1] + [0] * 10),
        (0, "d", 6),
        (1, "forms", list(range(8))),
        (1, "words", [0, 1] + rows[1]["words"][2:]),
        (1, "xor_failure", [0, 1]),
    ]
    for i, key, value in faults:
        altered = rows.copy()
        altered[i] = dict(rows[i], **{key: value})
        try:
            verify(altered, lp_rows)
        except ValueError:
            continue
        raise ValueError("undetected nonlinear corruption")
    for key, value in (("bound", "13"), ("primal", [])):
        damaged = [dict(lp, **{key: value}) if lp["n"] == 10 else lp for lp in lp_rows]
        try:
            verify(rows, damaged)
        except ValueError:
            continue
        raise ValueError("undetected nonlinear LP mismatch")

    # Keep eight full cosets, but make one difference the rank-two form x0*x1.
    forms = [0, 1, *rows[1]["forms"][2:]]
    invalid = _record(16, 6, _cosets(forms), forms)
    try:
        verify([rows[0], invalid], lp_rows)
    except ValueError as error:
        if str(error) == "non-bent difference":
            return len(faults) + 3
        raise
    raise ValueError("undetected Walsh mutation")
