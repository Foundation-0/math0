"""A grounded Laplacian whose binary32 elimination loses one chip.

Each elementary operation rounds separately, to nearest with ties to even.
All arithmetic here is integral or rational. Only normal non-zero results
occur in this trace, so we deliberately reject any other encoding.
"""

from fractions import Fraction

M = 8192


def _word(x):
    """Encode a non-zero rational by rounding its 24-bit significand."""
    y = abs(x)
    e = y.numerator.bit_length() - y.denominator.bit_length()
    if y < Fraction(2) ** e:
        e -= 1
    significand = round(y * Fraction(2) ** (23 - e))
    if significand == 1 << 24:
        significand >>= 1
        e += 1
    if not -126 <= e <= 127 or not (1 << 23) <= significand < (1 << 24):
        raise ValueError("expected a normal binary32 result")
    return ((x < 0) << 31) | ((e + 127) << 23) | (significand - (1 << 23))


def _value(word):
    if type(word) is not int or not 0 <= word < (1 << 32):
        raise ValueError("invalid binary32 word")
    exponent = (word >> 23) & 255
    if not 1 <= exponent <= 254:
        raise ValueError("expected a normal binary32 word")
    mantissa = (1 << 23) | (word & ((1 << 23) - 1))
    sign = -1 if word >> 31 else 1
    return sign * mantissa * Fraction(2) ** (exponent - 150)


def _problem():
    # Ground vertex 0. The remaining equations have matrix
    # [[M+1, -M], [-M, M]], determinant M and right hand side [M, 0].
    return {
        "n": 3, "q": 0, "edges": [[0, 1, 1], [1, 2, M]],
        "divisor": [-M, M, 0], "target": [0, 0, 0],
    }


def _solve(op):
    """Eliminate the first unknown, then substitute backwards."""
    a, b, d = map(Fraction, (M + 1, -M, M))
    multiplier = op(b / a)
    pivot = op(d - op(multiplier * b))
    rhs = op(0 - op(multiplier * M))
    second = op(rhs / pivot)
    first = op(op(M - op(b * second)) / a)
    return [0, first, second]


def generate():
    words = []

    def rounded(value):
        words.append(_word(value))
        return _value(words[-1])

    exact = _solve(lambda x: x)
    if any(x.denominator != 1 for x in exact):
        raise ValueError("non-integral exact solution")
    script = [int(x) for x in exact]
    approx = [round(x) for x in _solve(rounded)]
    _, x, y = approx
    residual = [-M + x, M - (M + 1) * x + M * y, M * (x - y)]
    # ||A||_inf = 2M+1 and ||adj(A)||_inf = 2M+1.
    return dict(_problem(), condition_inf=[(2 * M + 1) ** 2, M],
                script=script, binary32_words=words, rounded_script=approx,
                residual=residual)


def _nearest(word, exact):
    """Independently check rounding by comparing both adjacent midpoints."""
    value = _value(word)
    for neighbour in (_value(word - 1), _value(word + 1)):
        gap = abs(value - exact) - abs(neighbour - exact)
        if gap > 0 or (gap == 0 and word & 1):
            raise ValueError("incorrect binary32 rounding")
    return value


def _same(a, b):
    if type(a) is not type(b):
        return False
    if type(b) is list:
        return len(a) == len(b) and all(_same(x, y) for x, y in zip(a, b))
    return a == b


def verify(record):
    """Replay the words and check both scripts with edge-wise transfers."""
    problem = _problem()
    fields = {"script", "binary32_words", "rounded_script", "residual", "condition_inf"}
    if type(record) is not dict or set(record) != fields | problem.keys():
        raise ValueError("unexpected rounding fields")
    if any(not _same(record[k], v) for k, v in problem.items()):
        raise ValueError("changed grounding or input")
    a, b, d = M + 1, -M, M
    determinant = a * d - b * b
    norm = max(a - b, d - b)
    inverse_norm = Fraction(max(d - b, a - b), determinant)
    condition = norm * inverse_norm
    if not _same(record["condition_inf"], [condition.numerator, condition.denominator]):
        raise ValueError("incorrect condition number")

    words = record["binary32_words"]
    if type(words) is not list or len(words) != 9:
        raise ValueError("expected nine binary32 operations")
    factor = _nearest(words[0], Fraction(-M, M + 1))
    product = _nearest(words[1], -M * factor)
    pivot = _nearest(words[2], M - product)
    scaled = _nearest(words[3], M * factor)
    rhs = _nearest(words[4], -scaled)
    y = _nearest(words[5], rhs / pivot)
    correction = _nearest(words[6], -M * y)
    numerator = _nearest(words[7], M - correction)
    x = _nearest(words[8], numerator / (M + 1))
    if not _same(record["rounded_script"], [0, round(x), round(y)]):
        raise ValueError("incorrect integer rounding")
    if not _same(record["script"], [0, M, M]):
        raise ValueError("incorrect grounded solution")

    def fire(script):
        result = problem["divisor"].copy()
        for i, j, count in problem["edges"]:
            transfer = count * (script[i] - script[j])
            result[i] -= transfer
            result[j] += transfer
        return result

    if fire(record["script"]) != problem["target"]:
        raise ValueError("exact solution misses the target")
    residual = fire(record["rounded_script"])
    if not _same(record["residual"], residual) or min(residual) >= 0:
        raise ValueError("missing debt after rounding")
