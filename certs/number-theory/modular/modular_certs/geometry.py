"""Exact proper equivalence of positive forms and words in SL(2, Z).

Matrices are flat row-major tuples. A form (a,b,c) denotes ax² + bxy + cy².
The right action F | M substitutes M (x,y)^t for the column (x,y)^t.
"""

from collections.abc import Iterator
from math import gcd, isqrt

Matrix = tuple[int, int, int, int]
Form = tuple[int, int, int]
Word = tuple[tuple[str, int], ...]

I = (1, 0, 0, 1)
S = (0, -1, 1, 0)
T = (1, 1, 0, 1)


def _integers(values: tuple, length: int) -> None:
    if (type(values) is not tuple or len(values) != length
            or any(type(x) is not int for x in values)):
        raise ValueError(f"expected a tuple of {length} integers")


def _matrix(matrix: Matrix) -> None:
    _integers(matrix, 4)
    a, b, c, d = matrix
    if a * d - b * c != 1:
        raise ValueError("expected determinant one")


def _multiply(left: Matrix, right: Matrix) -> Matrix:
    a, b, c, d = left
    e, f, g, h = right
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def replay(word: Word) -> Matrix:
    """Multiply (generator, exponent) pairs from left to right."""
    return _replay(word, bounded=False)


def _replay(word: Word, *, bounded: bool) -> Matrix:
    if type(word) is not tuple:
        raise ValueError("expected a tuple of powers")
    result = I
    for term in word:
        if type(term) is not tuple or len(term) != 2:
            raise ValueError("expected a generator and an exponent")
        letter, exponent = term
        if type(letter) is not str or letter not in ("S", "T") or type(exponent) is not int:
            raise ValueError("expected a power of S or T")
        if letter == "S":
            for _ in range(exponent % 4):
                result = _multiply(result, S)
        else:
            result = _multiply(result, (1, exponent, 0, 1))
        if bounded and any(abs(x) > 10**18 for x in result):
            raise ValueError("word prefix exceeds certificate range")
    return result


def decompose(matrix: Matrix) -> Word:
    """Factor an arbitrary element of SL(2,Z), retaining the central sign."""
    _matrix(matrix)
    a, b, c, d = matrix
    powers = []
    while c:
        quotient = a // c
        # Peel off T^quotient S. The new lower left entry has magnitude < |c|.
        if quotient:
            powers.append(("T", quotient))
        powers.append(("S", 1))
        a, b, c, d = c, d, quotient * c - a, quotient * d - b
    # Now a=d=±1 and the remaining matrix is aI times T^(ab).
    if a < 0:
        powers.append(("S", 2))
    if b:
        powers.append(("T", a * b))
    word = tuple(powers)
    if replay(word) != matrix:
        raise ArithmeticError("word reconstruction failed")
    return word


def discriminant(form: Form) -> int:
    """Return b²−4ac for an integral form of any signature."""
    _integers(form, 3)
    a, b, c = form
    return b * b - 4 * a * c


def transform(form: Form, matrix: Matrix) -> Form:
    """Apply a proper substitution, preserving discriminant and content."""
    _integers(form, 3)
    _matrix(matrix)
    a, b, c = form
    u, v, w, z = matrix
    return (
        a * u * u + b * u * w + c * w * w,
        2 * a * u * v + b * (u * z + v * w) + 2 * c * w * z,
        a * v * v + b * v * z + c * z * z,
    )


def is_reduced(form: Form) -> bool:
    """Use the representative with nonnegative b on either paired edge."""
    _integers(form, 3)
    a, b, c = form
    return 0 < a <= c and -a < b <= a and (a != c or b >= 0)


def reduce_form(form: Form) -> tuple[Form, Matrix]:
    """Return (reduced, M) satisfying form | M = reduced. Content is arbitrary."""
    disc = discriminant(form)
    if form[0] <= 0 or disc >= 0:
        raise ValueError("expected a positive definite form")
    a, b, c = form
    change = I
    while True:
        shift = (a - b) // (2 * a)
        # T^shift centers the middle coefficient in (-a, a].
        change = _multiply(change, (1, shift, 0, 1))
        b, c = b + 2 * a * shift, c + shift * (b + a * shift)
        if a < c or (a == c and b >= 0):
            break
        # Strict descent in a, except at a=c where one swap fixes the sign.
        change = _multiply(change, S)
        a, b, c = c, -b, a
    reduced = (a, b, c)
    if (not is_reduced(reduced) or discriminant(reduced) != disc
            or transform(form, change) != reduced):
        raise ArithmeticError("reduction witness failed")
    return reduced, change


def reduced_forms(disc: int) -> tuple[Form, ...]:
    """Enumerate primitive reduced positive forms of a negative discriminant."""
    if type(disc) is not int or disc >= 0 or disc % 4 not in (0, 1):
        raise ValueError("expected a negative discriminant congruent to 0 or 1 modulo 4")
    forms = []
    # 4ac−b² ≥ 3a² bounds the outer loop. The parity is forced by b² ≡ D mod 4.
    for a in range(1, isqrt((-disc) // 3) + 1):
        for b in range(-a + (disc + a) % 2, a + 1, 2):
            c, remainder = divmod(b * b - disc, 4 * a)
            if not remainder and gcd(a, b, c) == 1 and is_reduced((a, b, c)):
                forms.append((a, b, c))
    return tuple(forms)


def class_number(disc: int) -> int:
    """Proper class number of the quadratic order of discriminant disc."""
    return len(reduced_forms(disc))


# Finite certificate profile. Bounds here concern the wire format only.
_MATRICES = (
    I, (-1, 0, 0, -1), S, T, (1, -10**12, 0, 1),
    (89, 55, 55, 34), (-7, 3, 2, -1), (13, -8, -8, 5),
)
_CLASSES = (
    (-3, 1), (-4, 1), (-7, 1), (-8, 1), (-11, 1), (-19, 1),
    (-43, 1), (-67, 1), (-163, 1), (-23, 3), (-31, 3), (-47, 5),
)
_SUBSTITUTIONS = ((2, 3, 1, 2), (1, -4, -2, 9))


def _row(*fields: object) -> str:
    return " ".join(map(str, fields))


def geometry_lines() -> Iterator[str]:
    """Emit the ordered matrix words, class lists and reduction witnesses."""
    for matrix in _MATRICES:
        word = decompose(matrix)
        yield _row("WORD", *matrix, len(word), *(x for pair in word for x in pair))
    for disc, _ in _CLASSES:
        forms = reduced_forms(disc)
        yield _row("CLASS", disc, len(forms))
        for target in forms:
            yield _row("FORM", *target)
            for matrix in _SUBSTITUTIONS:
                source = transform(target, matrix)
                reduced, change = reduce_form(source)
                yield _row("REDUCE", *source, *reduced, *change)


def _bounded(token: str, limit: int) -> int:
    if len(token) > 17:
        raise ValueError("integer too long")
    value = int(token)
    if token != str(value) or abs(value) > limit:
        raise ValueError("invalid integer encoding or range")
    return value


def _suffix(lines: Iterator[str], *fields: object) -> list[str]:
    """Check the fixed fields exactly and return the supplied proof tokens."""
    prefix = _row(*fields) + " "
    line = next(lines, "")
    if not line.startswith(prefix):
        raise ValueError(f"expected record starting with {prefix!r}")
    return line[len(prefix):].split(" ")


def verify_geometry(lines: Iterator[str]) -> None:
    """Consume one geometry section, allowing equivalent proof witnesses."""
    minus_i = (-1, 0, 0, -1)
    if (replay((("S", 2),)) != minus_i
            or replay((("S", 1), ("T", 1)) * 3) != minus_i):
        raise ValueError("central relation failed")
    for matrix in _MATRICES:
        count, *tokens = _suffix(lines, "WORD", *matrix)
        if len(tokens) != 2 * _bounded(count, 128):
            raise ValueError("invalid word length")
        word = tuple((g, _bounded(e, 10**15)) for g, e in zip(tokens[::2], tokens[1::2]))
        if _replay(word, bounded=True) != matrix:
            raise ValueError("word does not reconstruct matrix")
    for disc, expected in _CLASSES:
        forms = reduced_forms(disc)
        if len(forms) != expected or next(lines, "") != _row("CLASS", disc, expected):
            raise ValueError(f"incorrect class count for {disc}")
        for target in forms:
            if next(lines, "") != _row("FORM", *target):
                raise ValueError(f"incorrect reduced form for {disc}")
            for matrix in _SUBSTITUTIONS:
                source = transform(target, matrix)
                tokens = _suffix(lines, "REDUCE", *source, *target)
                change = tuple(_bounded(x, 10**6) for x in tokens)
                if transform(source, change) != target:
                    raise ValueError("substitution does not recover reduced form")
