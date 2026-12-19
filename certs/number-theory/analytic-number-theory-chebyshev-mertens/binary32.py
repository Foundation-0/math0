"""Ascending prime reciprocals, with exact nearest-even binary32 arithmetic."""

from copy import deepcopy
from fractions import Fraction
from functools import cache
from math import isqrt, prod

LIMIT = 16_777_259
SCALE = 1 << 48
WINDOW = 32


def _nearest(a, b):
    q, r = divmod(a, b)
    return q + (2 * r > b or (2 * r == b and q % 2 == 1))


def _reciprocal(p):
    """Correctly rounded 1/p, in units of 2^-48 for 2 <= p <= LIMIT+1."""
    k = 23 + (p - 1).bit_length()
    return _nearest(1 << k, p) << (48 - k)


def _add(units, term):
    raw = units + term
    step = 1 << (raw.bit_length() - 24)
    return _nearest(raw, step) * step


def _pair(value):
    return [value.numerator, value.denominator]


def generate():
    sieve = bytearray([1]) * (LIMIT + 1)
    for p in range(2, isqrt(LIMIT) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes(LIMIT // p - p + 1)

    total = lower = count = skipped = previous = 0
    exact = Fraction(0)
    result = {}
    p = sieve.find(1, 2)
    while p != -1:
        count += 1
        lower += SCALE // p
        updated = _add(total, _reciprocal(p))
        if updated == total:
            if skipped == 0:
                result.update({
                    "last_change": previous,
                    "first_unchanged": p,
                    "first_index": count,
                    "first_term_units": _reciprocal(p),
                    "lower_at_first": lower,
                })
            skipped += 1
            if skipped <= WINDOW:
                exact += Fraction(1, p)
        elif skipped:
            raise ValueError("accumulation resumed")
        previous, total = p, updated
        p = sieve.find(1, p + 1)

    shift = total.bit_length() - 24
    exponent = shift + 23 - 48
    word = ((exponent + 127) << 23) | ((total >> shift) - (1 << 23))
    converted = _nearest(LIMIT, 2) * 2
    result.update({
        "word": f"0x{word:08x}",
        "value": _pair(Fraction(total, SCALE)),
        "unchanged_count": skipped,
        "skipped_window": WINDOW,
        "exact_window_sum": _pair(exact),
        "limit": LIMIT,
        "prime_count": count,
        "last_term_units": _reciprocal(LIMIT),
        "converted_denominator": converted,
        "converted_term_units": _reciprocal(converted),
        "unit_denominator": SCALE,
        "lower_at_limit": lower,
        "upper_at_limit": lower + count - 1,
    })
    return result


def _odd_primes():
    """Sieve odd numbers 2i+1 only."""
    size = (LIMIT + 1) // 2
    composite = bytearray(size)
    for i in range(1, (isqrt(LIMIT) + 1) // 2):
        if not composite[i]:
            p = 2 * i + 1
            start = p * p // 2
            composite[start::p] = bytes([1]) * len(range(start, size, p))
    i = composite.find(0, 1)
    while i != -1:
        yield 2 * i + 1
        i = composite.find(0, i + 1)


@cache
def _reference():
    # Represent each partial sum in units of 2^-24. Its spacing in
    # those units is 1, 2 or 4, depending on the exact pre-rounding sum.
    units = 1 << 23
    upper = SCALE // 2
    previous = 2
    first = None
    window = []
    for index, p in enumerate(_odd_primes(), 2):
        upper += (SCALE - 1) // p + 1
        if first is None:
            # For odd primes, a dyadic multiple of 1/p is never a half-integer.
            shift = p.bit_length() - 1
            numerator = ((1 << (25 + shift)) + p) // (2 * p)
            raw = (units << shift) + numerator
            unit = 1 << (24 + shift)
            if raw >= 4 * unit:
                raise ValueError("unexpected binade")
            step = 4 if raw >= 2 * unit else 2 if raw >= unit else 1
            updated = step * round(Fraction(raw, step << shift))
            if updated == units:
                first = (previous, p, index, upper - index + 1)
            units = updated
        if first and len(window) < WINDOW:
            window.append(p)
        if p > 1 << 24 and p != LIMIT:
            raise ValueError("earlier prime above the integer precision threshold")
        previous = p
    if not first or previous != LIMIT or len(window) != WINDOW:
        raise ValueError("incomplete stagnation interval")
    denominator = prod(window)
    exact = Fraction(sum(denominator // p for p in window), denominator)
    return first, Fraction(units, 1 << 24), exact, index, upper


def verify(data):
    (last, first, index, lower), value, exact, count, upper = _reference()
    if not (2 < value < 4 and 1 << 23 < first < 1 << 24):
        raise ValueError("unexpected first unchanged sum")
    first_term = round(Fraction(1 << 47, first)) * 2
    converted = 2 * round(Fraction(LIMIT, 2))
    last_term = round(Fraction(SCALE, LIMIT))
    converted_term = round(Fraction(SCALE, converted))
    if not (0 < converted_term <= last_term < first_term < SCALE >> 23):
        raise ValueError("term too large to prove permanent stagnation")
    if not (value * SCALE < upper - count + 1 and exact > 0):
        raise ValueError("rational comparison failed")
    fraction_bits = (value - 2) * (1 << 22)
    if fraction_bits.denominator != 1:
        raise ValueError("sum is off the binary32 grid")
    expected = {
        "last_change": last,
        "first_unchanged": first,
        "first_index": index,
        "first_term_units": first_term,
        "lower_at_first": lower,
        "word": f"0x{0x40000000 + int(fraction_bits):08x}",
        "value": _pair(value),
        "unchanged_count": count - index + 1,
        "skipped_window": WINDOW,
        "exact_window_sum": _pair(exact),
        "limit": LIMIT,
        "prime_count": count,
        "last_term_units": last_term,
        "converted_denominator": converted,
        "converted_term_units": converted_term,
        "unit_denominator": SCALE,
        "lower_at_limit": upper - count + 1,
        "upper_at_limit": upper,
    }
    if data != expected:
        raise ValueError("binary32 certificate mismatch")


def mutations(data):
    for key in ("first_unchanged", "first_index", "last_change", "first_term_units",
                "last_term_units", "converted_term_units", "upper_at_limit",
                "lower_at_limit", "unchanged_count"):
        yield "binary32 " + key, {**data, key: data[key] + 1}
    yield "binary32 flipped bit", {**data, "word": f"0x{int(data['word'], 16) ^ 1:08x}"}
    bad = deepcopy(data)
    bad["exact_window_sum"][0] -= 1
    yield "binary32 exact growth", bad


def split_sum(primes, start, stop):
    """Return a reduced numerator and denominator over distinct primes."""
    if stop - start == 1:
        return 1, primes[start]
    middle = (start + stop) // 2
    a, b = split_sum(primes, start, middle)
    c, d = split_sum(primes, middle, stop)
    return a*d + b*c, b*d


def full_sum(record):
    """Independently add all the exact terms and check both rational bounds."""
    from hashlib import sha256

    rows = []
    primes = [2, *_odd_primes()]
    if len(primes) != record['prime_count'] or primes[-1] != record['limit']:
        raise ValueError('incomplete prime list')
    a, b = split_sum(primes, 0, len(primes))
    if not record['lower_at_limit'] * b < a * SCALE < record['upper_at_limit'] * b:
        raise ValueError('full rational sum outside its enclosure')
    u, v = record['value']
    if a*v <= b*u:
        raise ValueError('full sum does not exceed the frozen value')
    for label, value in (('numerator', a), ('denominator', b)):
        bits = value.bit_length()
        digest = sha256(value.to_bytes((bits + 7) // 8, 'big')).hexdigest()
        rows.append(f'{label} {bits} {digest}\n')
    return ''.join(rows).encode('ascii')


if __name__ == '__main__':
    from json import loads
    from pathlib import Path

    directory = Path(__file__).resolve().parent.joinpath('data')
    section = loads(directory.joinpath('certificates.json').read_bytes())['binary32']
    result = full_sum(section)
    if result != directory.joinpath('prime-sum.txt').read_bytes():
        raise ValueError('full rational sum differs')
    print('Full reciprocal prime sum verified')
    print(result.decode('ascii'), end='')
