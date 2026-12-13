"""Binary cyclic codes and Hamming codes. Bit i is the coefficient of x**i."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from types import MappingProxyType


def _require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def _check_bits(value, width):
    if type(value) is not int or not 0 <= value < 1 << width:
        raise ValueError(f"expected a {width}-bit unsigned integer")


def _masks(n, weight):
    for positions in combinations(range(n), weight):
        yield sum(1 << i for i in positions)


def _remainder(value, divisor):
    while value.bit_length() >= divisor.bit_length():
        value ^= divisor << (value.bit_length() - divisor.bit_length())
    return value


def _multiple(message, generator):
    result = 0
    while message:
        if message & 1:
            result ^= generator
        message >>= 1
        generator <<= 1
    return result


def _extend(word, n):
    return word | ((word.bit_count() & 1) << n)


_GOLAY = 0xAE3


def _golay_length(extended):
    if type(extended) is not bool:
        raise ValueError("extended must be a boolean")
    return 24 if extended else 23


def golay_encode(message, *, extended=True):
    """Multiply by the cyclic generator and optionally append even parity."""
    _golay_length(extended)
    _check_bits(message, 12)
    word = _multiple(message, _GOLAY)
    return _extend(word, 23) if extended else word


def golay_syndrome(word, *, extended=True):
    """Return the 11-bit remainder with optional whole-word parity at bit 11."""
    _check_bits(word, _golay_length(extended))
    result = _remainder(word & 0x7FFFFF, _GOLAY)
    return result | ((word.bit_count() & 1) << 11) if extended else result


@cache
def _leaders(extended):
    corrections = {}
    for weight in range(4):
        for error in _masks(24 if extended else 23, weight):
            syndrome = golay_syndrome(error, extended=extended)
            _require(syndrome not in corrections, "ambiguous three-error decoding")
            corrections[syndrome] = error
    return MappingProxyType(corrections)


def golay_decode(word, *, extended=True):
    """Return the codeword within distance three or None if there is none.

    Four errors are always detected with the parity bit. Without that bit,
    every received word has a correction and a fourth error can go unnoticed.
    """
    syndrome = golay_syndrome(word, extended=extended)
    correction = _leaders(extended).get(syndrome)
    return None if correction is None else word ^ correction


def _golay_records():
    _require(_remainder((1 << 23) | 1, _GOLAY) == 0, "invalid cyclic generator")
    rows = [golay_encode(1 << i) for i in range(12)]
    _require(all((x & y).bit_count() % 2 == 0 for x in rows for y in rows),
             "Golay generator rows are not mutually orthogonal")
    words = {golay_encode(m) for m in range(1 << 12)}
    _require(len(words) == 4096 and all(golay_syndrome(c) == 0 for c in words),
             "invalid Golay dimension or syndrome")
    counts = Counter(c.bit_count() for c in words)
    _require(counts == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1},
             "unexpected Golay weight distribution")

    # S(c + e) = S(e) for all codewords c. One translate tests every support.
    base = golay_encode(0xA35)
    for weight in range(4):
        for error in _masks(24, weight):
            _require(golay_decode(base ^ error) == base, "Golay correction failed")
    detected = 0
    for error in _masks(24, 4):
        _require(golay_decode(base ^ error) is None, "missed a four-bit error")
        detected += 1
    _require(detected == comb(24, 4) and len(_leaders(True)) == 2325,
             "incomplete Golay error coverage")
    extended = {
        "id": "golay24", "n": 24, "k": 12, "d": 8, "rows": rows,
        "words": len(words), "weights": [[i, counts[i]] for i in sorted(counts)],
        "correctable_masks": len(_leaders(True)), "detected_quads": detected,
    }

    # Puncturing the parity coordinate loses one unit of minimum distance.
    punctured = {c & 0x7FFFFF for c in words}
    _require(len(punctured) == 4096 and min(c.bit_count() for c in punctured if c) == 7,
             "unexpected punctured Golay parameters")
    _require(len(_leaders(False)) == 1 << 11, "incomplete punctured syndrome table")
    received = 0x63
    wrong = golay_decode(received, extended=False)
    _require(received.bit_count() == 4 and wrong == _GOLAY and wrong in punctured
             and (received ^ wrong).bit_count() == 3
             and golay_syndrome(wrong, extended=False) == 0
             and golay_decode(received) is None, "missing miscorrection witness")
    return [extended, {
        "id": "golay23", "n": 23, "k": 12, "d": 7, "generator": _GOLAY,
        "correctable_masks": len(_leaders(False)), "sent": 0, "received": received,
        "decoded": wrong, "residual_syndrome": golay_syndrome(wrong, extended=False),
    }]


def _check_hamming_length(n):
    if type(n) is not int or n not in (7, 15):
        raise ValueError("supported Hamming lengths are 7 and 15")


def hamming_syndrome(word, n):
    """Use the binary expansion of position i+1 as parity-check column i."""
    _check_hamming_length(n)
    _check_bits(word, n)
    result = 0
    while word:
        low_bit = word & -word
        result ^= low_bit.bit_length()
        word ^= low_bit
    return result


def hamming_encode(message, n):
    """Place parity checks at positions 1, 2, 4, ... (one-based)."""
    _check_hamming_length(n)
    _check_bits(message, n - n.bit_length())
    word = 0
    for position in range(1, n + 1):
        if position & (position - 1):
            word |= (message & 1) << (position - 1)
            message >>= 1
    check = hamming_syndrome(word, n)
    for i in range(n.bit_length()):
        word |= ((check >> i) & 1) << ((1 << i) - 1)
    return word


def hamming_decode(word, n):
    """Return the unique codeword at distance at most one."""
    index = hamming_syndrome(word, n)
    return word if index == 0 else word ^ (1 << (index - 1))


def _hamming_record(n):
    k = n - n.bit_length()
    words = {hamming_encode(m, n) for m in range(1 << k)}
    volume = len(words) * (n + 1)
    _require(volume == 1 << n and min(c.bit_count() for c in words if c) == 3,
             "Hamming packing equality failed")
    for c in words:
        _require(hamming_syndrome(c, n) == 0 and hamming_decode(c, n) == c,
                 "invalid Hamming codeword")
        for i in range(n):
            _require(hamming_decode(c ^ (1 << i), n) == c, "single-error correction failed")
    return {"id": f"hamming{n}", "n": n, "k": k, "d": 3, "words": len(words),
            "ball_size": n + 1, "covered": volume, "space": 1 << n}


def _nonperfect_record():
    words = {_extend(hamming_encode(m, 7), 7) for m in range(16)}
    ball = [0] + [1 << i for i in range(8)]
    covered = {c ^ e for c in words for e in ball}
    _require(min(c.bit_count() for c in words if c) == 4
             and len(covered) == 16 * 9 < 256 and 3 not in covered,
             "expected a gap in the radius-one packing")
    return {"id": "hamming8", "n": 8, "k": 4, "d": 4, "covered": len(covered),
            "space": 256, "uncovered_word": 3}


def _gf16_product(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0x13
    return result


def _bch_record(delta):
    """Certify the BCH bound from delta-1 consecutive roots, then measure d."""
    powers = [1]
    for _ in range(15):
        powers.append(_gf16_product(powers[-1], 2))
    _require(powers[15] == 1 and set(powers[:15]) == set(range(1, 16)),
             "invalid primitive element for the BCH code")

    # Closure under squaring gives a binary polynomial. Form it in GF(16).
    roots = sorted({(j << i) % 15 for j in range(1, delta) for i in range(4)})
    coefficients = [1]
    for exponent in roots:
        product = [0] + coefficients
        for i, value in enumerate(coefficients):
            product[i] ^= _gf16_product(powers[exponent], value)
        coefficients = product
    _require(set(coefficients) <= {0, 1}, "BCH generator is not binary")
    g = sum(bit << i for i, bit in enumerate(coefficients))
    _require(_remainder((1 << 15) | 1, g) == 0, "invalid BCH divisor")

    # Each row evaluates the monomials 1, x, ..., x^14 at alpha**j.
    def evaluate(word, exponent):
        value = 0
        while word:
            bit = word & -word
            value ^= powers[((bit.bit_length() - 1) * exponent) % 15]
            word ^= bit
        return value

    _require([j for j in range(15) if evaluate(g, j) == 0] == roots,
             "BCH root set mismatch")
    excluded = 0
    for weight in range(1, delta):
        for mask in _masks(15, weight):
            _require(any(evaluate(mask, j) for j in range(1, delta)),
                     "low-weight support vanishes at all consecutive roots")
            excluded += 1
    _require(excluded == sum(comb(15, i) for i in range(1, delta)),
             "incomplete BCH support check")
    k = 15 - len(roots)
    words = {_multiple(m, g) for m in range(1 << k)}
    distance = min(c.bit_count() for c in words if c)
    _require(len(words) == 1 << k and distance == delta
             and all(_remainder(c, g) == 0 for c in words),
             "unexpected BCH code parameters")
    return {"id": f"bch15_{delta}", "n": 15, "k": k, "d": distance, "delta": delta,
            "modulus": 0x13, "primitive": 2, "generator": g, "roots": roots,
            "words": len(words), "excluded_supports": excluded}


def records():
    """Recompute every binary certificate, raising on any failed identity."""
    return [*_golay_records(), _hamming_record(7), _hamming_record(15),
            _nonperfect_record(), _bch_record(5), _bch_record(7)]


if __name__ == "__main__":
    import json

    for record in records():
        print(json.dumps(record, sort_keys=True))
