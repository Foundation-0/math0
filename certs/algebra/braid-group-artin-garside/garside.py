"""Classical left normal forms. Simple factors are one-based permutations."""

from itertools import permutations, product


def _swap(p, i):
    """Multiply the permutation p on the right by (i, i+1)."""
    return p[:i-1] + (p[i], p[i-1]) + p[i+1:]


def _move(left, right):
    """Move one initial generator of right onto left, keeping both simple."""
    for i in range(1, len(left)):
        if left[i-1] < left[i] and right.index(i) > right.index(i+1):
            # Left multiplication swaps values, right multiplication positions.
            tail = list(right)
            tail[right.index(i)] = i+1
            tail[right.index(i+1)] = i
            return _swap(left, i), tuple(tail)
    return None


def normal(n, word):
    """Return (Delta power, proper simple factors) for a signed Artin word."""
    if type(n) is not int or n < 2:
        raise ValueError("expected at least two strands")
    unit = tuple(range(1, n+1))
    delta = unit[::-1]
    power = 0
    factors = []
    # A negative letter becomes Delta^-1 times its positive left complement.
    # Each inverse Delta to the right flips the current generator index.
    for letter in reversed(tuple(word)):
        if type(letter) is not int or not 0 < abs(letter) < n:
            raise ValueError("invalid signed generator")
        i = n - abs(letter) if power % 2 else abs(letter)
        if letter < 0:
            power -= 1
            factor = _swap(delta, i)
        else:
            factor = _swap(unit, i)
        if factor != unit:
            factors.append(factor)
    factors.reverse()

    # After a move, all pairs strictly before the preceding pair remain greedy.
    k = 0
    while k + 1 < len(factors):
        pair = _move(factors[k], factors[k+1])
        if pair is None:
            k += 1
            continue
        factors[k], factors[k+1] = pair
        if factors[k+1] == unit:
            del factors[k+1]
        k = max(0, k-1)

    prefix = 0
    while prefix < len(factors) and factors[prefix] == delta:
        prefix += 1
    return power + prefix, tuple(factors[prefix:])


def is_normal(n, form):
    """Check shape, properness and left-weighting independently of _move."""
    if type(n) is not int or n < 2 or type(form) is not tuple or len(form) != 2:
        return False
    power, factors = form
    if type(power) is not int or type(factors) is not tuple:
        return False
    unit = tuple(range(1, n+1))
    finishes = set(range(1, n))
    for p in factors:
        if type(p) is not tuple or len(p) != n or any(type(v) is not int for v in p):
            return False
        if tuple(sorted(p)) != unit or p in (unit, unit[::-1]):
            return False
        pos = {v: j for j, v in enumerate(p)}
        starts = {i for i in range(1, n) if pos[i] > pos[i+1]}
        if not starts <= finishes:
            return False
        finishes = {j for j in range(1, n) if p[j-1] > p[j]}
    return True


def _lift(p):
    """Reverse a list of adjacent inversion removals to lift a simple braid."""
    swaps = []
    row = list(p)
    for value in range(1, len(row)+1):
        for i in range(row.index(value), value-1, -1):
            row[i-1], row[i] = row[i], row[i-1]
            swaps.append(i)
    return tuple(reversed(swaps))


def expand(n, form):
    """Write a left normal form as a signed Artin word."""
    if not is_normal(n, form):
        raise ValueError("invalid left normal form")
    power, factors = form
    delta = tuple(i for j in reversed(range(1, n)) for i in range(1, j+1))
    if power < 0:
        delta = tuple(-i for i in reversed(delta))
    return delta * abs(power) + tuple(i for p in factors for i in _lift(p))


def self_test():
    """Check every simple lift and short signed words, including inverses."""
    simples = words = 0
    for n in range(2, 7):
        unit = tuple(range(1, n+1))
        for p in permutations(unit):
            expected = (0, (p,))
            if p == unit or p == unit[::-1]:
                expected = (int(p != unit), ())
            word = _lift(p)
            inversions = sum(a > b for j, b in enumerate(p) for a in p[:j])
            if len(word) != inversions or normal(n, word) != expected:
                raise ArithmeticError(f"simple lift failed for {p}")
            simples += 1
        alphabet = tuple(i for i in range(1-n, n) if i)
        for length in range(4):
            for word in product(alphabet, repeat=length):
                form = normal(n, word)
                if normal(n, expand(n, form)) != form:
                    raise ArithmeticError(f"round trip failed for {n}, {word}")
                inverse = tuple(-i for i in reversed(word))
                if normal(n, word + inverse) != (0, ()):
                    raise ArithmeticError(f"inverse failed for {n}, {word}")
                words += 1

    a, b = (2, 1, 3), (1, 3, 2)
    invalid = (
        (False, ()), (1, ((1, 2, 3),)), (0, ((3, 2, 1),)),
        (0, ((1, 2, 2),)), (0, (a, b)), (0, ((2, True, 3),)),
    )
    for form in invalid:
        try:
            expand(3, form)
        except ValueError:
            continue
        raise ArithmeticError(f"invalid form accepted {form}")
    return {"simples": simples, "signed_words": words, "invalid_forms": len(invalid)}
