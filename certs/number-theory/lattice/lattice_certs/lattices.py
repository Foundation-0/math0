"""Lattice certificates in integer coordinates, with no real approximations."""

from array import array
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm

from .gram import bareiss, dot, dual_gram, gram, require, sphere


def _edge(n, i, j, step=1):
    row = [0] * n
    row[i] = step
    row[j] = -step
    return row


def _bits(mask):
    return [(mask >> i) & 1 for i in range(24)]


def _bases(generators):
    """Each entry consists of the row numerators and the squared denominator."""
    a = [_edge(3, i, i + 1) for i in range(2)]
    d = [_edge(4, i, i + 1) for i in range(3)] + [[0, 0, 0, 2]]
    e = [[1] * 8] + [_edge(8, i, i + 1, 2) for i in range(1, 7)] + [[0] * 7 + [4]]
    leech = [[1] * 23 + [-3]]
    leech.extend([2 * b for b in _bits(word)] for word in generators[1:])
    leech.extend(_edge(24, i, 23, 4) for i in range(12, 23))
    leech.append([0] * 23 + [8])
    return {"A2": (a, 1), "D4": (d, 1), "E8": (e, 4), "Leech": (leech, 8)}


def _golay(generators):
    words = {0}
    for i, row in enumerate(generators):
        require(row.bit_count() % 2 == 0, "Golay parity error")
        require(row == ((0xAE3 << i) | (1 << 23)), "unexpected cyclic Golay row")
        require(all((row & other).bit_count() % 2 == 0 for other in generators[:i+1]),
                "Golay rows are not orthogonal over F2")
        words.update({row ^ w for w in words})
    require(len(words) == 1 << 12, "Golay rank is not 12")
    require((1 << 24) - 1 in words, "missing all-ones word")
    weights = Counter(w.bit_count() for w in words)
    require(weights == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1},
            "wrong Golay weight distribution")
    return {bytes(_bits(w)) for w in words}, weights


# In the shell and basis, each coordinate fits in one signed byte. Applying
# the tables to 24 bytes at once avoids 24 Python iterations per contact.
# Adding 256 preserves all congruences. A saturated square causes rejection.
_PARITY = bytes(i % 2 for i in range(256))
_RESIDUE = bytes(i // 2 % 2 for i in range(256))
_SQUARE = bytes(min(255, min(i, 256 - i) ** 2) for i in range(256))


def _leech_norm(y, words):
    """Check the coupled residue and sum conditions, then return the raw norm."""
    m = y[0] & 1
    require(sum(y.translate(_PARITY)) == 24 * m, "mixed Leech parity")
    require(y.translate(_RESIDUE) in words, "Leech residue outside Golay")
    require(sum(y) % 8 == 4 * m, "wrong Leech coordinate sum")
    squared = sum(y.translate(_SQUARE))
    require(squared < 255, "coordinate outside short-vector domain")
    return squared


def check_lattice_witnesses(witnesses):
    """Validate the generator rows, a Leech contact and all claimed determinants."""
    require(len(witnesses) == 41 and all(type(x) is int for x in witnesses[:41]),
            "incomplete or nonintegral lattice witness")
    generators = witnesses[:12]
    words, weights = _golay(generators)
    sample = witnesses[12:36]
    require(all(abs(x) <= 4 for x in sample), "oversized Leech contact")
    require(_leech_norm(array("b", sample).tobytes(), words) == 32,
            "wrong Leech contact norm")
    data = {}
    for name, (rows, scale) in _bases(generators).items():
        matrix = gram(rows, scale)
        det = bareiss(matrix)
        require(all(row[i] % 2 == 0 for i, row in enumerate(matrix)), "odd norm")
        data[name] = {"basis": rows, "scale": scale, "gram": matrix,
                      "det": det, "even": True}
    unit = Fraction(data["A2"]["det"], 2 ** 2)
    claims = [unit.numerator, unit.denominator, data["D4"]["det"],
              data["E8"]["det"], data["Leech"]["det"]]
    require(claims == list(witnesses[36:41]) == [3, 4, 4, 1, 1], "wrong Gram determinant")

    # These inclusions are equalities by the Gram determinants and ambient indices.
    require(all(sum(row) == 0 for row in data["A2"]["basis"]), "A2 plane")
    require(all(sum(row) % 2 == 0 for row in data["D4"]["basis"]), "D4 parity")
    for row in data["E8"]["basis"]:
        require(len({x % 2 for x in row}) == 1 and sum(row) % 4 == 0, "E8 coset")
    for row in data["Leech"]["basis"]:
        _leech_norm(array("b", row).tobytes(), words)
    # The all-ones word absorbs the residue carry when adding two odd rows.
    # Each parity and codeword leaves 23 free high bits modulo eight.
    indices = {"D4": 2, "E8": 4 ** 8 // (2 * 2 ** 7),
               "Leech": 8 ** 24 // (2 * len(words) * 2 ** 23)}
    for name, index in indices.items():
        entry = data[name]
        require(index ** 2 == entry["det"] * entry["scale"] ** len(entry["basis"]),
                "basis index does not exhaust residue classes")
    return data, words, weights


def _small_shell(entry, bound):
    """Enumerate coefficients by positive rational squares and check every row."""
    theta = [0] * (1 + bound // 2)
    shell = []
    columns = list(zip(*entry["basis"]))
    for norm, coeffs in sphere(entry["gram"], bound):
        require(norm % 2 == 0, "odd squared length in even lattice")
        theta[norm // 2] += 1
        if norm == 2:
            shell.append(tuple(dot(coeffs, col) for col in columns))
    require(theta[0] == 1 and len(set(shell)) == len(shell), "duplicate shell vector")
    scale = entry["scale"]
    require(all(dot(x, x) == 2 * scale for x in shell), "bad root norm")
    rows = [Counter(dot(x, y) for y in shell) for x in shell]
    require(rows and all(row == rows[0] for row in rows), "inhomogeneous shell")
    return {Fraction(k, 2 * scale): v for k, v in rows[0].items()}, theta


def leech_theta(weights):
    """Count all vectors of squared norm <= 10, independently of the shell.

    For each residue pattern, permute the w marked coordinates to the front.
    The state records raw squared length and coordinate sum modulo eight.
    """
    counts = [0] * 6
    for m in range(2):
        for w, multiplicity in weights.items():
            states = {(0, 0): 1}
            for i in range(24):
                residue = m + 2 * (i < w)
                choices = range(-8 + residue, 9, 4)
                updated = Counter()
                for (norm, total), count in states.items():
                    for x in choices:
                        if norm + x * x <= 80:
                            updated[norm + x * x, (total + x) % 8] += count
                states = updated
            for (norm, total), count in states.items():
                if total == 4 * m:
                    require(norm % 16 == 0, "noneven Leech length")
                    counts[norm // 16] += multiplicity * count
    require(counts[:3] == [1, 0, 196560], "wrong Leech minimum")
    return counts


def _contacts(words, octads):
    """Generate one contact at a time in the three disjoint shapes."""
    zero = array("b", [0]) * 24
    for i, j in combinations(range(24), 2):
        for a, b in product((-4, 4), repeat=2):
            y = zero[:]
            y[i], y[j] = a, b
            yield "pair", y
    patterns = [s for s in product((-2, 2), repeat=8) if s.count(-2) % 2 == 0]
    for support in octads:
        for signs in patterns:
            y = zero[:]
            for i, value in zip(support, signs, strict=True):
                y[i] = value
            yield "octad", y
    for word in words:
        signs = array("b", (1 - 2 * b for b in word))
        for i in range(24):
            y = signs[:]
            y[i] *= -3
            yield "odd", y


def _leech_profile(octads, nwords, size):
    """Recover every row from the second and fourth moments in raw coordinates.

    Sign flips on a codeword preserve all three families by self-orthogonality
    and linearity. A monomial having odd powers on 1 to 4 coordinates therefore
    sums to zero, since the dual code has minimum weight eight.
    """
    singles = Counter(i for support in octads for i in support)
    pairs = Counter(ij for support in octads for ij in combinations(support, 2))
    require(len(singles) == 24 and set(singles.values()) == {253}, "octad degrees")
    require(len(pairs) == 276 and set(pairs.values()) == {77}, "octad codegrees")
    # Contributions from pairs, signed octads, then the 24 choices of odd offset.
    m2 = 23 * 4 * 16 + 253 * 128 * 4 + nwords * (23 + 9)
    m4 = 23 * 4 * 256 + 253 * 128 * 16 + nwords * (23 + 81)
    m22 = 4 * 256 + 77 * 128 * 16 + nwords * (22 + 18)
    require(m4 == 3 * m22 and 24 * m2 == 32 * size, "anisotropic Leech moments")
    # Integrality and minimum 4 applied to x±y leave only 0, ±1/4, ±1/2
    # and ±1. Subtract the two endpoints and fold by antipodal symmetry.
    a = (Fraction(m2, 32) - 2) * 8
    b = (Fraction(m4, 32 ** 2) - 2) * 128
    half = (b - a) / 12
    quarter = a - 4 * half
    require(quarter.denominator == half.denominator == 1, "nonintegral profile")
    row = {0: size - 2 * (1 + int(quarter) + int(half))}
    for sign in (-1, 1):
        row[sign] = 1
        row[Fraction(sign, 2)] = int(half)
        row[Fraction(sign, 4)] = int(quarter)
    return row


def _leech_shell(words, sample, size):
    octads = [tuple(i for i, bit in enumerate(w) if bit)
              for w in words if sum(w) == 8]
    nonzero = [(i, x) for i, x in enumerate(sample) if x]
    seen = set()
    shapes, observed = Counter(), Counter()
    for shape, y in _contacts(words, octads):
        packed = y.tobytes()
        require(_leech_norm(packed, words) == 32, "wrong Leech squared length")
        seen.add(packed)
        shapes[shape] += 1
        observed[sum(x * y[i] for i, x in nonzero)] += 1
    require(shapes == {"pair": 1104, "octad": 97152, "odd": 98304},
            "unexpected Leech shape counts")
    require(len(seen) == size == sum(shapes.values()), "incomplete Leech shell")
    require(array("b", sample).tobytes() in seen, "Leech contact absent")
    row = _leech_profile(octads, len(words), size)
    require(row == {Fraction(k, 32): v for k, v in observed.items()},
            "Leech contact sample disagrees with tensor moments")
    return row, dict(shapes)


def _design(row, n, strength):
    """Summing over the rows gives the double moments for the design criterion."""
    size = sum(row.values())
    average = Fraction(1)
    for k in range(1, strength + 2):
        target = 0
        if k % 2 == 0:
            average *= Fraction(k - 1, n + k - 2)
            target = size * average
        moment = sum(count * angle ** k for angle, count in row.items())
        require((moment == target) == (k <= strength), "wrong spherical design strength")


def certify_lattices(witnesses):
    """Return JSON-compatible certificates and two even-power theta prefixes."""
    data, words, weights = check_lattice_witnesses(witnesses)
    leech_counts = leech_theta(weights)
    specs = {"A2": (6, 5, Fraction(4, 3)), "D4": (24, 5, 4),
             "E8": (240, 7, 256), "Leech": (196560, 11, 4 ** 24)}
    for name, (size, strength, hermite) in specs.items():
        entry = data[name]
        n = len(entry["gram"])
        inverse = dual_gram(entry["gram"])
        self_dual = lcm(*(x.denominator for line in inverse for x in line)) == 1
        require(self_dual == (entry["det"] == 1), "wrong dual integrality")
        minimum = 4 if name == "Leech" else 2
        power = Fraction(minimum ** n, entry["det"])
        require(power == hermite, "wrong Hermite power")
        if name == "Leech":
            row, entry["shapes"] = _leech_shell(words, witnesses[12:36], leech_counts[2])
        else:
            row, counts = _small_shell(entry, 10 if name == "E8" else 2)
            if name == "E8":
                e8_counts = counts
        require(sum(row.values()) == size and row[1] == row[-1] == 1,
                "wrong contact count")
        require(max(t for t in row if t < 1) == Fraction(1, 2), "wrong contact angle")
        _design(row, n, strength)
        entry.update(dual_gram=[[str(x) for x in line] for line in inverse],
                     self_dual=self_dual, minimum_squared=minimum,
                     hermite_power=str(power), design_strength=strength,
                     angles=[str(t) for t in sorted(row) if t != 1],
                     profile={str(t): row[t] for t in sorted(row)}, kissing=size)
    a2 = data["A2"]
    unit = [[Fraction(x, 2) for x in line] for line in a2["gram"]]
    unit_det = Fraction(a2["det"], 4)
    unit_min = Fraction(a2["minimum_squared"], 2)
    require(unit[0][0] == unit_min == 1 and unit_min**2 / unit_det == Fraction(4, 3),
            "A2 scale invariance")
    a2["unit"] = {
        "scale": 2,
        "gram": [[str(x) for x in line] for line in unit],
        "dual_gram": [[str(x) for x in line] for line in dual_gram(unit)],
        "det": str(unit_det),
        "hermite_power": str(unit_min**2 / unit_det),
        "minimum_squared": a2["minimum_squared"] // 2,
        "even": False,
    }
    data["Golay"] = {"length": 24, "dimension": 12, "self_dual": True,
                     "size": len(words), "distance": min(w for w in weights if w),
                     "weights": {str(w): count for w, count in sorted(weights.items())}}
    return data, e8_counts, leech_counts
