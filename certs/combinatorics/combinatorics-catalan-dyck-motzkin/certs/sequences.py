"""Integer moment sequences and peak refinements computed in separate ways."""

from fractions import Fraction
from math import comb


def segner(limit):
    numbers = [1]
    for n in range(limit):
        numbers.append(sum(numbers[k] * numbers[n-k] for k in range(n + 1)))
    return numbers


def motzkin_walks(limit):
    """Transfer counts at each height, with an absorbing forbidden region."""
    layer = [1]
    returns = [1]
    for _ in range(limit):
        new = [0] * (len(layer) + 1)
        for height, count in enumerate(layer):
            new[height + 1] += count
            new[height] += count
            if height:
                new[height - 1] += count
        layer = new
        returns.append(layer[0])
    return returns


def motzkin_exhaustive(n):
    """Grow each admissible word once. Prune when the remaining drops cannot suffice."""
    stack = [("", 0)]
    while stack:
        word, level = stack.pop()
        left = n - len(word)
        if left == 0:
            if level:
                raise ValueError("unfinished Motzkin word")
            yield word
            continue
        if level:
            stack.append((word + "D", level - 1))
        if level < left:
            stack.append((word + "H", level))
        if level + 1 < left:
            stack.append((word + "U", level + 1))


def count_distinct(n, words):
    seen = set()
    for word in words:
        if len(word) != n or word in seen or set(word) - set("UHD"):
            raise ValueError("invalid or duplicate Motzkin word")
        height = 0
        for step in word:
            height += (step == "U") - (step == "D")
            if height < 0:
                raise ValueError("negative Motzkin prefix")
        if height:
            raise ValueError("nonzero Motzkin endpoint")
        seen.add(word)
    return len(seen)


def check_catalan(n, value):
    central = comb(2*n, n)
    difference = central - (comb(2*n, n-1) if n else 0)
    if value != Fraction(central, n+1) or value != difference:
        raise ValueError(f"Catalan disagreement at {n}")
    return difference


def check_motzkin(n, cat, mot, count):
    even = sum(comb(n, 2*k) * cat[k] for k in range(n//2 + 1))
    direct = sum(comb(n, k) * mot[k] for k in range(n+1))
    inverse = sum((-1)**(n-k) * comb(n, k) * cat[k+1] for k in range(n+1))
    if even != mot[n] or direct != cat[n+1] or inverse != mot[n]:
        raise ValueError(f"binomial transform at {n}")
    if count is not None and count != mot[n]:
        raise ValueError(f"Motzkin enumeration at {n}")
    return even, direct, inverse


def moments(limit=40, exhaustive=14):
    cat = segner(limit + 1)
    mot = motzkin_walks(limit)
    rows = []
    for n, c in enumerate(cat):
        difference = check_catalan(n, c)
        row = dict(n=n, catalan=c, reflection_difference=difference)
        if n <= limit:
            count = None
            if n <= exhaustive:
                count = count_distinct(n, motzkin_exhaustive(n))
                row["enumerated_motzkin"] = count
            even, direct, inverse = check_motzkin(n, cat, mot, count)
            row.update(motzkin=mot[n], even_transform=even, binomial=direct,
                       signed_inverse=inverse, segner_next=cat[n+1])
        rows.append(row)
    return cat, mot, rows


def peak_rows(limit):
    """Transfer over (height, last step, peaks) without generating Dyck words."""
    current = {(0, False, 0): 1}
    yield [1]
    for length in range(1, 2*limit + 1):
        nxt = {}
        for (h, up, peaks), count in current.items():
            # A rise must still leave room to descend to zero.
            if h + 1 <= 2*limit - length:
                key = (h+1, True, peaks)
                nxt[key] = nxt.get(key, 0) + count
            if h:
                key = (h-1, False, peaks + int(up))
                nxt[key] = nxt.get(key, 0) + count
        current = nxt
        if length % 2 == 0:
            yield [current.get((0, False, k), 0) for k in range(1, length//2 + 1)]


def check_peaks(n, coeffs, total, words=None):
    formula = ([Fraction(comb(n, k) * comb(n, k-1), n) for k in range(1, n+1)]
               if n else [Fraction(1)])
    if coeffs != formula or coeffs != coeffs[::-1] or sum(coeffs) != total:
        raise ValueError(f"Narayana coefficients at {n}")
    if words is not None:
        hist = [0] * len(coeffs)
        for word in words:
            peaks = word.count("UD")
            if not (1 <= peaks <= n or n == peaks == 0):
                raise ValueError("peak range")
            hist[peaks-1 if n else 0] += 1
        if hist != coeffs:
            raise ValueError(f"peak enumeration at {n}")


def mutations():
    # Preserve symmetry and row sum in the first mutant.
    faults = [
        lambda: check_peaks(4, [2, 5, 5, 2], 14),
        lambda: check_peaks(3, [1, 3, 1], 6),
        lambda: check_peaks(2, [1, 1], 2, {"UDUD"}),
        lambda: check_catalan(4, 15),
        lambda: count_distinct(2, ["HH", "HH"]),
        lambda: count_distinct(2, ["DU"]),
        lambda: count_distinct(2, ["UH"]),
        lambda: count_distinct(2, ["HX"]),
        lambda: count_distinct(2, ["H"]),
        lambda: check_motzkin(2, [1, 1, 2, 5], [1, 1, 2], 3),
        lambda: check_motzkin(2, [1, 1, 2, 5], [1, 1, 3], 3),
        lambda: check_motzkin(2, [1, 1, 3, 5], [1, 1, 2], 2),
        lambda: check_motzkin(2, [1, 1, 2, 4], [1, 1, 2], 2),
    ]
    for i, fault in enumerate(faults):
        try:
            fault()
        except ValueError:
            continue
        raise RuntimeError(f"sequence mutation {i} survived")
    return len(faults)
