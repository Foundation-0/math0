"""Exhaustive first-hit reflection, occupation and strict ballot certificates."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def balanced_words(n):
    for rises in combinations(range(2*n), n):
        word = ["D"] * (2*n)
        for i in rises:
            word[i] = "U"
        yield "".join(word)


def occupation(word):
    """A step is below the axis when its open segment is below."""
    if set(word) - {"U", "D"}:
        raise ValueError("invalid balanced path alphabet")
    height = minimum = below = 0
    for step in word:
        end = height + (1 if step == "U" else -1)
        below += (height + end < 0)
        height = end
        minimum = min(minimum, height)
    if height or below % 2:
        raise ValueError("unbalanced word or odd occupation")
    return minimum, below // 2


def reflect(word):
    """Keep the step reaching -1 and interchange U and D after it."""
    height = 0
    for hit, step in enumerate(word, 1):
        height += 1 if step == "U" else -1
        if height == -1:
            return hit, word[:hit] + word[hit:].translate(_SWAP)
    raise ValueError("no hit at -1")


_SWAP = str.maketrans("UD", "DU")


def validate_pair(word, hit, image):
    # Check the cut from the target side. The two heights add to -2 from
    # the cut onwards. This pins down every edge of the reflected suffix.
    if set(word + image) - {"U", "D"}:
        raise ValueError("invalid reflection alphabet")
    if not 1 <= hit <= len(word) or len(image) != len(word):
        raise ValueError("reflection size")
    left = right = 0
    for i, (x, y) in enumerate(zip(word, image), 1):
        left += 1 if x == "U" else -1
        right += 1 if y == "U" else -1
        if i < hit and (right < 0 or right != left):
            raise ValueError("first hit")
        if i == hit and (right != -1 or left != -1):
            raise ValueError("reflection height")
        if i > hit and left + right != -2:
            raise ValueError("suffix")
    if left != 0 or right != -2 or reflect(image) != (hit, word):
        raise ValueError("inverse reflection")


def check_cover(images, bad, targets):
    if len(images) != bad or set(images) != targets:
        raise ValueError("reflection collision or incomplete image")


def check_occupation(n, histogram, catalan):
    if histogram != [catalan] * (n+1):
        raise ValueError(f"Chung-Feller discrepancy at {n}")


def reflection(n, dyck, catalan):
    # Construct the entire codomain independently, even for the empty case.
    targets = {"".join(t) for t in product("UD", repeat=2*n) if t.count("U") == n-1}
    histogram = [0] * (n+1)
    images = {}
    good = set()
    total = bad = 0
    for word in balanced_words(n):
        total += 1
        minimum, k = occupation(word)
        histogram[k] += 1
        if minimum == 0:
            good.add(word)
            continue
        bad += 1
        hit, image = reflect(word)
        validate_pair(word, hit, image)
        images[image] = (word, hit)
    check_cover(images, bad, targets)
    check_occupation(n, histogram, catalan)
    if (total != comb(2*n, n) or total != len(good) + bad or
            bad != (comb(2*n, n-1) if n else 0) or good != dyck or len(good) != catalan):
        raise ValueError(f"reflection counts at {n}")
    row = dict(n=n, balanced=total, good=len(good), bad=bad, targets=len(targets),
               collisions=bad-len(images), missed=len(targets - images.keys()),
               chung_feller=histogram)
    return row, images


def check_ballot(p, q, total, strict, weak):
    ways = comb(p+q, p)
    if total != ways or strict != Fraction((p-q)*ways, p+q):
        raise ValueError(f"strict ballot count at {p},{q}")
    if weak != Fraction((p-q+1)*ways, p+1) or (p == q and strict != 0):
        raise ValueError(f"ballot boundary at {p},{q}")


def ballots(limit=10):
    """Count every vote ordering, retaining failed prefixes and final ties."""
    counts = {(p, q): [0, 0, 0] for p in range(1, limit+1) for q in range(p+1)}

    def visit(p, q, least):
        if p and p >= q:
            count = counts[p, q]
            count[0] += 1
            count[1] += least > 0
            count[2] += least >= 0
        if p < limit:
            visit(p+1, q, min(least, p+1-q))
        if q < limit:
            visit(p, q+1, min(least, p-q-1))

    visit(0, 0, 1)
    for (p, q), (total, strict, weak) in counts.items():
        check_ballot(p, q, total, strict, weak)
        yield dict(p=p, q=q, total=total, strict=strict, weak=weak)


def mutations():
    faults = [
        lambda: reflect("UUDD"),
        lambda: occupation("DUU"),
        lambda: occupation("UX"),
        lambda: validate_pair("XU", 1, "XD"),
        lambda: validate_pair("DUDU", 3, "DUDD"),  # second hit
        lambda: validate_pair("DUDU", 1, "DUDD"),  # right endpoint, wrong suffix
        lambda: validate_pair("UDDU", 3, "UDDU"),
        lambda: check_cover({"DD": 1}, 2, {"DD"}),
        lambda: check_cover({"DU": 1}, 1, {"DD"}),
        lambda: check_occupation(2, [2, 1, 3], 2),
        lambda: check_ballot(3, 3, 20, 5, 5),  # weak count substituted
        lambda: check_ballot(3, 2, 10, 3, 5),
        lambda: check_ballot(2, 2, 6, 0, 1),
    ]
    for i, fault in enumerate(faults):
        try:
            fault()
        except ValueError:
            continue
        raise RuntimeError(f"path mutation {i} survived")
    return len(faults)
