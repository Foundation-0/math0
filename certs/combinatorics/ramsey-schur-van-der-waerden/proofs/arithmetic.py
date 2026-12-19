"""Schur partitions and two-colour progressions on the interval [1, n]."""

from copy import deepcopy
from itertools import combinations, combinations_with_replacement, product


# Parameter and first impossible length. A Schur triple allows equal addends.
SCHUR = ((1, 2), (2, 5), (3, 14))
PROGRESSIONS = ((3, 9), (4, 35))


def _masks(n, length):
    """Group forbidden sets of points by their largest member, using one-based bits."""
    masks = [[] for _ in range(n + 1)]
    for z in range(1, n + 1):
        if length is None:
            for x in range(1, z // 2 + 1):
                masks[z].append((1 << x) | (1 << (z - x)) | (1 << z))
        else:
            for d in range(1, (z - 1) // (length - 1) + 1):
                masks[z].append(sum(1 << (z - j * d) for j in range(length)))
    return masks


def _search(r, n, length=None):
    """Depth-first search. Count every labelled prefix, including the empty one."""
    masks = _masks(n, length)
    classes = [0] * r
    counts = [0] * (n + 1)
    witness = []

    def visit(z):
        counts[z - 1] += 1
        if z == n and not witness:
            for x in range(1, n):
                witness.append(next(c for c, bits in enumerate(classes) if bits >> x & 1))
        if z > n:
            return
        for c, bits in enumerate(classes):
            new = bits | (1 << z)
            if any(new & mask == mask for mask in masks[z]):
                continue
            classes[c] = new
            visit(z + 1)
            classes[c] = bits

    visit(1)
    return {"colours": witness, "prefix_counts": counts}


def generate():
    schur = {str(r): _search(r, n) for r, n in SCHUR}
    progressions = {str(k): _search(2, n, k) for k, n in PROGRESSIONS}

    masks = [m for group in _masks(9, 3) for m in group]
    histogram = [0] * (len(masks) + 1)
    for word in range(1 << 9):
        hits = sum((word << 1) & mask in (0, mask) for mask in masks)
        histogram[hits] += 1
    progressions["3"]["histogram"] = histogram
    progressions["3"]["flip"] = {"point": 1, "violations": [[1, 4, 7]]}
    schur["2"]["flip"] = {"point": 3, "violations": [[1, 3, 4]]}
    progressions["3"]["greedy"] = {
        "prefix": [0, 0, 1, 0, 0, 1, 1], "blocks": [[2, 5, 8], [6, 7, 8]],
    }
    schur["2"]["greedy"] = {"prefix": [0, 1, 0], "blocks": [[1, 3, 4], [2, 2, 4]]}

    # Use the recurrence construction for the explicit witnesses at 4, 13 and 40.
    colours = schur["1"]["colours"]
    for r in range(1, 4):
        colours = colours + [r] * (len(colours) + 1) + colours
        if r < 3:
            schur[str(r + 1)]["colours"] = colours
    return {
        "schur": schur,
        "progressions": progressions,
        "recurrence": {"shift": [2, 1], "size": [3, 1], "colours": colours},
    }


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _fields(row, *keys):
    _require(type(row) is dict and row.keys() == set(keys), f"expected fields {keys}")


def _integers(row):
    _require(type(row) is list and all(type(x) is int for x in row), "expected integer list")
    return row


def _tuples(n, length=None):
    """Independent enumeration by combinations, without shifts or bit masks."""
    points = range(1, n + 1)
    if length is None:
        return [(x, y, x + y) for x, y in combinations_with_replacement(points, 2)
                if x + y <= n]
    return [t for t in combinations(points, length)
            if len({b - a for a, b in zip(t, t[1:])}) == 1]


def _violations(colours, tuples):
    return [list(t) for t in tuples if len({colours[i - 1] for i in t}) == 1]


def _check_witness(colours, r, n, tuples):
    _require(len(_integers(colours)) == n and set(colours) == set(range(r)), "bad partition")
    _require(not _violations(colours, tuples), "monochromatic tuple")


def _check_failures(row, tuples):
    change = row["flip"]
    _fields(change, "point", "violations")
    point = change["point"]
    after = row["colours"].copy()
    _require(type(point) is int and 1 <= point <= len(after), "invalid flip")
    after[point - 1] ^= 1
    found = _violations(after, tuples)
    claimed = change["violations"]
    _require(type(claimed) is list and found and found == [_integers(t) for t in claimed],
             "wrong consequences of flip")

    # First-fit always tries colour 0 first. Every choice of 1 needs a reason.
    greedy = row["greedy"]
    _fields(greedy, "prefix", "blocks")
    prefix, blocks = greedy["prefix"], greedy["blocks"]
    n = len(after) - 1
    _check_witness(prefix, 2, n, [t for t in tuples if t[-1] <= n])
    for i, c in enumerate(prefix):
        if c == 1:
            _require(_violations(prefix[:i] + [0], [t for t in tuples if t[-1] == i + 1]),
                     "first-fit skipped a legal colour")
    _require(type(blocks) is list and len(blocks) == 2, "missing obstructions")
    for c, block in enumerate(blocks):
        _require(_violations(prefix + [c], tuples) == [_integers(block)], "wrong obstruction")


def _check_case(row, r, n, length=None, failures=False):
    fields = ["colours", "prefix_counts"]
    if failures:
        fields.extend(["flip", "greedy"])
    if length == 3:
        fields.append("histogram")
    _fields(row, *fields)
    tuples = _tuples(n, length)
    lower = [t for t in tuples if t[-1] < n]
    _check_witness(row["colours"], r, n - 1, lower)
    if failures:
        _check_failures(row, lower)

    # Breadth-first replay. Only a tuple ending at the new point can be new.
    counts = _integers(row["prefix_counts"])
    _require(len(counts) == n + 1 and counts[0] == 1, "bad prefix table")
    prefixes = [()]
    for z in range(1, n + 1):
        tests = [t[:-1] for t in tuples if t[-1] == z]
        prefixes = [p + (c,) for p in prefixes for c in range(r)
                    if not any(all(p[x - 1] == c for x in t) for t in tests)]
        _require(len(prefixes) == counts[z], f"wrong prefix count at {z}")
    _require(not prefixes, "upper bound has a counterexample")

    if length == 3:
        histogram = [0] * (len(tuples) + 1)
        for word in product(range(2), repeat=n):
            histogram[len(_violations(word, tuples))] += 1
        _require(histogram[0] == 0 and sum(histogram) == 512 and
                 histogram == _integers(row["histogram"]), "wrong progression histogram")


def _check_recurrence(rule, schur):
    """For every n >= 1 copy each old class by a shift s = 2n+1.

    Two original points sum to at most 2n < s+1, so cannot reach the copy.
    A mixed sum lies above s and subtracting s would recover an old triple.
    Two copied points sum to at least 2(s+1) > s+n. The new class [n+1,s]
    has minimum sum 2(n+1) > s. Hence S(r+1) >= 3 S(r) + 1.
    """
    _fields(rule, "shift", "size", "colours")
    # A pair [a,b] denotes a*n+b. Compare at n=1 and then compare slopes.
    def larger(left, right):
        return sum(left) > sum(right) and left[0] >= right[0]

    shift, size = _integers(rule["shift"]), _integers(rule["size"])
    _require(len(shift) == 2 and size == [3, 1], "wrong interval rule")
    a, b = shift
    _require([a + 1, b] == size, "copy must end at 3n+1")
    _require(larger([a, b + 1], [2, 0]), "original sums may reach the copy")
    _require(larger([2 * a, 2 * b + 2], size), "copied sums may stay in range")
    _require(larger([2, 2], shift), "middle interval may contain a sum")
    for r in range(1, 4):
        old = schur[str(r)]["colours"]
        new = schur[str(r + 1)]["colours"] if r < 3 else rule["colours"]
        n = len(old)
        s = shift[0] * n + shift[1]
        end = size[0] * n + size[1]
        _check_witness(new, r + 1, end, _tuples(end))
        _require(new[:n] == new[s:] == old and set(new[n:s]) == {r}, "wrong copy or gap")


def verify(data):
    _fields(data, "schur", "progressions", "recurrence")
    schur, progressions = data["schur"], data["progressions"]
    _fields(schur, "1", "2", "3")
    _fields(progressions, "3", "4")
    for r, n in SCHUR:
        _check_case(schur[str(r)], r, n, failures=(r == 2))
    _check_recurrence(data["recurrence"], schur)
    for k, n in PROGRESSIONS:
        _check_case(progressions[str(k)], 2, n, k, failures=(k == 3))


def mutations(data):
    """One edit at a time, covering witnesses, refutations and failure cases."""
    for family in ("schur", "progressions"):
        for parameter, row in data[family].items():
            label = f"{family} {parameter}"
            if len(row["colours"]) > 1:
                bad = deepcopy(data)
                bad[family][parameter]["colours"][-1] ^= 1
                yield label + " recoloured witness", bad
            bad = deepcopy(data)
            bad[family][parameter]["prefix_counts"][-1] = 1
            yield label + " surviving extension", bad
            if "flip" in row:
                bad = deepcopy(data)
                bad[family][parameter]["flip"]["violations"][0][-1] -= 1
                yield label + " wrong triple", bad
                bad = deepcopy(data)
                bad[family][parameter]["greedy"]["blocks"].reverse()
                yield label + " swapped greedy obstructions", bad
    bad = deepcopy(data)
    counts = bad["progressions"]["3"]["histogram"]
    counts[1] -= 1
    counts[2] += 1
    yield "redistributed progression counts", bad
    for key in ("shift", "size", "colours"):
        bad = deepcopy(data)
        bad["recurrence"][key][-1] ^= 1
        yield "altered recurrence " + key, bad
