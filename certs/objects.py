"""Four independent object generators with bijection and crossing checks."""

from itertools import combinations
from math import comb


class ObjectError(ValueError):
    """An object, inverse map or enumeration violates its certificate."""


def _dyck(n):
    """Extend only legal prefixes, with separate quotas for each step."""
    def extend(prefix, up, down):
        if down == n:
            yield prefix
            return
        if up < n:
            yield from extend(prefix + "U", up + 1, down)
        if down < up:
            yield from extend(prefix + "D", up, down + 1)

    yield from extend("", 0, 0)


def _validate_words(n, paths):
    words = set()
    for path in paths:
        if len(path) != 2 * n or path in words:
            raise ObjectError("wrong Dyck length or repeated path")
        reduced = path
        while "UD" in reduced:
            reduced = reduced.replace("UD", "")
        if reduced:
            raise ObjectError("path fails adjacent peak cancellation")
        words.add(path)
    return words


def _trees(n):
    """Graft a new rightmost leaf. Deleting it contracts a unique parent."""
    if n == 0:
        yield ()
        return

    def graft(subtree):
        yield (subtree, ())
        if subtree:
            left, right = subtree
            for replacement in graft(right):
                yield (left, replacement)

    for tree in _trees(n - 1):
        yield from graft(tree)


def _tree_word(tree):
    """Preorder with the last leaf suppressed."""
    def visit(node):
        if node == ():
            return "D"
        if not isinstance(node, tuple) or len(node) != 2:
            raise ObjectError("a full tree needs two children per internal node")
        return "U" + visit(node[0]) + visit(node[1])

    return visit(tree)[:-1]


def _decode_tree(word):
    forest = []
    for symbol in reversed(word + "D"):
        if symbol == "D":
            forest.append(())
        elif symbol == "U" and len(forest) >= 2:
            forest.append((forest.pop(), forest.pop()))
        else:
            raise ObjectError("missing preorder children")
    if len(forest) != 1:
        raise ObjectError("preorder did not produce one tree")
    return forest[0]


def _triangulations(n):
    """Choose n-1 compatible interior diagonals in increasing order."""
    last = n + 1
    diagonals = [(a, b) for a in range(last) for b in range(a + 2, last + 1)
                 if (a, b) != (0, last)]
    # Earlier endpoint pairs precede later ones lexicographically.
    # A later pair (c,d) crosses (a,b) precisely when a < c < b < d.
    conflicts = {(a, b): {(c, d) for c, d in diagonals if a < c < b < d}
                 for a, b in diagonals}

    def choose(options, missing, chosen):
        if not missing:
            yield frozenset(chosen)
            return
        for index in range(len(options) - missing + 1):
            chord = options[index]
            forbidden = conflicts[chord]
            rest = [edge for edge in options[index + 1:] if edge not in forbidden]
            yield from choose(rest, missing - 1, chosen + [chord])

    yield from choose(diagonals, max(0, n - 1), [])


def _polygon_word(chords, last):
    """Read the triangle incident to each base. The formal digon is empty."""
    edges = chords.union((i, i + 1) for i in range(last))

    def read(a, b):
        if b == a + 1:
            return ""
        tips = [k for k in range(a + 1, b) if (a, k) in edges and (k, b) in edges]
        if len(tips) != 1:
            raise ObjectError("base does not determine a unique triangle")
        tip = tips[0]
        return "U" + read(a, tip) + "D" + read(tip, b)

    return read(0, last)


def _decode_polygon(word):
    """A first return at step 2r places the triangle tip r vertices ahead."""
    chords = set()

    def split(a, part):
        if not part:
            return
        b = a + 1 + len(part) // 2
        height = 0
        for index, step in enumerate(part, 1):
            height += 1 if step == "U" else -1
            if height == 0:
                tip = a + index // 2
                if tip > a + 1:
                    chords.add((a, tip))
                if b > tip + 1:
                    chords.add((tip, b))
                split(a, part[1:index - 1])
                split(tip, part[index:])
                return
        raise ObjectError("polygon code has no return")

    split(0, word)
    return frozenset(chords)


def _partitions(n):
    """Label blocks in order of first occurrence by restricted growth."""
    def append(labels, blocks):
        if len(labels) == n:
            yield labels
            return
        for label in range(blocks):
            yield from append(labels + (label,), blocks)
        yield from append(labels + (blocks,), blocks + 1)

    yield from append((), 0)


def _crosses(labels):
    for a, b, c, d in combinations(range(len(labels)), 4):
        if labels[a] == labels[c] and labels[b] == labels[d] and labels[a] != labels[b]:
            return True
    return False


def _bell(n):
    # Select the other members of the block containing 1.
    counts = [1]
    for size in range(1, n + 1):
        counts.append(sum(comb(size - 1, j) * counts[size - 1 - j] for j in range(size)))
    return counts[n]


def _classify(n, partitions, crosses):
    seen = set()
    noncrossing = []
    crossing = []
    for labels in partitions:
        if len(labels) != n or labels in seen:
            raise ObjectError("wrong partition length or duplicate partition")
        seen.add(labels)
        if tuple(dict.fromkeys(labels)) != tuple(range(len(set(labels)))):
            raise ObjectError("block labels violate restricted growth")
        (crossing if crosses(labels) else noncrossing).append(labels)
    if len(seen) != _bell(n):
        raise ObjectError("partition count differs from Bell recurrence")
    if bool(crossing) != (n >= 4):
        raise ObjectError("incorrect crossing threshold")
    if n == 4 and crossing != [(0, 1, 0, 1)]:
        raise ObjectError("incorrect first crossing partition")
    return noncrossing, crossing


def _partition_word(labels):
    """At each block minimum open a run as long as the block. Close at each index."""
    parts = []
    for index, label in enumerate(labels):
        if labels.index(label) == index:
            parts.append("U" * labels.count(label))
        parts.append("D")
    return "".join(parts)


def _decode_partition(word):
    """The most recently opened unfinished block receives the next element."""
    labels = []
    pending = []
    block = -1
    previous = "D"
    for step in word:
        if step == "U":
            if previous == "D":
                block += 1
            pending.append(block)
        elif step == "D" and pending:
            labels.append(pending.pop())
        else:
            raise ObjectError("no block to close")
        previous = step
    if pending:
        raise ObjectError("unfinished partition blocks")
    return tuple(labels)


def _check_crossings(crossing, words):
    # All partitions give legal words. A crossing forces at least one
    # assignment away from the most recently opened unfinished block.
    for labels in crossing:
        code = _partition_word(labels)
        if code not in words or _decode_partition(code) == labels:
            raise ObjectError("crossing classification disagrees with stack inverse")


def _bijection(name, objects, encode, decode, reference):
    """Compare only after generation. Check the inverse on every object."""
    image = set()
    for obj in objects:
        code = encode(obj)
        if code in image:
            raise ObjectError(f"{name} repeated an image")
        if decode(code) != obj:
            raise ObjectError(f"{name} round trip failed")
        image.add(code)
    if image != reference:
        raise ObjectError(f"{name} image differs from the Dyck set")
    return len(image)


def enumerate_size(n):
    """Return the Dyck words and the independently verified counts at size n."""
    if n < 0:
        raise ValueError("negative semilength")
    words = _validate_words(n, _dyck(n))
    trees = _bijection("tree", _trees(n), _tree_word, _decode_tree, words)
    polygons = _bijection("polygon", _triangulations(n),
                          lambda edges: _polygon_word(edges, n + 1), _decode_polygon, words)
    nc, crossing = _classify(n, _partitions(n), _crosses)
    count = _bijection("partition", nc, _partition_word, _decode_partition, words)
    _check_crossings(crossing, words)
    summary = dict(dyck=len(words), trees=trees, triangulations=polygons,
                   noncrossing=count, bell=_bell(n), crossing=len(crossing))
    if n == 4:
        summary["crossing_witness"] = [
            [i for i, label in enumerate(crossing[0], 1) if label == block]
            for block in (0, 1)
        ]
    return words, summary


def mutations():
    """Inject invalid objects, inverse errors, omissions and predicate faults."""
    faults = {
        "negative prefix": lambda: _validate_words(1, ["DU"]),
        "duplicate Dyck word": lambda: _validate_words(1, ["UD", "UD"]),
        "unary branch": lambda: _tree_word(((),)),
        "lost subtree": lambda: _bijection("tree", _trees(1), _tree_word,
                                          lambda word: (), {"UD"}),
        "repeated leaf": lambda: _bijection("tree", [(), ()], _tree_word,
                                            _decode_tree, {""}),
        "missing triangle": lambda: _bijection("polygon", [], lambda e: _polygon_word(e, 2),
                                               _decode_polygon, {"UD"}),
        "crossed diagonals": lambda: _polygon_word({(0, 2), (1, 3)}, 4),
        "wrong diagonal": lambda: _bijection("polygon", _triangulations(2),
                                             lambda e: _polygon_word(e, 3),
                                             lambda word: frozenset({(0, 2)}),
                                             {"UUDD", "UDUD"}),
        "duplicate partition": lambda: _classify(2, [(0, 0), (0, 0)], _crosses),
        "missing partition": lambda: _classify(2, [(0, 1)], _crosses),
        "skipped label": lambda: _classify(2, [(0, 2), (0, 0)], _crosses),
        "missed crossing": lambda: _classify(4, _partitions(4), lambda p: False),
        "wrong witness": lambda: _classify(4, _partitions(4), lambda p: p == (0, 1, 1, 0)),
        "false crossing": lambda: _check_crossings([(0, 1, 1, 0)], {"UUDUUDDD"}),
        "merged blocks": lambda: _bijection("partition", [(0, 1)], _partition_word,
                                            lambda word: (0, 0), {"UDUD"}),
    }
    for name, test in faults.items():
        try:
            test()
        except ObjectError:
            continue
        raise RuntimeError(f"undetected object mutation: {name}")
    return len(faults)
