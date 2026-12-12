"""Replay all legal Nim reductions and all cuts of ordered stalk sums."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, floor


def _moves(heaps):
    for i, size in enumerate(heaps):
        for replacement in range(size):
            yield [i, replacement], heaps[:i] + (replacement,) + heaps[i + 1:]


@cache
def _play(heaps, misere):
    if not any(heaps):
        return misere, []
    wins = [m for m, t in _moves(heaps) if not _play(t, misere)[0]]
    return bool(wins), wins


def _nim_oracle():
    rows = []
    edges = changed = losing = 0
    for width, radix in ((3, 9), (4, 6)):
        for index in range(radix ** width):
            heaps = tuple(index // radix ** j % radix for j in reversed(range(width)))
            normal, nw = _play(heaps, False)
            misere, mw = _play(heaps, True)
            nim_sum = 0
            for h in heaps:
                nim_sum ^= h
            criterion = sum(heaps) % 2 == 0 if max(heaps) <= 1 else nim_sum != 0
            if normal != bool(nim_sum) or misere != criterion:
                raise ValueError("Nim criteria disagree with game trees")
            losing += not misere
            for move, child in _moves(heaps):
                differs = (move in nw) != (move in mw)
                if differs != (max(child) <= 1):
                    raise ValueError("inexact misère obstruction boundary")
                changed += differs
                edges += 1
            rows.append(dict(heaps=list(heaps), xor=nim_sum,
                             normal="N" if normal else "P",
                             misere="N" if misere else "P",
                             normal_wins=nw, misere_wins=mw))
    return rows, dict(misere_positions=len(rows), misere_p=losing,
                      misere_edges=edges, misere_obstructions=changed)


def _simplest(lo, hi):
    """Find the coarsest open dyadic grid point, breaking ties toward zero."""
    if lo is None:
        return Fraction(0 if hi is None else min(0, ceil(hi) - 1))
    if hi is None:
        return Fraction(max(0, floor(lo) + 1))
    if lo >= hi:
        raise ValueError("overlapping Left and Right options")
    # The midpoint of the bounds needs at most one additional bit.
    for power in range(max(lo.denominator, hi.denominator).bit_length() + 1):
        scale = 1 << power
        first = (lo.numerator * scale) // lo.denominator + 1
        last = -((-hi.numerator * scale) // hi.denominator) - 1
        if first <= last:
            return Fraction(max(first, min(0, last)), scale)
    raise ValueError("missing separating dyadic")


def _cuts(board):
    for i, word in enumerate(board):
        for j, color in enumerate(word):
            yield color, [i, j], board[:i] + (word[:j],) + board[i + 1:]


@cache
def _game(board):
    # Evaluate the actual disjunctive game. Each move truncates just one stalk.
    blue, red, left, right = [], [], [], []
    for color, move, child in _cuts(board):
        value, lw, rw = _game(child)
        if color == "B":
            blue.append(value)
            if not rw:
                left.append(move)
        else:
            red.append(value)
            if not lw:
                right.append(move)
    value = _simplest(max(blue, default=None), min(red, default=None))
    if (bool(left), bool(right)) != (value > 0, value < 0):
        raise ValueError("partisan outcome differs from sign")
    return value, left, right


def _encode(value):
    exponent = value.denominator.bit_length() - 1
    if value.denominator != 1 << exponent:
        raise ValueError("non-dyadic game")
    return [value.numerator, exponent]


def _inverse(word):
    return "".join("B" if c == "R" else "R" for c in word)


def _check_inverse(a, b):
    if _game((a, b)) != (0, [], []):
        raise ValueError("inverse sum is not a second-player win")
    for color, (i, height), child in _cuts((a, b)):
        if child[1 - i][height] == color:
            raise ValueError("illegal mirror cut")
        if _game((a[:height], b[:height])) != (0, [], []):
            raise ValueError("mirror reply failed")


@cache
def _oracle():
    # The cache contains only results of independent play, never input rows.
    heaps, counts = _nim_oracle()
    words = [bin(i)[3:].replace("0", "B").replace("1", "R") for i in range(1, 1024)]
    stalks, sums = [], []
    values = {}
    for word in words:
        values[word] = _game((word,))[0]
        cuts = list(_cuts((word,)))
        stalks.append(dict(word=word, value=_encode(values[word]),
                           left=[m[1] for c, m, _ in cuts if c == "B"],
                           right=[m[1] for c, m, _ in cuts if c == "R"]))
        _check_inverse(word, _inverse(word))

    small = words[:63]
    for a in words:
        partners = small if len(a) <= 5 else [_inverse(a)]
        for b in partners:
            value, lw, rw = _game((a, b))
            if value != values[a] + values[b]:
                raise ValueError("sum disagrees with simplicity")
            sums.append(dict(a=a, b=b, value=_encode(value),
                             outcome="L" if lw else "R" if rw else "P",
                             left_wins=lw, right_wins=rw))

    comparisons = 0
    ordered = sorted(small, key=values.get)
    for shift in small:
        translated = [_game((w, shift))[0] for w in ordered]
        for low, high in combinations(translated, 2):
            if low >= high:
                raise ValueError("strict order lost under addition")
            comparisons += 1
    counts.update(stalks=len(words), stalk_sums=len(sums), inverse_pairs=len(words),
                  order_checks=comparisons, partisan_states=_game.cache_info().currsize)
    return {"misere.jsonl": heaps, "stalks.jsonl": stalks, "sums.jsonl": sums}, counts


def _exact_types(obj):
    if type(obj) is list:
        return all(_exact_types(x) for x in obj)
    if type(obj) is dict:
        return all(type(k) is str and _exact_types(v) for k, v in obj.items())
    return type(obj) in (str, int)


def check(data):
    expected, counts = _oracle()
    if type(data) is not dict or data.keys() != expected.keys():
        raise ValueError("wrong partisan files")
    for name, target in expected.items():
        rows = data.get(name)
        if type(rows) is not list or len(rows) != len(target):
            raise ValueError(f"{name} coverage")
        for index, row in enumerate(rows):
            if row != target[index]:
                raise ValueError(f"{name} row {index + 1} disagrees with replay")
    if not all(_exact_types(data[name]) for name in expected):
        raise ValueError("noncanonical partisan data type")
    return counts.copy()


def mutations(data):
    def replace(name, index, **fields):
        rows = data[name].copy()
        rows[index] = {**rows[index], **fields}
        return {**data, name: rows}

    nim, stalk, pair = "misere.jsonl", "stalks.jsonl", "sums.jsonl"
    pos = next(i for i, row in enumerate(data[nim]) if row["heaps"] == [2, 1, 1])
    half = next(i for i, row in enumerate(data[stalk]) if row["word"] == "BR")
    yield "misere terminal", replace(nim, 0, misere="P")
    yield "misere heap", replace(nim, pos, heaps=[1, 2, 1])
    yield "misere xor", replace(nim, pos, xor=3)
    yield "misere parity", replace(nim, 1, misere="N")
    yield "normal terminal", replace(nim, 0, normal="N")
    yield "normal winning target", replace(nim, pos, normal_wins=[[0, 1]])
    yield "misere winning target", replace(nim, pos, misere_wins=[[0, 0]])
    yield "misere missing win", replace(nim, 10, misere_wins=[[1, 0]])
    yield "left cut omitted", replace(stalk, half, left=[])
    yield "right cut misplaced", replace(stalk, half, right=[0])
    yield "dyadic sign", replace(stalk, half, value=[-1, 1])
    yield "dyadic reduction", replace(stalk, half, value=[2, 2])
    yield "dyadic denominator", replace(stalk, half, value=[1, 2])
    yield "stalk labels", replace(stalk, half, word="RB")
    yield "sum first operand", replace(pair, 1, a="B")
    yield "sum translated", replace(pair, 1, value=[2, 0])
    yield "sum left win", replace(pair, 1, left_wins=[])
    yield "sum right win", replace(pair, 2, right_wins=[[0, 0]])
    yield "inverse outcome", replace(pair, -1, outcome="R")
    yield "inverse operand", replace(pair, -1, b="")
    yield "inverse omitted", {**data, pair: data[pair][:-1]}
