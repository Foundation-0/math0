"""Construct certificates by the Nim criteria and the stalk expansion."""

from functools import reduce
from itertools import product
from operator import xor


def _nim(heaps):
    total = reduce(xor, heaps, 0)
    normal = [[i, h ^ total] for i, h in enumerate(heaps) if (h ^ total) < h]
    large = [i for i, h in enumerate(heaps) if h > 1]
    ones = heaps.count(1)
    if not large:
        losing = ones % 2 == 1
        wins = [[i, 0] for i, h in enumerate(heaps) if h and not losing]
    elif len(large) == 1:
        losing = False
        wins = [[large[0], 1 - ones % 2]]
    else:
        losing = total == 0
        wins = normal.copy()
    return {
        "heaps": list(heaps),
        "xor": total,
        "normal": "N" if total else "P",
        "misere": "P" if losing else "N",
        "normal_wins": normal,
        "misere_wins": wins,
    }


def _expansion(word):
    if not word:
        return [0, 0]
    run = len(word) - len(word.lstrip(word[0]))
    numerator = run if word[0] == "B" else -run
    for edge in word[run:]:
        numerator = 2 * numerator + (1 if edge == "B" else -1)
    return [numerator, len(word) - run]


def _add(x, y):
    m = max(x[1], y[1])
    k = (x[0] << (m - x[1])) + (y[0] << (m - y[1]))
    while m and k % 2 == 0:
        k //= 2
        m -= 1
    return [k, m]


def _sum(a, b, values):
    value = _add(values[a], values[b])
    left, right = [], []
    for side, word in enumerate((a, b)):
        other = values[b if side == 0 else a]
        for cut, edge in enumerate(word):
            after = _add(values[word[:cut]], other)
            if edge == "B" and after[0] >= 0:
                left.append([side, cut])
            if edge == "R" and after[0] <= 0:
                right.append([side, cut])
    return {
        "a": a,
        "b": b,
        "value": value,
        "outcome": "L" if value[0] > 0 else "R" if value[0] < 0 else "P",
        "left_wins": left,
        "right_wins": right,
    }


def generate():
    heaps = [
        _nim(t)
        for width, bound in ((3, 9), (4, 6))
        for t in product(range(bound), repeat=width)
    ]
    words = ("".join(w) for size in range(10) for w in product("BR", repeat=size))
    values = {word: _expansion(word) for word in words}
    stalks = [
        {
            "word": word,
            "value": value,
            "left": [i for i, edge in enumerate(word) if edge == "B"],
            "right": [i for i, edge in enumerate(word) if edge == "R"],
        }
        for word, value in values.items()
    ]
    small = [word for word in values if len(word) <= 5]
    sums = [_sum(a, b, values) for a in small for b in small]
    opposite = str.maketrans("BR", "RB")
    sums.extend(
        _sum(a, a.translate(opposite), values) for a in values if len(a) > 5
    )
    return {"misere.jsonl": heaps, "stalks.jsonl": stalks, "sums.jsonl": sums}
