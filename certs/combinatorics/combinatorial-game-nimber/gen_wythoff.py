"""Construct Wythoff certificates by greedy pairing and integer square roots."""

from math import isqrt


def beatty(n):
    return (n + isqrt(5 * n * n)) // 2


def position(n, a):
    t = 2 * a - n
    return dict(n=n, a=a, b=a + n, lower_gap=5 * n * n - t * t,
                upper_gap=(t + 2) ** 2 - 5 * n * n)


def greedy():
    used = set()
    a = 1
    for n in range(1, 8193):
        while a in used:
            a += 1
        used.update((a, a + n))
        yield position(n, a)


def board(pairs):
    cold = [(0, 0)]
    for row in pairs:
        a, b = row["a"], row["b"]
        if b > 128:
            break
        cold.extend(((a, b), (b, a)))
    for x in range(129):
        moves = []
        for y in range(129):
            for i, j in cold:
                h, k = x - i, y - j
                if (h > 0 and k in (0, h)) or (k > 0 and h == 0):
                    moves.append([i, j])
                    break
            else:
                moves.append(None)
        yield dict(x=x, moves=moves)


def fibonacci():
    n, nxt = 1, 2
    for k in range(2, 257):
        yield dict(k=k, **position(n, beatty(n)))
        n, nxt = nxt, n + nxt


def prefix(n):
    # By complementarity, subtract the upper sequence up to A(n).
    if not n:
        return 0
    last = beatty(n)
    count = last - n
    return last * (last + 1) // 2 - prefix(count) - count * (count + 1) // 2


def drift(width, precision):
    d = 1 << (precision - 1)
    c = (beatty(2 * d) + 1) // 2
    for row in fibonacci():
        n = row["n"]
        scaled = n * c
        ulp = 1 << (scaled.bit_length() - precision)
        units, extra = divmod(scaled, ulp)
        if 2 * extra > ulp or (2 * extra == ulp and units & 1):
            units += 1
        rounded = units * ulp
        if rounded // d != row["a"]:
            break
    else:
        raise ValueError("no candidate")
    intervals = []
    start = 1
    while start < n:
        e = (start * c // d).bit_length() - 1
        stop = min(n, ((d << (e + 1)) + c - 1) // c)
        intervals.append([start, stop, e, prefix(stop - 1) - prefix(start - 1)])
        start = stop
    return dict(width=width, c=c, d=d, n=n, exact=row["a"], rounded=rounded,
                observed=rounded // d, intervals=intervals)


def generate():
    pairs = list(greedy())
    return {"wythoff.jsonl": pairs, "board.jsonl": list(board(pairs)),
            "fibonacci.jsonl": list(fibonacci()),
            "drift.jsonl": [drift(32, 24), drift(64, 53)]}
