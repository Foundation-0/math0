"""Replay integer inequalities, recursive play and round-to-nearest proofs."""


def require(ok, why):
    if not ok:
        raise ValueError(why)


def inequalities(row, n, a, **extra):
    t = 2 * a - n
    pivot = 5 * n ** 2
    require(t >= 0 and t ** 2 < pivot < (t + 2) ** 2, "Beatty inequality")
    require(row == dict(n=n, a=a, b=a + n, lower_gap=pivot - t ** 2,
                        upper_gap=(t + 2) ** 2 - pivot, **extra), "pair identity")


def floor_sum(count, denominator, slope, offset):
    """Sum floor((slope*i + offset)/denominator) for 0 <= i < count."""
    # Extract the integer parts, then count lattice points by columns.
    u, a = divmod(slope, denominator)
    v, b = divmod(offset, denominator)
    total = u * count * (count - 1) // 2 + v * count
    height, rem = divmod(a * count + b, denominator)
    if height:
        total += floor_sum(height, a, denominator, rem)
    return total


def first_error(row, width, p):
    require(set(row) == {"width", "c", "d", "n", "exact", "rounded",
                         "observed", "intervals"}, "drift schema")
    n, c, d = row["n"], row["c"], row["d"]
    require(row["width"] == width and d == 2 ** (p - 1) and d < c < 2 * d,
            "format")
    # c/d rounds phi upward, less than half a unit above it.
    require((2 * c - 1 - d) ** 2 < 5 * d * d < (2 * c - d) ** 2, "coefficient")
    require(1 < n and n * c < d * d, "integer spacing")
    exact = row["exact"]
    t = 2 * exact - n
    require(t >= 0 and t ** 2 < 5 * n ** 2 < (t + 2) ** 2, "exact floor")
    product = c * n
    unit = 2 ** ((product // d).bit_length() - 1)
    rounded = row["rounded"]
    twice = 2 * abs(rounded - product)
    require(rounded % unit == 0 and
            (twice < unit or (twice == unit and rounded % (2 * unit) == 0)),
            "nearest even product")
    require(rounded // d == row["observed"] == exact + 1, "no drift")

    # A rational below phi bounds all exact floors from below.
    bot, top = 1, 1
    while bot <= n or top ** 2 >= top * bot + bot ** 2:
        bot, top = top, top + bot
    left = 1
    for lo, hi, e, certified in row["intervals"]:
        require(left == lo < hi <= n and 0 <= e < p - 1, "prior coverage")
        require(d << e <= c * lo <= c * (hi - 1) < d << (e + 1), "binade")
        low = floor_sum(hi - lo, bot, top, top * lo)
        # Spacing is 2^e/d. A tie at an integer always rounds to it.
        high = floor_sum(hi - lo, 2 * d, 2 * c, 2 * c * lo + (1 << e))
        require(low == certified == high, "earlier rounding error")
        left = hi
    require(left == n, "incomplete minimality proof")


def play(rows, cold):
    require(len(rows) == 129, "board extent")
    losing = set()
    for x, row in enumerate(rows):
        moves = row["moves"]
        require(set(row) == {"x", "moves"} and row["x"] == x and
                len(moves) == 129, "board shape")
        for y, move in enumerate(moves):
            wins = (any((i, y) in losing for i in range(x)) or
                    any((x, j) in losing for j in range(y)) or
                    any((x - t, y - t) in losing for t in range(1, min(x, y) + 1)))
            if wins:
                require(type(move) is list and len(move) == 2, "missing move")
                i, j = move
                require((i, j) in losing and i <= x and j <= y and
                        (i == x or j == y or x - i == y - j), "illegal board move")
            else:
                require(move is None, "move from cold position")
                losing.add((x, y))
    require(losing == cold, "quadratic pairs disagree with recursive play")
    return len(losing)


def check(data):
    require(set(data) == {"wythoff.jsonl", "board.jsonl", "fibonacci.jsonl",
                          "drift.jsonl"}, "file set")
    pairs = data["wythoff.jsonl"]
    fib = data["fibonacci.jsonl"]
    drift = data["drift.jsonl"]
    require(len(pairs) == 8192 and len(fib) == 255 and len(drift) == 2, "coverage")
    for row, width, p in zip(drift, (32, 64), (24, 53)):
        first_error(row, width, p)
    prev, f = 1, 1
    for k, row in enumerate(fib, 2):
        next_f = f + prev
        require(next_f * prev - f * f == (-1) ** k, "Cassini")
        inequalities(row, f, next_f - (k % 2 == 0), k=k)
        prev, f = f, next_f

    seen = set()
    cold = {(0, 0)}
    for n, row in enumerate(pairs, 1):
        a, b = row["a"], row["b"]
        inequalities(row, n, a)
        require(a not in seen and b not in seen, "overlapping Beatty values")
        seen.update((a, b))
        if b <= 128:
            cold.update(((a, b), (b, a)))
    limit = pairs[-1]["a"]
    require(all(i in seen for i in range(1, limit + 1)), "Beatty gap")
    losses = play(data["board.jsonl"], cold)
    return dict(beatty_pairs=len(pairs), partition=limit, fibonacci=len(fib),
                board=129 ** 2, cold=losses, first32=drift[0]["n"], first64=drift[1]["n"])


def mutations(data):
    for key, idx, name, value in (
        ("drift", 0, "c", data["drift.jsonl"][0]["c"] - 1),
        ("drift", 1, "rounded", data["drift.jsonl"][1]["rounded"] + 1),
        ("drift", 0, "observed", 4180),
        ("drift", 1, "n", 102334154),
        ("drift", 1, "intervals", data["drift.jsonl"][1]["intervals"][:-1]),
        ("drift", 0, "intervals", [[1, 2, 0, 2]] + data["drift.jsonl"][0]["intervals"][1:]),
        ("fibonacci", -1, "a", data["fibonacci.jsonl"][-1]["a"] + 1),
        ("wythoff", 0, "a", 0),
        ("wythoff", 4, "b", 15),
        ("wythoff", 13, "upper_gap", 0),
        ("board", 0, "moves", [[0, 0]] + data["board.jsonl"][0]["moves"][1:]),
        ("board", 2, "moves", [None] + data["board.jsonl"][2]["moves"][1:]),
        ("board", 3, "moves", [[1, 2]] + data["board.jsonl"][3]["moves"][1:]),
    ):
        filename = key + ".jsonl"
        rows = data[filename].copy()
        rows[idx] = {**rows[idx], name: value}
        yield f"{key}[{idx}].{name}", {**data, filename: rows}
