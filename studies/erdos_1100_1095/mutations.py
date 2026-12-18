"""Substitute one expression at a time in memory. Only wrong results or
mathematical rejections count. Compilation and runtime errors propagate.
"""

from pathlib import Path


def check(data):
    root = Path(__file__).resolve().parent
    carry = (root / "carry.py").read_text()
    family = (root / "fibonacci.py").read_text()
    c = data["carry"]
    f = data["family"]
    # Functions are exercised on bounded inputs so a corrupted wheel cannot
    # turn an empty set of residues into an unbounded search.
    cases = [
        ("q <= k", "q < k", "allowed", (8, 2), (16, list(range(8, 16)))),
        ("k // q % p", "k % p", "allowed", (8, 2), (16, list(range(8, 16)))),
        ("q * digit", "digit", "allowed", (8, 2), (16, list(range(8, 16)))),
        ("n > k + 1", "n >= k + 1", "minimum", (2,), c["minima"][1]),
        ("wheel.sort()", "wheel.sort(reverse=True)", "minimum", (6,), c["minima"][5]),
        ("difference = y - x", "difference = x - y", "jump", (6, 62, 143), c["jumps"][5]),
        ("m, m - k)", "m, m - k - 1)", "jump", (6, 62, 143), c["jumps"][5]),
        ("int(prime(k + 2))", "0", "jump", (3, 7, 7), c["jumps"][2]),
        ("range(1, 129)", "range(1, 128)", "saving", (), c["saving"]),
        ("4 * j + 1", "4 * j + 2", "saving", (), c["saving"]),
        ("z**3 / 3", "z**3 / 4", "saving", (), c["saving"]),
        ("z**5 /", "z**7 /", "saving", (), c["saving"]),
    ]
    for before, after in [
        ("2 * r < p", "2 * r > p"), ("a * (p - r)", "a * p"),
        ("q * bit", "b * bit"), ("q - b) * coefficient", "q + b) * coefficient"),
        ("1 - count", "1 + count"), ("count <= d", "count < d"),
        ("count == d + 1", "count == d"), ("period**3", "period**2"),
    ]:
        cases.append((before, after, "sieve_row", (19, 1), c["sieves"][1]))
    trials = [(carry, *row) for row in cases]
    for before, after in [
        ("(2, 2, 1, 4, 4)", "(2, 2, 1, 4, 3)"),
        ("18, 5, 10", "18, 5, 11"), ("SCALE = 64", "SCALE = 60"),
        ("range(16)", "range(2, 16)"), ("3 * (-1) ** m", "2 * (-1) ** m"),
    ]:
        trials.append((family, before, after, "build", (), f))
    originals = {}
    for text in (carry, family):
        originals[text] = {}
        exec(compile(text, "<baseline>", "exec"), originals[text])
    for source, before, after, name, args, expected in trials:
        if originals[source][name](*args) != expected:
            raise ValueError(f"failed baseline for {before}")
        if source.count(before) != 1:
            raise ValueError(f"nonunique mutation site {before}")
        space = {}
        exec(compile(source.replace(before, after), "<mutation>", "exec"), space)
        try:
            result = space[name](*args)
        except ValueError:
            continue
        if result == expected:
            raise ValueError(f"surviving source mutation {before}")
    return len(trials)
