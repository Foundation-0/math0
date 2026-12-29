"""Use one-based positions. Only pairs in the same set can begin a bad AP."""
from itertools import combinations
import os
import sys

CASES = ((312, (4, 4, 5)), (409, (4, 5, 5)), (201, (3, 3, 4, 4)),
         (330, (3, 4, 4, 4)), (197, (3, 3, 3, 3, 4)), (311, (3, 3, 3, 4, 4)),
         (427, (3, 3, 4, 4, 4)), (1086, (3, 4, 4, 4, 4)))


def verify(filename, bound, lengths):
    with open(filename, encoding="ascii", newline="") as handle:
        data = handle.read()
    if not data.endswith("\n") or len(data[:-1]) != bound:
        sys.exit("length")
    positions = {str(i): [] for i in range(len(lengths))}
    for index, symbol in enumerate(data[:-1], 1):
        if symbol not in positions:
            sys.exit("alphabet")
        positions[symbol].append(index)
    tested = possible = 0
    for digit, points in positions.items():
        width = lengths[int(digit)] - 1
        steps = (bound - 1) // width
        possible += steps * bound - width * steps * (steps + 1) // 2
        included = set(points)
        for left, right in combinations(points, 2):
            gap = right - left
            if left + width * gap > bound:
                continue
            tested += 1
            if all(left + gap * j in included for j in range(2, width + 1)):
                sys.exit(f"AP {digit} at {left} step {gap}")
    return possible, tested


if __name__ == "__main__":
    folder = os.path.join(os.path.dirname(os.path.realpath(__file__)), "witnesses")
    selected = sys.argv[1:]
    if len(selected) not in (0, 2):
        sys.exit("expected zero or two arguments")
    seen = set()
    count = pairs = 0
    for n, sizes in CASES:
        code = "".join(str(k) for k in sizes)
        if selected and selected[0] != code:
            continue
        seen.add(code + ".txt")
        path = selected[1] if selected else os.path.join(folder, code + ".txt")
        universe, checked = verify(path, n, sizes)
        print(code, n, universe, "pair_tests", checked)
        count += universe
        pairs += checked
    if not seen or (not selected and set(os.listdir(folder)) != seen):
        sys.exit("bad file list")
    print("total", count, "pair_tests", pairs)
