"""Enumerate normalised supports by their successive elements."""

import json


def extremisers(start, end, cap):
    """List every support containing 0 with ordered counts in [1, cap] on [start, end]."""
    supports = []
    counts = [0] * (2 * end + 1)
    counts[0] = 1
    chosen = [0]

    def extend(gap):
        while gap <= end and counts[gap]:
            gap += 1
        if gap > end:
            # Further insertions can preserve feasibility. Count those separately.
            if counts[end + 1] <= cap:
                raise AssertionError(("extendible prefix", start, end, cap, chosen))
            supports.append(tuple(chosen))

        # The next element cannot exceed the first uncovered sum.
        for new in range(chosen[-1] + 1, min(gap, end) + 1):
            for old in chosen:
                n = new + old
                if start <= n <= end and counts[n] + 2 > cap:
                    break
            else:
                # All prior sums are strictly below 2*new.
                for old in chosen:
                    counts[new + old] += 2
                counts[2 * new] = 1
                chosen.append(new)
                extend(gap)
                chosen.pop()
                counts[2 * new] = 0
                for old in chosen:
                    counts[new + old] -= 2

    extend(start)
    if not supports:
        raise AssertionError(("unattainable endpoint", start, end, cap))
    return supports


def check():
    # These endpoints are targets. Enumeration verifies both attainability
    # and a forced overflow at the very next sum for every extremiser.
    targets = {
        4: [55, 55, 59, 59, 59, 59, 59, 70, 70, 87, 87, 99, 99, 115, 115, 133],
        5: [69, 69, 71, 71, 71, 71, 83, 83, 103],
    }
    rows = []
    for cap, endpoints in targets.items():
        for start, end in enumerate(endpoints):
            words = extremisers(start, end, cap)
            if cap == 4 and start in (13, 14):
                unique = (*range(9), 17, 24, 30, 38, 49, 58, 67, 76, 85, 94, 103, 112)
                if words != [unique]:
                    raise AssertionError(("uniqueness", start, words))
            rows.append([cap, start, end, len(words)])
    return rows


if __name__ == "__main__":
    print(json.dumps(check()))
