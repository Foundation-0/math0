"""Two endpoint coefficients using cycles and single-round tournaments."""

from collections import defaultdict
from math import comb, factorial, prod


def one_extra(n):
    totals = [1]
    for size in range(1, n+1):
        # Select and order the rest of the cycle containing the first team.
        value = 0
        for k in range(2, size+1):
            orders = factorial(size-1) // factorial(size-k)
            value += orders * (2 if k == 2 else 2**k) * totals[size-k]
        totals.append(value)
    return totals[n]


def decisive(limit):
    # A score histogram counts labelled orientations of one complete graph.
    counts = {(1,): 1}
    for n in range(1, limit+1):
        squares = 0
        for hist, ways in counts.items():
            labels = factorial(n) // prod(factorial(c) for c in hist)
            per_vector, remainder = divmod(ways, labels)
            if remainder:
                raise ArithmeticError("nonintegral count per labelled vector")
            squares += ways * per_vector
        yield squares
        if n == limit:
            break
        new = defaultdict(int)
        for hist, ways in counts.items():
            # Among c old teams tied at j, choose k to beat the new team.
            scores = list(hist) + [0]
            groups = [(j, c) for j, c in enumerate(hist) if c]

            def insert(i, wins, mult):
                if i == len(groups):
                    scores[wins] += 1
                    new[tuple(scores)] += mult
                    scores[wins] -= 1
                    return
                j, c = groups[i]
                for k in range(c+1):
                    scores[j] -= k
                    scores[j+1] += k
                    insert(i+1, wins-k, mult*comb(c, k))
                    scores[j] += k
                    scores[j+1] -= k

            insert(0, n, ways)
        counts = new


if __name__ == "__main__":
    for teams, value in enumerate(decisive(12), 1):
        print(teams, one_extra(teams), value, flush=True)
