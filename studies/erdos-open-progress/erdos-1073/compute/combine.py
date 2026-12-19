"""Build all (u,n) in Oracle A from the sorted prime hit file."""
import itertools
import math
import sys


def reduce_hits(limit, lines):
    output = []
    prev_n = 0
    for n, group in itertools.groupby(lines, key=lambda triple: triple[0]):
        if n <= prev_n:
            raise ValueError("unsorted index")
        prev_n = n
        prev_q = n
        factors = []
        for _, q, v in group:
            if q <= prev_q or q*(n+1) >= limit or v < 1 or v >= limit.bit_length() or q**v >= limit:
                raise ValueError("bad prime hit")
            prev_q = q
            factors.extend([q]*v)
        # The folded scan order is a multiset combination, including collisions
        # only from genuinely available exponents.
        for k in range(2, len(factors)+1):
            if math.prod(factors[:k]) >= limit:
                break
            for fs in set(itertools.combinations(factors, k)):
                u = math.prod(fs)
                if u < limit:
                    output.append((u, n))
    return sorted(output)


if __name__ == "__main__":
    bound = int(sys.argv[1])
    with open(sys.argv[2], encoding="ascii") as source:
        for number, index in reduce_hits(bound, (tuple(map(int, line.split())) for line in source)):
            print(number, index)
