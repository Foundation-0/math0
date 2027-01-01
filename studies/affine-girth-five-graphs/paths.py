"""Check simple paths from their least vertex using integer subsets."""
import re
import sys


def examine(filename):
    with open(filename, 'rb') as stream:
        body = stream.read()
    if not re.fullmatch(rb'(?:(?:0|[1-9][0-9]*) (?:0|[1-9][0-9]*)\n)+', body):
        raise ValueError
    tokens = iter(map(int, body.split()))
    n = next(tokens)
    m = next(tokens)
    if n not in range(5, 256):
        raise ValueError
    graph = [0] * n
    seen = 0
    pairs = 0
    for x, y in zip(tokens, tokens):
        code = (x << 8) + y
        if code <= seen or x >= y or y >= n:
            raise ValueError
        seen = code
        graph[x] |= 1 << y
        graph[y] |= 1 << x
        pairs += 1
    if pairs != m:
        raise ValueError
    cycles = 0
    for a in range(n):
        # Keep only vertices strictly above a. Distinguish each cycle
        # by its two distinct neighbours b,c at a, with b < c.
        mask = -(2 << a)
        tail = graph[a] & mask
        while tail:
            bit = tail & -tail
            tail -= bit
            b = bit.bit_length() - 1
            rem = tail
            if graph[b] & rem:
                raise ValueError
            while rem:
                lo = rem & -rem
                rem ^= lo
                c = lo.bit_length() - 1
                if graph[c] & graph[b] & mask:
                    raise ValueError
                middle = graph[b] & mask
                while middle:
                    key = middle & -middle
                    middle -= key
                    d = key.bit_length() - 1
                    cycles += (graph[d] & graph[c] & mask).bit_count()
    if not cycles:
        raise ValueError
    sizes = sorted(x.bit_count() for x in graph)
    return f'{n} {m} 5 {sizes[0]} {sizes[-1]} {cycles}'


if __name__ == '__main__':
    bad = False
    if not sys.argv[1:]:
        sys.exit(2)
    for arg in sys.argv[1:]:
        try:
            print(examine(arg))
        except (OSError, ValueError):
            bad = True
            print('REJECT')
    sys.exit(int(bad))
