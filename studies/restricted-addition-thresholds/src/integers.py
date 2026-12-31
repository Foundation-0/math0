"""Integer oracle. Rebuild the search, grouped payment witnesses, and the lifts."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def reachable(values, steps):
    bits = 1
    for _ in range(steps):
        old = bits
        for value in values:
            bits |= old << value
    return bits


def sweep(output):
    count, best, winners = 0, -999, []
    for tail in combinations(range(6, 53), 4):
        coins = (1, 2, 3, 4, 5) + tail
        word = reachable(coins, 4)
        length = ((word + 1) & ~word).bit_length() - 1
        gap = length - sum(coins)
        if gap > best:
            best, winners = gap, []
        if gap == best:
            winners.append((length, *coins))
        count += 1
    with (output / 'search.txt').open('w') as f:
        print(count, best, len(winners), file=f)
        for row in winners:
            print(*row, file=f)
    require(len(winners) == 1, 'nonunique seed')
    return winners[0]


def proof_table(output, coins, limit):
    # A prefix p gives the entire interval sum(p)..sum(p)+5*(4-len(p)).
    options = []
    for k in range(5):
        for p in combinations_with_replacement(coins[5:], k):
            options.append((sum(p), sum(p) + 5*(4-k), p))
    cursor = 0
    with (output / 'tiles.txt').open('w') as f:
        while cursor < limit:
            end, prefix = max((end, p) for start, end, p in options if start <= cursor)
            require(cursor <= end < limit, 'interval uncovered')
            print(cursor, end, *prefix, file=f)
            cursor = end + 1


def main(out):
    width, *coins = sweep(out)
    proof_table(out, coins, width)
    require(width-1 > 3*max(coins), 'cheap last amount')
    with (out / 'family.txt').open('w') as f:
        for depth in range(4):
            h = 5 + depth
            weight = sum(coins)
            surplus = width-weight
            order = surplus+len(coins)
            old = 1 + (1 << ((1 << depth) + depth))
            require(1 in coins and surplus >= 2*13**(2**depth) and order > old, 'comparison')
            bound, previous = surplus, 0
            for v in coins:
                require(previous < v < bound, 'failed overlap or ordering')
                previous = v
                bound += v
            require(bound == width, 'width')
            if depth <= 2:
                # Check every amount, no digit assumptions in these tests.
                mask = (1 << width) - 1
                require(reachable(coins, h-1) & mask == mask, 'ordinary hole')
                require(reachable(coins, h-2) >> (width-1) & 1 == 0, 'cheap endpoint')
            print(h, width, weight, len(coins), surplus, order, old, file=f)
            if depth == 3:
                break
            radix = surplus+1
            expanded = list(range(1, radix)) + [v*radix for v in coins]
            require(divmod(width*radix-1, radix) == (width-1, radix-1), 'last digit')
            require(width*radix-sum(expanded) == surplus*radix//2, 'mass identity')
            width, coins = width*radix, expanded


if __name__ == '__main__':
    main(Path(sys.argv[1]))
