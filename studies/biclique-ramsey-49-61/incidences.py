"""Transpose the count. Each right vertex contributes one to each left subset it sees."""
import itertools
import math
import re
import sys


def tally(filename, order):
    with open(filename, 'rb') as stream:
        board = stream.read().decode('ascii')
    stride = order + 1
    if len(board) != stride * order:
        raise ValueError('wrong size')
    for v in range(order):
        source = board[stride*v:stride*(v+1)]
        if not re.fullmatch('[01]{%d}x[01]{%d}\n' % (v, order-v-1), source):
            raise ValueError('invalid row')
        for u in range(v):
            if board[u*stride+v] != source[u]:
                raise ValueError('two different colours')
    for colour in '01':
        for size, limit in ([(3, 7), (4, 4)] if order == 49 else [(4, 6)]):
            witnesses = {}
            for target in range(order):
                sources = (u for u in range(order) if board[u*stride+target] == colour)
                for group in itertools.combinations(sources, size):
                    count = witnesses.get(group, 0) + 1
                    if count > limit:
                        raise ValueError('too many right vertices')
                    witnesses[group] = count
            total = math.comb(order, size)
            peak = max(witnesses.values(), default=0)
            bins = [total - len(witnesses)] + [0] * peak
            for value in witnesses.values():
                bins[value] += 1
            print(order, colour, size, total, peak, *bins)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(2)
    tally(sys.argv[1], 49)
    tally(sys.argv[2], 61)
