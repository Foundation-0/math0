"""Check peaks by interpolation error and enumerate orthogonal sets directly."""
from itertools import product
from json import dumps


def coordinates(n, d):
    # z = (n + i sqrt(d^2 - n^2))/d. Use common denominator d^15.
    a, b = 1, 0
    delta = d*d-n*n
    values = []
    for j in range(16):
        values.append((a*d**(15-j), b*d**(15-j)))
        a, b = n*a-delta*b, a+n*b
    return values


def moderate(row):
    for real, imag, delta in SAMPLES:
        a = sum(c*x for c, x in zip(real, row))
        b = sum(c*x for c, x in zip(imag, row))
        if (a*a+delta*b*b)*10**6 >= 31591076*16**30:
            return False
    return True


SAMPLES = [(*zip(*coordinates(n, 16)), 256-n*n)
           for n in [16, -16, 0] + [i for i in range(-15, 16) if i]]


def locate(row):
    # Evaluate squared modulus by z^2 = 2xz - 1 and bound interpolation
    # errors by the a priori second derivative bound for each interval.
    corr = [sum(x*y for x, y in zip(row, row[k:])) for k in range(1, 16)]
    curvature = 2*sum(abs(x)*j**4 for j, x in enumerate(corr, 1))

    def at(n, d):
        a, b = row[-1], 0
        den = 1
        for sign in row[-2::-1]:
            den *= d
            a, b = sign*den - b*d, d*a+2*n*b
        return (d*(a*a+b*b) + 2*n*a*b)*10**6

    def under(bound):
        def interval(n, d, left, right):
            space = bound*d**31-max(left, right)
            if space <= 0:
                return False
            if 8*space > 10**6*curvature*d**29:
                return True
            if d > 2**42:
                raise AssertionError('unresolved comparison')
            mid = at(2*n+1, 2*d)
            return (interval(2*n, 2*d, left << 31, mid)
                    and interval(2*n+1, 2*d, mid, right << 31))
        return all(interval(i, 1, at(i, 1), at(i+1, 1)) for i in (-1, 0))

    if under(31591075):
        return 'lower'
    if not under(31591076):
        return 'higher'
    w = [-1, 0, 3, 0, -1, 0, 3, 0, 1, 0, -3, 0, -3, 0, 1]
    if corr != w and corr != [-x for x in w]:
        raise AssertionError(corr)
    return 'edge'


def verify():
    masks = {}
    edge = []
    for signs in product((1, -1), repeat=15):
        row = (1,) + signs
        if not moderate(row):
            continue
        kind = locate(row)
        if kind == 'higher':
            continue
        code = sum(2**i for i, x in enumerate(row) if x < 0)
        masks[code] = row
        if kind == 'edge':
            edge.append(code)

    adjacent = {a: {b for b in masks if b > a and
                    sum(x*y for x, y in zip(masks[a], masks[b])) == 0}
                for a in masks}
    solutions = []

    def visit(selected, allowed):
        if len(selected) == 16:
            if not set(edge).issubset(selected):
                raise AssertionError(selected)
            solutions.append(selected)
        elif len(selected)+len(allowed) >= 16:
            for a in allowed:
                visit(selected+[a], allowed & adjacent[a])

    visit([], set(masks))
    if len(solutions) != 4 or len(edge) != 4:
        raise AssertionError('census')
    return dict(frames=sorted(solutions), pool=len(masks),
                threshold=[31591075, 31591076, 1000000], edge_rows=sorted(edge))


if __name__ == '__main__':
    print(dumps(verify(), sort_keys=True))
