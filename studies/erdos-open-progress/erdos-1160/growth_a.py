"""Interval proof with Fraction endpoints and a breadth-first subdivision."""
from fractions import Fraction as Q


def guard(ok):
    if not ok:
        raise ArithmeticError("growth certificate failed")


def high():
    # At 64, divide by a positive power of a so all later margins improve.
    n = 64
    guard(2**6 == n and 6 + 2 <= n // 8)
    guard(Q(7, 6)**2 / (2*Q(14, 15)) == Q(35, 48))
    guard(1 <= Q(5*10, 48))
    guard(Q(8, 9) + Q(32, 27*n) < 1)
    guard(Q(3) + Q(1, 8) + Q(8, n) <= Q(n, 10))
    guard(3 + Q(3, 8) + Q(4, n) < Q(n, 18))
    guard(Q(1, 28) + Q(9, 8*n) + Q(8, n*n) < Q(1, 10))
    at_start = (Q(1, 18) - Q(1, 28))*n*n - (Q(8, 9) - Q(5, 48) + Q(3, 8))*n - 5 - Q(32, 27)
    guard(at_start > 0 and n >= 2*28)
    return at_start


def upper(left, right, bottom, top, enhanced):
    top = min(top, 1 - left)
    remainder = 1 - left - bottom
    width = min(right, top)
    coarse = right * (1-left) / 2
    candidates = []
    z_grid = FINE if enhanced else Z
    for lo, hi in zip(z_grid, z_grid[1:]):
        hi = min(top, hi)
        if lo > hi:
            continue
        quad = right * (right + hi) / 2
        # The exponent h divided by a^2.
        ratio = Q(1, 28) if enhanced else 2*hi
        index = ratio + hi*(3*(1-left) + 2*top + 8*hi - Q(7, 8))
        step = max(0, min(quad - bottom*lo, index))
        roots = hi**2 * (Q(1, 8) + 2*hi) + (top-lo)*step
        above = remainder*(quad + (top*(top-lo) + width*max(0, remainder-lo))/2)
        extra = hi*ratio + (Q(5, 4) + 2*hi)*hi**2
        candidates.append(extra + min(coarse, roots + above))
    return max(candidates)


Z = tuple(Q(j, 256) for j in range(5))
FINE = tuple(Q(j, 1024) for j in range(17))


def certify(enhanced):
    rows = [(Q(0), Q(3, 5), Q(0), Q(1))]
    depth, accepted = 0, 0
    area, margin = Q(0), Q(1)
    while rows:
        guard(depth <= 16)
        pending = []
        for x, X, y, Y in rows:
            if x+y > 1:
                area += (X-x)*(Y-y)
                continue
            gap = Q(2, 27) - upper(x, X, y, Y, enhanced)
            if gap <= 0:
                u, v = (x+X)/2, (y+Y)/2
                pending.extend(((x,u,y,v), (x,u,v,Y), (u,X,y,v), (u,X,v,Y)))
            else:
                area += (X-x)*(Y-y)
                accepted += 1
                margin = min(margin, gap)
        rows = pending
        depth += 1
    guard(area == Q(3, 5) and accepted > 0 and margin > 0)
    return accepted, depth-1, margin


if __name__ == '__main__':
    print("growth high gain at 64", high())
    print("v5 rectangles", *certify(False))
    print("quadratic rectangles", *certify(True))
