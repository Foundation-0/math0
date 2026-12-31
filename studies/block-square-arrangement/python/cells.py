"""Forward checks. Enumerate actual painted arrays, then build balanced rectangles."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import isqrt


def require(ok, *case):
    if not ok:
        raise ArithmeticError(case)


def ceiling(n):
    return 0 if n == 0 else isqrt(n - 1) + 1


def cost(n):
    return ceiling(4 * n)


def side(counts):
    return (sum(map(cost, counts)) + 1) // 2


def valid(array, width):
    for i in range(width):
        if len(set(array[i * width:(i + 1) * width]) - {0}) > 1:
            return False
        if len(set(array[i::width]) - {0}) > 1:
            return False
    return True


def tiny():
    totals = []
    for width in range(4):
        seen = set()
        good = 0
        for array in product(range(4), repeat=width * width):
            if valid(array, width):
                good += 1
                seen.add(tuple(array.count(j) for j in (1, 2, 3)))
        totals.append(good)
        for ns in product(range(width * width + 2), repeat=3):
            require((ns in seen) == (side(ns) <= width), ns, width)
    # Dropping either coordinate condition admits (1,2) on side two.
    for bad in [(1, 0, 2, 2), (1, 2, 0, 2)]:
        require(not valid(bad, 2) and side((1, 2)) == 3, bad)
    return totals


def build(ns):
    height = width = 0
    cells = {}
    for label, n in enumerate(reversed(ns), 1):
        a, extra = divmod(cost(n), 2)
        b = a + extra
        require(a * b >= n and b - a <= 1, n)
        if height < width:
            a, b = b, a
        for index in range(n):
            row, column = divmod(index, b)
            pos = height + row, width + column
            require(pos not in cells and row < a, n, pos)
            cells[pos] = label
        height += a
        width += b
        require(abs(height - width) <= 1, ns)
    size = max(height, width)
    out = [cells.get((i, j), 0) for i in range(size) for j in range(size)]
    require(valid(out, size), ns)
    require(tuple(out.count(i) for i in range(len(ns), 0, -1)) == ns, ns)
    require(size == side(ns) and height + width == sum(map(cost, ns)), ns)
    return size


def arithmetic():
    for n in range(4097):
        u, v = ceiling(n), cost(n)
        require(n <= u*u and (not u or (u-1)**2 < n), n)
        require(v*v >= 4*n and (not v or (v-1)**2 < 4*n), v)
        require(2*u-v in (0, 1) and 3*(2*u-v) <= v, n)
        require(3*v*v <= 16*n and ((3*v*v == 16*n) == (n in (0, 3))), n)
        if n >= 7:
            require(3*(n+1)**2 <= 4*n*n, n)
        for d in range(1, 10):
            a = isqrt(d*d*n)
            q, r = divmod(a, d)
            require(q*d + r == a and 0 <= r < d, d, a)
            if a*a == d*d*n:
                require(r == 0 and q*q == n, d, n)
    for a, b, c, d in product(range(9), repeat=4):
        require((a*b)*c == a*(b*c) and (a+b)*c == a*c+b*c, a, b, c)
        require(a+b+(c+d) == a+c+(b+d) and a*b*(c*d) == a*c*(b*d), a, b)
        require((a*b)**2 == a*a*b*b and (a+b)**2 == a*a+b*b+2*a*b, a, b)
        require((a <= b) == (a*a <= b*b) == (a+c <= b+c), a, b)
        require(2*a*b <= a*a+b*b and 4*a*b <= (a+b)**2, a, b)
        require((2*a+1)**2 == 4*a*(a+1)+1 and 4*a == 2*a+2*a, a)
        require(12*(a+b)**2 <= 28*a*a+21*b*b, a, b)
        if a <= c and b <= d and a+b == c+d:
            require(a == c and b == d, a, b)
        if a <= b+c:
            require(a-min(a, b) <= c, a, b, c)
        if b <= a+1 and a+b <= 2*c:
            require(b <= c, a, b)
        if d:
            require((d*a == d*b) == (a == b), a, b, d)
        if b*a*a <= d*c*c and b*c*c <= d*a*a:
            require(b*a*c <= d*c*a, a, b, c, d)


@lru_cache(None)
def interval(n):
    base = 1 << 40
    return isqrt(n * base * base), ceiling(n * base * base)


def cut(ns, factor, divisor):
    # Enclose sum sqrt(factor*n)/divisor in rational units.
    lower = sum(interval(n * factor)[0] for n in ns)
    upper = sum(interval(n * factor)[1] for n in ns)
    unit = divisor << 40
    first = (upper + unit - 1) // unit
    require((first - 1)*unit < lower <= upper <= first*unit, ns)
    require(upper < first*unit or lower == upper, ns)
    return first, upper == first*unit, upper, unit


def scaled(ns, t, high, unit):
    prices = [cost(t*t*n) for n in ns]
    amount = sum(prices)
    diagonal = 4*t*t*sum(ns)
    pair = sum(2*a*b for i, a in enumerate(prices) for b in prices[:i])
    envelope = diagonal + pair
    require(envelope <= amount**2, ns, t)
    exact = all(isqrt(n)**2 == n for n in ns)
    require((envelope == amount**2) == exact, ns, t)
    if exact:
        require(amount == 2*t*sum(map(isqrt, ns)), ns)
    require(sum(max(0, v-1) for v in prices) + len(ns) >= amount, ns)
    # The envelope is an upper bound on the mass cut. Test several
    # common lower weights including the sharp ratio and the scaled prices.
    for x, y in ((1, 1), (16, 3), (4*t*t, 1), (11, 7)):
        low = sum(isqrt(x*n//y) for n in ns)
        require(4*t*t*y*low*low <= envelope*x, ns, t, x, y)
    if sum(n > 0 for n in ns) <= 1:
        require(envelope == 4*t*t*sum(ns), ns, t)
    elif not exact:
        require(4*t*t*high*high <= envelope*unit*unit, ns, t)
    return (amount + 1)//2


def families():
    for k in range(130):
        require(side([2]*k) == (3*k+1)//2 and 2*k-side([2]*k) == k//2, k)
        require(side([3]*k) == 2*k, k)
        for s in range(10):
            require((side([3]*k) <= s) == (2*k <= s), k, s)
        if k >= 2:
            for v in range(1, k+1):
                for u in (v+1, 2*v+1):
                    require(3*(k+1)**2*v*v <= 3*(u*k)**2, k, u, v)
            require(3*(k+1) <= (2*k)**2 < side([3]*(k+1))**2, k)
    require(12*(3+5) < 189 < 12*16 and side([3, 5]) == 5, 'strict')
    require(cut([3, 5], 1, 1)[2]**2*12 < 189*(1 << 80), 'strict mass')
    require(side([12, 20]) == 8 and side([2, 2]) == 3, 'padding')
    for t in range(1, 100):
        require(side([3*t*t, 3*t*t]) > 3*t == side([t*t, 4*t*t]), t)
        require(side([3*(1**t), 5*(1**t)]) > 4, t)
        require(2**t >= t+1 and 3**t >= t+1, t)


def main():
    arithmetic()
    families()
    print('valid_grids', *tiny())
    digest = sha256()
    cases = fits = saved = rescued = 0
    for length in range(5):
        for ns in combinations_with_replacement(range(16), length):
            cases += 1
            size = build(ns)
            orig = sum(map(ceiling, ns))
            fee = sum(2*ceiling(n)-cost(n) for n in ns)
            require(orig-size == fee//2 <= length//2 and 3*orig <= 4*size, ns)
            first, on_edge, upper, unit = cut(ns, 1, 1)
            safe = cut(ns, 12, 3)[0]
            values = tuple(scaled(ns, t, upper, unit) for t in (1, 2, 3, 4, 8, 9, 27))
            require(first <= size <= safe and size == values[0], ns)
            squares = all(ceiling(n)**2 == n for n in ns)
            require(on_edge == squares, ns)
            for s in range(17):
                ok = size <= s
                fits += ok
                saved += ok and s < orig
                rescued += not ok and first <= s
                require(ok == (2*orig <= 2*s+fee), ns, s)
                require(ok or s > 3 or s < first, ns, s)
                require(not ok or s > 2 or s >= orig, ns, s)
                possible = upper < unit*s or (squares and orig <= s)
                require(possible == (s >= first), ns, s)
                for t, need in zip((1, 2, 3, 4, 8, 9, 27), values):
                    require(need > s*t or possible, ns, s, t)
                    require(need <= s*t or not (squares and orig <= s), ns, s, t)
            # At the first strictly feasible side, check the quantitative
            # scale bound, and explicitly reach a power in each alphabet.
            s = first + int(on_edge)
            bound = unit*unit*s*s*length
            require(upper**2 < (unit*s)**2, ns)
            require(side([bound*bound*n for n in ns]) <= bound*s, ns)
            for base in (2, 3):
                t = 1
                while side([n*t*t for n in ns]) > t*first:
                    require(t < bound, ns, base)
                    t *= base
            digest.update(repr((ns, values, first, safe, on_edge, fee)).encode('ascii'))
    print('profiles decisions fits saved repairable', cases, cases*17, fits, saved, rescued)
    print('outcomes_sha256', digest.hexdigest())
    print('boundaries 1,2:3 2,2:3 3,5:5 12,20:8 cutoff_squared=3/4')


if __name__ == '__main__':
    main()
