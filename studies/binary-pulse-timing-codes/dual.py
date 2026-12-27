"""Reverse oracle. Resultants, reflection, bounded compositions and projections."""
import sys
import json
from math import comb
from fractions import Fraction
from itertools import combinations, product, groupby
from functools import lru_cache
from pathlib import Path


def verify(condition):
    if not condition:
        raise ArithmeticError("inconsistent witness")


def determinant(rows):
    # Bareiss elimination on a Sylvester matrix.
    n = len(rows)
    last = sign = 1
    for k in range(n-1):
        if not rows[k][k]:
            h = next((r for r in range(k+1, n) if rows[r][k]), None)
            if h is None:
                return 0
            rows[k], rows[h] = rows[h], rows[k]
            sign = -sign
        d = rows[k][k]
        for r in range(k+1, n):
            for s in range(k+1, n):
                v = d*rows[r][s]-rows[r][k]*rows[k][s]
                verify(v % last == 0)
                rows[r][s] = v//last
        last = d
    return sign*rows[-1][-1]


def resultant(b, z):
    p = [1]*(b-1)+[1-z, z]
    q = [x*(b-i) for i, x in enumerate(p[:-1])]
    rows = []
    for t in (p, q):
        for shift in range(2*b-len(t)):
            rows.append([0]*shift+t+[0]*(2*b-1-len(t)-shift))
    return -determinant(rows)


def polynomial(b):
    # Interpolate from the integer resultant. Coefficients in descending order.
    diff = [resultant(b, i) for i in range(b+1)]
    basis = [Fraction(1)]
    ans = [Fraction(0)]*(b+1)
    for r in range(b+1):
        for i, x in enumerate(basis):
            ans[i] += x*diff[0]
        basis = [(v-r*u)/(r+1) for u, v in zip(basis+[0], [0]+basis)]
        diff = [y-x for x, y in zip(diff, diff[1:])]
    verify(all(v.denominator == 1 for v in ans))
    verify(ans[-1] == (b-1)**(b-1))
    verify(sum(int(v)*(-3)**i for i, v in enumerate(ans)) == resultant(b, -3))

    def derivative(x):
        return sum(k*x**(k-1) for k in range(1, b+1))

    def h(x):
        return (x-1)*derivative(x)-sum(x**i for i in range(1, b+1))

    lo, hi = Fraction(1), Fraction(4)
    for _ in range(40):
        mid = (lo+hi)/2
        if h(mid) < 0:
            lo = mid
        else:
            hi = mid
    verify(h(lo) < 0 <= h(hi))
    verify(sum(v*derivative(lo)**i for i, v in enumerate(ans)) <= 0
           <= sum(v*derivative(hi)**i for i, v in enumerate(ans)))
    return list(map(int, reversed(ans)))


def choose(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def ballot(n, k, height):
    down = n-k
    up = down-height
    if height < 0 or up < 0 or not 0 <= k <= n:
        return 0
    return choose(n, down+up)*(choose(up+down, up)-choose(up+down, up-1))


def source(r, n=24, k=14):
    verify(0 <= r < ballot(n, k, 0))
    y = 0
    record = []
    while n:
        n -= 1
        q0 = ballot(n, k, y-1)
        q1 = ballot(n, k-1, y)
        digit = int(r >= q0)+int(r >= q0+q1)
        record.append(digit)
        r -= q0*(digit >= 1)+q1*(digit == 2)
        y += digit-1
        k -= digit != 0
    verify(r == y == k == 0)
    return record


def source_index(s):
    size = len(s)
    height = idx = 0
    busy = sum(x > 0 for x in s)
    for i, x in enumerate(s):
        for a in range(x):
            idx += ballot(size-i-1, busy-int(a != 0), height+a-1)
        busy -= x > 0
        height += x-1
        verify(0 <= x <= 2 and height >= 0)
    verify(height == 0)
    return idx


@lru_cache(None)
def parts(n, m):
    if m == 0:
        return int(n == 0)
    if m < 0 or not m <= n <= 5*m:
        return 0
    return sum((-1)**j*comb(m, j)*comb(n-5*j-1, m-1) for j in range((n-m)//5+1))


def inventory(w):
    return sum(parts(w, r)*parts(80-w, r) for r in range(1, 41))


def level_string(rank):
    # Order runs of zeros from longest to shortest, runs of ones in reverse.
    left = [51, 29]
    level = 0
    word = ''
    while any(left):
        for length in (range(1, 6) if level else range(5, 0, -1)):
            z, o = left
            if level:
                count = sum(parts(z, i)*parts(o-length, i) for i in range(30))
            else:
                count = sum(parts(z-length, i)*parts(o, i+1) for i in range(30))
            if rank < count:
                word += str(level)*length
                left[level] -= length
                level = 1-level
                break
            rank -= count
        else:
            raise ArithmeticError("no run")
    verify(rank == level == 0)
    return word


def level_index(w):
    verify(set(w) == {'0', '1'} and w[0]+w[-1] == '01')
    verify(w.count('1') == 29 and w.count('0') == 51)
    rank = 0
    for i, d in enumerate(w):
        if d == '0':
            continue
        head = w[:i]+'0'
        t = len(head)-len(head.rstrip('0'))
        z = 51-head.count('0')
        o = 29-head.count('1')
        rank += sum(parts(z-h, m)*parts(o, m+1)
                    for h in range(6-t) for m in range(o))
    verify(max(len(list(g)) for _, g in groupby(w)) <= 5)
    return rank


def golden_data(n):
    # Enumerate independent sets by size. Follow possible bounded integral
    # carries around the join for simultaneous pairs of legal labellings.
    linear = sum(choose(n+1-i, i) for i in range(n+1))
    circular = 1+sum(n*choose(n-i, i)//(n-i) for i in range(1, n//2+1))
    edges = {}
    for s in product((-1, 0, 1), (-1, 0, 1), range(2), range(2)):
        a, b, u, v = s
        edges[s] = []
        for left in range(2-u):
            for right in range(2-v):
                c = a+b-left+right
                if abs(c) <= 1:
                    edges[s].append(((b, c, left, right), int(left != right)))
    totals = [0]*(n+1)
    for start in edges:
        current = {(start, 0): 1}
        for _ in range(n):
            new = {}
            for (where, changes), ways in current.items():
                for finish, cost in edges[where]:
                    key = (finish, changes+cost)
                    new[key] = new.get(key, 0)+ways
            current = new
        for i in range(n+1):
            totals[i] += current.get((start, i), 0)
    verify(totals[0] == circular and all(v%2 == 0 for v in totals[1:]))
    distances = [i for i in range(1, n+1) for _ in range(totals[i]//2)]
    verify(distances == ([n//2, n//2, n] if n%2 == 0 else []))
    return [linear, circular, circular-2*(n%2 == 0), distances]


def angle_weights(n):
    # floor(m*alpha) by squaring a nonnegative integer.
    def floor(m):
        return max(i for i in range(m+1) if 3*m-2*i >= 0 and (3*m-2*i)**2 >= 5*m*m)
    f = [floor(i) for i in range(n+1)]
    return sorted(f[n-i]+f[i]+int(i > 0) for i in range(n+1))


def gap_counts():
    out = []
    for low, high in ((1, 2), (2, 6), (3, 15)):
        # Pulse at the end of each interarrival interval.
        tally = [1]+[0]*16
        for n in range(1, 17):
            for w in range(1, n+1):
                free = n-low*w
                block = high-low+1
                tally[n] += sum((-1)**j*choose(w, j)*choose(free-j*block+w-1, w-1)
                                for j in range(w+1))
        out.append(tally)
    # Maximal separated timing code for two interior pulses via disjoint
    # output sets. Each legal path has one representative in the coarse grid.
    for total in range(9, 28, 3):
        paths = [(i, j) for i in range(3, 10) for j in range(i+3, i+10)
                 if 3 <= total-j <= 9]
        grid = [(x, y) for x, y in paths if x%3 == y%3 == 0]
        balls = [{(x+a, y+b) for a, b in product(range(-1, 2), repeat=2)}
                 for x, y in grid]
        verify(len(set.union(*balls)) == len(grid)*9)
        for x, y in paths:
            verify((x-x%3, y-y%3) in grid)
    # Decode a coarse grid path by restoring its lexicographic index.
    for rank in (0, 1, 159, 2**33-1, parts(48, 16)-1):
        rem = 48
        off = rank
        x = [0]
        for m in reversed(range(16)):
            for a in range(1, 6):
                if off < parts(rem-a, m):
                    break
                off -= parts(rem-a, m)
            rem -= a
            x.append(x[-1]+3*a)
        verify(rem == off == 0)
        r = 0
        for i in range(16):
            r += sum(parts(48-x[i]//3-h, 15-i) for h in range(1, (x[i+1]-x[i])//3))
        verify(r == rank and x[-1] == 144)
    return out


def disparity_distribution():
    state = [1, 0]
    rows = []
    for _ in range(8):
        for size, swaps in [(32, {0, 1, 2, 4, 8, 15, 16, 23, 24, 27, 29, 30, 31}),
                            (8, {0, 4, 7})]:
            nxt = [0, 0]
            for entry in range(size):
                for sign, number in enumerate(state):
                    nxt[sign ^ (entry in swaps)] += number
            state = nxt
        rows.append(state)
    return rows


def order():
    # Closed form of the alternating coordinate exchange.
    result = []
    for time in range(64):
        seed = (0, 54, 23, 45, 9, 53, 3, 59)[time & 7]
        ab, c = divmod(seed, 4)
        a, b = divmod(ab, 4)
        stage = time >> 3
        if stage & 1:
            a, b = b, a
        result.append(16*((a+stage//2)%4)+4*((b+(stage+1)//2)%4)+(c-stage)%4)
    verify(set(result) == set(range(64)))
    return result


def rows(p, plus):
    # Each information site generates the indicator of an eight-corner box.
    generators = []
    for a, b, c in product(range(3), repeat=3):
        box = {16*i+4*j+k for i in (3, a) for j in (3, b) for k in (3, c)}
        generators.append(sum(1 << t for t, x in enumerate(p) if x in box))
    if plus:
        pivot = generators.pop(0)
        control = (1 << 6)+(1 << 15)+(1 << 30)
        verify((pivot & control).bit_count()%2 == 1)
        generators = [w ^ pivot if (w & control).bit_count()%2 else w for w in generators]
    return generators


def dependent(gens, erase):
    # Row-reduce projected generator words outside the erased interval.
    pivots = {}
    for row in gens:
        r = row & ~erase
        while r:
            bit = r & -r
            if bit not in pivots:
                pivots[bit] = r
                break
            r ^= pivots[bit]
        if not r:
            return True
    return False


def supports(p, plus):
    basis = rows(p, plus)
    verify(not dependent(basis, 0))
    result = []
    for w in [37, 38, 16, 17, 18]:
        blocks = []
        for s in range(64):
            t = (2**w-1)*2**s
            blocks.append((t >> 64) | (t % 2**64))
        masks = blocks if w >= 37 else (x | y for x, y in combinations(blocks, 2))
        result.append(sum(dependent(basis, erased) for erased in masks))
    verify(result[0] == 0 and result[1] > 0 and result[2+plus] == 0 and result[3+plus] > 0)
    minimum = 0
    side_masks = []
    for axis in (1, 4, 16):
        side_masks.append([sum(2**t for t, x in enumerate(p) if (x//axis)%4 in s)
                           for s in combinations(range(4), 2)])
    for x, y, z in product(*side_masks):
        v = x & y & z
        verify(v.bit_count() == 8)
        minimum += dependent(basis, v)
    verify(minimum > 0)
    return [minimum, result]


def bits_for(m, basis):
    v = 0
    for i in range(m.bit_length()):
        if (m >> i) & 1:
            v ^= basis[i]
    return format(v, '064b')[::-1]


def read_wire(p, t, plus, j):
    stream = {}
    verify(len(t) == len(set(t)) == 129)
    for v in t:
        index, delta = divmod(v, 5)
        verify(abs(delta-2) <= j and index <= 256)
        stream[index] = 1
    verify(0 in stream)
    cube = [0]*64
    for i in range(64):
        cell = sum(stream.get(1+4*i+s, 0) << s for s in range(4))
        verify(cell in (5, 10))
        cube[p[i]] = cell == 10
    for stride in [1, 4, 16]:
        for x in range(64):
            if x//stride%4 == 0:
                verify(sum(cube[x+r*stride] for r in range(4))%2 == 0)
    verify(not plus or (cube[p[6]]+cube[p[15]]+cube[p[30]])%2 == 0)
    s = [cube[x] for x in range(64) if 3 not in (x%4, x//4%4, x//16)]
    return sum(2**i for i, v in enumerate(s[plus:]) if v)


def raw(bits):
    mask = '1'+''.join('1010' if b == '0' else '0101' for b in bits)
    return [2+5*t for t, digit in enumerate(mask) if digit == '1']


def raw_cert(p, plus):
    gen = rows(p, plus)
    for r in list(range(128))+[2**k for k in range(len(gen))]+[2**len(gen)-1]:
        seq = raw(bits_for(r, gen))
        verify(len(seq) == 129)
        for j in (0, 1, 2):
            verify(read_wire(p, [x+j*(i%3-1) for i, x in enumerate(seq)], plus, j) == r)
    zero = raw('0'*64)
    ones = raw(bits_for(2**len(gen)-1, gen))
    verify(read_wire(p, ones, plus, 0) == 2**len(gen)-1)
    verify(max(y-x for x, y in zip(zero, ones)) == 5)
    # Collision at radius three on a locked grid, and at two with unknown phase.
    for delta, radius in [(0, 3), (-2, 2)]:
        verify(all(abs(y+delta-x) <= 2*radius for x, y in zip(zero, ones)))
    for t in range(1, 129):
        bad = zero.copy()
        bad[t] += 5
        try:
            read_wire(p, bad, plus, 0)
        except ArithmeticError:
            continue
        raise ArithmeticError("changed pulse")
    thin = [0, 9, 13, 22, 35, 43, 50, 58]
    short = [3, 7, 15, 18, 19, 38, 41, 42, 46, 48, 53, 54]
    long = [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21,
            26, 27, 28, 29, 30, 31, 34, 36, 37]
    for sites in [thin, long, long if plus else short]:
        alt = raw(''.join(str(int(i in sites)) for i in range(64)))
        verify(read_wire(p, alt, plus, 0) != 0)
        changes = sorted(set(zero).symmetric_difference(alt))
        verify(len(changes) == 4*len(sites))
        for j in range(3):
            # The earliest and latest changed bins can move inward independently.
            span = changes[-1]-changes[0]+1-2*j
            dual = min(max(changes[h-1]-changes[0], changes[-1]-changes[h])+1-2*j
                       for h in range(1, len(changes)))
            if sites == long:
                verify(span == 756-2*j and dual == 356-2*j)
            if sites == short:
                verify(dual == 336-2*j)
    w = bits_for(159, gen)
    return [source(159), w, raw(w)]


def streaming():
    def step(state, symbol):
        if state == 0 and symbol >= 2:
            return 1+4*(symbol-2), 2
        return (0, 2, 0)[state]+(symbol//2)*2, symbol%2

    possible = {}
    mass = [0, 0, 0]
    total = 0
    for s in range(3):
        for d in range(4):
            x, t = step(s, d)
            amount = 1 if s == 2 else 2
            total += amount*x.bit_count()
            mass[t] += amount
            for e in range(4):
                y, _ = step(t, e)
                pair = 8*x+y
                verify(pair & (pair << 1) == 0)
                verify(possible.setdefault((s, pair), (d, t)) == (d, t))
    verify(mass == [8, 8, 4] and total == 16)
    for msg in range(4**5):
        s = 0
        blocks = []
        for i in range(6):
            w, s = step(s, (msg >> (2*i))%4)
            blocks.append(w)
        t = 0
        output = 0
        for i, (u, v) in enumerate(zip(blocks, blocks[1:])):
            d, t = possible[t, 8*u+v]
            output += d*4**i
        verify(output == msg)
    return [mass, total]


def budgets():
    a, b, c, d = [level_string(i) for i in (0, 1, 159, 2**65-1)]
    verify(int(a, 2) ^ int(b, 2) == 3 << 22)
    for word in (a, b, c, d):
        verify(len(word) == 80 and word.count('1') == 29)
    verify(2*80-2*65 == 30 and 65-2*29 == 7)
    verify(8*80 < 65*10 and 8*29 < 65*5 and 80 < 65*2 and 29 < 65)
    metrics = []
    for radius in range(3):
        def size(symbols):
            return (symbols*4-1)*5+1-2*radius
        metrics.append([radius]+[size(k) for k in (38, 17, 18)])
    totals = []
    for aug in (False, True):
        data = rows(order(), aug)
        t = raw(bits_for(0, data))
        verify(1305+t[0]-t[-1] == 30)
        totals.append([5*(1+4*len(order())+4), len(data), len(t)])
    # Double buffering. The three optional overlaps are independent.
    counts = [comb(3, t) for t in range(3, -1, -1)]
    return [counts, metrics, [[len(d), inventory(29).bit_length()-1, d.count('1')],
                              [48*3, parts(48, 16).bit_length()-1, 16]]+totals]


def label_test():
    # The conjugate of lambda is its reciprocal. Its positive powers lie in (0,1).
    traces = [2, 6]
    while len(traces) < 9:
        traces.append(6*traces[-1]-traces[-2])
    lengths = [0]+[(k-1).bit_length() for k in traces[1:]]
    info = []
    for alphabet in ([(0,), (1,)], [(0,), (1,)], [(0, 1), (1, 0), (1, 1)]):
        index = len(info)
        observed = largest = bits = 0
        for log in product(alphabet, repeat=8):
            current = {(0, 0): 1}
            for entry in log:
                dest = {}
                for (back, cost), multiplicity in current.items():
                    for x in (0, 1, 2):
                        load = x+back
                        output = (int(load > 0), int(load != 1))
                        if entry != (output if index == 2 else (output[index],)):
                            continue
                        item = (max(0, load-1), cost+int(x > 0))
                        dest[item] = dest.get(item, 0)+multiplicity
                current = dest
            freq = [current.get((0, k), 0) for k in range(9)]
            if sum(freq):
                observed += 1
                largest = max(largest, sum(freq))
                slots = 1
                old = 0
                for count, depth in zip(freq, lengths):
                    slots = (slots << (depth-old))-count
                    verify(slots >= 0)
                    bits += count*depth
                    old = depth
        info.append([observed, largest, bits])
    left, right = 1, 0
    for _ in range(8):
        left, right = 2*left+right, left+right
    verify([rec[0] for rec in info] == [256, 256, left])
    return [lengths, info]


def reference_projection():
    base = rows(list(range(64)), False)
    misses = []
    for length in (21, 22, 5, 6):
        blocks = [(2**length-1) << i for i in range(65-length)]
        unions = blocks if length > 10 else [v | u for v, u in combinations(blocks, 2)]
        misses.append(sum(dependent(base, u) for u in unions))
    return misses


def calculate():
    cert = {"signals": budgets(), "split": streaming(),
            "labels": label_test(), "natural": reference_projection()}
    cert['polynomials'] = {str(k): polynomial(k) for k in range(2, 7)}
    cert['histories'] = [[ballot(k+t, k, 0) for t in range(k+1)] for k in range(15)]
    for k, row in enumerate(cert['histories']):
        for t, ways in enumerate(row):
            for r in (range(ways) if k < 7 else [0, ways//2, ways-1]):
                verify(source_index(source(r, k+t, k)) == r)
    cert['layers'] = [inventory(p) for p in range(30)]
    verify(max(cert['layers'][:29]).bit_length() == 65 and inventory(29).bit_length() == 66)
    cert['words'] = [level_string(i) for i in (0, 1, 159, 2**65-1)]
    for i in [0, 1, 159, 2**65-1, inventory(29)-1]+[2**v for v in range(65)]:
        verify(level_index(level_string(i)) == i)
    cert['rll'] = gap_counts()
    cert['gaps'] = parts(48, 16)
    verify(cert['gaps'].bit_length() == 34)
    cert['golden'] = [golden_data(n) for n in range(1, 17)]
    cert['wheel'] = [angle_weights(n) for n in range(1, 17)]
    cert['disparity'] = disparity_distribution()
    p = order()
    cert['order'] = p
    cert['profile'] = [supports(p, mode) for mode in range(2)]
    cert['examples'] = [raw_cert(p, mode) for mode in range(2)]
    return cert


if __name__ == "__main__":
    expected = json.dumps(calculate(), indent=2, sort_keys=True)+"\n"
    target = Path(sys.argv[1] if len(sys.argv) > 1 else 'data/facts.json')
    verify(expected.encode('ascii') == target.read_bytes())
    print('projection checks passed')
