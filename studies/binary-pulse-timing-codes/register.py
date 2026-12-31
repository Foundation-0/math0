"""Forward oracle. Prefix trees, transfer matrices, parity columns and a receiver."""
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import combinations, product, accumulate
from operator import xor
from pathlib import Path
import json
import sys


def require(ok, label):
    if not ok:
        raise ValueError(label)


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("accepted malformed input")


# Traversal of an ordered finite tree. The same subtractors work for each model.
def walk(state, branches, rank=0, received=None):
    out = []
    require(rank >= 0, "rank sign")
    while True:
        choices = branches(*state)
        if choices is None:
            break
        for token, child, size in choices:
            if received is None:
                if rank < size:
                    break
                rank -= size
            elif received[len(out):len(out)+1] == [token] and size:
                break
            else:
                rank += size
        else:
            raise ValueError("no path")
        out.append(token)
        state = child
    if received is None:
        require(rank == 0, "rank overflow")
        return out
    require(received == out, "tail")
    return rank


@cache
def arrivals(n, k, q, b):
    if min(n, k, q) < 0 or k > n or q > n:
        return 0
    if n == 0:
        return 1
    return sum(arrivals(n-1, k-(a > 0), q+a-1, b) for a in range(b+1))


def queue(n, k, q, b):
    if n:
        children = [(n-1, k-(a > 0), q+a-1, b) for a in range(b+1)]
        return [(i, x, arrivals(*x)) for i, x in enumerate(children)]
    return None


@cache
def level(z, o, prev, run):
    if min(z, o) < 0 or run > 5:
        return 0
    if not z+o:
        return int(prev == 1)
    return sum(w for _, _, w in levels(z, o, prev, run))


def levels(z, o, prev, run):
    if z+o:
        ans = []
        for bit in range(2):
            st = (z-(1-bit), o-bit, bit, run+1 if bit == prev else 1)
            ans.append((bit, st, level(*st) if prev >= 0 or not bit else 0))
        return ans
    return None


@cache
def ways(n, w, a, b):
    if not w:
        return int(n == 0)
    if not w*a <= n <= w*b:
        return 0
    return sum(ways(n-g, w-1, a, b) for g in range(a, b+1))


def gaps(n, w, a, b):
    if w:
        children = [(n-g, w-1, a, b) for g in range(a, b+1)]
        return [(g, s, ways(*s)) for g, s in zip(range(a, b+1), children)]
    return None


def multiply(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def characteristic(b):
    identity = [[Q(i == j) for j in range(b)] for i in range(b)]
    a = identity[1:]+[[Q(1+(i > 0), b-1) for i in range(b)]]
    m = [[Q(0)]*b for _ in a]
    p = identity
    for k in range(1, b+1):
        m = [[x+k*y for x, y in zip(r, s)] for r, s in zip(m, p)]
        p = multiply(p, a)
    require(all(v >= 0 for row in m for v in row), "positivity")
    if b == 2:
        require(m == p == [[1, 2], [2, 5]], "Pell")
    # Trace recurrence for det(zI-M), with the final matrix as a residual.
    cs = [Q(1)]
    f = identity
    for k in range(1, b+1):
        f = multiply(m, f)
        ck = -sum(f[i][i] for i in range(b))/k
        cs.append(ck)
        for i in range(b):
            f[i][i] += ck
    require(not any(any(r) for r in f), "Cayley-Hamilton")
    cs = [x*(b-1)**(b-1) for x in cs]
    require(all(c.denominator == 1 for c in cs), "scale")
    return [int(x) for x in cs]


def golden(n):
    # Powers in the basis (1,phi), followed by the adjugate of multiplication.
    a, b = 1, 0
    powers = []
    for _ in range(n):
        powers.append((a, b))
        a, b = b, a+b
    a -= 1
    det = abs(a*(a+b)-b*b)
    byclass = {}
    linear = 0
    for v in range(1 << n):
        if v & (v << 1):
            continue
        linear += 1
        if (v & 1) and (v >> (n-1)):
            continue
        x, y = (sum(col[i] for i in range(n) if (v >> i) & 1)
                for col in zip(*powers))
        key = (((a+b)*x-b*y) % det, (a*y-b*x) % det)
        byclass.setdefault(key, []).append(v)
    ds = sorted((i ^ j).bit_count() for group in byclass.values()
                for i, j in combinations(group, 2))
    require(len(byclass) == det and ds == ([] if n%2 else [n//2, n//2, n]), "carry")
    return [linear, sum(map(len, byclass.values())), det, ds]


def wheel(n):
    # Counts of pulses in words for all starting phases. Order the breakpoints
    # {-i alpha} by scaling alpha=(3-sqrt(5))/2 inside a rational enclosure.
    from math import isqrt
    scale = 1 << 64
    t = (3*scale-isqrt(5*scale*scale))//2
    require(all((i*t)//scale == (i*(t+1))//scale for i in range(1, n+1)), "floor")
    words = set()
    for i in range(n+1):
        def f(j):
            return (j*t)//scale
        words.add(tuple(f(k+1-i)-f(k-i) for k in range(n)))
    require(len(words) == n+1, "rotation")
    return sorted(sum(w) for w in words)


def channels():
    table = {}
    for b in range(2, 7):
        table[str(b)] = characteristic(b)
        for k in range(7):
            row = [arrivals(n, k, 0, b) for n in range(b*k+1)]
            tree = [1]
            for i in range(k):
                power = [1]
                new = 0
                for _ in range(b):
                    power = [sum(power[j]*tree[t-j] for j in range(min(t+1, len(power))))
                             for t in range(i+1)]
                    new += power[i]
                tree.append(new)
            require(tree[-1] == sum(row), "tree count")
    counts = [[arrivals(k+t, k, 0, 2) for t in range(k+1)] for k in range(15)]
    require(max(map(max, counts[:-1])) < 2**26 <= counts[14][8] < 2**27
            <= counts[14][10] < 2**28, "queue capacity")
    for k, row in enumerate(counts[:7]):
        for t, n in enumerate(row):
            for i in range(n):
                s = (k+t, k, 0, 2)
                require(walk(s, queue, received=walk(s, queue, i)) == i, "queue inverse")
    lw = [level(80-w, w, -1, 0) for w in range(30)]
    require(max(lw[:-1]) < 2**65 <= lw[-1] < 2**66, "level budget")
    g = (48, 16, 1, 5)
    require(2**33 <= ways(*g) < 2**34, "jitter capacity")
    for state, fn, top in [((51, 29, -1, 0), levels, lw[-1]), (g, gaps, ways(*g))]:
        for i in [0, top-1, 1]+[top*r//257 for r in range(1, 257)]:
            w = walk(state, fn, i)
            require(walk(state, fn, received=w) == i, "tree inverse")
        rejects(walk, state, fn, top)
        rejects(walk, state, fn, 0, w+[1])
    words = [''.join(map(str, walk((51, 29, -1, 0), levels, i)))
             for i in (0, 1, 159, 2**65-1)]
    # Exhaustive small timing balls. Bin occupancies for anchored paths.
    for w in range(1, 5):
        groups = {}
        for gs in product(range(3, 10), repeat=w):
            if (sum(gs)-3*w)%3:
                continue
            ts = tuple(accumulate(gs))
            key = tuple((v-3*i)//3 for i, v in enumerate(ts, 1))
            groups.setdefault(key, []).append(ts)
        for key, rows in groups.items():
            for i, col in enumerate(zip(*rows), 1):
                require(max(col)-min(col) <= 2 and 3*(key[i-1]+i) == min(col), "bin")
        require(len(groups) == 3**w, "grid")
    rll = [[sum(ways(n, w, a, b) for w in range(n+1)) for n in range(17)]
           for a, b in [(1, 2), (2, 6), (3, 15)]]
    return dict(polynomials=table, histories=counts, layers=lw, words=words,
                gaps=ways(*g), rll=rll, wheel=[wheel(i) for i in range(1, 17)],
                golden=[golden(n) for n in range(1, 17)])


def linecode():
    # Six and four bit data parts for the negative entering sign.
    six = [39, 29, 45, 49, 53, 41, 25, 56, 57, 37, 21, 52, 13, 44, 28, 23,
           27, 35, 19, 50, 11, 42, 26, 58, 51, 38, 22, 54, 14, 46, 30, 43]
    four = [11, 9, 5, 12, 13, 10, 6, 14]
    for sign in [0, 1]:
        tab = {}
        for byte in range(256):
            x, y = byte%32, byte//32
            p, q = six[x], four[y]
            change = p.bit_count() != 3
            if sign and (change or x == 7):
                p ^= 63
            mid = sign ^ change
            if y == 7 and x in ((17, 18, 20), (11, 13, 14))[mid]:
                q = 7
            if mid and (q.bit_count() != 2 or y == 3):
                q ^= 15
            tab[16*p+q] = byte
        require(len(tab) == 256 and sum(x.bit_count() == 5 for x in tab) == 134
                and all(x.bit_count() in (5, 6-2*sign) for x in tab), "disparity")
    return [[(256**n+12**n)//2, (256**n-12**n)//2] for n in range(1, 9)]


ORDER = [0, 54, 23, 45, 9, 53, 3, 59]
for pos in range(56):
    x = ORDER[pos]
    ORDER.append(16*(x//4%4)+4*((x//16+1)%4)+(x+3)%4)
INNER = [16*i+4*j+k for i, j, k in product(range(3), repeat=3)]


def columns(extra):
    out = []
    for t, x in enumerate(ORDER):
        a, b, c = x//16, x//4%4, x%4
        h = 1 << (4*a+b) | 1 << (16+4*a+c) | 1 << (32+4*b+c)
        out.append(h | (int(extra and t in (6, 15, 30)) << 48))
    return out


def eliminate(cols, indices):
    basis, null = {}, []
    for i in indices:
        x, y = cols[i], 1 << i
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = (x, y)
                break
            u, v = basis[j]
            x, y = x ^ u, y ^ v
        if not x:
            null.append(y)
    return basis, null


def solve(cols, indices, need):
    basis, null = eliminate(cols, indices)
    require(not null, "ambiguous erasures")
    out = 0
    while need:
        if need.bit_length() not in basis:
            return None
        u, v = basis[need.bit_length()]
        need, out = need ^ u, out ^ v
    return out


def encode(m, extra):
    require(0 <= m < 1 << (27-extra), "payload")
    cells = dict(zip(INNER, [(m << extra >> i) & 1 for i in range(27)]))
    if extra:
        cells[0] = cells[1] ^ cells[2] ^ cells[34] ^ cells[24]
    for x in range(64):
        if x not in cells:
            s = next(v for v in (1, 4, 16) if x//v%4 == 3)
            cells[x] = cells[x-s] ^ cells[x-2*s] ^ cells[x-3*s]
    return [cells[x] for x in ORDER]


def times(bits):
    return [2]+[7+20*i+5*b+u for i, b in enumerate(bits) for u in (0, 10)]


def payload(bits, extra):
    value = sum(bits[ORDER.index(x)] << i for i, x in enumerate(INNER)) >> extra
    require(encode(value, extra) == bits, "parity")
    return value


def aligned(trace, extra, j):
    require(len(trace) == 129 and 0 <= j <= 2 and abs(trace[0]-2) <= j, "pilot")
    bits = []
    for i in range(64):
        x, y = trace[1+2*i:3+2*i]
        b = int(x >= 10+20*i)
        z = 7+20*i+5*b
        require(abs(x-z) <= j and abs(y-z-10) <= j, "timing")
        bits.append(b)
    return payload(bits, extra)


def receive(obs, extra, j, burst=None):
    # Presence in each disjoint timing bin is a binary observation.
    require(0 <= j <= 2 and all(0 <= i < 1305 for i in obs), "slot")
    grid = [7+5*i for i in range(256)]
    hits = [int(any(t in obs for t in range(x-j, x+j+1))) for x in grid]
    cols = columns(extra)
    if burst is None:
        # Enumerate inner assignments in a cost ball, then restore checks.
        costs = [[sum(hits[4*i+k] != int(k%2 == b) for k in range(4))
                  for b in (0, 1)] for i in range(64)]
        sites = [ORDER.index(x) for x in INNER[extra:]]

        def visit(t, m, budget):
            if t == len(sites):
                bits = encode(m, extra)
                if sum(costs[i][b] for i, b in enumerate(bits)) <= 15:
                    return m
                return None
            for b, c in enumerate(costs[sites[t]]):
                if c <= budget:
                    ok = visit(t+1, m | b << t, budget-c)
                    if ok is not None:
                        return ok
            return None

        result = visit(0, 0, 15)
        require(result is not None, "too many flips")
        return result
    require(0 < burst <= 335+20*extra-2*j, "outside burst guarantee")
    for l in range(1306-burst):
        known = {}
        for k, x in enumerate(grid):
            if x+j < l or x-j >= l+burst:
                b = (k & 1) ^ (1-hits[k])
                if known.setdefault(k//4, b) != b:
                    break
        else:
            syn = reduce(xor, (cols[i] for i in known if known[i]), 0)
            sol = solve(cols, [i for i in range(64) if i not in known], syn)
            if sol is not None:
                return payload([known.get(i, (sol >> i) & 1) for i in range(64)], extra)
    raise ValueError("unexplained burst")


def protected():
    require(sorted(ORDER) == list(range(64)), "permutation")
    profile, examples = [], []
    for extra in (0, 1):
        cols = columns(extra)
        require(len(eliminate(cols, range(64))[0]) == 37+extra, "rank")
        # Distinct syndromes through weight three exclude weights 1..6.
        syn = {reduce(xor, xs, 0) for r in range(4) for xs in combinations(cols, r)}
        require(len(syn) == 43745, "syndromes")
        # Every word is even. Enumerate all minimum boxes and test their images.
        mins = []
        for sides in product(list(combinations(range(4), 2)), repeat=3):
            support = [ORDER.index(16*i+4*k+l) for i, k, l in product(*sides)]
            if reduce(xor, (cols[t] for t in support)):
                continue
            v = [int(i in support) for i in range(64)]
            payload(v, extra)
            x, y = times(v), times([0]*64)
            require(len(set(x)^set(y)) == 32 and max(abs(u-v) for u, v in zip(x, y)) == 5,
                    "distance")
            mins.append(support)
        require(mins, "attainment")
        defects = []
        for w in (37, 38, 16, 17, 18):
            windows = [{(a+i)%64 for i in range(w)} for a in range(64)]
            sets = windows if w > 18 else (a | b for a, b in combinations(windows, 2))
            dep = sum(bool(eliminate(cols, sorted(s))[1]) for s in sets)
            defects.append(dep)
        require(defects[0] == defects[2+extra] == 0 and min(defects[1], defects[3+extra]),
                "burst limits")
        profile.append([len(mins), defects])
        for m in [0, 1, 159, (1 << (27-extra))-1]+[1 << i for i in range(27-extra)]:
            bits = encode(m, extra)
            train = times(bits)
            require(len(set(train)) == 129 and aligned(train, extra, 0) == m, "inverse")
            s = (24, 14, 0, 2)
            src = walk(s, queue, m)
            require(walk(s, queue, received=src) == m, "source")
            if m == 159:
                examples.append([src, ''.join(map(str, bits)), train])
        for j in range(3):
            train = times(encode(159, extra))
            changed = [v+(-1)**i*j for i, v in enumerate(train)]
            require(aligned(changed, extra, j) == 159, "jitter")
            require(receive(set(changed)^set(train[1:16]), extra, j) == 159, "flips")
            width = 335+20*extra-2*j
            for start in (0, 617, 1305-width):
                noisy = set(changed)^set(range(start, start+width))
                require(receive(noisy, extra, j, width) == 159, "burst decoder")
            rejects(receive, set(train), extra, j, width+1)
        bad = times(encode(0, extra))
        bad[1] += 5
        bad[2] += 5
        rejects(aligned, bad, extra, 2)
    return dict(order=ORDER, profile=profile, examples=examples)


# A two-bit input selects one of four branches. The next block reveals
# which copy of the zero state was used for a repeated output.
SPLIT = ((('000', 0), ('000', 1), ('001', 2), ('101', 2)),
         (('010', 0), ('010', 1), ('100', 0), ('100', 1)),
         (('000', 0), ('000', 1), ('010', 0), ('010', 1)))


def stream(digits):
    state, text = 0, ''
    for i in list(digits)+[0]:
        block, state = SPLIT[state][i]
        text += block
    return text


def recover(text):
    require(len(text)%3 == 0 and len(text) >= 3, "framing")
    idx, state = [], 0
    for i in range(0, len(text)-3, 3):
        x, y = text[i:i+3], text[i+3:i+6]
        matches = [(d, t) for d, (v, t) in enumerate(SPLIT[state])
                   if x == v and any(f == y for f, _ in SPLIT[t])]
        require(len(matches) == 1, "continuation")
        d, state = matches[0]
        idx.append(d)
    require(SPLIT[state][0][0] == text[-3:], "flush")
    return tuple(idx)


def split_tests():
    for ds in product(range(4), repeat=6):
        text = stream(ds)
        require('11' not in text and recover(text) == ds, "state split")
    rejects(recover, '000111')
    dist = (2, 2, 1)
    flows = [sum(m for m, row in zip(dist, SPLIT) for x, y in row if y == t)
             for t in range(3)]
    require(flows == [4*v for v in dist], "stationary")
    cost = sum(m*x.count('1') for m, row in zip(dist, SPLIT) for x, _ in row)
    require(Q(cost, 8*sum(dist)) == Q(2, 5), "stream cost")
    return [flows, cost]


def signal_checks():
    # Sums of per-slot and per-pulse costs, normalized by payload bits.
    for s, p in product(range(10), range(41)):
        cost = Q(80*s+29*p, 65)
        require((cost < s+Q(p, 2)) == (7*p > 30*s), "crossover")
        if s+p:
            require(cost < min(2*s+p, Q(10*s+5*p, 8)), "dominance")
    require(Q(80*7+29*30, 65) == 7+Q(30, 2), "tie")
    # All possible pairs of inner phases and integer jitter offsets.
    for a, b, e, f in product((0, 1), (0, 1), range(-2, 3), range(-2, 3)):
        first, second = 5*a+e, 5*b+f
        require(a == b or first != second, "locked")
        if abs(e) <= 1 and abs(f) <= 1:
            require(abs(e-f) <= 2 and 10+second-first < 25+e-f, "acquisition")
    for extra in [0, 1]:
        for j in [0, 1, 2]:
            x = times(encode(0, extra))
            y = times(encode(1, extra))
            require(all(abs(a-b) <= 5 for a, b in zip(x, y)), "phase")
            for drift, budget in ((0, 3), (-2, 2)):
                mid = [(a+b+drift)//2 for a, b in zip(x, y)]
                require(all(abs(a-c) <= budget and abs(b+drift-c) <= budget
                            for a, b, c in zip(x, y, mid)), "overlap")
            noisy = set(y)
            for u in y[1:16]:
                noisy.remove(u)
            require(receive(noisy, extra, j) == 1, "fifteen missing pulses")
    # A two-slot change between the earliest two ranks.
    first = walk((51, 29, -1, 0), levels, 0)
    second = walk((51, 29, -1, 0), levels, 1)
    require([i for i, pair in enumerate(zip(first, second)) if pair[0] != pair[1]]
            == [56, 57], "fast minimum")
    # Four alternating fetches and writes. Merge only disjoint neighbouring jobs.
    labels = [0, 0, 1, 1, 0, 0, 1, 1]
    loads = []
    for cuts in product((0, 1), repeat=7):
        beats = [[labels[0]]]
        for split, buf in zip(cuts, labels[1:]):
            if split:
                beats.append([])
            beats[-1].append(buf)
        if all(len(set(v)) == len(v) for v in beats):
            loads.append([len(v) for v in beats])
    require(len(loads) == 8 and min(loads, key=len) == [1, 2, 2, 2, 1], "pipeline")
    return [[sum(len(v) == i for v in loads) for i in range(5, 9)],
            [[j, 756-2*j, 336-2*j, 356-2*j] for j in range(3)],
            [[n, k, w] for n, k, w in ((80, 65, 29), (144, 33, 16),
                                        (1305, 27, 129), (1305, 26, 129))]]


def prefixes():
    aa, bb = 1, 0
    length = []
    for _ in range(9):
        l = 0
        while 2**l < aa or (2**l-aa)**2 < 2*bb*bb:
            l += 1
        length.append(l)
        aa, bb = 3*aa+4*bb, 2*aa+3*bb
    fibers = [{}, {}, {}]
    for history in product(range(3), repeat=8):
        q, dots, events = 0, 0, 0
        for a in history:
            v = q+a-1
            dots = 2*dots+int(v >= 0)
            events = 2*events+int(v != 0)
            q = max(v, 0)
        if q:
            continue
        for f, tag in zip(fibers, (dots, events, (dots, events))):
            f.setdefault(tag, []).append(history)
    census = []
    for f in fibers:
        units, peak = 0, 0
        for values in f.values():
            ordered = sorted((length[8-x.count(0)], x) for x in values)
            offset = 0
            trie = {}
            labels = []
            for l, x in ordered:
                code = offset >> (length[-1]-l)
                require(code < (1 << l), "prefix overflow")
                bits = tuple((code >> i) & 1 for i in reversed(range(l)))
                node = trie
                for digit in bits:
                    require('leaf' not in node, "prefix")
                    node = node.setdefault(digit, {})
                require(not node, "duplicate")
                node['leaf'] = x
                labels.append(bits)
                offset += 1 << (length[-1]-l)
                units += l
            for bits, (_, x) in zip(labels, ordered):
                node = trie
                for d in bits:
                    node = node[d]
                require(node['leaf'] == x, "label")
            peak = max(peak, len(values))
        census.append([len(f), peak, units])
    return [length, census]


def control():
    natural = [columns(False)[ORDER.index(i)] for i in range(64)]
    counts = []
    for w in (21, 22, 5, 6):
        v = [set(range(k, k+w)) for k in range(65-w)]
        candidates = v if w > 6 else (a | b for a, b in combinations(v, 2))
        counts.append(sum(bool(eliminate(natural, s)[1]) for s in candidates))
    require(counts[0] == counts[2] == 0 and min(counts[1], counts[3]) > 0, "control")
    return counts


def main():
    data = dict(channels(), signals=signal_checks(), split=split_tests(),
                labels=prefixes(), natural=control(), disparity=linecode(), **protected())
    wire = (json.dumps(data, sort_keys=True, indent=2)+'\n').encode()
    if sys.argv[1:] == ['--emit']:
        sys.stdout.buffer.write(wire)
    else:
        path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path('data/facts.json')
        require(path.read_bytes() == wire, "certificate mismatch")
        print("forward checks passed")


if __name__ == '__main__':
    main()
