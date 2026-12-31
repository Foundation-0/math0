"""Exact finite checks for the ContractingMemory library.

All arithmetic uses integers and rationals. Every check raises on failure. The certificate depends
only on the checks, so repeated runs write identical bytes.

Usage: python3 -I -B oracle.py [output path]
"""
import itertools
import json
import math
import sys
from collections import Counter
from fractions import Fraction as F

counts = Counter()


def check(condition, group):
    if condition is not True:
        raise RuntimeError(f"check {counts[group] + 1} of group {group} failed")
    counts[group] += 1


def distances(span, q):
    out = [span]
    while out[-1]:
        out.append(math.floor(q * out[-1]))
    return out


# --- the equivalence chain and the autonomous minimum -------------------------------------------

def canonical(labels):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in labels)


def chain(table, n):
    level = tuple(range(n))
    levels = [level]
    for _ in range(n + 1):
        level = canonical(tuple(level[row[s]] for row in table) for s in range(n))
        levels.append(level)
    return levels


def nested_code(levels, horizon, dist):
    """One coordinate per level and binary digit. The digit word numbers a class of level j inside
    its class of level j + 1, at scale dist[horizon - 1 - j]."""
    n = len(levels[0])
    code = []
    for s in range(n):
        point = []
        for j in range(horizon):
            inside = sorted({levels[j][t] for t in range(n)
                             if levels[j + 1][t] == levels[j + 1][s]})
            index = inside.index(levels[j][s])
            point += [dist[horizon - 1 - j] * ((index >> b) & 1) for b in range(2)]
        code.append((levels[horizon][s], tuple(point)))
    return code


def sup(w, v):
    return max((abs(x - y) for x, y in zip(w, v, strict=True)), default=0)


def autonomous():
    out = {}
    for n, letters in ((3, 2), (4, 1)):
        states = tuple(range(n))
        partitions = sorted({canonical(p) for p in itertools.product(states, repeat=n)})
        histogram = Counter()
        for table in itertools.product(itertools.product(states, repeat=n), repeat=letters):
            levels = chain(table, n)
            check(levels[n - 1] == levels[n] == levels[n + 1], "chain")
            words = [states]
            for j in range(1, n):
                words = [tuple(row[s] for s in w) for w in words for row in table]
                check(levels[j] == canonical(zip(*words, strict=True)), "chain")
                check(max(len(set(w)) for w in words) <= len(set(levels[j])), "chain")
            stable = [p for p in partitions if all(
                p[s] != p[t] or all(p[row[s]] == p[row[t]] for row in table)
                for s, t in itertools.combinations(states, 2))]
            for horizon in (1, 2, 3):
                dist = distances(2 ** horizon - 1, F(1, 2))
                check(len(dist) == horizon + 1, "autonomous")
                level = levels[horizon]
                least = min(len(set(p)) for p in stable if all(
                    p[s] != p[t] or level[s] == level[t]
                    for s, t in itertools.combinations(states, 2)))
                check(least == len(set(level)), "autonomous")
                code = nested_code(levels, horizon, dist)
                check(len(set(code)) == n, "autonomous")
                for s, t in itertools.combinations(states, 2):
                    if code[s][0] == code[t][0]:
                        for row in table:
                            check(2 * sup(code[row[s]][1], code[row[t]][1])
                                  <= sup(code[s][1], code[t][1]), "autonomous")
                histogram[f"H{horizon}_{least}"] += 1
        out[f"{n}_states_{letters}_letters"] = dict(sorted(histogram.items()))
    return out


def full_box():
    """All self maps of a small filled box that contract by one half are constant."""
    points = list(itertools.product(range(2), repeat=2))
    good = 0
    for image in itertools.product(points, repeat=len(points)):
        ok = all(2 * sup(image[i], image[j]) <= sup(points[i], points[j])
                 for i, j in itertools.combinations(range(4), 2))
        check(ok == (len(set(image)) == 1), "full_box")
        good += ok
    line = list(range(4))
    for image in itertools.product(line, repeat=4):
        ok = all(2 * abs(image[i] - image[j]) <= abs(i - j)
                 for i, j in itertools.combinations(line, 2))
        check(ok == (len(set(image)) == 1), "full_box")
    # Two exchanged states with constant output have two classes at every level.
    levels = chain(((1, 0),), 2)
    check(all(len(set(p)) == 2 for p in levels), "full_box")
    return {"constant_maps_on_square": good}


# --- delay and parity ---------------------------------------------------------------------------

def tick(x, p, letter):
    a, u = letter
    return (a,) + x[:-1], p ^ u


def emit(x, p, horizon, k):
    n = len(x)
    bits = [x[i * (horizon + 1) + horizon] if i * (horizon + 1) + horizon < n else 0
            for i in range(k - 1)]
    last = min((k - 1) * (horizon + 1) + horizon - 1, n - 1)
    return tuple(bits) + (p ^ x[last],)


def rank_two(rows):
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length()
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    return len(pivots)


def least_exponent(n, horizon):
    k = 0
    while 1 + max(0, n - horizon) > k * (horizon + 1):
        k += 1
    return k


def delay():
    letters = tuple(itertools.product((0, 1), repeat=2))
    for n in range(1, 6):
        states = [(x, p) for x in itertools.product((0, 1), repeat=n) for p in (0, 1)]
        for j in range(4):
            for word in itertools.product(letters, repeat=j):
                image = set()
                for x, p in states:
                    for z in word:
                        x, p = tick(x, p, z)
                    image.add((x, p))
                check(len(image) == 2 ** (1 + max(0, n - j)), "delay_image")
    # Windows determine the final state for every admissible small delay.
    for horizon, k in ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)):
        for n in range(1, k * (horizon + 1) + horizon):
            states = [(x, p) for x in itertools.product((0, 1), repeat=n) for p in (0, 1)]
            for word in itertools.product(letters, repeat=horizon):
                seen = {}
                for x, p in states:
                    key = [emit(x, p, horizon, k)]
                    for z in word:
                        x, p = tick(x, p, z)
                        key.append(emit(x, p, horizon, k))
                    check(seen.setdefault(tuple(key), (x, p)) == (x, p), "delay_window")
    # Differences of runs with common letters are linear over two elements. The symbols and the
    # known new bits have full rank on differences up to the greatest delay, and not beyond it.
    ranks = {}
    for n, k in ((12, 1), (16, 1), (17, 1), (25, 2), (26, 2), (26, 3), (34, 3), (35, 3)):
        # The final difference has n bits and one parity. The first eight bits are common.
        columns = []
        for i in range(n + 1):
            final = [int(j == i) for j in range(n)]
            parity = int(i == n)
            column = final[:8] + [0] * (9 * k)
            for back in range(9):
                old = final[back:] + [0] * back
                for r, bit in enumerate(emit(tuple(old), parity, 8, k)):
                    column[8 + 9 * r + back] = bit
            columns.append(sum(bit << j for j, bit in enumerate(column)))
        rank = rank_two(columns)
        check((rank == n + 1) == (n <= k * 9 + 7), "delay_rank")
        ranks[f"n{n}_k{k}"] = rank
    for horizon in range(1, 12):
        for n in range(1, 80):
            k = least_exponent(n, horizon)
            check(k == math.ceil(F(1 + max(0, n - horizon), horizon + 1)), "delay_formula")
            check(2 ** (1 + max(0, n - horizon)) <= (2 ** k) ** (horizon + 1), "delay_formula")
            check(2 ** (1 + max(0, n - horizon)) > (2 ** (k - 1)) ** (horizon + 1), "delay_formula")
        for k in range(1, 6):
            top = k * (horizon + 1) + horizon - 1
            check(least_exponent(top, horizon) == k, "delay_formula")
            check(least_exponent(top + 1, horizon) == k + 1, "delay_formula")
    check(distances(254, F(1, 2)) == [254, 127, 63, 31, 15, 7, 3, 1, 0], "delay_formula")
    check([least_exponent(n, 8) for n in (12, 16, 17, 25, 26)] == [1, 1, 2, 2, 3], "delay_formula")
    check(2 ** 10 == 1024 and 1024 > 2 ** 9 and 2 ** 9 == 512, "delay_formula")
    check(2 ** 19 == 524288 and 524288 > 4 ** 9 and 4 ** 9 == 262144, "delay_formula")
    check(2 ** 10 <= 3 ** 9, "delay_formula")
    return ranks


def ternary():
    table = ((0, 1, 2, 0, 0, 1, 1, 0), (2, 1, 1, 2, 0, 1, 1, 2))
    sizes = set()
    for increments in range(256):
        rows = []
        p = 0
        for i in range(9):
            rows.append((table[p], table[p ^ 1]))
            p ^= (increments >> i) & 1
        seen = {}
        for start in (0, 1):
            for word in range(1 << 11):
                key = word & 1
                for i, pair in enumerate(rows):
                    key = 3 * key + pair[start][(word >> (8 - i)) & 7]
                value = (start, (word >> 1) & 511)
                if seen.setdefault(key, value) != value:
                    raise RuntimeError("ternary conflict")
        check(len({v for v in seen.values()}) == 1024, "ternary")
        sizes.add(len(seen))
    return {"keys_per_word": [min(sizes), max(sizes)], "assignments": 256 * 2 * 2048}


# --- cycles and the identity letter -------------------------------------------------------------

CUT = (0, 16, 24, 36, 40, 50, 52, 56, 57, 60, 68, 73, 82, 84, 88, 89, 90, 92, 102, 106, 108, 109,
       116, 117, 118, 122, 123, 124, 125, 126, 148, 152, 153, 170, 172, 182, 186, 188, 189, 214,
       219, 220, 221, 238, 254, 255, 280, 308, 312, 313, 316, 346, 348, 374, 380, 381, 382, 444,
       445, 511)


def necklaces(k, length):
    return sum(k ** math.gcd(length, j) for j in range(length)) // length


def rotations(w):
    return {w[j:] + w[:j] for j in range(len(w))}


def peel(live, size, symbols):
    rounds = 0
    rank = {}
    while live:
        dead = {w for w in live
                if all((symbols * w) % size + b not in live for b in range(symbols))}
        if not dead:
            return None, rank
        rounds += 1
        for w in dead:
            rank[w] = rounds
        live = live - dead
    return rounds, rank


def idle():
    for k, length in ((2, 2), (2, 3), (2, 5), (2, 6), (2, 9), (3, 2), (3, 3), (3, 4), (4, 3)):
        words = list(itertools.product(range(k), repeat=length))
        classes = {min(rotations(w)) for w in words}
        check(len(classes) == necklaces(k, length), "necklaces")
        for j in range(length):
            fixed = sum(1 for w in words if w[j:] + w[:j] == w)
            check(fixed == k ** math.gcd(length, j), "necklaces")
    check(necklaces(2, 9) == 60 and 60 < 512, "necklaces")
    # The cut from integer weights close to a sine wave.
    weights = (0, 643, 985, 866, 342, -342, -866, -985, -643)

    def score(w):
        return sum(x * y for x, y in zip(w, weights, strict=True))

    def number(w):
        return sum(b << (8 - i) for i, b in enumerate(w))

    words = list(itertools.product((0, 1), repeat=9))
    cut = {number(w) for w in words
           if score(w) >= 0 > score(w[-1:] + w[:-1])
           or (w == min(rotations(w)) and all(score(v) == 0 for v in rotations(w)))}
    check(cut == set(CUT) and len(CUT) == 60, "cut")
    for w in words:
        check(sum(1 for v in rotations(w) if number(v) in cut) == 1, "cut")
    rounds, rank = peel(set(range(512)) - cut, 512, 2)
    check(rounds == 55, "cut")
    for w in range(512):
        for b in (0, 1):
            nxt = (2 * w) % 512 + b
            if w not in cut and nxt not in cut:
                check(rank[nxt] < rank[w], "cut")
    # Every word of the cut is needed. Without it some cycle survives.
    for w in CUT:
        left, _ = peel(set(range(512)) - (cut - {w}), 512, 2)
        check(left is None, "cut")
    # Attainment. Rotation keeps the class, and nine symbols determine the word.
    for w in words:
        run = [w[i:] + w[:i] for i in range(9)]
        check(tuple(v[0] for v in run) == w and min(rotations(run[8])) == min(rotations(w)), "reset")
    return {"cut": len(cut), "rounds": rounds, "naive": 512}


# --- group actions ------------------------------------------------------------------------------

PERMS = tuple(itertools.permutations(range(3)))


def perm_mul(p, a):
    return tuple(p[i] for i in a)


def sign_bit(p):
    return sum(1 for i, j in itertools.combinations(range(3), 2) if p[i] > p[j]) % 2


def dihedral_mul(m):
    def mul(x, y):
        return ((x[0] - y[0] if x[1] else x[0] + y[0]) % m, x[1] ^ y[1])
    return mul


def hall_ok(assign, images):
    for image in images:
        for r in range(1, len(image) + 1):
            for part in itertools.combinations(image, r):
                union = 0
                for t in part:
                    union |= assign[t]
                if union.bit_count() < r:
                    return False
    return True


def hall_count(table, letters, k):
    """Count the nonempty assignments with k core values that satisfy the matching condition."""
    n = len(table)
    found = []
    masks = range(1, 1 << k)

    def extend(assign):
        size = len(assign)
        # Restrictions of a valid assignment to fewer states satisfy the identity condition.
        rows = [tuple(s for s in range(size) if assign[s] >> i & 1) for i in range(k)]
        if not hall_ok(assign, rows):
            return
        if size == n:
            images = {tuple(sorted(table[s][a] for s in row)) for a in letters for row in rows}
            if hall_ok(assign, images):
                found.append(tuple(assign))
            return
        for mask in masks:
            extend(assign + [mask])

    extend([])
    return found


def horizon_one():
    out = {}
    sym = [[PERMS.index(perm_mul(p, a)) for a in PERMS] for p in PERMS]
    cyc = [[(x + a) % 6 for a in range(6)] for x in range(6)]
    swaps = [PERMS.index(p) for p in ((0, 1, 2), (1, 0, 2), (0, 2, 1))]
    for triple in itertools.combinations(range(6), 3):
        rest = set(range(6)) - set(triple)
        check(any({sym[s][a] for s in triple} == rest for a in range(6)), "hall")
    for name, table, letters in (("sym3_all", sym, range(6)), ("cyc6_all", cyc, range(6)),
                                 ("sym3_three_letters", sym, swaps)):
        found = hall_count(table, letters, 3)
        check((len(found) == 0) == (name == "sym3_all"), "hall")
        check(len(hall_count(table, letters, 2)) == 0, "hall")
        out[name] = len(found)
    edges = [(1 << i) | (1 << j) for i, j in itertools.combinations(range(4), 2)]
    for table, letters in ((sym, range(6)), (cyc, range(6))):
        images = {tuple(sorted(table[s][a] for s in range(6) if edges[s] >> i & 1))
                  for a in letters for i in range(4)}
        check(hall_ok(edges, images), "hall")
    return out


def schedules():
    out = {}
    d4, d32 = dihedral_mul(4), dihedral_mul(32)
    cases = (
        ("sym3", PERMS, perm_mul, 9, 2, lambda k, s, p: (
            0, 0, 1, sign_bit(s), 1, s[0] & 1, p[0] >> 1, s[0] & 1, p[0] >> 1)[k]),
        ("dihedral_8", tuple(itertools.product(range(4), (0, 1))), d4, 8, 2, lambda k, s, p: (
            0, 0, 1, s[1], 1, s[0] & 1, s[0] >> 1, 0)[k]),
        ("cyclic_16", tuple(range(16)), lambda x, y: (x + y) % 16, 8, 2, lambda k, s, p: (
            0, 0, 1, s & 1, 1, s >> 1 & 1, s >> 2 & 1, s >> 3)[k]),
        ("dihedral_64", tuple(itertools.product(range(32), (0, 1))), d32, 7, 3, lambda k, s, p: (
            2, s[1], *(s[0] >> i & 1 for i in range(5)))[k]),
    )
    for name, states, mul, period, symbols, symbol in cases:
        check(all(len({mul(s, a) for s in states}) == len(states) for a in states), "group")
        ranges = [{symbol(k, s, p) for s in states for p in (states if period == 9 else (s,))}
                  for k in range(period)]
        check(set().union(*ranges) == set(range(symbols)), "group")
        for shift in range(1, period):
            check(any(not ranges[k] & ranges[(k + shift) % period] for k in range(period)), "group")
        for start in range(period):
            pairs = set()
            for s, t in itertools.combinations(states, 2):
                olds = states if period == 9 else states[:1]
                if {symbol(start, s, p) for p in olds} & {symbol(start, t, p) for p in olds}:
                    pairs.add((s, t))
            steps = 0
            while pairs:
                steps += 1
                k = (start + steps) % period
                nxt = set()
                for s, t in pairs:
                    for a in states:
                        x, y = mul(s, a), mul(t, a)
                        if symbol(k, x, s) == symbol(k, y, t):
                            nxt.add((x, y) if x < y else (y, x))
                pairs = nxt
                if steps > 8:
                    break
            check(not pairs and steps <= 8, "group")
        out[name] = {"order": len(states), "symbols": symbols, "period": period}
    check(64 > necklaces(2, 9) and 64 <= 2 ** 9 and 64 <= necklaces(3, 9), "group")
    return out


# --- rounding -----------------------------------------------------------------------------------

def rounded(y, rule):
    low = math.floor(y)
    if rule == "floor":
        return low
    if rule == "zero":
        return low if y >= 0 else math.ceil(y)
    twice = 2 * (y - low)
    if twice != 1:
        return low + (twice > 1)
    if rule == "even":
        return low + low % 2
    if rule == "away":
        return low + (y > 0)
    if rule == "up":
        return low + 1
    raise RuntimeError(rule)


def rounding():
    slopes = sorted({F(i, j) for j in range(2, 34) for i in range(1, j)})
    for q in slopes:
        a = 1 / (2 * (1 - q))
        big = math.floor(a)
        even = big - (a == big and big % 2 == 1)
        up = math.ceil(a) - 1
        low = math.ceil(1 / (1 - q)) - 1
        expected = {"away": (-big, big), "even": (-even, even), "up": (-up, big), "zero": (0, 0),
                    "floor": (-low, 0)}
        for rule, (lo, hi) in expected.items():
            fixed = [x for x in range(-40, 41) if rounded(q * x, rule) == x]
            check(fixed == list(range(lo, hi + 1)), "rounding")
    q = F(4, 5)
    table = {rule: [x for x in range(-60, 61) if rounded(q * x, rule) == x]
             for rule in ("away", "even", "up", "zero", "floor")}
    for rule in ("away", "even", "up"):
        check(table[rule] == [-2, -1, 0, 1, 2], "rounding")
    half = [x for x in range(-60, 61) if rounded(F(1, 2) * x, "up") == x]
    check(half == [0, 1] and len(half) != 2 * math.floor(F(1)) + 1, "rounding")
    return {"slopes": len(slopes), "four_fifths": table, "half_up_at_one_half": half}


def stochastic():
    for q in (F(1, 3), F(1, 2), F(4, 5), F(9, 10)):
        reach = range(-12, 13)
        survive = {x: F(int(x != 0)) for x in reach}
        for t in range(1, 25):
            nxt = {}
            for x in reach:
                y = q * x
                low = math.floor(y)
                p = y - low
                check(p * abs(low + 1) + (1 - p) * abs(low) == q * abs(x), "stochastic")
                nxt[x] = p * survive.get(low + 1, F(0)) + (1 - p) * survive[low]
            survive = nxt
            for x in reach:
                check(survive[x] <= q ** t * abs(x), "stochastic")
                check((survive[x] > 0) == (x != 0), "stochastic")
            check(survive[1] == survive[-1] == q ** t, "stochastic")
    return {"steps": 24}


# --- pairs --------------------------------------------------------------------------------------

def survivors(states, core, work, maps):
    """Return the least empty level of the recursion, or None when a pair cycle exists."""
    base = {(s, t) for s, t in itertools.combinations(states, 2)
            if core(s) == core(t) and work(s) != work(t)}
    level, j = base, 0
    while level:
        nxt = set()
        for s, t in base:
            for f in maps:
                x, y = sorted((f(s), f(t)))
                if work(x) != work(y) and (j == 0 or (x, y) in level):
                    nxt.add((s, t))
                    break
        check(nxt <= level, "pairs")
        j += 1
        level = nxt
        if j > len(base) + 1:
            return None
    return j


def has_cycle(states, core, work, maps):
    live = {(s, t) for s, t in itertools.combinations(states, 2)
            if core(s) == core(t) and work(s) != work(t)}
    while True:
        keep = {(s, t) for s, t in live
                if any(tuple(sorted((f(s), f(t)))) in live for f in maps)}
        if keep == live:
            return bool(live)
        live = keep


def pairs():
    q = F(4, 5)

    def drive(x):
        return rounded(q * x + 1, "zero")

    check(drive(1) == 1 and drive(2) == 2, "pairs")
    check(survivors([1, 2], lambda x: 0, lambda x: x, [drive]) is None, "pairs")
    free = survivors(range(5), lambda x: 0, lambda x: x, [lambda x: rounded(q * x, "zero")])
    check(free == 4, "pairs")
    first, second = (0, 0, 1), (1, 2, 2)
    for maps, expected in (([first], 2), ([second], 2), ([first, second], None)):
        got = survivors(range(3), lambda x: 0, lambda x: x, [m.__getitem__ for m in maps])
        check(got == expected, "pairs")
    check({second[0], second[1]} == {1, 2} and {first[1], first[2]} == {0, 1}, "pairs")
    # All pairs of self maps on three points and all self maps on two cores with two workspaces.
    cyclic = 0
    tables = list(itertools.product(range(3), repeat=3))
    for f, g in itertools.product(tables, repeat=2):
        maps = [f.__getitem__, g.__getitem__]
        level = survivors(range(3), lambda x: 0, lambda x: x, maps)
        loop = has_cycle(range(3), lambda x: 0, lambda x: x, maps)
        check((level is None) == loop, "pairs")
        cyclic += loop
    for f in itertools.product(range(4), repeat=4):
        maps = [f.__getitem__]
        level = survivors(range(4), lambda x: x // 2, lambda x: x % 2, maps)
        check((level is None) == has_cycle(range(4), lambda x: x // 2, lambda x: x % 2, maps),
              "pairs")
    return {"unforced_truncation_horizon": free, "cyclic_map_pairs_on_three_points": cyclic}


# --- corners of grid cells ----------------------------------------------------------------------

def odd_grid():
    attained = {}
    for scale in range(1, 9):
        target = 4 * scale * scale
        reachable = 1
        mask = (1 << (target + 1)) - 1
        hits = []
        for d in range(1, target + 10):
            bits = 0
            for k in range(1, 2 * scale, 2):
                bits |= reachable << (k * k)
            reachable = bits & mask
            hit = bool(reachable >> target & 1)
            check(hit == (d <= target and (d - target) % 8 == 0), "odd_grid")
            if hit:
                hits.append(d)
        attained[str(scale)] = hits[:4]
    check((12 - 4) % 8 == 0 and 12 not in attained["1"] and attained["1"] == [4], "odd_grid")
    # The gap bound on rational unit vectors from sums of three and four squares.
    vectors = []
    for a, b, c in itertools.product(range(-3, 4), repeat=3):
        n = 1 + a * a + b * b + c * c
        vectors.append([F(2 * a, n), F(2 * b, n), F(2 * c, n), F(2 - n, n)])
        if c == 0:
            vectors.append([F(2 * a, n), F(2 * b, n), F(2 - n, n)])
    vectors += [[F(1, 2)] * 4, [F(1)], [F(3, 5), F(-4, 5)]]
    # Padding with zeros reaches dimensions above 4 L^2.
    vectors += [v + [F(0)] * extra for v in vectors[:40] for extra in (3, 9)]
    for x in vectors:
        check(sum(c * c for c in x) == 1, "odd_grid")
        d = len(x)
        for scale in (1, 2, 3, 7, 127):
            error = sum((c - F(rounded(scale * c, "up"), scale)) ** 2 for c in x)
            n = d - 4 * scale * scale
            gap = max(min(n % 8, 8 - n % 8), n)
            check(4 * scale * scale * error <= d - F(gap, 4 * scale - 1), "odd_grid")
            check(error <= F(d, 4 * scale * scale), "odd_grid")
    return attained


def main():
    result = {
        "autonomous": autonomous(),
        "full_box": full_box(),
        "delay_ranks": delay(),
        "ternary": ternary(),
        "idle": idle(),
        "horizon_one_assignments": horizon_one(),
        "schedules": schedules(),
        "rounding": rounding(),
        "stochastic": stochastic(),
        "pairs": pairs(),
        "odd_grid": odd_grid(),
    }
    result["checks"] = dict(sorted(counts.items()))
    result["total_checks"] = sum(counts.values())
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if len(sys.argv) > 1:
        with open(sys.argv[1], "w", encoding="ascii") as handle:
            handle.write(text)
    print(f"passed {result['total_checks']} checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
