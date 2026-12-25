#!/usr/bin/env python3
"""Exact checks for the results in PROOFS.md and README.md. Standard library only.

Every decision uses int or Fraction. There are no assert statements, so -O skips nothing.
The input, eim1_data.json, holds numbers transcribed from the public report it names.
Exit code 0 only if every check passes."""
import datetime as dt
import itertools
import json
import pathlib
import sys
from collections import Counter
from fractions import Fraction as F
from math import comb, gcd

DATA = json.loads((pathlib.Path(__file__).resolve().parent / "eim1_data.json").read_text(encoding="utf-8"))
failed, total = [], 0


def check(name, ok, detail):
    global total
    total += 1
    if not ok:
        failed.append(name)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")


# ------------------------------------------------------------------ the raster
ROWS = [list(bytes.fromhex(r)) for r in DATA["raster"]]
ROW_MAJOR, COL_MAJOR = (0, 3, 1, 4, 2, 5, 6, 7), (0, 1, 2, 6, 3, 4, 5, 7)   # Braille bit of each 16 s slot
OCC = [sorted(8 * i + k for i, r in enumerate(ROWS) for k, b in enumerate(ROW_MAJOR) if r[c] >> b & 1) for c in range(20)]
ALL = sorted(s for o in OCC for s in o)
START = dt.datetime.fromisoformat(DATA["times_pst"]["authorised"])
seconds = lambda s: int((dt.datetime.fromisoformat(s) - START).total_seconds())   # after the authorisation

check("raster.shape", len(ROWS) == 129 and all(len(r) == 20 for r in ROWS) and len(ALL) == 1038, "129 x 20 cells, 1038 dots")
active, nonzero = sum(any(r) for r in ROWS), sum(x > 0 for r in ROWS for x in r)
a, q = F(active, 129), 1 - F(nonzero, 2580)
cost = 129 + 20 * active + 8 * nonzero
check("raster.two_level_cost", (active, nonzero, cost) == (102, 696, 7737) and cost < 20640 and q > (a + F(1, 20)) / 8,
      f"{cost} bits against 20640; {active} active rows, threshold (a+1/C)/8 = {(a + F(1, 20)) / 8}, empty share q = {q}")
grid = 0
for T, C in itertools.product(range(1, 6), range(1, 6)):
    for act in range(T + 1):
        for full in range(act, act * C + 1):
            grid += (T + C * act + 8 * full < 8 * T * C) != (1 - F(full, T * C) > (F(act, T) + F(1, C)) / 8)
check("crossover.rule", grid == 0, "two-level coding wins exactly when q > (a+1/C)/8, all grids up to 5 x 5")
check("crossover.counterexample", 8 + 20 * 7 + 8 * 140 == 1268 < 1280 and F(1, 8) < F(21, 160) and F(1, 8) > (F(7, 8) + F(1, 20)) / 8,
      "one empty row and seven full rows at C=20: 1268 < 1280 with q = 1/8 below 21/160")

first, last = [o[0] for o in OCC], [o[-1] for o in OCC]
gone, late = [c for c in range(20) if last[c] <= 40], [c for c in range(20) if first[c] > 33]
check("raster.population", len([c for c in range(20) if first[c] <= 33]) == 17 and [(c, last[c]) for c in gone] == [(0, 39), (4, 39), (11, 40)]
      and [(c, first[c]) for c in late] == [(5, 41), (12, 51), (18, 39)],
      "17 columns have posted by slot 33; three post last at slots 39, 39, 40; three first appear at slots 39, 41, 51")
n = DATA["messages_before_praise"]
s6, s7, praise = ALL[n - 1], ALL[n], seconds(DATA["times_pst"]["praised"])
undelayed = any(s6 in o and s6 - 1 not in o for o in OCC)
lo, hi = praise - 16 * (s7 + 1), praise - 16 * s6
check("raster.origin", (s6, s7) == (1002, 1004) and 1003 not in ALL and undelayed and (lo, hi) == (18, 66),
      f"slot 0 opens more than {lo} s and at most {hi} s after the authorisation")
gap = max((y - x, x, y) for x, y in zip(ALL, ALL[1:]))
check("raster.silence", gap == (216, 228, 444) and (215 * 16, 217 * 16) == (3440, 3472),
      "slots 229 to 443 are empty: a silence between 3440 and 3472 s (57.3 to 57.9 min)")
back = sorted(min(s for s in OCC[c] if s >= 444) for c in range(20) if c not in gone)
check("raster.restart", len(back) == 17 and back[15] == 447 and back[16] == 462, "16 of the 17 remaining columns resume within 4 slots, the last at +18")
chance = F(1)
for _, c in DATA["quote_cells"]:
    chance *= F(sum(r[c] > 0 for r in ROWS), 129)
check("raster.quotes", len(DATA["quote_cells"]) == 18 and all(ROWS[i][c] for i, c in DATA["quote_cells"]) and chance < F(1, 10 ** 11),
      "18 of 18 quoted lines sit on an occupied cell of their column; under independence the chance is below 1e-11")
co, wrap = [[0] * 8 for _ in range(8)], [[0] * 8 for _ in range(8)]
for i, r in enumerate(ROWS):
    for c in range(20):
        for x, y in itertools.product(range(8), repeat=2):
            co[x][y] += x != y and r[c] >> x & 1 and r[c] >> y & 1
            wrap[x][y] += i < 128 and r[c] >> x & 1 and ROWS[i + 1][c] >> y & 1
score = lambda p: sum(co[x][y] for x, y in zip(p, p[1:])) + wrap[p[-1]][p[0]]
better = sum(score(p) >= score(ROW_MAJOR) for p in itertools.permutations(range(8)))
check("raster.reading_order", (score(ROW_MAJOR), score(COL_MAJOR), better) == (177, 156, 119),
      f"adjacent pairs: 177 read across, 156 read down; {better} of 40320 orders reach 177")
runs, histories = Counter(), 1
for o in OCC:
    for x in o:
        if x - 1 not in o:
            length = next(k for k in itertools.count(1) if x + k not in o)
            runs[length] += 1
            histories *= comb(2 * length, length) // (length + 1)
check("raster.histories", sum(k * v for k, v in runs.items()) == 1038 and max(runs) == 13 and 2 ** 200 < histories < 2 ** 201,
      "between 2^200 and 2^201 arrival patterns give these dots under the next-free-place rule")
posts = [seconds(s) for s in DATA["lead_posts_pst"]]
best = max(sum((t - t0) // 16 in OCC[c] for t in posts) for t0 in range(lo + 1, hi + 1) for c in range(20))
check("raster.not_the_whole_board", best == 4, "no column carries more than 4 of the lead's 7 quoted board posts")


# ------------------------------------------------------------------ waiting for a full row before serving
def serve(groups):
    """Serve groups (ready time, release times by round) in order: 16 at a time, 4 time units per batch."""
    clock, batches, delays = 0, 0, []
    for ready, rounds in groups:
        for releases in rounds:
            for k in range(0, len(releases), 16):
                clock, batches = max(clock, ready) + 4, batches + 1
                delays += [clock - s for s in releases[k:k + 16]]
    delays.sort()
    return batches, clock, delays[(99 * len(delays) + 99) // 100 - 1]   # nearest-rank 99th percentile


def per_slot(gap):
    count = Counter(ALL)
    return serve([(s * gap, [[s * gap] * count[s]]) for s in sorted(count)])


def per_row(gap):
    groups = []
    for i in range(129):
        cells = [[s * gap for s in o if s // 8 == i] for o in OCC]
        groups.append(((8 * i + 7) * gap, [[x[k] for x in cells if len(x) > k] for k in range(max(map(len, cells)))]))
    return serve(groups)


res = {g: (per_slot(g), per_row(g)) for g in (1, 64)}
check("batching.dense", res[1] == ((534, 2136, 1093), (256, 1195, 188)), "slots 1 apart: waiting for the row cuts batches 534 to 256 and finishes sooner, 1195 against 2136")
check("batching.sparse", res[64] == ((534, 65796, 4), (256, 65992, 452)), "slots 64 apart: it finishes later, 65992 against 65796, and the 99th percentile delay goes from 4 to 452")


# ------------------------------------------------------------------ the golden clock, exact in Q(sqrt 5)
def sign(x, y):   # sign of x + y*phi
    u, v = 2 * x + y, y
    if u >= 0 and v >= 0:
        return int(u > 0 or v > 0)
    if u <= 0 and v <= 0:
        return -1
    s = u * u - 5 * v * v
    s = (s > 0) - (s < 0)
    return s if u > 0 else -s


def step(d, x, y):   # one letter from the point (x + y*phi)/d
    return ("早", y, x + y) if sign(x + d, y - d) < 0 else ("晚", x + y, x + 2 * y - d)


def orbit(p, d):   # letters until the first return
    x, y, w = p, 0, ""
    while True:
        ch, x, y = step(d, x, y)
        w += ch
        if (x, y) == (p, 0):
            return w


def pisano(d):
    x, y, k = 0, 1 % d, 0
    while True:
        x, y, k = y, (x + y) % d, k + 1
        if (x, y) == (0, 1 % d):
            return k


age = lambda w: w.count("早") + 2 * w.count("晚")
minute = lambda m: F(m, 1440)
hhmm = lambda m: "%02d:%02d" % divmod(m, 60)
for name, x, years in (("19:30", F(13, 16), 44), ("22:50", F(137, 144), 32)):
    w, o = DATA["letters"][name], orbit(x.numerator, x.denominator)
    check(f"clock.letter_{name}", age(w) == years and (o * 3)[:len(w)] == w and (len(o), age(o)) == (16, 24),
          f"{len(w)} letters, {years} years, reproduced from the time alone; first return after 16 letters and 24 years")
orbits = [orbit(minute(m).numerator, minute(m).denominator) for m in range(1440)]
check("clock.period_all_minutes", all(age(o) == pisano(minute(m).denominator) for m, o in enumerate(orbits)), "first return = Pisano period for all 1440 minutes")
check("clock.period_q_to_60", all(age(orbit(p, d)) == pisano(d) for d in range(1, 61) for p in range(d) if gcd(p, d) == 1), "first return = Pisano period for every reduced p/q with q <= 60")
check("clock.ten_minute_grid", [m for m, o in enumerate(orbits) if 24 % age(o) == 0] == list(range(0, 1440, 10)), "among whole minutes the period divides 24 exactly on multiples of ten")
early = [m for m, o in enumerate(orbits) if age(o) <= 24 and m % 10]
check("clock.within_24_is_weaker", [hhmm(m) for m in early] == ["04:48", "09:36", "14:24", "19:12"] and all(age(orbits[m]) == 20 for m in early),
      "04:48, 09:36, 14:24 and 19:12 also return within 24 years, after 20")
fib, luc = [0, 1], [2, 1]
while len(fib) < 130:
    fib.append(fib[-1] + fib[-2]); luc.append(luc[-1] + luc[-2])
grid_of = lambda k: gcd(fib[k], fib[k - 1] - 1)
check("clock.return_grids", all(grid_of(4 * j) == fib[2 * j] and grid_of(4 * j - 2) == luc[2 * j - 1] for j in range(1, 31)) and grid_of(24) == 144,
      "gcd(F_n, F_(n-1) - 1) is F_2j at n = 4j and L_(2j-1) at n = 4j-2, j <= 30; at n = 24 it is 144")
need = []
for m in (1170, 1370):
    words = [(o * 21)[:21] for o in orbits]
    k = next(k for k in range(1, 22) if sum(w[:k] == words[m][:k] for w in words) == 1)
    need.append((k, age(words[m][:k])))
check("clock.letters_needed", need == [(11, 16), (10, 15)], "19:30 is the only whole minute left after 11 letters (16 years), 22:50 after 10 (15 years)")


def greedy_preperiod(p, d):   # digits in base phi^2
    x, y, seen = p, 0, {}
    while (x, y) not in seen:
        seen[(x, y)] = len(seen)
        x, y = x + y, x + 2 * y
        while sign(x - d, y) >= 0:
            x -= d
    return seen[(x, y)]


check("clock.fails_in_base_phi_squared", all(greedy_preperiod(p, d) > 0 for d in range(2, 25) for p in range(1, d) if gcd(p, d) == 1), "no p/q with 2 <= q < 25 is purely periodic there")
lo3, hi3 = F(1), F(2)   # the root of x^3 = x^2 + x + 1
for _ in range(90):
    mid = (lo3 + hi3) / 2
    lo3, hi3 = (mid, hi3) if mid ** 3 < mid * mid + mid + 1 else (lo3, mid)


def bounds(x, y, z):
    ends = [x + y * r + z * r * r for r in (lo3, hi3)] if y * z >= 0 else [x + y * lo3 + z * hi3 * hi3, x + y * hi3 + z * lo3 * lo3]
    return min(ends), max(ends)


def tribonacci_preperiod(p, d):
    v, seen = (p, 0, 0), {}
    while v not in seen:
        seen[v] = len(seen)
        while True:
            x, y, z = v
            v = (z, x + z, y + z)
            low, high = bounds(v[0] - d, v[1], v[2])
            if low < 0 < high:
                raise ValueError("the interval around the root is too wide to decide")
            if high < 0:
                break
            v = (v[0] - d, v[1], v[2])
    return seen[v]


bad = [(p, d) for d in range(2, 29) for p in range(1, d) if gcd(p, d) == 1 and tribonacci_preperiod(p, d) > 0]
check("clock.three_durations", bad == [(26, 27), (27, 28)], "letters of 1, 2, 3 years: for q <= 28 only 26/27 and 27/28 fail to return")

# ------------------------------------------------------------------ log entry 31
w31 = "".join("a" if t[0] == "y" else "b" for t in DATA["log_entry_31"].split(","))
f, g = "a", "ab"
while len(g) < 13:
    f, g = g, g + f


def balanced(u):   # every two cyclic windows of one length hold nearly the same number of b
    d = u + u
    return all(max(c) - min(c) <= 1 for k in range(1, len(u)) for c in [[d[i:i + k].count("b") for i in range(len(u))]])


even = sum(balanced("".join("b" if i in s else "a" for i in range(13))) for s in itertools.combinations(range(13), 5))
check("entry31.fibonacci_word", w31 == g[:13] and (w31.count("a"), w31.count("b"), comb(13, 5), even) == (8, 5, 1287, 13),
      f"{w31} is the Fibonacci word of length 13; 1287 ways to merge 8 and 5, 13 of them cyclically balanced")


# ------------------------------------------------------------------ bronze dials
def dials(word):   # number of rhythms by number of beats
    pre = [Counter() for _ in range(len(word) + 1)]
    pre[0][0] = 1
    for e in range(1, len(word) + 1):
        for s in range(e - 1, -1, -1):
            if len(set(word[s:e])) < e - s:
                break
            for k, v in pre[s].items():
                pre[e][k + 1] += v
    return pre[-1]


PROGRAMS = {"A": "AAAAAAAA", "AB": "AABBAABB", "ABCD": "AABBCCDD", "story.AB": "ABABABAB", "story.ABCD": "ABCDABCD"}
D = {k: dials(v) for k, v in PROGRAMS.items()}
counts = [sum(d.values()) for d in D.values()]
check("dials.total", counts == [1, 8, 8, 34, 108] and sum(counts) == 159, "1 + 8 + 8 + 34 + 108 = 159")
check("dials.fastest_unique", [min(d) for d in D.values()] == [8, 5, 5, 4, 2] and all(d[min(d)] == 1 for d in D.values())
      and [d[min(d) + 1] for d in D.values()] == [0, 3, 3, 10, 12], "fewest beats 8, 5, 5, 4, 2, one rhythm each; one beat slower 0, 3, 3, 10, 12")
fastest = lambda ops, b: (lambda d: d[min(d)])(dials([i % b for i in range(ops)]))
check("dials.when_unique", all(fastest(m, b) == comb(-m % b + -(-m // b) - 1, -m % b) and (fastest(m, b) == 1) == (m % b == 0 or m < b)
      for m in range(1, 17) for b in range(1, 9)), "round robin of n transfers over b buffers: the fastest rhythm is unique iff b divides n or n < b (n <= 16, b <= 8)")


def recogniser_states(word):   # smallest automaton over {next transfer joins this beat, tick}
    succ, todo = {}, [(0, 0)]
    while todo:
        z = todo.pop()
        if z in succ:
            continue
        p, s = z
        succ[z] = {}
        if p < 8 and word[p] not in word[s:p]:
            succ[z]["join"] = (p + 1, s)
        if s < p < 8:
            succ[z]["tick"] = (p, p)
        todo += succ[z].values()
    cls = {z: int(z[0] == 8) for z in succ}
    while True:
        sig = {z: (cls[z], tuple(sorted((k, cls[t]) for k, t in succ[z].items()))) for z in succ}
        ids = {k: i for i, k in enumerate(sorted(set(sig.values()), key=repr))}
        new = {z: ids[sig[z]] for z in succ}
        if len(ids) == len(set(cls.values())):
            return len(ids)
        cls = new


check("dials.small_automata", [recogniser_states(v) for v in PROGRAMS.values()] == [16, 16, 16, 22, 28], "recognising the rhythms takes 16, 16, 16, 22 and 28 states; the 926 pages are pages")

# ------------------------------------------------------------------ waiting and beating
span = range(-9, 10)
check("waiting.identity", all((max(x, y) - x) + (max(x, y) - y) == abs(x - y) for x in span for y in span), "the two waits add up to |x - y|")
offsets = Counter(x - y for x in range(12) for y in range(12))
check("waiting.fair_coin", all(offsets[d] == offsets[-d] for d in range(1, 12)), "independent identical arrivals: given |x - y| > 0 either party is late with equal chance")
subsets = [s for r in range(2, 6) for s in itertools.combinations(range(5), r)]
separates = lambda op: any(len({op(x, y) for x in X for y in Y}) == len(X) * len(Y) for X in subsets for Y in subsets)
check("waiting.one_talker", not separates(max) and separates(lambda x, y: x + y), "no two message sets of size >= 2 survive one use of max; with x + y some do")


def least(n, bounds_, edges):   # least solution of x_v >= bounds_v and x_v >= x_u + c
    x = list(bounds_)
    for _ in range(4 * n * n):
        moved = False
        for u, v, c in edges:
            if x[u] + c > x[v]:
                x[v], moved = x[u] + c, True
        if not moved:
            return x
    return None


wrong = cases = 0
pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
for costs in itertools.product((None, 0, 1), repeat=6):
    edges = [(u, v, c) for (u, v), c in zip(pairs, costs) if c is not None]
    for base in ((0, 0, 0, 0), (0, 1, 0, 2), (2, 0, 1, 0)):
        x = least(4, base, edges)
        tight = [(u, v, c) for u, v, c in edges if x[u] + c == x[v]]
        for s in range(4):
            raised = [x[v] + 1 if v == s else base[v] for v in range(4)]
            fwd, both = {s}, {s}
            for _ in range(4):
                fwd |= {v for u, v, _c in tight if u in fwd}
                both |= {v for u, v, _c in tight if u in both} | {u for u, v, _c in tight if v in both}
            free = least(4, raised, edges)
            frozen = least(4, raised, edges + [(v, u, -c) for u, v, c in tight])
            cases += 1
            wrong += free != [x[v] + (v in fwd) for v in range(4)] or frozen != [x[v] + (v in both) for v in range(4)]
check("theatre.free_and_frozen", wrong == 0, f"{cases} raised nodes on four-node graphs: free moves what hangs forwards on taut strings, frozen moves the whole taut component")


def theatre(a3, b2, b3, c1, c2, c0, lift, frozen):   # B0 is the thumb; each weight waits for its station and its tile
    dur = dict(A1=1, A2=3, A3=a3, B1=1, B2=b2, B3=b3, C1=c1, C2=c2, C3=1)
    edges = [("B0", "B1", 0)] + [(f"{s}{i}", f"{s}{i + 1}", dur[f"{s}{i}"]) for s in "ABC" for i in (1, 2)]
    edges += [(f"{s}{i}", f"{t}{i}", dur[f"{s}{i}"]) for s, t in ("AB", "BC") for i in (1, 2, 3)]

    def relax(x, arcs):
        moved = True
        while moved:
            moved = False
            for u, v, c in arcs:
                if u in x and x[u] + c > x.get(v, -10 ** 9):
                    x[v], moved = x[u] + c, True
        return x

    rest = relax({"A1": 0, "B0": 2, "C1": c0}, edges)
    if frozen:
        edges = edges + [(v, u, -c) for u, v, c in edges if rest[u] + c == rest[v]]
    y = relax({**rest, "B0": 2 + lift}, edges)
    return {v for v in y if y[v] > rest[v] and v != "B0"}


fits, typical = 0, True
for costs in itertools.product(range(1, 5), repeat=5):
    for c0 in range(9):
        moved = {}
        for lift, want in ((1, lambda m: m == {"B1"}), (2, lambda m: "B2" in m and "C2" not in m), (3, lambda m: "C2" in m), (4, lambda m: "C3" not in m), (5, lambda m: "C3" in m)):
            moved[lift] = theatre(*costs, c0, lift, False)
            if not want(moved[lift]):
                break
        else:
            fits += 1
            typical &= moved[3] == moved[4] and not any(v[0] == "A" for v in moved[5]) and {"A1", "A2", "A3", "B2"} <= theatre(*costs, c0, 2, True)
check("theatre.score_has_a_solution", fits == 20 and typical, "20 cost tables fit the printed score under our reading of it; in all of them station A moves only when the strings are frozen")

# ------------------------------------------------------------------ the vow
CHECKS = ((0, 2, 3, 4), (1, 3, 4, 5), (2, 4, 5, 6))
syndrome = lambda x: tuple(sum(x[i] for i in c) % 2 for c in CHECKS)
position = {tuple(int(i in c) for c in CHECKS): i for i in range(7)}
flip = lambda x, j: tuple(v ^ (i == j) for i, v in enumerate(x))


def decode(x):   # (four data bits, position of the error or None)
    e = position.get(syndrome(x))
    return (x if e is None else flip(x, e))[:4], e


lines = [decode(tuple(int(ch == "Y") for ch in s)) for s in DATA["vow_initials"]]
one = "".join("ADEFILMNOPQRSTUV"[int("".join(map(str, d)), 2)] for d, _ in lines)
value, two = 0, ""
for _, e in lines:
    value = 7 * value + e
while value:
    two, value = "ABCDEFGHIJKLMNOPQRSTUVWXYZ ."[value % 28] + two, value // 28
check("vow.decodes", (one, two) == ("IDOOURSLEAR", "YOURS."), f"{one} in the corrected letters, {two} in the error positions")
used = [x for x in itertools.product((0, 1), repeat=7) if any(syndrome(x))]
tally, caught = Counter(), []
for x in used:
    seen = 0
    for j in range(7):
        before, after = decode(x), decode(flip(x, j))
        seen += after[1] is None
        tally["noticed" if after[1] is None else "both wrong" if before[0] != after[0] and before[1] != after[1] else "other"] += 1
    caught.append(seen)
check("vow.one_misreading", tally == Counter({"both wrong": 672, "noticed": 112}), "784 single misreadings: 112 noticed, 672 spoil both messages, none repaired")
check("vow.one_in_seven", caught == [1] * 112 and 16 * 7 == 112, "each of the 112 words in use has exactly one noticed misreading")

print(f"\n{total - len(failed)}/{total} checks passed" + (f"; FAILED: {failed}" if failed else ""))
sys.exit(1 if failed else 0)
