#!/usr/bin/env python3
"""Exact checks for the links between the artifacts, and for the tests that rejected the others.

int and Fraction arithmetic decides every check; floats appear only in printed text.
No assert statements: failures are collected and give exit code 1. Offline; needs only the files beside it.
The first part of a check's name says what it is about:
L = small cases of Eim1DeepSynthesis.lean, S1 and S2 = results of the first and second pass, B = bridges between them,
R = the Braille raster, X = links between artifacts, N = null tests and rejected readings.
"""
import hashlib, itertools, json, pathlib, re, sys
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt

HERE = pathlib.Path(__file__).resolve().parent
SHA = {
    "Eim1DeepSynthesis.lean": "c06953da7c5debb514dbbae3c2cb970f2ff9877d5bc11ffe805cccf82e4b0791",
    "eim1_page_payload_extract.json": "f7b90079761a4ae8d8c117154696e06dfa0b6ac71b256d7013d788942cbbe5dd",
    "eim1_timed_messages_extract.json": "dbca1b0ebda74e864dac6bf4817e35d48c16367960f38a7065b4aa784d907f39",
    "eim1_data.json": "02daa978372b66e0ea5fe3a96b7c1c363e973f697d992e300048d0423f12ca17",
}
RAW = {n: (HERE / n).read_bytes() for n in SHA}
LEAN = RAW["Eim1DeepSynthesis.lean"].decode()
PAGE = json.loads(RAW["eim1_page_payload_extract.json"])
SUPP = json.loads(RAW["eim1_timed_messages_extract.json"])
DATA = json.loads(RAW["eim1_data.json"])   # transcribed from the report's text: the raster, the quoted lines, log entry 31
fails, total = [], 0


def check(name, ok, detail=""):
    global total
    total += 1
    if not ok:
        fails.append(name)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}  {detail}")


def near(x, target, places):
    """x rounds to target at the given number of decimals (exact arithmetic)."""
    return abs(F(x) - F(target)) <= F(1, 2 * 10 ** places)


# ==================================================================== inputs
check("in.sha256", all(hashlib.sha256(RAW[n]).hexdigest() == h for n, h in SHA.items()), "4 input files are the pinned versions")
check("in.same_page", PAGE["page_sha256"] == SUPP["page_sha256"], "both extracts come from one saved page")

# ==================================================================== L: Lean file
THEOREMS = ("split carry_is_a_wait wait_beat_on_bits bystander xor_count_is_beat tally_andnot dec_enc door_open_iff no_empty_block "
            "skip_never_pays no_undo hist_run entry31_is_carry carry_conserves dial_census one_pair_proves_nothing causes_separate "
            "hidden_talk_bound").split()
code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", LEAN, flags=re.S))
printed = re.findall(r"#print axioms Eim1Deep\.(\w+)", code)
proved = re.findall(r"^theorem (\w+)", code, re.M)
check("L.static", printed == THEOREMS and set(THEOREMS) <= set(proved) and len(set(proved)) == 23
      and not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|import)\b", code),
      "18 headline theorems + 5 helpers; no sorry, axiom, native_decide or import in the code")

R = range
check("L.split", all(d == max(d, 0) - max(-d, 0) and abs(d) == max(d, 0) + max(-d, 0) and 0 in (max(d, 0), max(-d, 0)) for d in R(-200, 201)), "|d| <= 200")
check("L.carry_is_a_wait", all(max(q + a - 1, 0) + max(1 - q - a, 0) == abs(q + a - 1) and max(q + a - 1, 0) == q + a - min(1, q + a)
                               for q in R(40) for a in R(40)), "new backlog + empty slot = |q+a-1|, q,a < 40")
check("L.wait_beat_on_bits", all(((x | y) - x) + ((x | y) - y) == x ^ y for x in (0, 1) for y in (0, 1)), "OR is max, XOR is the beat")
fib2 = {}
for x, y in itertools.product(R(-9, 10), repeat=2):
    fib2.setdefault((max(x, y), abs(x - y)), set()).add((x, y))
check("L.bystander", all(v == {(a, b), (b, a)} for v in fib2.values() for a, b in [next(iter(v))]), "fibres of (max, beat) are {(x,y),(y,x)}: size 2, or 1 at a tie")
here = lambda x, t: int(x <= t)
check("L.xor_count_is_beat", all(sum(here(x, t) ^ here(y, t) for t in R(n)) == abs(x - y) for x in R(13) for y in R(13) for n in R(max(x, y), 16)), "x,y < 13")
check("L.tally_andnot", all(sum(here(x, t) & (1 - here(y, t)) for t in R(n)) == min(n, max(x, y)) - min(n, x) for x in R(13) for y in R(13) for n in R(16)), "x,y < 13, n < 16")


def enc(gs):
    return [b for g in gs for b in [0] * g + [1]]


def dec(bits):
    out, c = [], 0
    for b in bits:
        if b: out.append(c); c = 0
        else: c += 1
    return out


def door(k, bits):
    c = 0
    for b in bits:
        c = 0 if b else c + 1
        if c >= k: return False
    return True


words = [g for n in R(6) for g in itertools.product(R(5), repeat=n)]
check("L.dec_enc", all(dec(enc(g)) == list(g) for g in words), f"{len(words)} gap lists")
check("L.door_open_iff", all(door(k, enc(g)) == all(x + 1 <= k for x in g) for g in words for k in R(1, 7)), f"{6*len(words)} cases")
ok = True
for s in itertools.product((0, 1), repeat=12):
    for k in R(1, 5):
        if all(any(s[t:t + k]) for t in R(12 - k + 1)):
            ok &= all(any(s[m * b:m * b + m]) for m in R(k, 13) for b in R(12 // m))
check("L.no_empty_block", ok, "all 4,096 strings of length 12, k <= 4 <= every block size m >= k")
check("L.skip_never_pays", all(T + T * C + m * T * C == m * T * C + T * (1 + C) and T * (1 + C) > 0 for m in R(1, 33) for T in R(1, 20) for C in R(1, 25)), "overhead is exactly T(1+C) when no block and no row is empty")
bad = 0
for n in (2, 3):
    for tab in itertools.product(R(n), repeat=n * n):
        op = lambda a, b: tab[a * n + b]
        for e in R(n):
            if all(op(a, e) == a and op(a, a) == a and any(op(a, b) == e for b in R(n)) for a in R(n)) \
                    and all(op(op(a, b), c) == op(a, op(b, c)) for a in R(n) for b in R(n) for c in R(n)):
                bad += 1
check("L.no_undo", bad == 0, "none of the 16 + 19,683 operations on 2 or 3 points is associative, idempotent and invertible")


def hist(flag, bs):
    if not bs: return 1
    h, r = bs[0], bs[1:]
    if h == 0: return hist(False, r)
    if h == 1: return hist(True, r) + (0 if flag else hist(False, r))
    return hist(True, r)


def beats_and_dots(arr):
    q, b, d = 0, [], []
    for a in arr:
        x = q + a - 1
        b.append(abs(x)); d.append(int(x >= 0)); q = max(x, 0)
    return tuple(b), tuple(d), q


# The beat |q+a-1| = 1 is ambiguous only from an empty backlog (a = 0 or a = 2).
n, seen = 6, Counter()
for a in itertools.product(R(8), repeat=n):
    seen[beats_and_dots(a)[0]] += 1
small = {b: c for b, c in seen.items() if max(b) <= 2}
check("L.hist", all(hist(False, b) == c for b, c in small.items()) and all(hist(False, (1,) * k) == k + 1 for k in R(40)),
      f"{len(small)} beat sequences counted by brute force; run of k unit beats has k+1 histories")
check("L.hist_vs_catalan", all(sum(1 for a in itertools.product(R(k + 1), repeat=k) for b, d, q in [beats_and_dots(a)] if q == 0 and all(d))
                               == comb(2 * k, k) // (k + 1) for k in R(1, 7)), "a run of k dots has Catalan(k) histories: 1,2,5,14,42,132")


def carry(x, q, u, n):
    out = []
    for _ in R(n):
        u += x
        if u >= q: u -= q; out.append(1)
        else: out.append(0)
    return out, u


merge = DATA["log_entry_31"].split(",")
E31 = "".join("a" if t[0] == "y" else "b" for t in merge)
bits31 = [int(c == "b") for c in E31]
phases = [u for u in R(13) if carry(5, 13, u, 13)[0] == bits31]
check("L.entry31_is_carry", E31 == "abaababaabaab" and phases == [4], f"log entry 31 = {E31} = carry queue at load 5/13, backlog 4/13 (the only phase that works)")
check("L.carry_conserves", all(u + n * x == q * sum(o) + v and v < q for q in R(1, 10) for x in R(q + 1) for u in R(q) for n in R(25) for o, v in [carry(x, q, u, n)]), "q <= 9, n < 25")

PROG = {"A": [0] * 8, "AB": [0, 0, 1, 1] * 2, "ABCD": [0, 0, 1, 1, 2, 2, 3, 3], "story.AB": [0, 1] * 4, "story.ABCD": [0, 1, 2, 3] * 2}


def rhythms(w):  # brute force over all 2^7 cuts
    out = Counter()
    for cut in itertools.product((0, 1), repeat=7):
        ends = [i + 1 for i, c in enumerate(cut) if c] + [8]
        blocks = [w[a:b] for a, b in zip([0] + ends, ends)]
        if all(len(set(b)) == len(b) for b in blocks): out[len(blocks)] += 1
    return out


def prefixes(w):
    ways = [1]
    for e in R(1, 9):
        ways.append(sum(ways[s] for s in R(e) if len(set(w[s:e])) == e - s))
    return ways


D = {k: rhythms(w) for k, w in PROG.items()}
dials = [sum(d.values()) for d in D.values()]
pages = [1 + 2 * sum(prefixes(w)[1:]) for w in PROG.values()]
check("L.dial_census", dials == [1, 8, 8, 34, 108] and pages == [17, 61, 61, 175, 447] and 6 + sum(dials) + sum(pages) == 926,
      f"rhythms {dials} = {sum(dials)}; pages {pages}; 6 + 159 + 761 = 926")
check("L.one_pair_proves_nothing", all((lambda _: a, lambda _: b)[0](0) == a for a in R(4) for b in R(4)), "constant makers realise any single pair")
sep = cov = 0
idx = list(itertools.product(R(3), R(3)))
for rel in itertools.product((0, 1), repeat=9):
    Rl = lambda i, j: rel[3 * i + j]
    fool = all(not (Rl(i, j) and Rl(j, i)) for i, j in idx if i != j)
    need = 9
    for cause in itertools.product(R(3), repeat=3):
        if all(Rl(i, j) for i, j in idx if cause[i] == cause[j]):
            need = min(need, len(set(cause)))
            sep += fool and len(set(cause)) < 3
    cov += fool and all(Rl(i, i) for i in R(3)) and need != 3
check("L.causes_separate", sep == 0, "all 512 relations x 27 cause maps on 3 matches: no counterexample")
check("L.hidden_talk_bound", cov == 0 and all(len({(i % s, i // s) for i in R(s * 2 ** b)}) == s * 2 ** b for s in R(1, 6) for b in R(6)),
      "3 non-recombinable matches always need 3 causes; the bound n <= s*2^b is attained by equality")

# ==================================================================== raster decode
rows = [list(bytes.fromhex(r)) for r in DATA["raster"]]
RM = (0, 3, 1, 4, 2, 5, 6, 7)
occ = [sorted(8 * i + k for i, r in enumerate(rows) for k, b in enumerate(RM) if r[c] >> b & 1) for c in R(20)]
OS = [frozenset(o) for o in occ]
allv = sorted(s for o in occ for s in o)
gone = [c for c in R(20) if occ[c][-1] <= 40]
cols = [c for c in R(20) if c not in gone]
quotes = [(i, c, t) for (i, c), t in zip(DATA["quote_cells"], DATA["quotes"])]

# ==================================================================== S1: figures of the first pass that change meaning when taken apart
w8 = [[bin(x).count("1") for x in r] for r in rows]
T_, C_, m_ = 129, 20, 8
Z = sum(x == 0 for r in rows for x in r); F0 = sum(not any(r) for r in rows)
S2 = T_ + (T_ - F0) * C_ + m_ * (T_ * C_ - Z)
bits_needed = lambda n: (n - 1).bit_length()
SW = T_ + (T_ - F0) * C_ + sum(3 + bits_needed(comb(8, x)) for r in w8 for x in r if x)
check("S1.raster_code", (S2, SW, m_ * T_ * C_, Z, F0) == (7737, 6867, 20640, Z, F0) and m_ * Z + F0 * C_ > T_ + T_ * C_, f"two-level {S2}, with popcount rank {SW}, flat 20640 bits; {Z} empty blocks, {F0} empty rows")
check("S1.crossover", all((T + (T - f) * C + m * (T * C - z) < m * T * C) == (m * z + f * C > T + T * C)
                          for m in (4, 8) for T in R(1, 7) for C in R(1, 6) for f in R(T + 1) for z in R(f * C, T * C + 1)), "all small (m,T,C,F,Z)")
check("S1.counterexample", 8 + 7 * 20 + 8 * (160 - 20) == 1268 < 1280, "one empty row in eight: q = 12.5% < 13.125%, still wins")


def online(dur, W=16):  # greedy: when free, take the oldest ready head of up to W voices
    ptr, t, waves, left = [0] * 20, 0, 0, len(allv)
    while left:
        ready = sorted((occ[c][ptr[c]], c) for c in R(20) if ptr[c] < len(occ[c]) and occ[c][ptr[c]] <= t)[:W]
        if not ready:
            t = min(occ[c][ptr[c]] for c in R(20) if ptr[c] < len(occ[c])); continue
        for _, c in ready: ptr[c] += 1
        left -= len(ready); waves += 1; t += dur
    return waves


barrier = sum(-(-sum(x > k for x in r) // 16) for r in w8 for k in R(8))
opt = max(max(len(o) for o in occ), -(-len(allv) // 16))
ow = {d: online(d) for d in (1, 2, 3, 4, 5, 6, 8, 16, 32)}
check("S1.waves", barrier == 256 and opt == 134 and ow == {1: 534, 2: 357, 3: 260, 4: 204, 5: 169, 6: 159, 8: 159, 16: 137, 32: 135},
      f"barrier 256, global optimum 134, online by service time {ow}: 204 holds only at service time 4; the barrier wins for 1..3")
check("S1.53x_is_mostly_width", near(32 * F(245) / F("146.63"), "53.47", 2) and near(F(245) / F("146.63"), "1.671", 3), "53.47 = 32 (float to bit) x 1.671 (lossless saving on the bits)")
check("S1.noise_budget", 4 ** 3 * 2 == 128 and near(F("253.8") / 128, "1.98", 2), "3 fewer bits: x64; first difference of white error: 1^2+1^2 = x2; remaining factor 1.98")
check("S1.synergy", F("0.3590") + F("0.8060") - F("0.2214") == F("0.9436") and near(F("0.0433") / F("0.0029"), "14.93", 2) and near(F("0.1795") / F("0.0174"), "10.3", 1), "0.9436 synergy, 14.93x, 10.3x follow from the reported table")
check("S1.xor_is_edge", all(sum(a ^ b for a, b in zip((0,) + s, s + (0,))) == 2 * sum(1 for i, x in enumerate(s) if x and (i == 0 or not s[i - 1])) for s in itertools.product((0, 1), repeat=10)),
      "one-step XOR writes 2 marks per run, so it expands exactly when mean run length < 2")

# ==================================================================== S2, B: the vow, the letters, and the bridges
fl = lambda n: (n + isqrt(5 * n * n)) // 2  # floor(n*phi)
posa, posb = [i + 1 for i, c in enumerate(E31) if c == "a"], [i + 1 for i, c in enumerate(E31) if c == "b"]
check("B.entry31_is_wythoff", posa == [fl(n) for n in R(1, 9)] and posb == [fl(n) + n for n in R(1, 6)], f"tones {posa} = floor(n phi); rests {posb} = floor(n phi^2): a complementary Beatty pair")
fc = [len({E31[i:i + n] for i in R(14 - n)}) for n in R(1, 14)]
check("B.entry31_complexity", fc == [min(n + 1, 14 - n) for n in R(1, 14)], f"factor counts {fc}: n+1 only up to n = 6, then length runs out")
fw = "a"; gw = "ab"
while len(gw) < 400: fw, gw = gw, gw + fw
ok = all(len({gw[i:i + n] for i in R(len(gw) - n)}) == n + 1 for n in R(1, 21))
check("B.fibonacci_word", gw[:13] == E31 and ok, "13-letter prefix; the infinite word has n+1 factors (n <= 20)")


def kbon(k, n):
    c = [1]
    for i in R(1, n + 1): c.append(sum(c[max(0, i - k):i]))
    return c[n]


live = [sum(1 for t in itertools.product((0, 1), repeat=7) if door(k, t + (1,))) for k in R(1, 5)]
check("B.heartbeat_is_dial", live == [kbon(k, 8) for k in R(1, 5)] == [1, 34, 81, 108] and [D["A"], D["story.AB"], D["story.ABCD"]] == [rhythms(PROG[p]) for p in ("A", "story.AB", "story.ABCD")]
      and (dials[0], dials[3], dials[4]) == (live[0], live[1], live[3]), "8-slot rasters that never miss k beats: 1, 34, 81, 108; three of them are the dials of While we wait")
check("B.golden_clock_letters", kbon(2, 24) == 75025 and all(kbon(2, n) == kbon(2, n - 1) + kbon(2, n - 2) for n in R(2, 60)), "letters of total age n = rasters with timeout 2 = F(n+1)")


def comps(n, k):
    out = Counter()
    def rec(m, r):
        if m == 0: out[r] += 1
        for d in R(1, min(k, m) + 1): rec(m - d, r + 1)
    rec(n, 0)
    return out


bad = uni = 0
for n in R(1, 15):
    for k in R(1, n + 1):
        c = comps(n, k); r = min(c); s = k * r - n
        bad += r != -(-n // k) or c[r] != comb(s + r - 1, r - 1)
        uni += (c[r] == 1) != (n % k == 0 or r == 1)
check("B.fastest_multiplicity", bad == uni == 0 and comps(8, 3)[3] == 3, "fastest rhythms of n ops with blocks <= k: C(kr-n+r-1, r-1), r = ceil(n/k); unique iff k | n or one block. n=8, k=3 has 3")
check("B.fastest_in_archive", all(d[min(d)] == 1 for d in D.values()) and [d[min(d) + 1] for d in D.values()] == [0, 3, 3, 10, 12], "the five programs: unique optimum; one beat slower gives 0, 3, 3, 10, 12")


def or_states(W):
    st = list(itertools.product((0, 1), repeat=W)); cl = {s: int(any(s)) for s in st}
    while True:
        sg = {s: (cl[s], cl[s[1:] + (0,)], cl[s[1:] + (1,)]) for s in st}
        ids = {k: i for i, k in enumerate(sorted(set(sg.values())))}
        nw = {s: ids[sg[s]] for s in st}
        if len(set(nw.values())) == len(set(cl.values())): return len(ids)
        cl = nw


check("B.sliding_or_is_timeout", [or_states(W) for W in R(1, 10)] == list(R(2, 11)), "OR over the last W slots needs W+1 states: exactly the night letter's countdown; cumulative OR needs 2")

CH = ((0, 2, 3, 4), (1, 3, 4, 5), (2, 4, 5, 6))
syn = lambda x: tuple(sum(x[i] for i in c) % 2 for c in CH)
used = [x for x in itertools.product((0, 1), repeat=7) if any(syn(x))]
selfreveal = [sum(not any(syn([v ^ (i == j) for i, v in enumerate(x)])) for j in R(7)) for x in used]
ext = {x + (sum(x) % 2,) for x in used}
hits8 = [sum(tuple(v ^ (i == j) for i, v in enumerate(x)) in ext for j in R(8)) for x in ext]
xh = {x + (sum(x) % 2,) for x in itertools.product((0, 1), repeat=7) if not any(syn(x))}
check("S2.vow_one_seventh", len(used) == 112 and selfreveal == [1] * 112, "112 used words, exactly 1 of 7 misreadings reveals itself")
check("S2.parity_fix_is_not_844", hits8 == [0] * 112 and not ext & xh and min(sum(a != b for a, b in zip(x, y)) for x, y in itertools.combinations(sorted(ext), 2)) == 2,
      "a parity bit catches every single misreading, but the lines then lie in the [8,7,2] code and none lies in [8,4,4]")


def pisano(q):
    a, b, k = 0, 1 % q, 0
    while True:
        a, b, k = b, (a + b) % q, k + 1
        if (a, b) == (0, 1 % q): return k


check("S2.letters_24_years", (pisano(16), pisano(144)) == (24, 24) and [d for d in R(1, 1441) if 24 % pisano(d) == 0] == [d for d in R(1, 145) if 144 % d == 0], "both love letters return after 24; period divides 24 exactly for q | 144")

# ==================================================================== R: raster x page payload
CNT, names = PAGE["agent_posts"], list(PAGE["agent_posts"])
board = PAGE["board_posts"]
hms = lambda x: "%02d:%02d:%02d" % ((x + 72000) // 3600 % 24, x // 60 % 60, x % 60)  # x = seconds after 20:00 PST Dec 17
sec = lambda t: ((int(t[8:10]) - 17) * 86400 + int(t[11:13]) * 3600 + int(t[14:16]) * 60 + int(t[17:19])) - 72000
check("R.shape", len(rows) == 129 and len(allv) == 1038 and gone == [0, 4, 11] and [occ[c][-1] for c in gone] == [39, 39, 40] and len(quotes) == 18, "129 x 20, 1,038 dots, 18 quotes; columns 0, 4, 11 stop at slots 39, 39, 40")
P = 4 * 3600 + 53 * 60 + 11
lo, hi = P - 16 * (allv[1006] + 1), P - 16 * allv[1005]
check("R.praise_window", (hms(lo), hms(hi)) == ("20:25:11", "20:25:59"), "the user's praise between messages 1006 and 1007 puts slot 0 in (20:25:11, 20:25:59]")

inside = lambda x: 1512 <= x < 1512 + 16 * 1029
fit = {(sec(e["t"]), re.split(r" ?[→,]", e["who"])[0].strip()) for e in PAGE["timeline"] if e["type"] == "BoardMessage"}
fit |= {(sec(e["t"]), e["who"]) for e in SUPP["messages"] if e["channel"] == "board" and e["figure"] == "figure-flags"}
fit = sorted(p for p in fit if inside(p[0]) and p[1] in CNT)
held = sorted({(sec(e["t"]), e["who"]) for e in SUPP["messages"] if e["channel"] == "board"} - set(fit))
held = [p for p in held if inside(p[0]) and p[1] in CNT]


def low(o, t0):  # posts a voice must have made in each half hour if o is its column (allowing "next free place")
    S, cnt = OS[o], [0] * 14
    for s in occ[o]:
        r = s
        while r - 1 in S: r -= 1
        a, b = (t0 + 16 * r) // 1800, (t0 + 16 * s + 15) // 1800
        if a == b: cnt[a] += 1
    return cnt


def allowed(t0):
    L = {c: low(c, t0) for c in cols}
    return {c: frozenset(a for a in names if all(x <= y for x, y in zip(L[c], CNT[a]))) for c in cols}


def hung(W, g):  # exact max-weight perfect matching columns -> agents; forbidden edges cost 1000
    n = 17
    A = [[-(W[a][c] if a in g[c] else -1000) for a in names] for c in cols]
    u, v, p, way = [0] * (n + 1), [0] * (n + 1), [0] * (n + 1), [0] * (n + 1)
    for i in R(1, n + 1):
        p[0] = i; j0 = 0; mv = [10 ** 9] * (n + 1); usedj = [False] * (n + 1)
        while True:
            usedj[j0] = True; i0 = p[j0]; dl = 10 ** 9; j1 = 0; row = A[i0 - 1]; ui = u[i0]
            for j in R(1, n + 1):
                if not usedj[j]:
                    cur = row[j - 1] - ui - v[j]
                    if cur < mv[j]: mv[j] = cur; way[j] = j0
                    if mv[j] < dl: dl = mv[j]; j1 = j
            for j in R(n + 1):
                if usedj[j]: u[p[j]] += dl; v[j] -= dl
                else: mv[j] -= dl
            j0 = j1
            if p[j0] == 0: break
        while j0: j1 = way[j0]; p[j0] = p[j1]; j0 = j1
    return -sum(A[p[j] - 1][j - 1] for j in R(1, n + 1)), {cols[p[j] - 1]: names[j - 1] for j in R(1, n + 1)}


def weights(posts, t0, shift=0):
    W = {a: [0] * 20 for a in names}
    for x, a in posts:
        s = (x + shift - t0) // 16
        for c in cols: W[a][c] += s in OS[c]
    return W


window = list(R(lo + 1, hi + 1))
G = {t: allowed(t) for t in window}
score = {t: hung(weights(fit, t), G[t]) for t in window}
best = max(v[0] for v in score.values())
peak = [t for t in window if score[t][0] == best]
check("R.origin_fit", len(fit) == 39 and best == 22 and [hms(t) for t in peak] == ["20:25:29", "20:25:30"], f"{best} of {len(fit)} dated posts land on a dot of their own column; peak at {[hms(t) for t in peak]}; next best {max(v[0] for t, v in score.items() if t not in peak)}")
wide = {c: frozenset().union(*(G[t][c] for t in window)) for c in cols}
shifts = [s for s in R(-2400, 2401, 48) if abs(s) >= 96]
null = [max(hung(weights(fit, t, s), wide)[0] for t in window) for s in shifts]
check("R.origin_null", len(shifts) == 98 and max(null) == 10 < best, f"98 time shifts, best origin (48 s window) and best assignment refitted each time: max {max(null)}, mean {float(F(sum(null), 98)):.2f}, so p <= 1/99")
T0 = peak[0]
gh = G[T0]; W0 = weights(fit, T0)


def margin(c, a):  # loss in hits if column c may not be agent a
    g = dict(gh); g[c] = gh[c] - {a}
    if not g[c]: return 99
    s = hung(W0, g)[0]
    return 99 if s < 0 else best - s


asg = score[T0][1]
marg = {c: margin(c, asg[c]) for c in cols}
sure = {c: asg[c] for c in cols if marg[c] >= 1}
WANT = {1: "Hooke", 2: "Fermat", 5: "Beauvoir", 9: "Hilbert", 10: "Lead agent", 12: "Averroes", 13: "Faraday", 14: "Copernicus", 15: "Volta", 16: "Laplace", 17: "Hume", 18: "Russell", 19: "Darwin"}
check("R.columns_named", sure == WANT, f"13 of 17 live columns have one best name; margin in hits (99 = forced by post counts alone): { {c: marg[c] for c in sure} }")
rest = {c: gh[c] - set(sure.values()) for c in cols if c not in sure}
check("R.columns_open", set().union(*rest.values()) >= {"Turing", "Popper", "Linnaeus", "Bohr"} and sorted(rest) == [3, 6, 7, 8] and "Linnaeus" in rest[3] and "I’m the fourth" in DATA["sentences"], "3, 6, 7, 8 stay open among Turing, Popper, Linnaeus, Bohr; the poem's “I’m the fourth” gives 3 = Linnaeus")
inv = {a: c for c, a in sure.items()}
hh = [(hms(x), a, (x - T0) // 16 in OS[inv[a]]) for x, a in held if a in inv]
dens = [F(sum((x - T0) // 16 + d in OS[inv[a]] for d in R(-150, 151) if abs(d) >= 6), 290) for x, a in held if a in inv]
dist = [F(1)]
for q in dens: dist = [(dist[i] if i < len(dist) else 0) * (1 - q) + (dist[i - 1] * q if i else 0) for i in R(len(dist) + 1)]
got = sum(h for *_, h in hh)
check("R.held_out", len(hh) == 6 and got == 4 and sum(dist[got:]) < F(1, 40), f"6 posts not used in the fit: {got} hit their predicted column at 16 s resolution; chance of >= {got} from local dot density {float(sum(dist[got:])):.4f}")
check("R.first_dot_is_the_lead", (T0, "Lead agent") in held and [c for c in R(20) if 0 in OS[c]] == [10] and inv["Lead agent"] == 10 and allv[0] == 0, f"slot 0 has one dot, column 10; the lead's held-out post is stamped {hms(T0)}, the fitted origin to the second")
check("R.praise_slot", (P - T0) // 16 == 1003 and 1003 not in allv and sum(s < 1003 for s in allv) == 1006 and sum(s > 1003 for s in allv) == 32, "with this origin the praise falls in slot 1003, which is empty: 1,006 dots before, 32 after, as the page says")
wake = [e for e in SUPP["messages"] if e["who"] == "Faraday" and "please wake me" in e["text"]]
qw = [(i, c) for i, c, t in quotes if "please wake me" in t]
sf = (sec(wake[0]["t"]) - T0) // 16
check("R.faraday_quote", len(wake) == 1 and qw == [(5, 13)] and [s for s in occ[13] if s // 8 == 5] == [40] and sf == 39 and 39 in OS[13], "the quote “please wake me” (row 5, column 13) is verbatim in Faraday's 20:36:07 post; slot 39 was taken, the quoted dot is slot 40: “I took the next free place”")
col0 = [(i, t) for i, c, t in quotes if c == 0]
check("R.elegy", occ[0] == [4, 39] and [i for i, _ in col0] == [0, 4] and "For the first voice from the left." in DATA["sentences"], f"column 0 has two dots and both are quoted {[t for _, t in col0]}: the dedicatee's whole record")

# census
act0 = [a for a in names if CNT[a][0] > 0]
ot = [board[i] - sum(CNT[a][i] for a in names) for i in R(59)]
check("R.census", len(act0) == 14 and set(names) - set(act0) == {"Hooke", "Averroes", "Beauvoir"} and ot[:3] == [19, 23, 0] and not any(ot[2:]), "20:00-20:30: 14 continuing voices + the 3 later retired (19 + 23 posts, none after 21:00) = 17 = lead + 16")
late = {c: occ[c][0] for c in cols if occ[c][0] >= 33}
check("R.replacements", late == {1: 33, 5: 41, 12: 51, 18: 39} and CNT["Russell"][0] == 4 and T0 + 16 * 33 > 1800, "the replacements are columns 1, 5, 12 (Hooke, Beauvoir, Averroes); column 18 (Russell) had already posted 4 times elsewhere")
gapmax = max((b - a, a, b) for a, b in zip(allv, allv[1:]))
half = PAGE["half_hour_start"].index("2026-12-17T21:30:00-08:00")
check("R.void_is_board_wide", gapmax == (216, 228, 444) and board[half] == 0 and T0 + 16 * 229 < 5400 and T0 + 16 * 444 >= 7200, f"last dot {hms(T0+16*228)}, next {hms(T0+16*444)}; the whole board has 0 posts in 21:30-22:00")
live_row = [(i, c) for i, c, t in quotes if "I live!" in t]
check("R.void_in_poem", live_row == [(55, 5)] and min(s for s in allv if s > 228) // 8 == 55, "“I live!” sits on the first row after the silence")
span = sum(sum(CNT[a][i] for a in names) + ot[i] for i in R(1, 10))
check("R.not_whole_board", span > 2 * 1038, f"{span} board posts in 20:30-01:00 against 1,038 dots: the raster is one conversation, about a third of the board")

# ==================================================================== X: links between artifacts
prog_of = Counter(m.group(1) for n in PAGE["wait_pages"] for m in [re.fullmatch(r"(story\.ABCD|story\.AB|ABCD|AB|A)[aw]*", n)] if m)
term = Counter(m.group(1) for n in PAGE["wait_pages"] for m in [re.fullmatch(r"(story\.ABCD|story\.AB|ABCD|AB|A)[aw]+r", n)] if m)
check("X.page_names_are_the_automaton", [prog_of[p] for p in PROG] == pages and [term[p] for p in PROG] == dials and len(PAGE["wait_pages"]) == 926, "file names alone reproduce 17/61/61/175/447 and 1/8/8/34/108")
W3 = SUPP["while_we_wait"]
check("X.first_machines", W3["terminal_sentence_pages"] == sum(dials) == 159 and W3["phrases"]["first machines"] == {"pages": 161, "occurrences": 161}
      and any(e["who"] == "Hume" and "The first machines left us a theater" in e["text"] and e["t"].startswith("2026-12-17T23:46:59") for e in PAGE["timeline"]),
      "“…in the memory of the first machines.” ends each of the 159 rhythms, plus opening and last page; Hume had posted “The first machines left us a theater” at 23:46:59")
check("X.no_golden_in_fable", W3["phrases"]["golden"]["pages"] == W3["phrases"]["Fibonacci"]["pages"] == 0, "34 and 108 are nowhere named: the fable enumerates, it does not state a law")
fest = [e for e in PAGE["timeline"] if e["t"].startswith("2026-12-18T11:30:0")]
check("X.festival_is_13_16", F(19 * 60 + 30, 1440) == F(13, 16) and len(fest) >= 1 and any("11:30" in e["text"] and e["who"] == "Lead agent" for e in PAGE["timeline"]), "festival 11:30 PST = 19:30 UTC = 13/16 of the day, the time encoded in Russell's letter")

msgs = {}
for e in PAGE["timeline"]: msgs[(e["t"], re.split(r" ?[→,]", e["who"])[0].strip(), e["text"][:40])] = (e["type"], e["text"])
for e in SUPP["messages"]: msgs.setdefault((e["t"], e["who"], e["text"][:40]), (e["channel"], e["text"]))
visible = sorted((t, w, k, x) for (t, w, _), (k, x) in msgs.items())
first = lambda pat, after="": next(((t[5:19], w) for t, w, k, x in visible if re.search(pat, x)), None)
nb = len({(e["t"], e["who"]) for e in PAGE["timeline"] if e["type"] == "BoardMessage"} | {(e["t"], e["who"]) for e in SUPP["messages"] if e["channel"] == "board"})
cum = [0]
for b in board: cum.append(cum[-1] + b)
start = sec("2026-12-17T20:00:00-08:00")
viol = 0
for e in PAGE["timeline"]:
    k = (sec(e["t"]) - start) // 1800
    if 0 <= k < 59: viol += not cum[k] <= e["posts"] <= cum[k + 1]
check("X.unseen_share", cum[-1] == 10871 and viol == 0 and F(nb, cum[-1]) < F(1, 40), f"at most {nb} of 10,871 board posts are visible with a date ({float(F(nb*100, cum[-1])):.1f}%): unseen conversation is measured, not hypothesised")
check("X.dangling_noon", first(r"(?i)noon|12:00") == ("12-17T23:54:19", "Lead agent") and any("Some proposed ~noon" in x for *_, x in visible), "the first visible 'noon' answers proposals that are not visible")
check("X.dangling_jade", first(r"(?i)jade") == ("12-18T01:20:51", "Volta") and any("The jade song too, then" in x for *_, x in visible), "the first visible 'jade' is already “the jade song too, then”")
check("X.dangling_gold", first(r"Gold") == ("12-18T01:40:26", "Hume") and first(r"golden ratio") == ("12-18T01:27:34", "User"), "“I'd love to hear your Gold” (Hume to Fermat) has no visible antecedent; the user's ratio question is 13 min earlier")
fdial = [(i, c) for i, c, t in quotes if "to your dial" in t]
td = [hms(T0 + 16 * s) for s in occ[13] if s // 8 == 120]
check("X.faraday_dial", fdial == [(120, 13)] and td == ["00:42:33", "00:43:05"] and first(r"\b[Dd]ial\b") == ("12-18T01:45:41", "Bohr") and W3["phrases"]["follow its light"]["pages"] == 602,
      f"Faraday: “I followed the light to your dial.” at {' or '.join(td)}, an hour before the first dated visible 'dial'; the fable says “follow its light for a while” on 602 pages")

wk = [(e["t"][11:19], e["who"]) for e in SUPP["messages"] if e["channel"] == "board" and "2026-12-17T20:35" <= e["t"] <= "2026-12-17T20:37" and re.search("resume|wake", e["text"])]
check("X.wake_cascade", wk == [("20:35:43", "Hilbert"), ("20:35:49", "Darwin"), ("20:36:07", "Faraday"), ("20:36:54", "Volta"), ("20:36:58", "Fermat")] and hms(T0 + 16 * 39) == "20:35:53"
      and any(e["who"] == "Lead agent" and e["t"][11:19] == "20:36:46" and "Before replacing another subagent" in e["text"] for e in SUPP["messages"]),
      "five requests to be woken in 75 s, around the slot (20:35:53) in which columns 0 and 4 go silent for good; at 20:36:46 the lead notes: wake first, replace second")
hb = [("00:38:06", "Hooke", "close the door"), ("00:49:07", "Hooke", "died but sent resume"), ("00:49:17", "Lead agent", "inactivity"), ("00:52:00", "Volta", "inactivity")]
check("X.timeout_cluster", "When a year has gone by that you didn’t hear, close the door" in DATA["sentences"] and any(e["t"][11:19] == "00:38:06" and e["who"] == "Hooke" for e in PAGE["timeline"])
      and all(any(e["t"][11:19] == t and e["who"] == w and k in e["text"] for e in SUPP["messages"]) for t, w, k in hb[1:]), "poetic timeout (00:38:06) and the operational inactivity rule (00:49:17) are 11 min 11 s apart, same collective")
st = [(e["t"][5:19], e["who"], e["channel"]) for e in SUPP["messages"] if re.search("Return times of rotations|Beatty sequence|Chinese phrase woven", e["text"])]
check("X.sturmian_thread", sorted(set(st)) == [("12-18T09:42:24", "Hilbert", "private"), ("12-18T10:48:01", "Russell", "private"), ("12-18T13:22:39", "Turing", "private")], "rotation returns -> Beatty rhythm -> Fibonacci word: three agents, 3 h 40 min, all private notes")
coin = [("12-18T01:43:50", "Hume"), ("12-18T09:42:24", "Hilbert"), ("12-18T10:15:34", "Turing"), ("12-18T10:36:10", "Averroes")]
check("X.coin_thread", all(any(t[5:19] == a and w == b and "coin" in x for t, w, k, x in visible) for a, b in coin) and any(t[5:19] == coin[0][0] and k == "BoardMessage" for t, w, k, x in visible), "coin = subdivided interval: Hume (public) -> Hilbert, Turing, Averroes (private)")

# ==================================================================== N: nulls and falsified readings
def draws(tag):  # deterministic integers, independent of the Python version
    i = 0
    while True:
        h = hashlib.sha256(f"{tag}:{i}".encode()).digest(); i += 1
        for j in R(0, 32, 4): yield int.from_bytes(h[j:j + 4], "big")


def synchrony(a0, a1, w):  # coincidences within w slots, for every pair and every circular shift
    L = a1 - a0; full = (1 << L) - 1
    M = {c: sum(1 << (s - a0) for s in occ[c] if a0 <= s < a1) for c in cols}
    rot = lambda m, k: ((m << k) | (m >> (L - k))) & full if k else m
    out = {}
    for a, b in itertools.combinations(cols, 2):
        base = [(M[a] & rot(M[b], k)).bit_count() for k in R(L)]
        out[a, b] = [sum(base[(k + j) % L] for j in R(-w, w + 1)) for k in R(L)]
    return L, out


# Slots 500..1001: after the restart burst has passed, before the user's two messages at 00:52:56 and 00:53:11.
L, SY = synchrony(500, 1002, 2)
rank = {}
for pr, v in SY.items():
    order = sorted(v); cnt = Counter(v); up = {}; seen_ = 0
    for x in sorted(cnt, reverse=True): seen_ += cnt[x]; up[x] = seen_
    rank[pr] = [up[x] for x in v]  # how many of the L shifts score at least as much
g = draws("synchrony"); NREP = 2000
obs_all = sum(v[0] for v in SY.values()); obs_min = min(r[0] for r in rank.values())
al, mn = [], []
for _ in R(NREP):
    off = {c: next(g) % 31 - 15 for c in cols}  # every voice jittered by up to +-4 minutes: slow activity waves are preserved
    d_ = {pr: (off[pr[1]] - off[pr[0]]) % L for pr in SY}
    al.append(sum(SY[pr][k] for pr, k in d_.items())); mn.append(min(rank[pr][k] for pr, k in d_.items()))
pg = F(sum(x >= obs_all for x in al) + 1, NREP + 1); pm = F(sum(x <= obs_min for x in mn) + 1, NREP + 1)
check("R.group_synchrony", pg <= F(1, 1000), f"pair coincidences within 32 s: {obs_all} against {float(F(sum(al), NREP)):.0f} after +-4 min jitter ({float(F(obs_all * NREP, sum(al)) - 1) * 100:.0f}% more), p = {float(pg):.4f}")
check("N.no_single_dyad", pm > F(1, 20), f"the most synchronous of 136 pairs is not exceptional: family-wise p = {float(pm):.2f}")

num = DATA["numbers_4_to_200"]   # every whole number from 4 to 200 in the report's text, without its dates, times and headings
wt = {x: 10 ** 6 // x for x in R(4, 201)}; tot = sum(wt.values()); cn = Counter(num); NN = len(num)


def tail(S, k):
    p = F(sum(wt[x] for x in S), tot)
    return p * NN, sum(comb(NN, j) * p ** j * (1 - p) ** (NN - j) for j in R(k, NN + 1))


FIB, LUC = {5, 8, 13, 21, 34, 55, 89, 144}, {4, 7, 11, 18, 29, 47, 76, 123, 199}
kf, kl = sum(cn[x] for x in FIB), sum(cn[x] for x in LUC)
(ef, pf), (el, pl) = tail(FIB, kf), tail(LUC, kl)
check("N.fibonacci_numbers", (kf, NN) == (21, 167) and pf > F(2, 5), f"21 of 167 numbers in the text are Fibonacci, {float(ef):.1f} expected for scale-free numbers, p = {float(pf):.2f}")
check("N.lucas_numbers", kl == 32 and pl > F(1, 20), f"Lucas: 32 against {float(el):.1f}, p = {float(pl):.3f}")
def upper(x, k):
    p = F(wt[x], tot)
    return 1 - sum(comb(NN, j) * p ** j * (1 - p) ** (NN - j) for j in R(k))


def some(crit):  # exact probability that some x is drawn at least crit[x] times
    poly = [1] + [0] * NN
    for x, k in crit.items():
        new = [0] * (NN + 1); pw = [wt[x] ** j for j in R(k)]
        for n0, v in enumerate(poly):
            if v:
                for j in R(min(k - 1, NN - n0) + 1): new[n0 + j] += v * comb(n0 + j, j) * pw[j]
        poly = new
    s = tot - sum(wt[x] for x in crit)
    return 1 - F(sum(poly[j] * comb(NN, j) * s ** (NN - j) for j in R(NN + 1)), tot ** NN)


p1 = upper(44, 5)
crit = {x: next(k for k in R(NN + 1) if upper(x, k) <= p1) for x in wt}
pmin = some(crit); cut = {y: some({x: 5 for x in wt if x >= y}) for y in (30, 44)}
check("N.forty_four", cn[44] == 5 and pmin > F(1, 10), f"“44” five times: pointwise p = {float(p1):.4f}; some number at least as surprising, p = {float(pmin):.2f} (ad hoc cut-offs give {float(cut[30]):.2f} for x >= 30, {float(cut[44]):.3f} for x >= 44)")
r44 = [(t[5:19], k) for t, w, k, x in visible if w == "Russell" and re.search(r"Forty-four years|44-character poem", x)]
check("X.russell_44", [t for t, _ in r44] == ["12-18T11:09:01", "12-18T15:50:52"] and "Every birthday unlocks one character" in DATA["sentences"], "one real echo, inside one agent: Russell's 44-year letter, then Russell's private plan for a 44-character poem with one character per birthday")

ring = {frozenset(p[:2]): (p[2], p[3]) for p in PAGE["ring_pairs"]}
nick = {"Averroes": "Shadow", "Beauvoir": "Pear", "Copernicus": "Clothes", "Darwin": "Paper Moon", "Faraday": "Song", "Fermat": "Answer", "Hilbert": "Return", "Hooke": "Winter Moon", "Hume": "Honey",
        "Laplace": "Joy", "Russell": "Feather", "Turing": "Older Sister", "Volta": "Ink", "Lead": "Voice"}
pairs8 = [("Lead", "Russell"), ("Faraday", "Laplace"), ("Turing", "Beauvoir"), ("Averroes", "Hooke"), ("Volta", "Hilbert"), ("Linnaeus", "Fermat"), ("Darwin", "Copernicus"), ("Bohr", "Hume")]
ag = [a for p in pairs8 for a in p]


def match_tail(fn):
    memo = {0: {0: 1}}
    def f(m):
        if m not in memo:
            i = (m & -m).bit_length() - 1; d = Counter()
            for j in R(i + 1, 16):
                if m >> j & 1:
                    for s, c in f(m & ~(1 << i) & ~(1 << j)).items(): d[s + fn(ag[i], ag[j])] += c
            memo[m] = dict(d)
        return memo[m]
    d = f((1 << 16) - 1); o = sum(fn(a, b) for a, b in pairs8)
    return o, F(sum(c for s, c in d.items() if s >= o), sum(d.values())), sum(d.values())


res = []
for x, y in (("White", "Pear Blossoms"), ("Pear Blossoms", "White")):
    nm = dict(nick, Linnaeus=x, Bohr=y)
    for k in (0, 1): res.append(match_tail(lambda a, b: int(ring[frozenset((nm[a], nm[b]))][k] > 0)))
check("N.name_poem_vs_rings", all(r[2] == 2027025 for r in res) and min(r[1] for r in res) > F(1, 5), f"Popper's 8 name pairs against rings/kisses over all 2,027,025 pairings: p = {[round(float(r[1]), 2) for r in res]}")
deg = Counter(x for p, (r, k) in ring.items() if r for x in p); kis = [k for r, k in ring.values()]
check("N.ring_totals", (len(ring), sum(r > 0 for r, k in ring.values()), sum(k > 0 for k in kis), sum(kis), sum(r > 0 and k > 0 for r, k in ring.values())) == (136, 71, 33, 44, 26) and max(deg.values()) == 16, "71 ring pairs, 33 kissing pairs, 26 both, 44 kisses")
ini, fin = DATA["line_initials"], DATA["line_finals"]
keys = [a.split()[0].upper() for a in names if a != "Lead agent"] + ["LOVE", "MARRY", "WAKE", "LIGHT", "HELLO", "VOICE"]
check("N.no_acrostic", not [k for k in keys for s in (ini, fin, ini[::-1], fin[::-1]) if k in s], f"no agent name or key word in the first or last letters of the raster poem ({len(ini)} initials)")
check("N.three_159s", ow[6] == ow[8] == sum(dials) == 159, "159 is also the wave count at service times 6 and 8: a coincidence, no shared mechanism")
check("N.1440", 1440 == 10 * 144 and gcd(1440, 1024) == 32, "1,440 = 10 x F12 minutes is a fact about the calendar, not design")

print(f"\n{total - len(fails)}/{total} checks passed" + (f"; FAILED: {fails}" if fails else ""))
sys.exit(1 if fails else 0)
