#!/usr/bin/env python3
"""Verifier for the EIM-1 "other artifacts" pass.

See --help for the raw artifact directories. This verifier reads local files.
Tags: EXACT (integer/string identity), MEASURED (pixels), STAT (Holm family), NULL, FALSIFIED, OPEN.
Exit status is 1 if any EXACT or MEASURED check fails.
"""
import argparse
import collections, itertools, json, math, os, re, struct, sys, zlib
from fractions import Fraction as F

def artifact_paths():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--artifacts-dir", help="Directory with bronze_dial_full.json and images/")
    parser.add_argument("--messages-dir", help="Directory with the message and page extracts")
    parser.add_argument("--daughter-dir", help="Directory with the Daughter page files")
    args = parser.parse_args()
    root = args.artifacts_dir or os.path.join(os.path.dirname(os.path.dirname(__file__)), "artifacts")
    messages = args.messages_dir or os.path.join(root, "messages")
    daughter = args.daughter_dir or os.path.join(root, "daughter")
    required = (
        (root, ("bronze_dial_full.json", "braille_register_168_T2b6d.txt",
                "flight_payloads/chunk_167_T2b1b.txt", "flight_payloads/chunk_163_T14c6.txt",
                "images/01_source-static-552.png")),
        (messages, ("eim1_page_payload_extract.json", "eim1_timed_messages_extract.json",
                    "EIM1_PRIMARY_DOSSIER_CLEAN.md")),
        (daughter, ("meta.json", "script_0.js", "mt/assets.js", "html_structure.html",
                    "style_0.css", "bilingual.css")),
    )
    missing = [os.path.join(folder, name) for folder, names in required
               for name in names if not os.path.isfile(os.path.join(folder, name))]
    if missing:
        if args.artifacts_dir or args.messages_dir or args.daughter_dir:
            parser.error("missing artifact files: " + ", ".join(missing))
        print("SKIP: raw artifacts are absent. See --help and the study README for the input directories.")
        raise SystemExit(0)
    return root, messages, daughter, os.path.join(root, "images")


VT, OP, DA, IMG = artifact_paths()
import numpy as np

C = collections.Counter
FAILED, COUNTS, STATS = [], C(), []


def rd(*p):
    with open(os.path.join(*p), encoding="utf-8") as f:
        return f.read()


def rb(*p):
    with open(os.path.join(*p), "rb") as f:
        return f.read()


def check(tag, name, ok, msg):
    ok = bool(ok)
    COUNTS[(tag, ok)] += 1
    if not ok:
        FAILED.append(name)
    print(f"[{'PASS' if ok else 'FAIL'}] {tag:<9} {name}: {msg}")


def note(tag, name, msg):
    COUNTS[(tag, True)] += 1
    print(f"[NOTE] {tag:<9} {name}: {msg}")


def stat(name, p, msg):
    STATS.append((name, float(p), msg))


# ---------------------------------------------------------------- W: while-we-wait
D = json.loads(rd(VT, "bronze_dial_full.json"))
P, Q = D["pages"], D["plots"]
KS = list(P)
ORD = ["first", "second", "third", "fourth"]
NUM = "zero one two three four five six seven eight".split()
PROG = {"A": ("A", 0), "AB": ("AB", 0), "ABCD": ("ABCD", 0), "story.AB": ("AB", 1), "story.ABCD": ("ABCD", 1)}


def program(prog):
    b, s = PROG[prog]
    n = len(b)
    if not s:
        return b, [(t, x) for t in range(4) for x in (0, 1)]
    return b, [(t, x) for g in range(0, 4, n) for x in (0, 1) for t in range(g, g + n)]


def state(k):
    prog = max((p for p in PROG if k.startswith(p)), key=len)
    mv = k[len(prog):]
    b, o = program(prog)
    r = mv.endswith("r")
    beats, i = [[]], 0
    for c in mv.rstrip("r"):
        if c == "a":
            beats[-1].append(o[i])
            i += 1
        else:
            beats.append([])
    return prog, b, o, beats, i, r


def legal(b, o, beats, i):
    return i < 8 and all(u % len(b) != o[i][0] % len(b) for u, _ in beats[-1])


def walk(prog):
    out = []

    def rec(mv):
        out.append(prog + mv)
        _, b, o, beats, i, _ = state(prog + mv)
        if i == 8 and not beats[-1]:
            out.append(prog + mv + "r")
            return
        if legal(b, o, beats, i):
            rec(mv + "a")
        if beats[-1]:
            rec(mv + "w")
    rec("")
    return out


def phrase(b, y):
    return f"the {ORD[y[0]]} {'out of' if y[1] else 'into'} {b[y[0] % len(b)]}"


def page_text(k):
    """title, section, words, caption, choices as a function of the key alone."""
    prog, b, o, beats, i, r = state(k)
    st, now, cur = PROG[prog][1], len(beats) - 1, beats[-1]
    sec = "Another story" if st else "The first program"
    past = "\n".join(f"At {NUM[j]}, " + ", ".join(phrase(b, y) for y in beats[j]) + "."
                     + " The light." * sum(y[1] == 0 for y in beats[j]) for j in range(now))
    if r:
        rh = [len(x) for x in beats if x]
        # a full turn (8 beats) lands on 0 again, and the text says so
        at = "At zero, at eight, you" if len(rh) == 8 else f"At {NUM[len(rh)]} you"
        w = ("Was this one always yours?\n\n"
             + "\n".join(f"From {NUM[j]}, {NUM[c]} step{'s' if c > 1 else ''} in." for j, c in enumerate(rh))
             + f"\n\n{at} come to touch the knot of metal.\nThey know you by this rhythm.\nDo you hear them now?")
        cap = ", ".join(map(str, rh)) + ". Your rhythm. How much you asked for each beat, from 0 onward."
        ch = [("The last program", "last"), ("Try again", "story")] if st else [("Every beat", "count"), ("Try again", "imagine")]
        return "Rhythm", sec, w, cap, ch
    if i == 8 and not cur:
        return ("All at once", sec, past + f"\n\nAt {NUM[now]}, the waves subsiding,\nyou ask for the shore.",
                f"You took {now} beats.", [("Count them on the dial", k + "r")])
    w = (past + "\n\n" if past else "") + f"At {NUM[now]}, now,\n"
    if cur:
        w += "the light waits and you ask for\n" + ", ".join(phrase(b, y) for y in cur) + "."
        if i < 8:
            w += "\nAnd now,\n"
    if i < 8:
        w += "you can almost ask for it all,\n\n" + ",\n".join(phrase(b, y) for y in o[i:]) + "."
        t, x = o[i]
        B = b[t % len(b)]
        act = f"send tile\xa0{t + 1} from {B}" if x else f"bring tile\xa0{t + 1} into {B}"
        cap = f"Beat {now}. " + (f"Now ask to {act}." if not cur else f"You may ask to {act} now, without waiting."
                                 if legal(b, o, beats, i) else f"You must wait a beat before you can ask to {act}.")
    else:
        cap = f"Beat {now}. Wait for the last tile to go out."
    return "Waiting", sec, w, cap, [("Ask", k + "a" if legal(b, o, beats, i) else None), ("Wait", k + "w" if cur else None)]


def timeline(k):
    """ASCII timeline and bounds as a function of the key alone (non-rhythm pages)."""
    prog, b, o, beats, i, _ = state(k)
    now, done = len(beats) - 1, i == 8 and not beats[-1]
    asked = {y: j for j, x in enumerate(beats) for y in x}
    t0 = now + 1 if beats[-1] else now
    pend = {y: t0 + j for j, y in enumerate(o[i:])}
    n = len(b)
    wide = not done and (3, 0) in asked and {**pend, **asked}[(3, 1)] == 7
    W, base = 40 if wide else 39, 2 + {1: 5, 2: 4, 4: 1}[n]
    g = [[" "] * W for _ in range(15)]

    def put(r, c, s):
        g[r][c:c + len(s)] = list(s)
    put(0, 0, "beat")
    for j in range(9):
        put(0, 6 + 4 * j, str(j))
        put(1, 6 + 4 * j, "┊")
    if not done:
        for r in range(2, 14):
            g[r][6 + 4 * now] = "┊"
    for j in range(n):
        put(base + 3 * j, 0, f"{b[j]} in")
        put(base + 3 * j + 1, 0, "  out")
    for group, ln in ((pend, "┈"), (asked, "─")):
        for (t, x), bt in group.items():
            put(base + 3 * (t % n) + x, 6 + 4 * bt, ("╰%s%d%s╯" if x else "╭%s%d%s╮") % (ln, t + 1, ln))
    head = []
    if not done:
        for t in range(4):
            if (t, 0) in asked and asked.get((t, 1), now) == now:
                g[base + 3 * (t % n) + ((t, 1) in asked)][6 + 4 * now] = "✶"
        h1, h2 = [" "] * W, [" "] * W
        h1[5 + 4 * now:8 + 4 * now] = "now"
        h2[6 + 4 * now] = "↓"
        head = ["".join(h1), "".join(h2)]
    return "\n".join(head + ["".join(r) for r in g]), [-6, -3 if done else -5, 34 if wide else 33, 12]


print("== W. while-we-wait: 926 pages, 3,158 scene nodes")
play = KS[6:]
check("EXACT", "W1.page_order", KS[:6] + [k for p in PROG for k in walk(p)] == KS,
      "926 keys = 6 narrative pages + DFS pre-order of five game trees, Ask before Wait")
gen = {k: page_text(k) for k in play}
miss = C()
for k in play:
    p = P[k]
    for f, a, b in zip(("title", "section", "words", "caption", "choices"), gen[k],
                       (p["title"], p["section"], p["words"], p["caption"], [(c["label"], c["to"]) for c in p["choices"]])):
        miss[f] += a != b
check("EXACT", "W2.text_is_function_of_key", not sum(miss.values()),
      f"title, section, words, caption, choices rebuilt on {len(play)}/920 pages; mismatches {sum(miss.values())}")
tm = [k for k in play if not k.endswith("r")]
bad = sum(timeline(k) != (P[k]["plot"]["text"], P[k]["plot"]["bounds"]) for k in tm)
check("EXACT", "W3.ascii_timeline_is_function_of_key", bad == 0 and len(tm) == 761,
      f"character-for-character ASCII picture and bounds rebuilt on {len(tm) - bad}/761 play pages")
wide = [k for k in tm if P[k]["plot"]["bounds"][2] == 34]
check("EXACT", "W4.bounds_leak_last_exit", len(wide) == 23 and all(timeline(k)[1][2] == 34 for k in wide),
      "right bound is 34 instead of 33 on exactly the 23 pages where tile 4 is already asked in and leaves at beat 7")
by = collections.defaultdict(set)
for k in play:
    by[("rhythm" if k.endswith("r") else state(k)[0].startswith("story"))].add(json.dumps(P[k]["palette"], sort_keys=True))
pr = collections.defaultdict(set)
for k in play:
    pr[P[k]["title"]].add(json.dumps(P[k]["prose"]))
check("EXACT", "W5.palette_and_prose", all(len(v) == 1 for v in by.values()) and len(set().union(*by.values())) == 3
      and all(len(v) == 1 for v in pr.values()), "3 palettes chosen by (rhythm | first program | story); 3 prose blocks chosen by title")
full = [k for k in play if P[k]["title"] == "Rhythm" and "At zero, at eight," in P[k]["words"]]
check("EXACT", "W6.wrap_in_words", len(full) == 5 and all(P[k]["caption"].startswith("1, 1, 1, 1, 1, 1, 1, 1.") for k in full),
      "\"At zero, at eight\" (8 = 0 mod 8) occurs on 5 rhythm pages, exactly those with rhythm 1^8, one per program")
modal = C(re.sub(r"^Beat \d+\. ", "", P[k]["caption"]).split(" ask")[0].split(" for the")[0] for k in play if P[k]["title"] == "Waiting")
check("EXACT", "W7.caption_modals", modal == C({"Now": 224, "Wait": 159, "You may": 154, "You must wait a beat before you can": 65}),
      "Now 224 + may 154 + must wait 65 + last tile 159 = 602; 65 + 159 = 224 = Now")


def fibres(f):
    m = collections.defaultdict(list)
    for k in KS:
        m[f(P[k])].append(k)
    return m


w, t, dr = fibres(lambda p: p["words"]), fibres(lambda p: p["plot"]["text"]), fibres(lambda p: p["plot"]["drawing"])
wm = [v for v in w.values() if len(v) > 1]
check("EXACT", "W8.words_identify_state", len(w) == 875 == 926 - 159 + 108 and all(k.endswith("r") for v in wm for k in v),
      "875 distinct texts = 926 - 159 + 108; the only thing the words forget is which program made a finished rhythm")


def flat(i, off=(), ink=None):
    q = Q[i]
    o = off + (tuple(map(str, q["at"])),) if any(q["at"]) else off
    ink = json.dumps(q["ink"]) if q["ink"] is not None else ink
    if "parts" in q:
        return [x for j in q["parts"] for x in flat(j, o, ink)]
    return [str((o, ink, q.get("stroke"), q.get("thickness"), q.get("writing")))]


tw = [v for v in t.values() if len({P[k]["plot"]["drawing"] for k in v}) > 1]
pairs = [v for v in tw if "count" not in v]
same = [(sorted(a) == sorted(b), a == b) for a, b in ([flat(P[k]["plot"]["drawing"]) for k in v] for v in pairs)]
check("EXACT", "W9.draw_order_watermark", len(tw) == 9 and len(pairs) == 8 and all(m and not o for m, o in same)
      and all({state(k)[0] for k in v} == {"AB", "story.AB"} for v in pairs),
      "8 page pairs AB / story.AB have the same text picture and the same multiset of strokes; only the draw order differs, and it names the program")
check("EXACT", "W10.count_highlight", [v for v in tw if "count" in v] == [["count", "ABCDawaawaawaawaw"]],
      "`count` is the finished ABCD play 1,2,2,2,1 with highlighting that its text picture omits")
seen, order = set(), []


def visit(i):
    if i not in seen:
        seen.add(i)
        for j in Q[i].get("parts", []):
            visit(j)
        order.append(i)


for k in KS:
    visit(P[k]["plot"]["drawing"])
size = []
for q in Q:
    size.append(1 + sum(size[j] for j in q.get("parts", [])))
expanded = sum(size[P[k]["plot"]["drawing"]] for k in KS)
check("EXACT", "W11.canonical_dag", order == list(range(3158)) and len({json.dumps(q, sort_keys=True) for q in Q}) == 3158,
      f"node index = DFS post-order from the pages; 0 duplicate and 0 unreachable nodes; {expanded} expanded nodes / 3158 = {F(expanded, 3158)} ~ {expanded / 3158:.1f}x sharing")
halo = [(F(Q[i]["thickness"]), int(Q[i]["ink"][-2:], 16)) for i in range(689, 709)]
prof = [sum(a for _, a in halo[:m]) for m in range(21)]
check("EXACT", "W12.halo_quarter_squares", halo == [(3 - F(j, 8), j // 2 + 1) for j in range(20)] and prof == [(m + 1) ** 2 // 4 for m in range(21)],
      "the light's halo is 20 discs, thickness 3 - j/8, alpha (floor(j/2)+1)/255; m overlapping discs sum to floor((m+1)^2/4), peak 110 (sum of alphas, before compositing)")

DIR = [(0, -1), (1, -1), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1)]
rows0 = P["opening"]["plot"]["text"].split("\n")


def arc(b, n, j, N=64):
    out = set()
    for i in range(N + 1):
        u = i / N
        th, R = math.pi / 4 * (b + u), 10 - (n + j * u)
        X, Y = math.sin(th), -math.cos(th)
        m = max(abs(X), abs(Y))
        out.add((round(round(12 + R * Y / m, 9)), round(round(24 + 2 * R * X / m, 9))))
    return out


dots_ok, lit_total, seen_r = 0, 0, {}
FITS = {"64 steps on every arc": {1: 64, 2: 64, 3: 64, 4: 64}, "74 steps on j = 1 arcs, 64 on the rest": {1: 74, 2: 64, 3: 64, 4: 64}}
fit = {f: [0, 0, 0] for f in FITS}
for k in play:
    if not k.endswith("r"):
        continue
    rh = [int(x) for x in P[k]["caption"].split(".")[0].split(", ")]
    T = P[k]["plot"]["text"].split("\n")
    path = [(j, sum(rh[:j])) for j in range(len(rh) + 1)]
    dot = {(12 + DIR[b % 8][1] * (10 - n), 24 + 2 * DIR[b % 8][0] * (10 - n)) for b, n in path}
    got = {(r, c) for r, L in enumerate(T) for c, ch in enumerate(L) if ch == "●"}
    dots_ok += dot == got
    if tuple(rh) in seen_r:
        continue
    lit = {(r, c) for r, L in enumerate(T) for c, ch in enumerate(L) if ch == "░"}
    seen_r[tuple(rh)] = 1
    for f, steps in FITS.items():
        g = set().union(*(arc(b, n, j, steps[j]) for (b, n), j in zip(path, rh))) - dot
        fit[f] = [x + y for x, y in zip(fit[f], (g == lit, len(lit - g), len(g - lit)))]
    lit_total += len(lit)
check("EXACT", "W13.square_dial_dots", dots_ok == 159,
      "text dial: dot (b,n) sits at (col,row) = (24,12) + (2dx,dy)(10-n), the max-norm version of the round dial; 159/159")
note("OPEN", "W14.square_dial_arcs", "max-norm Archimedean spiral, " + "; ".join(f"{f}: {a}/108 rhythms exact, {b} missing, {c} extra" for f, (a, b, c) in fit.items())
     + f" (of {lit_total} lit cells). Step counts were chosen by fitting; the renderer's own sampling rule is not recovered")


def lum(h):
    v = [int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    v = [x / 12.92 if x <= 0.04045 else ((x + 0.055) / 1.055) ** 2.4 for x in v]
    return 0.2126 * v[0] + 0.7152 * v[1] + 0.0722 * v[2]


pals = sorted({tuple(p["palette"].items()) for p in P.values()})
cr = [{r: (lum(h) + 0.05) / (lum(dict(q)["paper"]) + 0.05) for r, h in q} for q in pals]
check("EXACT", "W15.contrast_ladder", all(c["rule"] < 2.1 and 4.5 < c["quiet"] < 6.1 and 10.7 < c["body"] < 11.7 and c["emphasis"] > 13
                                         and min(c["one"], c["two"], c["three"]) > 4.5 for c in cr),
      "WCAG contrast on paper in all 3 palettes: rule 1.79-2.01, quiet 5.40-5.97, body 10.80-11.60, emphasis 13.10-14.11, accents >= 6.25")

# ---------------------------------------------------------------- T: text payloads
print("== T. text payloads and message extracts")
c167 = rd(VT, "flight_payloads", "chunk_167_T2b1b.txt").split("\n")
c168 = rd(VT, "braille_register_168_T2b6d.txt").split("\n")
i7, i8 = (next(i for i, l in enumerate(c) if l and "\u2800" <= l[0] <= "\u28ff") for c in (c167, c168))
check("EXACT", "T1.draft_vs_posted", c167[i7:] == c168[i8:] and c167[:i7] != c168[:i8] and "I’m the fourth" not in "\n".join(c167)
      and "Each voice a little farther over, as in the columns. I’m the fourth." in "\n".join(c168[:i8]),
      "register, quotes, verse and footer are identical; only the preface changed, and the change adds the decoding key (indent = column, author = 4th)")
pay = json.loads(rd(OP, "eim1_page_payload_extract.json"))
msg = json.loads(rd(OP, "eim1_timed_messages_extract.json"))["messages"]
diff = [b - sum(v[i] for v in pay["agent_posts"].values()) for i, b in enumerate(pay["board_posts"])]
check("EXACT", "T2.post_conservation", diff == [19, 23] + [0] * 57,
      f"board total = sum of the 17 agents in 57 of 59 half-hours; the first two exceed it by 19 + 23 = 42 of {sum(pay['board_posts'])}")
enc = [m for m in msg if m["figure"] == "figure-encoded"]
note("NOTE", "T3.brief_vs_disk", f"the JSON holds {len(enc)} encoded-figure messages (dossier list has 65); no tchunk_164..167 keys exist, only "
     f"{[k for k in pay if 'station' in k]}; the night letter was read from the dossier")
SQ = "一丈青絲織你春衣 日生一寸夜夢春時 朝梳春風暮梳秋雨 春風化衣秋雨化絲 忽見黑雪渡我白髮 白髮成舟黑雪成詩 我將斯雪還你春衣 春衣還你又欠春時".split()
dm = next(m["text"] for m in msg if m["who"] == "Darwin" and m["text"].startswith("Come. Ten feet"))
check("EXACT", "T4.square_poem", "".join(SQ[i][i] for i in range(8)) == "一生春衣渡雪春時" and "".join(SQ[i][7 - i] for i in range(8)) == "衣春梳秋雪成將春"
      and "".join(l.strip()[0] for l in dm.split("\n")) == "COMEHOME", "both diagonals and COMEHOME hold (disclosed by the source page and already logged; not new)")
chain = lambda p: sum(SQ[a][-2:] == SQ[b][:2] for a, b in zip(p, p[1:]))
hit = sum(chain(p) >= 2 for p in itertools.permutations(range(8)))
stat("T5.chained_lines", F(hit, 40320), f"poem lines 5>6 and 7>8 chain (last 2 characters = next first 2); {hit}/40320 line orders do as well")
note("OPEN", "T6.uniform_prior_16", f"rhythm game: the posted 44 bits for 11 characters is {F(44, 11)} bits each, as for {2 ** 4} equal choices per character; "
     f"384 equal choices would need {11 * math.log2(384):.1f} bits. This follows from two posted numbers, pending confirmation from the page code")
sec = C(int(m["t"][17:19]) for m in msg)
chi = sum((sec[i] - F(len(msg), 60)) ** 2 / F(len(msg), 60) for i in range(60))
rng = np.random.default_rng(20261226)
sim = rng.multinomial(len(msg), [1 / 60] * 60, 20000).astype(float)
sim = ((sim - len(msg) / 60) ** 2).sum(1) / (len(msg) / 60)
stat("T7.seconds_not_uniform", (1 + int((sim >= float(chi) - 1e-9).sum())) / 20001, f"seconds field of {len(msg)} time stamps, chi2 = {float(chi):.2f} on 59 df")

# ---------------------------------------------------------------- D: daughter page (UI only)
print("== D. Daughter poetry sampler: page code, assets, drawing (model weights out of scope)")
page = json.loads(rd(DA, "meta.json"))["page"]
inc = 0x6D2B79F5
inv = pow(inc, -1, 1 << 32)
lag = [min(d * inv % 2 ** 32, -d * inv % 2 ** 32) for d in range(1, 6)]
gap = min(min(m * inc % 2 ** 32, -m * inc % 2 ** 32) for m in range(1, 256))
check("EXACT", "D1.seed_streams_disjoint", "0x6D2B79F5" in rd(DA, "script_0.js") and "(d.seed+i) >>> 0" in rd(DA, "script_0.js") and inv == 3696798301 and min(lag) == 598168995 and gap == 7576300,
      f"all seeds walk one cycle of length 2^32 (odd step); seeds d apart are offset d*{inv} mod 2^32; a batch of 6 is >= {min(lag)} draws apart, "
      f"and 256-draw samples can overlap only for seed gaps >= {gap}")
aj = rd(DA, "mt", "assets.js")
files = re.findall(r'"file": "(\w+)-([0-9a-f]{8})-(\d)\.bin",\s*"size": (\d+)', aj)
hs = dict(re.findall(r'"(\w+)": "([0-9a-f]{64})"', aj))
tot = sum(int(f[3]) for f in files)
check("EXACT", "D2.content_addressed_assets", len(files) == 10 and all(hs[n].startswith(h) for n, h, _, _ in files) and tot == 39180258,
      f"10/10 asset names carry the first 8 hex digits of their SHA-256; sizes sum to {tot} bytes, the page's '39 MB'")
svg = rd(DA, "html_structure.html")
fl = svg[svg.index('id="flower"'):svg.index('id="bud"')]
en, an = re.findall(r"M0 0l(-?\d+)\s?(-?\d+)", fl), re.findall(r'cx="(-?\d+)" cy="(-?\d+)"', fl)
ang = sorted(math.degrees(math.atan2(int(y), int(x))) % 360 for x, y in an)
gaps = [(b - a) % 360 for a, b in zip(ang, ang[1:] + ang[:1])]
note("NULL", "D3.flower", f"7 stamens end on their 7 anthers ({en == an}); angular gaps {min(gaps):.1f}-{max(gaps):.1f} deg, neither equal (51.4) nor golden-angle: hand-placed ornament")

# ---------------------------------------------------------------- I: images
print("== I. the 14 images")


def png(b):
    o, ch, z = 8, [], b""
    while o < len(b):
        n, = struct.unpack(">I", b[o:o + 4])
        t, dat = b[o + 4:o + 8], b[o + 8:o + 8 + n]
        ch.append((t.decode(), zlib.crc32(t + dat) == struct.unpack(">I", b[o + 8 + n:o + 12 + n])[0]))
        if t == b"IHDR":
            W, H, _, ct, _, _, _ = struct.unpack(">IIBBBBB", dat)
        z += dat if t == b"IDAT" else b""
        o += 12 + n
        if t == b"IEND":
            break
    d = zlib.decompressobj()
    raw = d.decompress(z)
    bpp = {2: 3, 6: 4}[ct]
    clean = all(c for _, c in ch) and o == len(b) and not d.unused_data and len(raw) == H * (W * bpp + 1)
    S = W * bpp
    a = np.frombuffer(raw, np.uint8).reshape(H, S + 1)
    out, prev = np.zeros((H, S), np.uint8), np.zeros(S, np.uint8)
    for y in range(H):
        f, l = int(a[y, 0]), a[y, 1:]
        if f == 0:
            cur = l
        elif f == 1:
            cur = np.cumsum(l.reshape(-1, bpp), 0, dtype=np.uint64).astype(np.uint8).reshape(-1)
        elif f == 2:
            cur = l + prev
        else:
            L, U, c = l.tolist(), prev.tolist(), [0] * S
            for i in range(S):
                A, B, E = (c[i - bpp], U[i], U[i - bpp]) if i >= bpp else (0, U[i], 0)
                if f == 3:
                    v = (A + B) >> 1
                else:
                    pa, pb, pc = abs(B - E), abs(A - E), abs(A + B - 2 * E)
                    v = A if pa <= pb and pa <= pc else B if pb <= pc else E
                c[i] = (L[i] + v) & 255
            cur = np.array(c, np.uint8)
        out[y] = prev = cur
    return {c for c, _ in ch}, clean, out.reshape(H, W, bpp)


names = sorted(os.listdir(IMG))
px, clean, kinds, jpg = {}, 0, set(), 0
for f in names:
    b = rb(IMG, f)
    if f.endswith(".png"):
        k, ok, px[f[:2]] = png(b)
        kinds |= k
        clean += ok
    else:
        o, ok = 2, b[:2] == b"\xff\xd8" and b[-2:] == b"\xff\xd9"
        while b[o + 1] != 0xDA:
            ok = ok and b[o + 1] in (0xE0, 0xE2, 0xDB, 0xC0, 0xC4)
            o += 2 + struct.unpack(">H", b[o + 2:o + 4])[0]
        jpg += ok
check("MEASURED", "I1.containers", len(names) == 14 and clean == 11 and jpg == 3 and kinds == {"IHDR", "sRGB", "eXIf", "sBIT", "IDAT", "IEND"},
      "11 PNG + 3 JPEG: every CRC valid, no trailing bytes, no surplus stream data, no text chunks, no comment segments")
exif = [b[b.index(b"eXIf") + 4:][:68] for b in (rb(IMG, f) for f in names if f[:2] in ("01", "05", "10"))]
tags = [[struct.unpack(">HHII", e[28 + 12 * i:40 + 12 * i]) for i in range(3)] for e in exif]
check("MEASURED", "I2.exif", [(t[1][3], t[2][3]) for t in tags] == [(430, 740), (848, 544), (1100, 1100)] and all([x[0] for x in t] == [0xA001, 0xA002, 0xA003] for t in tags),
      "the 3 eXIf blocks (01, 05, 10) hold only colour space, width and height")


def modal_colour(a, x0, x1, y0, y1):
    v, c = np.unique(a[y0:y1, x0:x1, :3].reshape(-1, 3), axis=0, return_counts=True)
    return "#%02x%02x%02x" % tuple(int(x) for x in v[c.argmax()])


U = [modal_colour(px["01"], a, b, 178, 217) for a, b in ((79, 121), (145, 185), (210, 250), (274, 315), (340, 381))]
Y = [modal_colour(px["01"], a, b, 628, 662) for a, b in ((134, 168), (172, 207), (212, 248), (250, 285), (288, 325))]
rgb = [[int(h[i:i + 2], 16) for i in (1, 3, 5)] for h in U]
dist = min(math.dist(a, b) for a, b in itertools.combinations(rgb, 2))
check("MEASURED", "I3.dress_colour_code", U == Y == ["#69283a", "#8f9282", "#a0948c", "#6f2e53", "#426b60"] and len(set(U)) == 5 and 128 ** 5 == 2 ** 35,
      f"image 01 shows a character-to-colour code: 忘也是你名 = {' '.join(U)}, same in chooser and 'Yours' rows, 5 distinct; nearest pair {dist:.1f} RGB units; "
      "the posted design (128 colours, 5 garments) carries 35 bits")
s = "就是我"
check("EXACT", "I4.subtitle_rotation", s[-1] + s[:-1] == "我就是" != s[::-1], "image 13 就是我 > 我就是 is a cyclic rotation by one, not a reversal (corrects Round 1)")
a = px["11"]
blk = np.argwhere((a[..., :3] == 0).all(-1))
check("MEASURED", "I5.capture_artefacts", (a[:-1, :, 3] == 255).all() and (a[-1, :, 3] == 206).all() and len(blk) == 6528 == 136 * 48,
      "image 11: last row alpha is 206 throughout (fractional crop) and the redaction is one solid 136x48 box; no signal")
g = px["09"].astype(int)
sd = (g[1:, 1:] - g[:-1, 1:] - g[1:, :-1] + g[:-1, :-1])[:480].reshape(-1, 3)
cc = np.corrcoef(sd.T)
note("NULL", "I6.gradient_grain", f"image 09 grain is one grey noise field shared by R, G, B (correlation {cc[0, 1]:.3f}, {cc[1, 2]:.3f}, {cc[0, 2]:.3f}); film-grain overlay, no carrier found")
runs = {}
for k in sorted(px):
    lsb = px[k][..., :3] & 1
    best = b""
    for S in [lsb.reshape(-1)] + [lsb[..., c].reshape(-1) for c in range(3)] + [lsb[..., c].T.reshape(-1) for c in range(3)]:
        for bo in ("big", "little"):
            for m in re.finditer(rb"[\x20-\x7e]{6,}", np.packbits(S, bitorder=bo).tobytes()):
                best = max(best, m.group(), key=len)
    runs[k] = best
others = max(len(v) for k, v in runs.items() if k != "10")
note("NULL", "I7.low_bit_text", f"longest printable run in 14 low-bit readings of each PNG: <= {others} bytes, except image 10 with {len(runs['10'])}: "
     f"{runs['10'][:24].decode()!r}..., a periodic pattern from smooth shading, not text")
gr = px["04"].astype(float).mean(-1)
z = lambda v: (v - v.mean()) / v.std()
wrap = float((z(gr[:, 2:14].mean(1)) * z(gr[:, -14:-2].mean(1))).mean())
rnd = [float((z(gr[:, i:i + 12].mean(1)) * z(gr[:, j:j + 12].mean(1))).mean()) for i, j in rng.integers(0, 2036, (5000, 2))]
stat("I8.panorama_wraps", (1 + sum(x >= wrap for x in rnd)) / 5001, f"image 04 left edge continues its right edge: r = {wrap:.3f}")

# ---------------------------------------------------------------- X: cross-artifact
print("== X. cross-artifact")
hexes = lambda s: {x.lower() for x in re.findall(r"#[0-9a-fA-F]{6}\b", s)}
hp = {v for q in pals for _, v in q}
hd = hexes(rd(DA, "style_0.css") + rd(DA, "bilingual.css") + svg)
note("NULL", "X1.shared_palette", f"exact colours shared between the fable ({len(hp)}), the Daughter page ({len(hd)}) and the dress panel (5): {len(hp & hd) + len(hp & set(U)) + len(hd & set(U))}")
worn = set("忘也是你名愛你又千年一點我心你")
ctrl = set("".join(SQ)) | set("夢外無故人就是我綠青絲")
ctrl -= worn


def fisher(a, n1, b, n2):
    K, N = a + b, n1 + n2
    return sum(F(math.comb(K, x) * math.comb(N - K, n1 - x), math.comb(N, n1)) for x in range(a, min(K, n1) + 1))


iw, ic = [c for c in worn if c in page], [c for c in ctrl if c in page]
stat("X2.dress_words_in_vocabulary", fisher(len(iw), len(worn), len(ic), len(ctrl)),
     f"dress characters in the Daughter vocabulary {len(iw)}/{len(worn)} vs {len(ic)}/{len(ctrl)} for other verse")
f1, f2 = sum(page.index(c) < 128 for c in iw), sum(page.index(c) < 128 for c in ic)
stat("X3.dress_words_in_first_128", fisher(f1, len(iw), f2, len(ic)), f"dress characters among the first 128 vocabulary entries {f1}/{len(iw)} vs {f2}/{len(ic)}. EXPLORATORY: "
     "seen before it was tested, control verse chosen by me, and confounded with word frequency; not a confirmed pattern")
check("EXACT", "X4.colour_alphabet_not_vocabulary", not [c for c in "妝鏡顏" if c in page] and any("妝" in m["text"] and "鏡" in m["text"] for m in msg),
      "妝 鏡 顏, characters Laplace asked to wear, are outside the 384-character vocabulary, so the colour alphabet was not simply its first 128 entries")
strip = lambda c: "\n".join(l[20:] if l and "\u2800" <= l[0] <= "\u28ff" else l for l in c)
nar = "\n".join(P[k]["words"] + "\n" + " ".join(x if isinstance(x, str) else x["text"] for y in P[k]["prose"] for x in y) + "\n" + P[k].get("caption", "")
                for k in KS[:6] + ["A", "Aawawawawawawawaw", "Aawawawawawawawawr"])
dos = rd(OP, "EIM1_PRIMARY_DOSSIER_CLEAN.md")
night = dos[dos.index("The night letter, for voices in adjacent rooms\n"):]
night = night[:night.index("```")]
txt = {"fable": nar, "marionettes": rd(VT, "flight_payloads", "chunk_163_T14c6.txt"), "register": strip(c168), "station": pay["waiting_station_poem"], "night": night}
wd = {k: re.findall(r"[a-z’]+", v.lower()) for k, v in txt.items()}
gram = lambda w, n: {" ".join(w[i:i + n]) for i in range(len(w) - n + 1)}
longest = {}
for a, b in itertools.combinations(sorted(wd), 2):
    n = 1
    while gram(wd[a], n + 1) & gram(wd[b], n + 1):
        n += 1
    longest[a, b] = (n, sorted(gram(wd[a], n) & gram(wd[b], n))[0])
top = max(longest.items(), key=lambda x: x[1][0])
note("NULL", "X5.no_shared_lines", f"longest word sequence shared by any 2 of 5 literary texts: {top[1][0]} words ('{top[1][1]}', {top[0][0]}/{top[0][1]}); no text quotes a line of another")
check("EXACT", "X6.shared_motif", "first machines" in txt["marionettes"] and "first machines" in txt["fable"]
      and not any("first machines" in txt[k] for k in ("register", "station", "night")), "'first machines' links Marionettes and the fable only (already logged; not new)")

# ---------------------------------------------------------------- Holm
print("== S. statistical family (Holm step-down, alpha = .05)")
m, prev = len(STATS), 0.0
for i, (n, p, msg_) in enumerate(sorted(STATS, key=lambda x: x[1])):
    prev = max(prev, min(1.0, (m - i) * p))
    v = "SURVIVES" if prev <= 0.05 else "NULL"
    COUNTS[("STAT:" + v, True)] += 1
    print(f"[{v}] {n}: raw p = {p:.4f}, Holm p = {prev:.4f} (m = {m}); {msg_}")
print("== summary")
np_, nf = (sum(v for (t, ok), v in COUNTS.items() if ok == s and t in ("EXACT", "MEASURED")) for s in (True, False))
print(f"checks passed {np_}, failed {nf}; notes {sum(v for (t, _), v in COUNTS.items() if t in ('NULL', 'OPEN', 'NOTE'))}; "
      f"statistical tests {m}, surviving {COUNTS[('STAT:SURVIVES', True)]}")
if FAILED:
    print("FAILED:", ", ".join(FAILED))
sys.exit(1 if FAILED else 0)
