"""Independent recheck of the honeycomb and Kagome spine certificates.

Shares no code with verify_kagome_saw.py. Reads only bounds.json, honeycomb.v
and kagome.v from the certificates directory next to this script (or from the
directory given as the first command line argument). Stdlib only; every
quantity is an int or a Fraction.

Models chosen to differ from the primary verifier's:
  honeycomb   triples with coordinate sum 0 or 1; each edge has an axis
              0, 1, 2, so a walk is an axis word; graph distance is the L1
              norm (tested against breadth-first search)
  symmetries  the colour-preserving axis permutations, applied as a greedy
              first-occurrence relabelling
  contacts    recomputed from the geometric definition on every enumerated
              spine, not from the transfer
"""
import hashlib
import json
import sys
from array import array
from fractions import Fraction

CERT = (sys.argv[1] if len(sys.argv) > 1 else
        (__file__.rsplit("/", 1)[0] + "/certificates" if "/" in __file__
         else "certificates"))


class Bad(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Bad(msg)


def load(fn):
    with open(CERT + "/" + fn, "rb") as fh:
        raw = fh.read()
    print("  sha256", fn, hashlib.sha256(raw).hexdigest(), "bytes", len(raw))
    return raw


def ceil_dec(fr, places=15):
    n = -((-fr.numerator * 10**places) // fr.denominator)
    s = str(n).rjust(places + 1, "0")
    return s[:-places] + "." + s[-places:]


def floor_dec(fr, places=15):
    n = (fr.numerator * 10**places) // fr.denominator
    s = str(n).rjust(places + 1, "0")
    return s[:-places] + "." + s[-places:]


# ------------------------------------------------------------------ parameters

def read_params():
    def pairs(items):
        d = {}
        for key, val in items:
            need(key not in d, "repeated JSON key")
            d[key] = val
        return d

    def no(tok):
        raise Bad("non-integer JSON number " + tok)

    data = json.loads(load("bounds.json").decode("ascii"), object_pairs_hook=pairs,
                      parse_float=no, parse_constant=no)
    base = {"p", "q", "k", "states", "edges"}
    want = {"honeycomb": base | {"above", "below", "den"},
            "kagome": base | {"b", "B", "r", "P", "Q"}}
    need(set(data) == set(want), "lattices")
    for nm, fields in want.items():
        need(set(data[nm]) == fields, "fields of " + nm)
        for val in data[nm].values():
            need(type(val) is int and val > 0, "positive int")
    return data


def sign_vs_h(fr):
    """Sign of fr - sqrt(2+sqrt 2) for positive rational fr, by nested squaring."""
    s = fr * fr - 2
    if s <= 0:
        return -1
    e = s * s - 2
    return (e > 0) - (e < 0)


def weights(fn, n):
    raw = load(fn)
    need(len(raw) == 6 * n, "vector length")
    v = [raw[j] | raw[j+1] << 8 | raw[j+2] << 16 | raw[j+3] << 24 | raw[j+4] << 32 | raw[j+5] << 40
         for j in range(0, len(raw), 6)]
    need(min(v) >= 1, "strictly positive vector")
    return v


def brute(neigh, root, depth):
    """Plain depth-first SAW counts on an arbitrary graph."""
    counts = [0]*(depth+1)
    on = {root}

    def go(x, n):
        counts[n] += 1
        if n < depth:
            for y in neigh(x):
                if y not in on:
                    on.add(y)
                    go(y, n+1)
                    on.discard(y)
    go(root, 0)
    return counts


def show(label, xs):
    print("  " + label, " ".join(str(x) for x in xs))


# ------------------------------------------------------------------ honeycomb

AX = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def hexn(v):
    s = 1 - 2*(v[0] + v[1] + v[2])          # +1 at sum 0, -1 at sum 1
    x, y, z = v
    return ((x+s, y, z), (x, y+s, z), (x, y, z+s))


def l1(u, w):
    return abs(u[0]-w[0]) + abs(u[1]-w[1]) + abs(u[2]-w[2])


def l1_test(radius):
    layer, dist = [(0, 0, 0)], {(0, 0, 0): 0}
    for n in range(1, radius+1):
        new = []
        for v in layer:
            for y in hexn(v):
                if y not in dist:
                    dist[y] = n
                    new.append(y)
        layer = new
    need(all(l1(v, (0, 0, 0)) == n for v, n in dist.items()), "L1 distance")
    ball = sum(1 for a in range(-radius, radius+1) for b in range(-radius, radius+1)
               for t in (0, 1) if abs(a) + abs(b) + abs(t-a-b) <= radius)
    need(ball == len(dist), "ball size")
    # t -> tip - t swaps the two colours and maps edges to edges.
    tip = (1, 0, 0)
    for v in dist:
        img = tuple(a-b for a, b in zip(tip, v))
        need(sum(img) == 1 - sum(v), "colour flip")
        need({tuple(a-b for a, b in zip(tip, y)) for y in hexn(v)} == set(hexn(img)), "flip edges")
    return len(dist)


def relabel(word):
    """First-occurrence relabelling of an axis word: the S3 canonical form."""
    f = word[0]
    if len(word) == 1:
        return b"\0"
    g = word[1]
    t = bytearray(3)
    t[f], t[g], t[3-f-g] = 0, 1, 2
    return bytes(t[c] for c in word)


class Honey:
    def __init__(self, h, t):
        self.h, self.t, self.k = h, t, h["k"]
        need(all(h[f] == t[f] for f in ("k", "states", "edges")), "shared graph")
        self.v = weights("honeycomb.v", h["states"])
        self.w = weights("kagome.v", t["states"])
        b, B = t["b"], t["B"]
        up = b*b // B + (1 if b*b % B else 0)
        self.fac = (B, b, up)

    @staticmethod
    def sites(word):
        p = [0, 0, 0]
        out = [(0, 0, 0)]
        s = 1
        for c in word:
            p[c] += s
            s = -s
            out.append(tuple(p))
        return out

    def expand(self, word):
        """Moves in certificate order: (axis, contacts, retained length, child word)."""
        sites = self.sites(word)
        occ = set(sites)
        need(len(occ) == len(sites), "spine state not self-avoiding")
        out = []
        # Certificate order at colour 0 is axis 0, then the axis seen third, then the axis seen second.
        for c in (0, 2, 1):
            tip = AX[c]
            if tip in occ:
                continue
            hits = 0
            for y in hexn(tip):
                if y != (0, 0, 0) and y in occ:
                    hits += 1
            m = max(j for j in range(len(sites)) if j + 1 + l1(tip, sites[j]) <= self.k)
            out.append((c, hits, m, bytes((c,)) + word[:m]))
        return out

    def run(self):
        h, t, v, w, fac = self.h, self.t, self.v, self.w, self.fac
        need(fac[2]*t["B"] >= t["b"]**2 > (fac[2]-1)*t["B"], "ceiling")
        names, words = {b"": 0}, [b""]
        self.words, self.names = words, names
        self.first = first = array("Q")
        self.to = to = array("I")
        self.con = con = bytearray()
        freq = [0, 0, 0]
        rows = set()
        low = low2 = None
        an, ad, ai = 0, 1, 0
        bn, bd, bi = 0, 1, 0
        i = 0
        while i < len(words):
            first.append(len(to))
            tot = til = 0
            sig = []
            for c, hits, m, raw in self.expand(words[i]):
                new = relabel(raw)
                j = names.get(new)
                if j is None:
                    j = names[new] = len(words)
                    need(j < len(v), "more spine states than weights")
                    words.append(new)
                freq[hits] += 1
                tot += v[j]
                til += fac[hits]*w[j]
                to.append(j)
                con.append(hits)
                sig.append((j, hits))
            sig.sort()
            rows.add(tuple(sig))
            g = h["p"]*v[i] - h["q"]*tot
            g2 = t["P"]*t["B"]*w[i] - t["Q"]*til
            need(g >= 0 and g2 >= 0, "spine row inequality")
            low = g if low is None or g < low else low
            low2 = g2 if low2 is None or g2 < low2 else low2
            if tot*ad > an*v[i]:
                an, ad, ai = tot, v[i], i
            if til*bd > bn*w[i]:
                bn, bd, bi = til, w[i], i
            i += 1
        first.append(len(to))
        need(i == h["states"] and len(to) == h["edges"], "spine graph size")
        print("  rows checked", 2*i, "(two vectors) moves", len(to), "contacts 0/1/2", *freq,
              "joint row classes", len(rows))
        print("  honeycomb min residual", low, "strict", low > 0)
        print("  kagome    min residual", low2, "strict", low2 > 0)
        self.rho = Fraction(an, ad)
        self.tilt = Fraction(bn, bd*t["B"])
        print("  honeycomb claimed ", Fraction(h["p"], h["q"]), " tightest", self.rho, "row", ai)
        print("            tightest <=", ceil_dec(self.rho))
        print("  weighted  claimed ", Fraction(t["P"], t["Q"]), " tightest", self.tilt, "row", bi)
        print("            tightest <=", ceil_dec(self.tilt))

    def path_sums(self, depth, weighted):
        cur = {0: 1}
        out = [1]
        for _ in range(depth):
            nxt = {}
            for s, c in cur.items():
                for e in range(self.first[s], self.first[s+1]):
                    j = self.to[e]
                    nxt[j] = nxt.get(j, 0) + c*(self.fac[self.con[e]] if weighted else 1)
            cur = nxt
            out.append(sum(cur.values()))
        return out


def geometric_contacts(spine):
    """(all, internal) nonconsecutive adjacent pairs, straight from the definition."""
    at = {u: i for i, u in enumerate(spine)}
    m = len(spine) - 1
    every, inner = [], []
    for i, u in enumerate(spine):
        for y in hexn(u):
            j = at.get(y)
            if j is not None and j > i + 1:
                every.append((i, j))
                if i > 0 and j < m:
                    inner.append((i, j))
    return every, inner


def spine_audit(auto, depth):
    """Exhaustive honeycomb SAWs from the root: transfer contacts vs. definition."""
    a_hist = [{} for _ in range(depth+1)]
    c_hist = [{} for _ in range(depth+1)]
    worst = [0]*(depth+1)
    path = [(0, 0, 0)]
    codes = [set() for _ in range(min(depth, 14) + 1)]

    def go(sid, frame, D, code):
        """frame[physical axis] = local axis."""
        m = len(path) - 1
        if m <= 14:
            codes[m].add(code)
        every, inner = geometric_contacts(path)
        need(D == len(every), "transfer contacts differ from the definition of D")
        used = [x for pr in inner for x in pr]
        need(len(used) == len(set(used)), "internal contacts are not a matching")
        for i, j in inner:
            free = [set(hexn(path[s])) - {path[s-1], path[s+1]} for s in (i, j)]
            need(free == [{path[j]}, {path[i]}], "third edges do not coincide")
        need(D <= len(inner) + 4, "D <= C+4")
        a_hist[m][D] = a_hist[m].get(D, 0) + 1
        c_hist[m][len(inner)] = c_hist[m].get(len(inner), 0) + 1
        if D - len(inner) > worst[m]:
            worst[m] = D - len(inner)
        if m == depth:
            return
        lo = auto.first[sid]
        moves = {}
        for e, (c, hits, _, raw) in enumerate(auto.expand(auto.words[sid])):
            moves[c] = (auto.to[lo+e], hits, raw)
        nb = hexn(path[-1])
        for ph in (0, 1, 2):
            y = nb[ph]
            if y in path:
                continue
            need(frame[ph] in moves, "spine automaton forbids a SAW step")
            j, hits, raw = moves[frame[ph]]
            if len(raw) == 1:
                rel = {raw[0]: 0}
                others = [c for c in (0, 1, 2) if c != raw[0]]
                rel[others[0]], rel[others[1]] = 1, 2
            else:
                rel = {raw[0]: 0, raw[1]: 1, 3-raw[0]-raw[1]: 2}
            path.append(y)
            go(j, tuple(rel[c] for c in frame), D + hits, code + bytes((frame[ph],)))
            path.pop()
    go(0, (0, 1, 2), 0, b"")
    for m, s in enumerate(codes):
        need(len(s) == sum(a_hist[m].values()), "spine choice sequences collide")
    return a_hist, c_hist, worst


# --------------------------------------------------------------------- Kagome

def kag_neigh(e):
    out = []
    for u in e:
        for y in hexn(u):
            if y not in e:
                out.append(frozenset((u, y)))
    return out


def polymul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def spine_poly(m, C):
    """Bound for one spine of m>=1 edges with C internal contacts."""
    poly = [0, 1, 1]                                    # reach the first spine edge
    for _ in range(C):
        poly = polymul(poly, [0, 0, 1, 2])              # conflicting pair
    for _ in range(m - 1 - 2*C):
        poly = polymul(poly, [0, 1, 1])
    return polymul(poly, [0, 2, 2])                     # finish at the last vertex


def kagome_audit(depth):
    """Decompose every Kagome SAW into its spine and test each step of the reduction."""
    root = frozenset(((0, 0, 0), (1, 0, 0)))
    counts = [0]*(depth+1)
    per = {}
    keys = set()
    edges = [root]
    maxm = 0

    def record():
        n = len(edges) - 1
        counts[n] += 1
        if n == 0:
            return
        shared = []
        for e, f in zip(edges, edges[1:]):
            both = e & f
            need(len(both) == 1, "shared vertex")
            shared.append(next(iter(both)))
        spine, runs = [], []
        for u in shared:
            if spine and spine[-1] == u:
                runs[-1] += 1
            else:
                spine.append(u)
                runs.append(1)
        need(max(runs) <= 2, "run length")
        need(len(set(spine)) == len(spine), "spine repeats a vertex")
        need(all(y in hexn(x) for x, y in zip(spine, spine[1:])), "spine not a path")
        need(spine[0] in root, "spine start")
        # spine + run lengths + last edge must determine the walk
        key = (tuple(spine), tuple(runs), edges[-1])
        need(key not in keys, "lift is not injective")
        keys.add(key)
        hist = per.setdefault(tuple(spine), {})
        hist[n] = hist.get(n, 0) + 1

    on = {root}

    def go():
        record()
        if len(edges) <= depth:
            for y in kag_neigh(edges[-1]):
                if y not in on:
                    on.add(y)
                    edges.append(y)
                    go()
                    edges.pop()
                    on.discard(y)
    go()
    tight = 0
    for spine, hist in per.items():
        m = len(spine) - 1
        maxm = max(maxm, m)
        poly = [0, 2, 2] if m == 0 else spine_poly(m, len(geometric_contacts(spine)[1]))
        for n, c in hist.items():
            need(n < len(poly) and c <= poly[n], "per-spine bound")
            tight += c == poly[n]
    return counts, len(per), maxm, tight


# ----------------------------------------------------------------------- main

def expect(label, got, want):
    need(got[:len(want)] == want, label + " counts")
    show(label, got)


def kagome_ok(p, q, r, b, B, P, Q, H, J):
    contact = B*(p*(p+2*q))**r <= b*(p+q)**(2*r)
    moment = (q*(p+q))**r * H**(r-1) * P < p**(2*r) * J**(r-1) * Q
    return contact, moment


def spine_part(data):
    print("HONEYCOMB / KAGOME SPINE")
    h, t = data["honeycomb"], data["kagome"]
    print("  L1 = graph distance on ball of", l1_test(h["k"] + 2), "vertices; colour flip ok")
    S = Honey(h, t)
    S.run()
    c_h = brute(hexn, (0, 0, 0), 16)
    expect("brute honeycomb c_n", c_h, [1, 3, 6, 12, 24, 48, 90, 174, 336, 648, 1218, 2328, 4416])
    sums = S.path_sums(32, False)
    need(all(x <= y for x, y in zip(c_h, sums)), "honeycomb c_n <= (A^n 1)_0")
    show("(A^n 1)_0 to n=32  ", sums)

    depth = 18
    dh, ch, worst = spine_audit(S, depth)
    need([sum(x.values()) for x in dh][:17] == c_h, "spine audit counts")
    print("  spine audit through m =", depth, ": D matches definition, internal contacts form a matching")
    show("max(D-C) by m      ", worst)
    print("  first m with D-C = c:", " ".join("%d:%d" % (c, worst.index(c)) for c in sorted(set(worst))))

    print("KAGOME")
    counts, nsp, maxm, tight = kagome_audit(11)
    expect("brute kagome c_n", counts, [1, 4, 12, 32, 88, 240, 652, 1744, 4616, 12208])
    print("  spines", nsp, "max m", maxm, "injective lift ok, per-spine polynomial bound ok, equalities", tight)
    n_top = len(counts) - 1
    U = [1, 4, 4] + [0]*(2*n_top + 10)
    for m in range(1, n_top):
        for C, mult in ch[m].items():
            for n, a in enumerate(spine_poly(m, C)):
                if n < len(U):
                    U[n] += 2*mult*a
    U = U[:n_top+1]
    show("coefficient bound ", U)
    need(all(x <= y for x, y in zip(counts, U)), "coefficientwise generating function bound")

    p, q, r, b, B, P, Q = (t[f] for f in ("p", "q", "r", "b", "B", "P", "Q"))
    H, HL, J = h["above"], h["below"], h["den"]
    need(sign_vs_h(Fraction(H, J)) > 0 > sign_vs_h(Fraction(HL, J)), "bracket of h")
    print("  h bracket", Fraction(HL, J), "< sqrt(2+sqrt2) <", Fraction(H, J), "ok")
    contact, moment = kagome_ok(p, q, r, b, B, P, Q, H, J)
    need(contact and moment, "contact/moment")
    x = Fraction(q, p)
    y = x + x*x
    a = Fraction(1 + 2*x, (1 + x)**2)
    need(a == Fraction(p*(p+2*q), (p+q)**2), "a formula")
    need(Fraction(b, B) >= a**r and Fraction(S.fac[2], B) >= Fraction(b, B)**2 >= a**(2*r), "dominance")
    rate = y**r * Fraction(H, J)**(r-1) * Fraction(P, Q)
    need(rate < 1, "rate")
    print("  y^12 h^11 P/Q <=", ceil_dec(rate), "< 1;  a^12 <=", ceil_dec(a**r), " b/B =", ceil_dec(Fraction(b, B)))
    lam = Fraction(p, q)
    need(Fraction(lam*lam, lam+1) < Fraction(HL, J), "below g(h)")
    print("  strictly below g(h): lambda^2/(lambda+1) <=", ceil_dec(Fraction(lam*lam, lam+1)))

    M = S.path_sums(depth, True)
    part = Fraction(1) + 4*x + 4*x*x
    left = Fraction(1)
    for m in range(1, depth+1):
        Z = sum(n*a**D for D, n in dh[m].items())
        Zr = sum(n*a**(r*D) for D, n in dh[m].items())
        cm = sum(dh[m].values())
        need(Z**r <= cm**(r-1)*Zr, "Hoelder")
        need(Zr <= Fraction(M[m], B**m), "tilted path sum")
        part += 16*y**(m-1)*Fraction(Z, a**4)
        if m <= n_top:
            left += counts[m]*x**m
    need(left <= part, "generating function partial sums")
    print("  Hoelder and tilted-sum inequalities ok for m <=", depth)
    print("  sum_{n<=%d} c_n x^n =" % n_top, ceil_dec(left, 6), "<= bound partial sum", ceil_dec(part, 6))

    # Tightest value the same vector w supports, with b, r, H/J unchanged.
    tp, tq = S.tilt.numerator, S.tilt.denominator
    scale = 10**15
    lo, hi = 2*scale, p*scale//q
    need(all(kagome_ok(hi, scale, r, b, B, tp, tq, H, J)), "upper end")
    while hi - lo > 1:
        mid = (lo+hi)//2
        if all(kagome_ok(mid, scale, r, b, B, tp, tq, H, J)):
            hi = mid
        else:
            lo = mid
    print("  tightest mu(Kagome) from same w, b, r, H/J <=", ceil_dec(Fraction(hi, scale)),
          " claimed-tightest >=", floor_dec(lam - Fraction(hi, scale), 15))

    return 2*len(S.words)


def main():
    print("PARAMETERS")
    data = read_params()
    rows = spine_part(data)
    print("TOTAL ROW INEQUALITIES", rows)
    need(rows == 2*data["honeycomb"]["states"], "advertised row total")
    h = data["honeycomb"]
    print("COMPARISONS")
    need(sign_vs_h(Fraction(h["p"], h["q"])) > 0, "honeycomb sanity")
    print("   honeycomb automaton bound exceeds the exact h (N0 sanity check)")
    print("ALL INDEPENDENT CHECKS PASSED")


if __name__ == "__main__":
    main()
