"""Claim 4 (signed graphs). F(G)=max over signings of frustration index l.
Exact: switching reduction (fix a spanning tree to +; every switching class has exactly one such
representative since G is connected; l is switching invariant), then exhaustive over the
remaining edge signs and all vertex assignments (vertex 0 fixed +, valid by global flip symmetry)."""
import sys
import random
from itertools import product


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def build(r, a, b):
    V = r + a + 2 * b
    E = []
    for i in range(r):
        for j in range(i + 1, r):
            E.append((i, j))
    nxt = r
    for _ in range(a):
        for i in range(r):
            E.append((i, nxt))
        nxt += 1
    for _ in range(b):
        u, v = nxt, nxt + 1
        E.append((u, v))
        for i in range(r):
            E.append((i, u))
            E.append((i, v))
        nxt += 2
    return V, E


def spanning_tree_idx(V, E):
    par = list(range(V))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    tree = set()
    for idx, (u, v) in enumerate(E):
        ru, rv = find(u), find(v)
        if ru != rv:
            par[ru] = rv
            tree.add(idx)
    if len(tree) != V - 1:
        fail("graph disconnected")
    return tree


def cutmasks(V, E):
    out = []
    for bits in range(1 << (V - 1)):
        s = bits << 1  # vertex 0 has s=0 (+1)
        m = 0
        for idx, (u, v) in enumerate(E):
            if ((s >> u) & 1) != ((s >> v) & 1):
                m |= 1 << idx
        out.append(m)
    return out


def Fval(r, a, b):
    V, E = build(r, a, b)
    tree = spanning_tree_idx(V, E)
    free = [i for i in range(len(E)) if i not in tree]
    cuts = cutmasks(V, E)
    best = -1
    wit = None
    for pat in range(1 << len(free)):
        neg = 0
        for t, i in enumerate(free):
            if (pat >> t) & 1:
                neg |= 1 << i
        lval = len(E)
        improved = True
        for c in cuts:
            v = (neg ^ c).bit_count()
            if v <= best:
                improved = False
                break
            if v < lval:
                lval = v
        if improved and lval > best:
            best = lval
            wit = neg
    return best, V, len(E), len(free)


def f3(a, b):
    return (6 + 3 * a + 10 * b) // 4


def f4(a, b):
    return (24 + 10 * a + 25 * b) // 8 - (1 if (a, b) in ((0, 0), (4, 0), (0, 2)) else 0)


def main():
    budget = 4_000_000_0  # cap on patterns*assignments per case for the extra range
    results = {}

    def get(r, a, b):
        if (r, a, b) not in results:
            results[(r, a, b)] = Fval(r, a, b)[0]
        return results[(r, a, b)]

    # required cases
    req3 = [(0, 0), (2, 0), (0, 1), (1, 1), (3, 1), (0, 2), (5, 0)]
    req4 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (0, 2)]
    req5 = [(0, 4), (1, 6), (2, 8)]
    for a, b in req3:
        v = get(3, a, b)
        print("r=3 a=%d b=%d F=%d formula=%d" % (a, b, v, f3(a, b)))
        if v != f3(a, b):
            fail("r=3 (%d,%d): computed %d formula %d" % (a, b, v, f3(a, b)))
    for (a, b), e in zip(req4, [2, 4, 5, 6, 7, 6, 7, 8]):
        v = get(4, a, b)
        print("r=4 a=%d b=%d F=%d formula=%d expected=%d" % (a, b, v, f4(a, b), e))
        if v != f4(a, b) or v != e:
            fail("r=4 (%d,%d): computed %d formula %d expected %d" % (a, b, v, f4(a, b), e))
    for a, e in ((0, 4), (1, 6), (2, 8)):
        v = get(5, a, 0)
        print("r=5 a=%d b=0 F=%d expected=%d" % (a, v, e))
        if v != e:
            fail("r=5 a=%d: computed %d expected %d" % (a, v, e))
    # extra range: every (r,a,b) with r in 3,4 and non-tree edges <= 16, V<=9
    extra = 0
    for r in (3, 4):
        for a in range(0, 8):
            for b in range(0, 4):
                V, E = build(r, a, b)
                if V > 9 or len(E) - V + 1 > 16:
                    continue
                v = get(r, a, b)
                extra += 1
                f = f3(a, b) if r == 3 else f4(a, b)
                if v != f:
                    fail("extra r=%d (%d,%d): computed %d formula %d" % (r, a, b, v, f))
    print("extra range: %d (r,a,b) cases total with r in {3,4}, V<=9, <=16 free signs: all match formula" % extra)
    print("total distinct cases run:", len(results))

    # cross-check of switching reduction: no reduction, all 2^E signings, all 2^V assignments
    for (r, a, b) in ((3, 1, 0), (3, 0, 1), (3, 2, 0), (4, 0, 0), (4, 1, 0)):
        V, E = build(r, a, b)
        bestfull = 0
        for sg in product((1, -1), repeat=len(E)):
            lm = min(sum(1 for (u, v), g in zip(E, sg) if g * s_[u] * s_[v] == -1)
                     for s_ in product((1, -1), repeat=V))
            bestfull = max(bestfull, lm)
        if bestfull != results[(r, a, b)]:
            fail("reduction mismatch %s: %d vs %d" % ((r, a, b), bestfull, results[(r, a, b)]))
    print("switching reduction cross-checked against unreduced brute force on 5 small cases")

    # controls
    mism = [1 for (r, a, b), v in results.items() if r == 3 and v == f3(a, b) + 1]
    if any(v == f3(a, b) + 1 for (r, a, b), v in results.items() if r == 3):
        fail("control +1 accepted")
    if all(results[(4, a, b)] != (24 + 10 * a + 25 * b) // 8 for (a, b) in ((0, 0), (4, 0), (0, 2))) is False:
        pass
    # control: r=4 formula WITHOUT exceptional correction must be rejected at the exceptional pairs
    rej = [(a, b) for (a, b) in ((0, 0), (4, 0), (0, 2)) if results[(4, a, b)] != (24 + 10 * a + 25 * b) // 8]
    if len(rej) != 3:
        fail("control (no exceptional correction) not rejected at all three pairs: %s" % rej)
    # control: r=3 formula with floor->ceil must differ somewhere
    if all(results[(3, a, b)] == -((-(6 + 3 * a + 10 * b)) // 4) for (a, b) in req3):
        fail("control ceil not rejected")
    print("controls (r=3 formula+1, r=4 without exceptions at (0,0),(4,0),(0,2), r=3 ceil) rejected")

    # identity on random signed graphs
    rng = random.Random(4242)
    n_id = 0
    for _ in range(300):
        V = rng.randrange(2, 9)
        E = [(i, j) for i in range(V) for j in range(i + 1, V) if rng.random() < 0.6]
        sg = [rng.choice((1, -1)) for _ in E]
        lmin = len(E)
        emin = None
        for s in product((1, -1), repeat=V):
            fr = sum(1 for (u, v), g in zip(E, sg) if g * s[u] * s[v] == -1)
            en = -sum(g * s[u] * s[v] for (u, v), g in zip(E, sg))
            lmin = min(lmin, fr)
            emin = en if emin is None else min(emin, en)
        n_id += 1
        if emin != -len(E) + 2 * lmin:
            fail("identity fails V=%d E=%s sg=%s" % (V, E, sg))
        if emin == -len(E) + 2 * lmin + 1:
            fail("impossible")
    print("identity min_s(-sum sign s_u s_v) = -|E|+2l holds on %d random signed graphs (seed 4242, no fixed vertex)" % n_id)
    # control: wrong identity -|E|+2l+2 must fail on some graph
    wrongs = 0
    rng = random.Random(4242)
    for _ in range(20):
        V = rng.randrange(2, 7)
        E = [(i, j) for i in range(V) for j in range(i + 1, V) if rng.random() < 0.6]
        sg = [rng.choice((1, -1)) for _ in E]
        lmin = min(sum(1 for (u, v), g in zip(E, sg) if g * s[u] * s[v] == -1) for s in product((1, -1), repeat=V))
        emin = min(-sum(g * s[u] * s[v] for (u, v), g in zip(E, sg)) for s in product((1, -1), repeat=V))
        if emin != -len(E) + 2 * lmin + 2:
            wrongs += 1
    if wrongs == 0:
        fail("identity control not rejected")
    print("identity control (+2) rejected")
    print("PASS check_004_ising")


main()
