#!/usr/bin/env python3
"""Independent checks of the statements proved in QldpcHook.

Standard library only.  Nothing is shared with the Lean sources: groups come from permutations, circuits
are simulated gate by gate on binary symplectic vectors, and distances come from exhaustive search.
The output does not depend on the interpreter flags.
"""
import itertools
import random
import sys

FAILED = []


def report(name, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + name + (": " + detail if detail else ""))
    if not ok:
        FAILED.append(name)


# ---------------------------------------------------------------- groups

def closure(gens):
    n = len(gens[0])
    els = [tuple(range(n))]
    seen = set(els)
    for x in els:
        for g in gens:
            y = tuple(x[g[i]] for i in range(n))
            if y not in seen:
                seen.add(y)
                els.append(y)
    pos = {x: i for i, x in enumerate(els)}
    return [[pos[tuple(x[y[i]] for i in range(n))] for y in els] for x in els]


def cycles(*orders):
    n = sum(orders)
    gens, at = [], 0
    for m in orders:
        p = list(range(n))
        for i in range(m):
            p[at + i] = at + (i + 1) % m
        gens.append(tuple(p))
        at += m
    return closure(gens)


def quaternion():
    i = (1, 2, 3, 0, 5, 6, 7, 4)
    j = (4, 7, 6, 5, 2, 1, 0, 3)
    return closure([i, j])


GROUPS = {
    "Z4": cycles(4), "Z5": cycles(5), "Z6": cycles(6), "Z8": cycles(8), "Z2xZ2": cycles(2, 2),
    "Z2xZ4": cycles(2, 4), "Z2xZ2xZ2": cycles(2, 2, 2), "S3": closure([(1, 0, 2), (1, 2, 0)]),
    "D4": closure([(1, 2, 3, 0), (0, 3, 2, 1)]), "Q8": quaternion(),
    "A4": closure([(1, 2, 0, 3), (1, 0, 3, 2)]), "Z12": cycles(12),
}


def inverse(m, g):
    return m[g].index(0)


def subgroup(m, gens):
    els = [0]
    for x in els:
        for g in gens:
            if m[x][g] not in els:
                els.append(m[x][g])
    return els


def has_character(m, els, ones):
    """Is there a homomorphism from the subgroup `els` to Z/2 that is 1 on `ones`?  Solve over F2."""
    pos = {x: i for i, x in enumerate(els)}
    n = len(els)
    rows = [(1 << pos[x]) ^ (1 << pos[y]) ^ (1 << pos[m[x][y]]) for x in els for y in els]
    rows += [(1 << pos[x]) | (1 << n) for x in ones]
    basis = {}
    for r in rows:
        while r & ((1 << n) - 1):
            low = r & -r
            if low not in basis:
                basis[low] = r
                break
            r ^= basis[low]
        else:
            if r:
                return False
    return True


# ---------------------------------------------------------------- the twin code

def column_types(depth):
    """Rounds (XT0, XT1, ZT0, ZT1, XF0, XF1, ZF0, ZF1) of the gates over one group element."""
    out = []
    sheets = list(itertools.permutations(range(depth), 4))
    for p in sheets:
        for r in sheets:
            if any(p[i] == r[i] for i in range(4)):
                continue
            if all((p[s] < p[2 + t]) == (r[s] < r[2 + t]) for s in (0, 1) for t in (0, 1)):
                out.append(p + r)
    return out


def twin_schedulable(m, u, v, depth, types):
    """Exact: assign a column type to each group element so that the gates at each check differ.
    Voltages a = (1, u), b = (1, v)."""
    n = len(m)

    def compatible(s, t, k):
        a = {s[k], s[k + 4]}
        b = {t[k + 1], t[k + 5]}
        return not a & b
    comp = [{i: frozenset(j for j, t in enumerate(types) if compatible(s, t, k)) for i, s in enumerate(types)}
            for k in (0, 2)]
    back = [{j: frozenset(i for i in range(len(types)) if j in comp[c][i]) for j in range(len(types))}
            for c in (0, 1)]
    arcs = []
    for g in range(n):
        for c, w in ((0, u), (1, v)):
            arcs.append((g, m[g][w], comp[c]))
            arcs.append((m[g][w], g, back[c]))
    touching = {}
    for arc in arcs:
        touching.setdefault(arc[0], []).append(arc)

    def propagate(dom, queue):
        while queue:
            x = queue.pop()
            for _, y, rel in touching[x]:
                allowed = frozenset().union(*(rel[i] for i in dom[x]))
                new = dom[y] & allowed
                if new != dom[y]:
                    if not new:
                        return False
                    dom[y] = new
                    queue.append(y)
        return True

    def solve(dom):
        x = min((g for g in range(n) if len(dom[g]) > 1), key=lambda g: len(dom[g]), default=None)
        if x is None:
            return True
        for i in sorted(dom[x]):
            d = list(dom)
            d[x] = frozenset([i])
            if propagate(d, [x]) and solve(d):
                return True
        return False
    dom = [frozenset(range(len(types)))] * n
    return propagate(dom, list(range(n))) and solve(dom)


def pillar_one():
    types = column_types(4)
    differ = []
    for name, m in GROUPS.items():
        n = len(m)
        bad = 0
        local = glob = 0
        pairs = [(u, v) for u in range(1, n) for v in range(1, n) if u != v and m[u][v] != 0]
        for u, v in pairs:
            h = has_character(m, subgroup(m, [u, v]), [u, v])
            g = has_character(m, list(range(n)), [u, v])
            local += h
            glob += g
            if twin_schedulable(m, u, v, 4, types) != h or (g and not h):
                bad += 1
        report("depth four = subgroup character, " + name, bad == 0,
               "%d pairs, %d with subgroup character, %d with global character" % (len(pairs), local, glob))
        if local != glob:
            differ.append(name)
    report("groups where the global criterion fails", differ == ["Z2xZ4", "D4", "A4", "Z12"], ", ".join(differ))


# ---------------------------------------------------------------- codes, circuits, distances

def twin_code(m, a, b):
    gates = []
    for g in range(len(m)):
        for r in (0, 1):
            for s, x in enumerate(a):
                gates.append((("xl", r, s), "X", g, (r, m[g][x])))
            for t, y in enumerate(b):
                gates.append((("zl", r, t), "Z", g, (r, m[g][y])))
    return gates


def two_block(m, a, b):
    gates = []
    for g in range(len(m)):
        for s, x in enumerate(a):
            gates.append((("xl", s), "X", g, (0, m[x][g])))
            gates.append((("zr", s), "Z", g, (1, m[inverse(m, x)][g])))
        for t, y in enumerate(b):
            gates.append((("xr", t), "X", g, (1, m[g][y])))
            gates.append((("zl", t), "Z", g, (0, m[g][inverse(m, y)])))
    return gates


class Code:
    """Wires are numbered; an operator is a pair of bit masks (x, z)."""

    def __init__(self, gates):
        self.gates = gates
        data = sorted({q for _, _, _, q in gates})
        self.data = {q: i for i, q in enumerate(data)}
        checks = sorted({(k, c) for _, k, c, _ in gates})
        self.anc = {kc: len(data) + i for i, kc in enumerate(checks)}
        self.n = len(data)
        self.rows = {kc: 0 for kc in checks}
        for _, k, c, q in gates:
            self.rows[k, c] ^= 1 << self.data[q]

    def cnots(self, rounds):
        """(round, control, target): an X-check ancilla controls, a Z-check ancilla is the target."""
        out = []
        for (label, k, c, q), t in zip(self.gates, rounds):
            a, d = self.anc[k, c], self.data[q]
            out.append((t, a, d) if k == "X" else (t, d, a))
        return sorted(out)

    def proper(self, rounds):
        seen = set()
        for t, a, b in self.cnots(rounds):
            if (t, a) in seen or (t, b) in seen:
                return False
            seen.update(((t, a), (t, b)))
        return True

    def extracts(self, rounds):
        """Does the circuit send X_a to X_a times the X-check, and Z_b to Z_b times the Z-check?"""
        circuit = self.cnots(rounds)
        for (k, c), w in self.anc.items():
            x, z = (1 << w, 0) if k == "X" else (0, 1 << w)
            for _, a, b in circuit:
                x ^= ((x >> a) & 1) << b
                z ^= ((z >> b) & 1) << a
            good = (1 << w) | self.rows[k, c]
            if (x, z) != ((good, 0) if k == "X" else (0, good)):
                return False
        return True

    def hooks(self, rounds, k):
        """Data errors left by one fault of type k on an ancilla, by simulation of the remaining gates."""
        circuit = self.cnots(rounds)
        out = set()
        for (kind, c), w in self.anc.items():
            if kind != k:
                continue
            for t in range(max(rounds) + 2):
                e = 1 << w
                for r, a, b in circuit:
                    if r >= t:
                        if k == "X":
                            e ^= ((e >> a) & 1) << b
                        else:
                            e ^= ((e >> b) & 1) << a
                out.add(e & ((1 << self.n) - 1))
        return out

    def stabilizers(self, k):
        out = {0}
        for (kind, _), r in self.rows.items():
            if kind == k and r not in out:
                out |= {o ^ r for o in out}
        return out

    def distance(self, faults, k, limit):
        """Least number of faults whose product is a nontrivial logical operator of type k."""
        stab = self.stabilizers(k)
        other = [r for (kind, _), r in self.rows.items() if kind != k]
        faults = sorted(faults - {0})
        level = {0}
        for d in range(1, limit + 1):
            level = {e ^ f for e in level for f in faults}
            for e in level:
                if e not in stab and all(bin(e & r).count("1") % 2 == 0 for r in other):
                    return d
        return limit + 1

    def code_distance(self, k, limit):
        return self.distance({1 << i for i in range(self.n)}, k, limit)

    def effective_distance(self, rounds, k, limit):
        return self.distance({1 << i for i in range(self.n)} | self.hooks(rounds, k), k, limit)


def random_schedule(code, depth, rng, budget=20000):
    """Random depth-first search for a proper schedule in which every X-check and Z-check that share two
    qubits see them in the same order.  Returns the rounds, None if there are none, or 'budget'."""
    gates = code.gates
    n = len(gates)
    near = [set() for _ in gates]
    groups = {}
    for i, (_, k, c, q) in enumerate(gates):
        groups.setdefault((k, c), []).append(i)
        groups.setdefault(("Q", q), []).append(i)
    for g in groups.values():
        for i in g:
            near[i].update(j for j in g if j != i)
    shared = {}
    for q in code.data:
        inc = groups["Q", q]
        for i in inc:
            for j in inc:
                if gates[i][1] == "X" and gates[j][1] == "Z":
                    shared.setdefault((gates[i][2], gates[j][2]), []).append((i, j))
    squares = [s for s in shared.values() if len(s) == 2]
    if any(len(s) != 2 for s in shared.values()):
        raise ValueError("two checks share a number of qubits other than two")
    by_gate = [[] for _ in gates]
    for s in squares:
        for i, j in s:
            by_gate[i].append(s)
            by_gate[j].append(s)
    lo_hi = {d: (min(d), max(d)) for r in range(1, depth + 1) for d in map(frozenset, itertools.combinations(range(depth), r))}

    def order(dom, i, j):
        (a, b), (c, d) = lo_hi[dom[i]], lo_hi[dom[j]]
        return True if b < c else False if a > d else None

    def restrict(dom, i, j, first, queue):
        (a, b), (c, d) = lo_hi[dom[i]], lo_hi[dom[j]]
        if first:
            new_i, new_j = frozenset(t for t in dom[i] if t < d), frozenset(t for t in dom[j] if t > a)
        else:
            new_i, new_j = frozenset(t for t in dom[i] if t > c), frozenset(t for t in dom[j] if t < b)
        for x, new in ((i, new_i), (j, new_j)):
            if not new:
                return False
            if new != dom[x]:
                dom[x] = new
                queue.append(x)
        return True

    def propagate(dom, queue):
        while queue:
            i = queue.pop()
            if len(dom[i]) == 1:
                for j in near[i]:
                    if dom[i] <= dom[j]:
                        new = dom[j] - dom[i]
                        if not new:
                            return False
                        dom[j] = new
                        queue.append(j)
            for (p, r), (p2, r2) in by_gate[i]:
                o1, o2 = order(dom, p, r), order(dom, p2, r2)
                if o1 is not None and not restrict(dom, p2, r2, o1, queue):
                    return False
                if o2 is not None and not restrict(dom, p, r, o2, queue):
                    return False
        return True
    count = [0]

    def solve(dom):
        count[0] += 1
        if count[0] > budget:
            raise TimeoutError
        open_ = [i for i in range(n) if len(dom[i]) > 1]
        if not open_:
            return [min(d) for d in dom]
        i = min(open_, key=lambda i: (len(dom[i]), rng.random()))
        for t in rng.sample(sorted(dom[i]), len(dom[i])):
            d = list(dom)
            d[i] = frozenset([t])
            if propagate(d, [i]):
                s = solve(d)
                if s is not None:
                    return s
        return None
    try:
        return solve([frozenset(range(depth))] * n)
    except TimeoutError:
        return "budget"


def slow_twin(label):
    kind, r, s = label
    return s + (0 if r == 1 else 2) + (0 if kind == "xl" else 2)


def pillar_two():
    types = column_types(5)
    one_side = all(max(p[i], p[i + 4]) <= 2 or min(p[i], p[i + 4]) >= 2 for p in types for i in range(4))
    report("five rounds: each term keeps its two copies on one side", one_side, "%d column types" % len(types))
    for name, u, v in (("Z5", 1, 2), ("Z2xZ2", 1, 2), ("S3", 1, 2), ("Q8", 1, 2), ("A4", 1, 2)):
        m = GROUPS[name]
        if u == v or m[u][v] == 0:
            raise ValueError("voltages are not separated")
        code = Code(twin_code(m, (0, u), (0, v)))
        rounds = [slow_twin(g[0]) for g in code.gates]
        ok = code.proper(rounds) and code.extracts(rounds)
        d = [code.code_distance(k, 2) for k in "XZ"]
        e = [code.effective_distance(rounds, k, 2) for k in "XZ"]
        report("twin code over %s at depth six" % name, ok and d == [2, 2] and e == [2, 2],
               "distance %s, effective %s" % (d, e))
        rng = random.Random(7)
        seen = []
        for _ in range(12):
            s = random_schedule(code, 5, rng)
            if isinstance(s, list) and code.proper(s) and code.extracts(s):
                seen.append(tuple(code.effective_distance(s, k, 2) for k in "XZ"))
        report("twin code over %s at depth five" % name, len(seen) > 0 and set(seen) == {(1, 1)},
               "%d sampled schedules, effective distances %s" % (len(seen), sorted(set(seen))))


def circuit_criterion():
    """Correct extraction of all checks happens exactly when every X-check and Z-check have an even number
    of shared qubits with the X gate first."""
    rng = random.Random(11)
    code = Code(two_block(GROUPS["Z5"], (0, 1), (0, 2)))
    agree = good = 0
    base = random_schedule(code, 5, rng)
    for trial in range(300):
        rounds = list(base)
        for _ in range(trial % 4):
            i = rng.randrange(len(rounds))
            rounds[i] = rng.randrange(7)
        if not code.proper(rounds):
            continue
        first = {}
        by_q = {}
        for (_, k, c, q), t in zip(code.gates, rounds):
            by_q.setdefault(q, []).append((k, c, t))
        for inc in by_q.values():
            for k, c, t in inc:
                for k2, c2, t2 in inc:
                    if k == "X" and k2 == "Z":
                        first[c, c2] = first.get((c, c2), 0) + (t < t2)
        even = all(v % 2 == 0 for v in first.values())
        ext = code.extracts(rounds)
        good += ext
        agree += (even == ext)
        if even != ext:
            report("circuit criterion", False)
            return
    report("circuit criterion", good > 0 and agree > good, "%d proper schedules, %d extract correctly" % (agree, good))


def tradeoff():
    rng = random.Random(5)
    code = Code(two_block(GROUPS["Z5"], (0, 1), (0, 2)))
    d = [code.code_distance(k, 3) for k in "XZ"]
    report("Z5 code distance", d == [3, 3], str(d))
    for depth in (4, 5):
        seen = {}
        for _ in range(40):
            s = random_schedule(code, depth, rng)
            if not (isinstance(s, list) and code.proper(s) and code.extracts(s)):
                report("Z5 code schedule", False)
                return
            e = tuple(code.effective_distance(s, k, 3) for k in "XZ")
            seen[e] = seen.get(e, 0) + 1
        report("Z5 code at depth %d" % depth, set(seen) == {(2, 2)}, "effective distances %s" % seen)
    start = {"xl": 0, "xr": 2, "zl": 2, "zr": 4}
    rounds = [start[g[0][0]] + g[0][1] for g in code.gates]
    e = [code.effective_distance(rounds, k, 3) for k in "XZ"]
    report("Z5 code at depth six", code.proper(rounds) and code.extracts(rounds) and e == [3, 3], "effective %s" % e)


# ---------------------------------------------------------------- averaging and exact depth

def weight(depth, t):
    return (2 * t + 1 < depth) - (2 * t + 1 > depth)


def averaging():
    bad = 0
    for depth in range(2, 9):
        for x, z, x2, z2 in itertools.product(range(depth), repeat=4):
            if x != z and x2 != z2 and (x < z) == (x2 < z2):
                w = [weight(depth, t) for t in (x, z, x2, z2)]
                bad += (w[0] + w[3]) * (w[2] + w[1]) < 0
    report("square inequality, depths 2 to 8", bad == 0)
    bad = tight = 0
    for m, n in itertools.product(range(1, 5), repeat=2):
        for depth in (m + n, m + n + 1):
            total = sum(weight(depth, t) for t in range(depth))
            for a in itertools.combinations(range(depth), m):
                for b in itertools.combinations(sorted(set(range(depth)) - set(a)), n):
                    p, r = (sum(weight(depth, t) for t in c) for c in (a, b))
                    bad += p * r > 0 or total != 0
                    tight += p * r == 0
    report("vertex inequality, weights up to 4", bad == 0, "%d balanced vertices" % tight)


def pair_schedule(m, n):
    """A paired label schedule of depth m + n + (mn mod 2), found by search over the X rounds."""
    depth = m + n + m * n % 2
    rounds = range(depth)
    for xl in itertools.permutations(rounds, m):
        if list(xl) != sorted(xl):
            continue
        for xr in itertools.combinations(sorted(set(rounds) - set(xl)), n):
            free_l = sorted(set(rounds) - set(xl))
            free_r = sorted(set(rounds) - set(xr))
            for zl in itertools.permutations(free_l, n):
                for zr in itertools.permutations(sorted(set(free_r) - set(zl)), m):
                    if all((xl[s] < zl[t]) == (xr[t] < zr[s]) for s in range(m) for t in range(n)):
                        return {"xl": xl, "xr": xr, "zl": zl, "zr": zr}
    return None


def exact_depth():
    rng = random.Random(3)
    for name, order, a, b, impossible in (("Z5", 5, (0, 1), (0, 2), 3), ("Z4", 4, (0,), (0, 1, 2), 4),
                                          ("Z6", 6, (0,), (0, 1, 3), 4), ("Z2xZ2", 4, (0,), (1, 2, 3), 4),
                                          ("S3", 6, (0,), (1, 2, 3), 4), ("Z8", 8, (0, 1), (0, 2, 4), 4)):
        m = GROUPS[name]
        code = Code(two_block(m, a, b))
        low = random_schedule(code, impossible, rng, 200000)
        depth = len(a) + len(b) + len(a) * len(b) % 2
        high = random_schedule(code, depth, rng, 200000)
        ok = low is None and isinstance(high, list) and code.proper(high) and code.extracts(high)
        report("two-block code over %s with %d and %d terms" % (name, len(a), len(b)), ok,
               "no schedule of depth %d, one of depth %d" % (impossible, depth))


def bivariate():
    for name, l, k, a, b in (("[[72,12,6]]", 6, 6, ((3, 0), (0, 1), (0, 2)), ((0, 3), (1, 0), (2, 0))),
                             ("[[90,8,10]]", 15, 3, ((9, 0), (0, 1), (0, 2)), ((0, 0), (2, 0), (7, 0))),
                             ("[[144,12,12]] (gross)", 12, 6, ((3, 0), (0, 1), (0, 2)), ((0, 3), (1, 0), (2, 0)))):
        m = [[((x // k + y // k) % l) * k + (x % k + y % k) % k for y in range(l * k)] for x in range(l * k)]
        ea = [i * k + j for i, j in a]
        eb = [i * k + j for i, j in b]
        products = {m[x][y] for x in ea for y in eb}
        code = Code(two_block(m, ea, eb))
        s = pair_schedule(3, 3)
        rounds = [s[g[0][0]][g[0][1]] for g in code.gates]
        rank = {}
        for t in "XZ":
            basis = {}
            for (kind, _), r in code.rows.items():
                while kind == t and r:
                    low = r & -r
                    if low not in basis:
                        basis[low] = r
                        break
                    r ^= basis[low]
            rank[t] = len(basis)
        logical = code.n - rank["X"] - rank["Z"]
        report("bivariate bicycle " + name, len(products) == 9 and code.proper(rounds) and code.extracts(rounds) and
               max(rounds) == 6, "n = %d, k = %d, nine products, depth seven" % (code.n, logical))
    code = Code(two_block(GROUPS["Z4"], (0, 1, 2), (0, 1, 2)))
    table = {("xl", 0): (4, 0, 3, 0), ("xl", 1): (3, 5, 1, 3), ("xl", 2): (0, 3, 5, 5),
             ("xr", 0): (5, 4, 4, 4), ("xr", 1): (2, 2, 2, 2), ("xr", 2): (1, 1, 0, 1),
             ("zl", 0): (0, 4, 4, 4), ("zl", 1): (2, 2, 2, 2), ("zl", 2): (1, 5, 1, 1),
             ("zr", 0): (4, 3, 0, 5), ("zr", 1): (3, 1, 5, 3), ("zr", 2): (5, 0, 3, 0)}
    rounds = [table[g[0]][g[2]] for g in code.gates]
    report("repeated products over Z4", code.proper(rounds) and code.extracts(rounds) and max(rounds) == 5,
           "three and three terms, depth six")
    code = Code(two_block(GROUPS["Z5"], (0, 1), (0, 2)))
    start = {"xl": 0, "xr": 2, "zl": 2, "zr": 4}
    wrong = [start[g[0][0]] + g[0][1] for g in code.gates]
    wrong[0] = 5
    report("negative control: a damaged schedule is rejected", not (code.proper(wrong) and code.extracts(wrong)))


def main():
    pillar_one()
    circuit_criterion()
    pillar_two()
    tradeoff()
    averaging()
    exact_depth()
    bivariate()
    print("failures: %d" % len(FAILED))
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
