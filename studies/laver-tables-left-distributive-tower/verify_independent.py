#!/usr/bin/env python3
"""Exact checks for the finite Laver tables, using only integers.

The tables are rebuilt here from the backward recursion on 1..N, with
a * 1 = a + 1 and a * (b + 1) = (a * b) * (a + 1). The Lean files use a
different recursion on complement masks, which is recomputed here as well and
compared entry by entry. Residue 0 stands for N = 2^m.

Every check returns a list of failure messages. The run succeeds only when all
checks return empty lists and every corrupted input of the mutation suite is
rejected by the check named for it.
"""
import re
import sys
from pathlib import Path

FULL = 8        # all triples are checked up to this level
TOP = 9         # tables are built up to this level


# ---------------------------------------------------------------- tables

def forced_rows(order):
    """Rows 1..order of the only candidate table, entries in 1..order."""
    rows = [None] * (order + 1)
    rows[order] = list(range(order + 1))
    for a in range(order - 1, 0, -1):
        row = [0, a + 1]
        while len(row) <= order:
            row.append(rows[row[-1]][a + 1])
        rows[a] = row
    return rows


def residue_table(m):
    """The table on residues 0..2^m-1, as a list of rows."""
    n = 1 << m
    rows = forced_rows(n)
    return [[rows[a or n][b or n] % n for b in range(n)] for a in range(n)]


def mask_table(m):
    """The same table from the recursion on complement masks used in Lean."""
    n = 1 << m
    cyc = []
    for z in range(n):
        vals = [z]
        while vals[-1]:
            prev = cyc[vals[-1] - 1]
            vals.append(prev[(n - 1 - z) % len(prev)])
        cyc.append(vals)
    out = []
    for a in range(n):
        vals = cyc[n - 1 - a]
        out.append([(n - vals[(b + n - 1) % n % len(vals)]) % n for b in range(n)])
    return out


def level(table):
    return len(table).bit_length() - 1


def period(row):
    n = len(row)
    for b in range(1, n):
        if row[b] == 0:
            return b
    return n


def code(m, k):
    """The residue -2^k in A_m."""
    return ((1 << m) - (1 << k)) % (1 << m)


def compose(table, a, b):
    n = len(table)
    return (table[a][(b + 1) % n] - 1) % n


def comp_table(table):
    size = range(len(table))
    return [[compose(table, a, b) for b in size] for a in size]


def log2_exact(x):
    """k with x = 2^k, or -1."""
    return x.bit_length() - 1 if x > 0 and x & (x - 1) == 0 else -1


# ---------------------------------------------------------------- checks

def first(msgs, limit=3):
    return msgs[:limit]


def check_laws(table):
    """a * 1 = a + 1, the one-step recurrence, and the law on all triples."""
    n = len(table)
    bad = []
    one = 1 % n
    for a in range(n):
        if table[a][one] != (a + 1) % n:
            bad.append(f"gen fails at a={a}")
        for b in range(n):
            if table[a][(b + 1) % n] != table[table[a][b]][(a + 1) % n]:
                bad.append(f"step fails at a={a} b={b}")
    pad = bytes(256 - n)
    rows = [bytes(r) for r in table]
    maps = [r + pad for r in rows]
    for a in range(n):
        for b in range(n):
            if rows[b].translate(maps[a]) != rows[a].translate(maps[table[a][b]]):
                bad.append(f"left distributivity fails at a={a} b={b}")
    return first(bad)


def check_units(table):
    n = len(table)
    bad = [f"0*{b} is not {b}" for b in range(n) if table[0][b] != b]
    bad += [f"{a}*0 is not 0" for a in range(n) if table[a][0] != 0]
    return first(bad)


def check_periods(table):
    n = len(table)
    m = level(table)
    bad = []
    for a in range(n):
        row = table[a]
        p = period(row)
        if log2_exact(p) < 0:
            bad.append(f"period of {a} is {p}")
            continue
        if any(row[b] != row[b % p] for b in range(n)):
            bad.append(f"row {a} is not {p}-periodic")
        if any((row[b] == 0) != (b % p == 0) for b in range(n)):
            bad.append(f"zeros of row {a}")
        if any(row[b] >= row[b + 1] for b in range(1, p - 1)):
            bad.append(f"row {a} is not increasing")
        if any(row[b] <= a for b in range(1, p)):
            bad.append(f"row {a} has an entry not above {a}")
        if a and 2 * p > n:
            bad.append(f"period of {a} is above half the order")
        if p > 1 << (m - a.bit_count()):
            bad.append(f"period of {a} is above the bound by zeros")
    if period(table[0]) != n:
        bad.append("period of 0")
    for k in range(m + 1):
        if period(table[code(m, k)]) != 1 << k:
            bad.append(f"period of the code of {k}")
    return first(bad)


def check_reduction(low, high):
    """Reduction is a homomorphism; a -> a + N is a section of it."""
    n = len(low)
    bad = []
    for a in range(2 * n):
        for b in range(2 * n):
            if high[a][b] % n != low[a % n][b % n]:
                bad.append(f"reduction fails at a={a} b={b}")

    def up(x):
        return x + n if x else 0

    for a in range(n):
        for b in range(n):
            if high[up(a)][up(b)] != up(low[a][b]):
                bad.append(f"section fails at a={a} b={b}")
    return first(bad)


def threshold(low, high, a):
    """The threshold of the lift of row a, or -1 when no single one exists."""
    n = len(low)
    p = period(low[a % n])
    jumps = []
    for b in range(1, p + 1):
        lo = low[a % n][b % n] or n
        hi = high[a][b % (2 * n)] or 2 * n
        jumps.append(hi - lo)
    t = sum(1 for j in jumps if j == 0)
    return t if jumps == [0] * t + [n] * (p - t) else -1


def check_doubling(low, high):
    n = len(low)
    bad = []
    for a in range(2 * n):
        p = period(low[a % n])
        q = period(high[a])
        t = threshold(low, high, a)
        if q not in (p, 2 * p):
            bad.append(f"period jump at a={a}: {p} to {q}")
        if t < 0:
            bad.append(f"no threshold at a={a}")
        if (q == 2 * p) != (t == p):
            bad.append(f"doubling and threshold disagree at a={a}")
        if a >= n and q != p:
            bad.append(f"upper lift {a} changes the period")
        if (q == 2 * p) != (high[a][p % (2 * n)] == n):
            bad.append(f"value at the old period at a={a}")
    return first(bad)


def check_composition(table, comp):
    n = len(table)
    bad = []
    pad = bytes(256 - n)
    rows = [bytes(r) for r in table]
    maps = [r + pad for r in rows]
    crows = [bytes(r) for r in comp]
    cmaps = [r + pad for r in crows]
    for a in range(n):
        if comp[0][a] != a or comp[a][0] != a:
            bad.append(f"0 is not a unit at {a}")
        for b in range(n):
            c = comp[a][b]
            if rows[c] != rows[b].translate(maps[a]):
                bad.append(f"action of {a} o {b}")
            if c != comp[table[a][b]][a]:
                bad.append(f"exchange law at {a}, {b}")
            if crows[c] != crows[b].translate(cmaps[a]):
                bad.append(f"associativity at {a}, {b}")
            if crows[b].translate(maps[a]) != rows[a].translate(cmaps[table[a][b]]):
                bad.append(f"a*(b o c) at {a}, {b}")
            if c & a != a:
                bad.append(f"digits of {a} lost in {a} o {b}")
    return first(bad)


def check_idempotents(comp, claimed):
    """The idempotents are the claimed set."""
    found = {x for x in range(len(comp)) if comp[x][x] == x}
    return [] if found == set(claimed) else [f"idempotents {sorted(found)}"]


def action(table):
    """act[a][k] with a * (-2^k) = -2^act[a][k]; None where this fails."""
    n = len(table)
    m = level(table)
    out = []
    for a in range(n):
        line = []
        for k in range(m + 1):
            gap = n - table[a][code(m, k)]
            t = log2_exact(gap)
            line.append(t if t >= 0 else None)
        out.append(line)
    return out


def check_action(table, act):
    n = len(table)
    m = level(table)
    bad = []
    for a in range(n):
        line = act[a]
        if None in line:
            bad.append(f"row {a} leaves the codes")
            continue
        p = period(table[a])
        for k in range(m + 1):
            if n - table[a][code(m, k)] != 1 << line[k]:
                bad.append(f"action of {a} at {k}")
            if line[k] < k:
                bad.append(f"{a} moves {k} down")
            if (line[k] == m) != ((1 << k) % p == 0):
                bad.append(f"top of the action of {a} at {k}")
            if k < m and line[k] < m and line[k] >= line[k + 1]:
                bad.append(f"action of {a} not increasing at {k}")
        for b in range(1, n):
            k = (b & -b).bit_length() - 1
            c = table[a][b]
            got = (c & -c).bit_length() - 1 if c else m
            if got != line[k]:
                bad.append(f"valuation of {a}*{b}")
    return first(bad)


def check_code_rows(table, comp):
    n = len(table)
    m = level(table)
    bad = []
    for k in range(m + 1):
        e = code(m, k)
        for x in range(n):
            if comp[e][x] != (n - (1 << k) + x % (1 << k)) % n:
                bad.append(f"-2^{k} o {x}")
            if (comp[e][x] == e) != (x % (1 << k) == 0):
                bad.append(f"divisibility of {x} by 2^{k}")
            if k < m and (comp[e][x] == comp[code(m, k + 1)][x]) != bool(x >> k & 1):
                bad.append(f"digit {k} of {x}")
    return first(bad)


def supersets(a, n):
    return {x for x in range(n) if x & a == a}


def check_masks(table, comp, maximal):
    """`maximal` is the claimed set of maximal masks."""
    n = len(table)
    m = level(table)
    bad = []
    for a in range(n):
        full = set(comp[a]) == supersets(a, n)
        p = period(table[a])
        if full != (a in maximal):
            bad.append(f"maximality of {a}")
        if full != (p == 1 << (m - a.bit_count())):
            bad.append(f"maximality and period of {a}")
        q = period(table[n - 1 - a])
        if n % (p * q) != 0:
            bad.append(f"product of periods at {a}")
        if (p * q == n) != (a in maximal and n - 1 - a in maximal):
            bad.append(f"equality in the product law at {a}")
    splits = {log2_exact(period(table[a])) for a in maximal if n - 1 - a in maximal}
    if splits != set(range(m + 1)):
        bad.append(f"splits {sorted(splits)}")
    return first(bad)


# ---------------------------------------------------------------- formulas

class Model:
    """Direct evaluation of the first-order formulas on a finite table."""

    def __init__(self, table):
        self.n = len(table)
        self.all = range(self.n)
        self.rows = [tuple(r) for r in table]
        find = {r: a for a, r in enumerate(self.rows)}
        # IsComp(c, a, b): the c with c*x = a*(b*x) for all x, or None
        self.comp = [[find.get(tuple(self.rows[a][y] for y in self.rows[b]))
                      for b in self.all] for a in self.all]
        self.idem = [e for e in self.all if self.comp[e][e] == e]
        ident = tuple(self.all)
        self.num = [e for e in self.idem if self.rows[e] != ident]
        self.digits = {e: {x for x in self.all if self.digit(e, x)} for e in self.num}

    def same(self, e, x, y):
        if x is None or y is None:
            return False
        return self.comp[e][x] is not None and self.comp[e][x] == self.comp[e][y]

    def le(self, e, f):
        return self.comp[e][f] == e

    def lt(self, e, f):
        return e != f and self.le(e, f)

    def nexts(self, e, pool):
        return [f for f in pool if self.lt(e, f)
                and all(self.le(f, g) for g in pool if self.lt(e, g))]

    def digit(self, e, x):
        return all(self.same_value(e, f, x) for f in self.nexts(e, self.idem))

    def digit_num(self, e, x):
        return all(self.same_value(e, f, x) for f in self.nexts(e, self.num))

    def same_value(self, e, f, x):
        return self.comp[e][x] is not None and self.comp[e][x] == self.comp[f][x]

    def below(self, k):
        return [e for e in self.num if self.lt(e, k)]

    def max_mask(self, k, a):
        pos = self.below(k)
        for c in self.all:
            if all(c in self.digits[e] for e in pos if a in self.digits[e]):
                if not any(self.same(k, self.comp[a][u], c) for u in self.all):
                    return False
        return True

    def has_period(self, k, a, i):
        return all(self.same(k, self.comp[a][u], self.comp[a][v]) == self.same(i, u, v)
                   for u in self.all for v in self.all)

    def add_triples(self):
        out = set()
        for k in self.idem:
            pos = self.below(k)
            good = [a for a in self.all if self.max_mask(k, a)]
            pers = {a: {i for i in self.idem if self.has_period(k, a, i)} for a in good}
            for a in good:
                for b in good:
                    if all((a in self.digits[e]) != (b in self.digits[e]) for e in pos):
                        out |= {(i, j, k) for i in pers[a] for j in pers[b]}
        return out


def check_formulas(table, plus):
    """`plus(i, j)` is the claimed value of the addition formula on positions."""
    m = level(table)
    mod = Model(table)
    codes = [code(m, k) for k in range(m + 1)]
    bad = []
    if sorted(mod.idem) != sorted(codes):
        bad.append("idempotents by formula")
    if set(mod.num) != set(codes[:m]):
        bad.append("nonidentity idempotents by formula")
    for j in range(m + 1):
        for k in range(m + 1):
            if mod.le(codes[j], codes[k]) != (j <= k):
                bad.append(f"order formula at {j}, {k}")
    for k in range(m):
        if mod.nexts(codes[k], mod.idem) != [codes[k + 1]]:
            bad.append(f"successor formula at {k}")
        if mod.digits[codes[k]] != {x for x in range(1 << m) if x >> k & 1}:
            bad.append(f"digit formula at {k}")
    if m and not all(mod.digit_num(codes[m - 1], x) for x in range(1 << m)):
        bad.append("restricted digit formula at the top")
    want = {(codes[i], codes[j], codes[plus(i, j)])
            for i in range(m + 1) for j in range(m + 1) if plus(i, j) <= m}
    if mod.add_triples() != want:
        bad.append("addition formula")
    return first(bad)


# ---------------------------------------------------------------- rigidity

def satisfies_ld(table):
    span = range(len(table))
    for a in span:
        ra = table[a]
        for b in span:
            rb = table[b]
            rab = table[ra[b]]
            for c in span:
                if ra[rb[c]] != rab[ra[c]]:
                    return False
    return True


def survivors(table, columns):
    """Single entry changes that keep left distributivity."""
    n = len(table)
    work = [list(r) for r in table]
    out = []
    for a in range(n):
        for b in columns:
            old = work[a][b]
            for v in range(n):
                if v != old:
                    work[a][b] = v
                    if satisfies_ld(work):
                        out.append((a, b, v))
            work[a][b] = old
    return out


def check_rigidity(claims):
    bad = []
    for m, want in claims.items():
        table = residue_table(m)
        got = survivors(table, range(1 << m))
        if got != want:
            bad.append(f"survivors at m={m}: {got}")
    return first(bad)


def check_orders(limit, claimed):
    """Orders for which the forced table is left distributive."""
    got = []
    for order in range(1, limit + 1):
        rows = forced_rows(order)
        table = [[rows[a or order][b or order] % order for b in range(order)]
                 for a in range(order)]
        if satisfies_ld(table):
            got.append(order)
    return [] if got == claimed else [f"orders {got}"]


def check_failures(limit):
    bad = []
    for m in range(1, limit + 1):
        n = 1 << m
        cyc = [[(a + b) % n for b in range(n)] for a in range(n)]
        flat = [[(a + 1) % n for _ in range(n)] for a in range(n)]
        for name, tab, x in (("addition", cyc, 1), ("flat", flat, 0)):
            if any(tab[a][1] != (a + 1) % n for a in range(n)):
                bad.append(f"{name} has the wrong column of 1 at m={m}")
            if tab[x][tab[x][x]] == tab[tab[x][x]][tab[x][x]]:
                bad.append(f"{name} does not fail at m={m}")
    return first(bad)


def check_automorphisms(table):
    """Endomorphisms are determined by the image of 1; only one is bijective."""
    n = len(table)
    found = []
    for g in range(n):
        image = [0] * n
        cur = g
        image[1 % n] = g
        for x in range(2, n + 1):
            cur = table[cur][g]
            image[x % n] = cur
        if len(set(image)) == n and all(
                image[table[a][b]] == table[image[a]][image[b]]
                for a in range(n) for b in range(n)):
            found.append(g)
    return [] if found == [1 % n] else [f"automorphisms {found}"]


# ---------------------------------------------------------------- claims

FIRST_PERIODS = [1, 1, 2, 4, 4, 8, 8, 8, 8, 16]
MAXIMAL_COUNTS = [1, 2, 4, 8, 14, 24, 38, 58, 84]


def check_first_periods(tables, claimed):
    got = [period(t[1 % len(t)]) for t in tables]
    return [] if got == claimed else [f"first periods {got}"]


def maximal_set(table, comp):
    n = len(table)
    return {a for a in range(n) if len(set(comp[a])) == 1 << (level(table) - a.bit_count())}


def check_maximal_counts(sets, claimed):
    got = [len(s) for s in sets]
    return [] if got == claimed else [f"maximal counts {got}"]


def check_lean_rows(text, tables):
    """The first rows and periods stated in the Lean source match."""
    bad = []
    rows = re.findall(r"laverMul (\d+) 1 \(j \+ 1\)\) =\s*\[([0-9, ]+)\]", text)
    if len(rows) != 7:
        bad.append(f"{len(rows)} first rows found in the Lean source")
    for lvl, body in rows:
        t = tables[int(lvl)]
        got = [int(x) for x in body.split(",")]
        p = period(t[1])
        if got != t[1][1:p] + [0]:
            bad.append(f"Lean first row at m={lvl}")
    pers = re.findall(r"theorem per_one_\w+ : per (\d+) 1 = (\d+)", text)
    if len(pers) != 10:
        bad.append(f"{len(pers)} first periods found in the Lean source")
    for lvl, val in pers:
        t = tables[int(lvl)]
        if period(t[1 % len(t)]) != int(val):
            bad.append(f"Lean first period at m={lvl}")
    return first(bad)


# ---------------------------------------------------------------- mutations

def with_entry(table, a, b, v):
    out = [list(r) for r in table]
    if out[a][b] == v:
        raise ValueError("mutation changes nothing")
    out[a][b] = v
    return out


def swap_rows(table, a, b):
    out = [list(r) for r in table]
    out[a], out[b] = out[b], out[a]
    return out


def bump(values, i, d):
    out = list(values)
    out[i] += d
    return out


def mutations(tables, comps, acts, maxi, lean_text):
    """Pairs (name, failure list of the check that must reject it)."""
    t2, t3, t4, t5 = tables[2], tables[3], tables[4], tables[5]
    c3, c4 = comps[3], comps[4]
    yield "A2 entry (1,2)", check_laws(with_entry(t2, 1, 2, 3))
    yield "A2 entry (3,3)", check_laws(with_entry(t2, 3, 3, 1))
    yield "A3 entry (1,2)", check_laws(with_entry(t3, 1, 2, 5))
    yield "A3 entry (4,6)", check_laws(with_entry(t3, 4, 6, 7))
    yield "A5 entry (17,9)", check_laws(with_entry(t5, 17, 9, 19))
    yield "A8 last entry", check_laws(with_entry(tables[8], 255, 255, 1))
    yield "A8 entry (1,4)", check_laws(with_entry(tables[8], 1, 4, 112))
    yield "A3 rows 1 and 2 exchanged", check_laws(swap_rows(t3, 1, 2))
    yield "column of 1 in A4", check_laws(with_entry(t4, 5, 1, 7))
    yield "0 not a left identity", check_units(with_entry(t3, 0, 5, 6))
    yield "0 not absorbing", check_units(with_entry(t3, 2, 0, 4))
    yield "row of A4 not increasing", check_periods(with_entry(t4, 1, 2, 15))
    yield "extra zero in A4", check_periods(with_entry(t4, 0, 8, 0))
    yield "reduction A4 to A3", check_reduction(t3, with_entry(t4, 1, 2, 13))
    yield "section A3 to A4", check_reduction(t3, with_entry(t4, 9, 9, 2))
    yield "threshold in A4", check_doubling(t3, with_entry(t4, 1, 3, 6))
    yield "doubling in A4", check_doubling(t3, with_entry(t4, 1, 4, 8))
    yield "composition entry", check_composition(t3, with_entry(c3, 1, 1, 7))
    yield "composition taken as *", check_composition(t3, t3)
    yield "composition taken as +", check_composition(
        t3, [[(a + b) % 8 for b in range(8)] for a in range(8)])
    yield "idempotents 2^k", check_idempotents(c4, [0, 1, 2, 4, 8])
    yield "idempotent missing", check_idempotents(c4, [0, 8, 12, 14])
    yield "action of 1 shifted", check_action(t4, [
        bump(line, 1, 1) if a == 1 else line for a, line in enumerate(acts[4])])
    yield "action read as identity", check_action(t4, [[0, 1, 2, 3, 4]] * 16)
    yield "row of a code", check_code_rows(t4, with_entry(c4, 12, 5, 14))
    yield "maximal mask added", check_masks(t4, c4, maxi[4] | {1})
    yield "maximal mask removed", check_masks(t4, c4, maxi[4] - {0})
    yield "all masks maximal", check_masks(t4, c4, set(range(16)))
    yield "addition formula off by one", check_formulas(t3, lambda i, j: i + j + 1)
    yield "addition formula as maximum", check_formulas(t3, max)
    yield "formulas on a corrupted table", check_formulas(
        with_entry(t2, 1, 1, 3), lambda i, j: i + j)
    yield "no survivor in A1", check_rigidity({1: []})
    yield "survivor in A2", check_rigidity({2: [(1, 1, 3)]})
    yield "order 12 allowed", check_orders(20, [1, 2, 4, 8, 12, 16])
    yield "order 16 denied", check_orders(20, [1, 2, 4, 8])
    yield "first period doubles at 4", check_first_periods(tables, bump(FIRST_PERIODS, 4, 4))
    yield "first period 16 at 8", check_first_periods(tables, bump(FIRST_PERIODS, 8, 8))
    yield "first period 8 at 9", check_first_periods(tables, bump(FIRST_PERIODS, 9, -8))
    yield "maximal count at 4", check_maximal_counts(maxi, bump(MAXIMAL_COUNTS, 4, 2))
    yield "Lean row altered", check_lean_rows(lean_text.replace("48, 50", "16, 18"), tables)
    yield "Lean period altered", check_lean_rows(
        lean_text.replace("per 9 1 = 16", "per 9 1 = 32"), tables)


# ---------------------------------------------------------------- driver

def main():
    here = Path(__file__).resolve().parent
    lean_text = here.joinpath("LaverTablesTower", "FirstRow.lean").read_text(encoding="utf-8")
    tables = [residue_table(m) for m in range(TOP + 1)]
    comps = [comp_table(tables[m]) for m in range(FULL + 1)]
    acts = [action(tables[m]) for m in range(FULL + 1)]
    maxi = [maximal_set(tables[m], comps[m]) for m in range(FULL + 1)]
    full = range(FULL + 1)

    def each(check, span):
        return [f"m={m}: {msg}" for m in span for msg in check(m)]

    results = [
        ("laws of A_m on all triples, m <= 8", each(lambda m: check_laws(tables[m]), full)),
        ("mask recursion gives the same tables, m <= 9",
         each(lambda m: [] if mask_table(m) == tables[m] else ["tables differ"], range(TOP + 1))),
        ("identity and absorbing element, m <= 9",
         each(lambda m: check_units(tables[m]), range(TOP + 1))),
        ("period structure, m <= 9", each(lambda m: check_periods(tables[m]), range(TOP + 1))),
        ("reduction and section, A_9 down to A_0",
         each(lambda m: check_reduction(tables[m], tables[m + 1]), range(TOP))),
        ("doubling dichotomy and thresholds, up to A_9",
         each(lambda m: check_doubling(tables[m], tables[m + 1]), range(TOP))),
        ("first periods, m <= 9", check_first_periods(tables, FIRST_PERIODS)),
        ("composition laws, m <= 8", each(lambda m: check_composition(tables[m], comps[m]), full)),
        ("idempotents are 2^m - 2^k, m <= 8",
         each(lambda m: check_idempotents(comps[m], [code(m, k) for k in range(m + 1)]), full)),
        ("action on codes and valuations, m <= 8",
         each(lambda m: check_action(tables[m], acts[m]), full)),
        ("rows of codes, divisibility, digits, m <= 8",
         each(lambda m: check_code_rows(tables[m], comps[m]), full)),
        ("maximal masks, product law, splits, m <= 8",
         each(lambda m: check_masks(tables[m], comps[m], maxi[m]), full)),
        ("number of maximal masks, m <= 8", check_maximal_counts(maxi, MAXIMAL_COUNTS)),
        ("first-order formulas by direct evaluation, m <= 4",
         each(lambda m: check_formulas(tables[m], lambda i, j: i + j), range(5))),
        ("single entry changes of A_1 to A_4",
         check_rigidity({1: [(0, 1, 0), (1, 1, 1)], 2: [], 3: [], 4: []})),
        ("orders 1 to 64 of cyclic left-distributive tables",
         check_orders(64, [1, 2, 4, 8, 16, 32, 64])),
        ("explicit failing triples, m <= 8", check_failures(FULL)),
        ("trivial automorphism group, m <= 6",
         each(lambda m: check_automorphisms(tables[m]), range(7))),
        ("first rows stated in Lean", check_lean_rows(lean_text, tables)),
    ]
    failures = 0
    for name, msgs in results:
        print(f"{'PASS' if not msgs else 'FAIL'}  {name}")
        for msg in msgs:
            print(f"      {msg}")
        failures += bool(msgs)

    total = 0
    missed = 0
    for name, msgs in mutations(tables, comps, acts, maxi, lean_text):
        total += 1
        missed += not msgs
        print(f"{'REJECTED' if msgs else 'MISSED'}  {name}: {msgs[0] if msgs else 'accepted'}")
    if total < 25:
        failures += 1
    print(f"first periods: {FIRST_PERIODS}")
    print(f"maximal masks: {MAXIMAL_COUNTS}")
    print(f"checks: {len(results)}, failed: {failures}")
    print(f"mutations: {total}, rejected: {total - missed}, missed: {missed}")
    return 1 if failures or missed else 0


if __name__ == "__main__":
    sys.exit(main())
