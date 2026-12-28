#!/usr/bin/env python3
"""Finite-model checks for the Lean library, written from the definitions.

No code is shared with the Lean sources. A verdict is never computed from the
axes: a scheme exists exactly when the largest sound acceptance set covers
every record where the claim can hold, and that set is computed directly.
Every check is an explicit comparison that exits nonzero on failure.
"""
import sys
from itertools import combinations, product

DONE = []


def check(name, ok, detail=""):
    if not ok:
        print("FAIL " + name)
        sys.exit(1)
    DONE.append(name)
    print("ok   " + name + (": " + detail if detail else ""))


def reflexive_relations(points):
    points = list(points)
    diag = {(p, p) for p in points}
    pairs = [(p, q) for p in points for q in points if p != q]
    for bits in range(1 << len(pairs)):
        yield diag | {pairs[i] for i in range(len(pairs)) if bits >> i & 1}


def star(rel, points):
    reach = {p: {p} for p in points}
    changed = True
    while changed:
        changed = False
        for a, b in rel:
            for p in points:
                if a in reach[p] and b not in reach[p]:
                    reach[p].add(b)
                    changed = True
    return reach


# Claims are sets of states (record, context).

def scheme_exists(claim, records, contexts, step, kappa, orbit):
    """A commitment may be accepted on some certificate only if every step out
    of every record behind it lands in the claim. `orbit` closes the accepted
    commitments under the symmetry that the verifier cannot see."""
    def safe(k):
        return all(q in claim for (p, q) in step if kappa[p[0]] == k)
    accepted = {k for k in set(kappa.values()) if all(safe(j) for j in orbit(k))}
    return all(kappa[w] in accepted for (w, _) in claim)


def determined(claim, records, contexts):
    return all(len({(w, x) in claim for x in contexts}) <= 1 for w in records)


def persists(claim, step):
    return all(q in claim for (p, q) in step if p in claim)


def identity_orbit(k):
    return (k,)


# ---------------------------------------------------------------- closure gap

def closure_gap():
    flip = {0: 1, 1: 0}
    growth = {(0, 0), (1, 1), (0, 1)}
    claim = {1}
    # equality of commitments is invariant under the paired involution
    ok_eq = all((flip[a] == flip[b]) == (a == b) for a in (0, 1) for b in (0, 1))
    ok_m = all(b in claim for a, b in growth if a in claim)
    # Encodings are (involution, flag). A pair with a flagged left factor gets
    # the identity involution, and every pair is flagged.
    def pair(a, b, left, right):
        if a[1]:
            return {(x, y): (x, y) for x in left for y in right}, True
        return {(x, y): (a[0][x], b[0][y]) for x in left for y in right}, True
    unit = ({0: 0}, False)
    given = pair((flip, False), unit, (0, 1), (0,))
    checker = pair(given, unit, list(given[0]), (0,))[0]
    ok_c = all((checker[p][0][0] in claim) == (p[0][0] in claim) for p in checker)
    found = 0
    searched = 0
    for size in (1, 2, 3):
        certs = range(size)
        for sigma in product(certs, repeat=size):
            if any(sigma[sigma[c]] != c for c in certs):
                continue
            cells = [(k, c) for k in (0, 1) for c in certs]
            for bits in range(1 << len(cells)):
                accept = {cells[i] for i in range(len(cells)) if bits >> i & 1}
                searched += 1
                if any(((flip[k], sigma[c]) in accept) != ((k, c) in accept) for k, c in cells):
                    continue
                complete = all(any((w, c) in accept for c in certs) for w in claim)
                sound = all(v in claim for (w, c) in accept for (a, v) in growth if a == w)
                found += complete and sound
    check("closure gap", ok_eq and ok_m and ok_c and found == 0,
          "%d candidate verifiers, none complete and sound" % searched)


# -------------------------------------------------------------------- the cube

RECORDS = range(4)
CONTEXTS = (0, 1)
STATES = [(r, x) for r in RECORDS for x in CONTEXTS]
SWAP = {0: 0, 1: 1, 2: 3, 3: 2}
MOVE = ((1, 1), (0, 0))
KEEP = ((3, 0), (0, 0))


def cube_verdict(claim, hidden, bounded, keep, move):
    step = {(p, p) for p in STATES}
    if keep:
        step.add(KEEP)
    if move:
        step.add(MOVE)
    if hidden:
        orbit = (lambda k: (k, SWAP[k])) if bounded else identity_orbit
        return scheme_exists(claim, RECORDS, CONTEXTS, step, {r: r for r in RECORDS}, orbit)
    # the context is part of the record
    lifted = {((p, 0), (q, 0)) for p, q in step}
    orbit = (lambda k: (k, (SWAP[k[0]], k[1]))) if bounded else identity_orbit
    return scheme_exists({(p, 0) for p in claim}, STATES, (0,), lifted,
                         {p: p for p in STATES}, orbit)


def cube_profile(claim):
    return (determined(claim, RECORDS, CONTEXTS),
            all(((SWAP[r], x) in claim) == ((r, x) in claim) for r, x in STATES),
            not (KEEP[0] in claim and KEEP[1] not in claim),
            not (MOVE[0] in claim and MOVE[1] not in claim))


def cube():
    settings = list(product((False, True), repeat=4))
    rows = {}
    mismatches = 0
    for bits in range(256):
        claim = {STATES[i] for i in range(8) if bits >> i & 1}
        profile = cube_profile(claim)
        fails = frozenset(s for s in settings if not cube_verdict(claim, *s))
        expected = frozenset(s for s in settings
                             if any(on and not good for on, good in zip(s, profile)))
        mismatches += fails != expected
        rows.setdefault(profile, fails)
    check("sixteen settings, all 256 claims", mismatches == 0,
          "4096 verdicts equal the conjunction of the conditions in force")
    check("sixteen profiles on four records and two contexts", len(rows) == 16)

    single = [tuple(i == j for j in range(4)) for i in range(4)]
    lone = [tuple(i != j for j in range(4)) for i in range(4)]
    fooling = all((single[j] in rows[lone[i]]) == (i == j) for i in range(4) for j in range(4))
    covered = all((s in rows[p]) == any((not p[i]) and s[i] for i in range(4))
                  for p in rows for s in settings)
    check("sixteen settings have rank four", fooling and covered,
          "four rectangles cover, a fooling set of four")

    tied = list(product((False, True), repeat=3))
    small = {p: frozenset(s for s in tied if (s[0], s[1], s[2], s[2]) in rows[p]) for p in rows}
    three = (tuple(i != j for j in range(3)) for i in range(3))
    merged = {}
    for p in rows:
        merged.setdefault((p[0], p[1], p[2] and p[3]), set()).add(small[p])
    check("one growth switch gives eight profiles", len(merged) == 8
          and all(len(v) == 1 for v in merged.values()))
    flat = [next(iter(v)) for v in merged.values()]
    check("eight settings have rank three", not two_cover(flat) and three_cover(flat, tied, merged)
          and all(t in merged for t in three))


def closure_under_meet(rows):
    seen = set(rows)
    todo = list(seen)
    while todo:
        a = todo.pop()
        for b in list(seen):
            c = a & b
            if c not in seen:
                seen.add(c)
                todo.append(c)
    return seen


def two_cover(rows):
    """The column side of a rectangle may be enlarged to the meet of the rows
    that use it, so meets of rows are the only candidates."""
    cand = list(closure_under_meet(rows)) + [frozenset()]
    empty = frozenset()
    for u in cand:
        for v in cand:
            if all((u if u <= r else empty) | (v if v <= r else empty) == r for r in rows):
                return True
    return False


def three_cover(rows, settings, merged):
    return all((s in next(iter(v))) == any((not p[i]) and s[i] for i in range(3))
               for p, v in merged.items() for s in settings)


def rank_three_condition():
    settings = list(product((0, 1), repeat=3))
    owed = list(product((0, 1), repeat=3))
    row = {a: frozenset(s for s in settings if any(x and y for x, y in zip(a, s))) for a in owed}
    exceptions = three = without_single = 0
    for bits in range(256):
        fam = [owed[i] for i in range(8) if bits >> i & 1]
        clash = any(a[0] and b[1] and c[2] and not (a[1] and b[0])
                    and not (a[2] and c[0]) and not (b[2] and c[1])
                    for a in fam for b in fam for c in fam)
        needs_three = not two_cover([row[a] for a in fam])
        exceptions += clash != needs_three
        three += needs_three
        without_single += needs_three and not {(1, 0, 0), (0, 1, 0), (0, 0, 1)} <= set(fam)
    check("exact condition for rank three", exceptions == 0,
          "256 families, %d of rank three, %d of them lack a single failure"
          % (three, without_single))
    check("rank three without the first two singles",
          not two_cover([row[a] for a in [(1, 1, 0), (0, 1, 1), (1, 0, 1)]]))


def four_records_needed():
    # With three records and a nontrivial involution there are two orbits, A
    # and B. A determined invariant claim that breaks is A or B, and only
    # steps between the orbits matter.
    cross = [("A", "B"), ("B", "A")]
    subsets = [set(c) for n in range(3) for c in combinations(cross, n)]
    best = 0
    for keep in subsets:
        for move in subsets:
            seen = set()
            for claim in ({"A", "B"}, set(), {"A"}, {"B"}):
                seen.add((all(b in claim for a, b in keep if a in claim),
                          all(b in claim for a, b in move if a in claim)))
            best = max(best, len(seen))
    check("three records do not carry sixteen profiles", best == 3,
          "at most 3 of the 4 growth profiles among determined invariant claims")


# ------------------------------------------------------------- coupled growth

def coupled():
    recs, ctxs = (0, 1), (0, 1)
    states = [(r, x) for r in recs for x in ctxs]
    claims = [{states[i] for i in range(4) if b >> i & 1} for b in range(16)]
    ident = {r: r for r in recs}
    bad_char = bad_push = bad_frozen = obstructed = systems = 0
    bad_cohesion = 0
    for step in reflexive_relations(states):
        systems += 1
        pushed = {(p[0], q[0]) for p, q in step}
        frozen = {(p, q) for p, q in step if p[1] == q[1]}
        pushed_lift = {((a, x), (b, x)) for a, b in pushed for x in ctxs}
        chain = star({(p[0], q[0]) for p, q in frozen}, recs)
        suffices = True
        for claim in claims:
            det = determined(claim, recs, ctxs)
            full = persists(claim, step)
            verdict = scheme_exists(claim, recs, ctxs, step, ident, identity_orbit)
            bad_char += verdict != (det and full)
            # frozen-context soundness along the pushed growth, contexts unlinked
            along = {((a, x), (b, y)) for a, b in pushed for x in ctxs for y in ctxs}
            bad_push += verdict != scheme_exists(claim, recs, ctxs, along, ident, identity_orbit)
            bad_push += det and (full != persists(claim, pushed_lift))
            if det and persists(claim, frozen) and not full:
                suffices = False
        obstructed += not suffices
        bad_frozen += suffices != all(b in chain[a] for a, b in pushed)
        reach = star(pushed, recs)
        for kappa in ({0: 0, 1: 0}, {0: 0, 1: 1}):
            every = all(scheme_exists(c, recs, ctxs, step, kappa, identity_orbit)
                        for c in claims if determined(c, recs, ctxs) and persists(c, step))
            cohesive = all(b in reach[a] for a in recs for b in recs if kappa[a] == kappa[b])
            bad_cohesion += every != cohesive
    check("coupled characterization, all systems on two records and two contexts",
          bad_char == 0 and systems == 4096, "4096 growths, 16 claims each")
    check("coupled verdict is the verdict along the pushed growth", bad_push == 0)
    check("frozen monotonicity suffices exactly under the chain condition", bad_frozen == 0,
          "%d of 4096 growths are obstructed" % obstructed)
    check("cohesion along the pushed growth is exact", bad_cohesion == 0)

    jump = {(p, p) for p in states} | {((0, 0), (1, 1))}
    unmoved = {(0, 0), (0, 1)}
    frozen = {(p, q) for p, q in jump if p[1] == q[1]}
    top = set(states)
    check("coupled obstruction",
          determined(unmoved, recs, ctxs) and persists(unmoved, frozen)
          and scheme_exists(unmoved, recs, ctxs, frozen, ident, identity_orbit)
          and not any(scheme_exists(unmoved, recs, ctxs, jump, k, identity_orbit)
                      for k in ({0: 0, 1: 0}, {0: 0, 1: 1})))
    check("same frozen profile, different coupled verdict",
          determined(top, recs, ctxs) and persists(top, frozen)
          and scheme_exists(top, recs, ctxs, jump, ident, identity_orbit))

    smaller = 0
    for nr, nx in ((1, 1), (1, 2), (1, 3), (2, 1), (3, 1)):
        pts = [(r, x) for r in range(nr) for x in range(nx)]
        for step in reflexive_relations(pts):
            keep = {(p, q) for p, q in step if p[1] == q[1]}
            for b in range(1 << len(pts)):
                claim = {pts[i] for i in range(len(pts)) if b >> i & 1}
                smaller += (determined(claim, range(nr), range(nx)) and persists(claim, keep)
                            and not persists(claim, step))
    check("no obstruction with one record or one context", smaller == 0)

    def lift(step):
        pushed = {(p[0], q[0]) for p, q in step} | {(r, r) for r in recs}
        return {((a, x), (b, x)) for a, b in pushed for x in ctxs}
    diag = {(p, p) for p in states}
    s1, c1 = diag | {((0, 0), (1, 0))}, set(states) - {(1, 1)}
    s2, c2 = diag | {((0, 1), (1, 0))}, {(0, 1), (1, 1)}
    check("coupled and pushed monotonicity separate when the claim is undetermined",
          persists(c1, s1) and not persists(c1, lift(s1))
          and not persists(c2, s2) and persists(c2, lift(s2))
          and not determined(c1, recs, ctxs) and not determined(c2, recs, ctxs))


# --------------------------------------------------------------------- budgets

def budgets():
    recs = (0, 1)
    step = {(0, 0), (1, 1), (0, 1)}
    cost, beta = {0: 1, 1: 2}, {0: 2, 1: 1}
    full = {w for w in recs if any(t == 1 for t in cost)}
    cut = {w for w in recs if any(t == 1 and cost[t] <= beta[w] for t in cost)}
    check("budget drop", full == {0, 1} and cut == {0}
          and all(b in full for a, b in step if a in full)
          and not all(b in cut for a, b in step if a in cut))
    # in-budget verification at the identity commitment, every budget
    bad = 0
    for rel in reflexive_relations(range(3)):
        for claim_bits in range(8):
            claim = {w for w in range(3) if claim_bits >> w & 1}
            mono = all(b in claim for a, b in rel if a in claim)
            for b in product(range(3), repeat=3):
                for costs in ((1,), (1, 2), (2,)):
                    fed = {w for w in range(3) if any(c <= b[w] for c in costs)}
                    certifiable = claim <= fed
                    safe = {w for w in range(3) if all(v in claim for a, v in rel if a == w)}
                    verifiable = claim <= (safe & fed)
                    bad += verifiable != (certifiable and mono)
    check("bounded verification is bounded certifiability with monotonicity", bad == 0,
          "64 growths, 8 claims, 27 budgets, 3 cost tables")
    bad = 0
    falls = 0
    tables = [frozenset(c) for n in range(7)
              for c in combinations([(w, t) for w in range(3) for t in range(2)], n)]
    for rel in reflexive_relations(range(3)):
        persistent = [x for x in tables
                      if all((v, t) in x for (w, t) in x for a, v in rel if a == w)]
        for b in product(range(3), repeat=3):
            for costs in product(range(3), repeat=2):
                kept = all(costs[t] <= b[v] for w, v in rel for t in range(2) if costs[t] <= b[w])
                mono = True
                for x in persistent:
                    held = {w for (w, t) in x if costs[t] <= b[w]}
                    if not all(v in held for a, v in rel if a in held):
                        mono = False
                        break
                bad += mono != kept
                falls += not kept
    check("cut claims stay monotone exactly when no affordable size is lost", bad == 0,
          "15552 cases, %d of them fail both sides" % falls)
    starving = {0: 1, 1: 0}
    check("a starved record removes certifiability",
          not any(all(any(c <= starving[w] and (w, i) in chk for i, c in enumerate(costs))
                      for w in recs)
                  for costs in product((1, 2, 3), repeat=2)
                  for n in range(5)
                  for chk in combinations([(w, i) for w in recs for i in (0, 1)], n)))
    check("polynomial budgets absorb the opening cost",
          all(s + (s + k) ** k + c <= (s + k + c + 2) ** (k + c + 2)
              for s in range(12) for k in range(8) for c in range(8)))


# ------------------------------------------------------------------- reflectors

def small(code, record, cert):
    """The three-shape verifier: codes are 'q', 't' or ('f', code, j)."""
    if cert == 0:
        return False
    if code == "t":
        return True
    if code == "q":
        return record[1] == cert - 1 and not small(record[0], (record[0], 0), cert - 1)
    return record[0] == code[1] and code[2] <= record[1]


def reflectors():
    codes = ["q", "t"]
    codes += [("f", a, j) for a in ("q", "t") for j in range(3)]
    codes += [("f", a, j) for a in codes[2:5] for j in range(2)]
    horizon = 8
    recs = [(e, k) for e in codes for k in range(horizon)]

    def quiet(p):
        return not small(p[0], (p[0], 0), p[1])

    def coded(e, p, limit):
        return any(small(e, p, t) for t in range(limit + 1))
    check("the diagonal claim has certificates within the counter plus one",
          all(coded("q", p, p[1] + 1) == quiet(p) for p in recs))
    check("its past closure is certified within the same budget",
          all(any(quiet((p[0], j)) for j in range(p[1] + 1)) and coded("t", p, p[1] + 1)
              for p in recs))
    future = {p: all(quiet((p[0], k)) for k in range(p[1], horizon + 4)) for p in recs}
    check("no listed code certifies its future closure",
          all(future[(e, 0)] != coded(e, (e, 0), horizon + 3) for e in codes),
          "%d codes, each refuted at its own record" % len(codes))
    refuted = 0
    for bits in range(1 << 12):
        def accepts(e, own, t):
            return bool(bits >> (6 * e + 3 * own + t) & 1)
        for e in (0, 1):
            closed = all(not accepts(e, e, t) for t in range(3))
            certified = any(accepts(e, e, t) for t in range(3))
            refuted += closed != certified
    check("the diagonal over every table of two checkers and three certificates",
          refuted == 2 * 4096)

    bad = asym = 0
    for n in (1, 2, 3):
        claims = [frozenset(c) for m in range(n + 1) for c in combinations(range(n), m)]
        for b in product(range(3), repeat=n):
            for costs in ((1,), (2,), (1, 2)):
                fed = frozenset(w for w in range(n) if any(c <= b[w] for c in costs))
                cls = [c for c in claims if c <= fed]
                for p in claims:
                    above = [q for q in cls if p <= q]
                    below = [q for q in cls if q <= p]
                    least = any(all(q <= r for r in above) for q in above)
                    greatest = any(all(r <= q for r in below) for q in below)
                    bad += least != (p in cls)
                    bad += greatest != ((p & fed) in cls)
                    asym += greatest and not least
    check("best bounded approximations exist exactly where stated", bad == 0,
          "%d cases have one below and none above" % asym)


# ------------------------------------------------------------------ divergence

def divergence():
    def cons(rel, a, b):
        return (a, b) in rel or (b, a) in rel

    def stable(rel):
        return all(cons(rel, a, b) or not cons(rel, c, d) for a, c in rel for b, d in rel)

    def down(rel):
        return all(cons(rel, a, b) for a, c in rel for b, d in rel if c == d)

    def transitive(rel):
        return all((a, d) in rel for a, b in rel for c, d in rel if b == c)
    split = total = trans = 0
    bad = 0
    for rel in reflexive_relations(range(4)):
        total += 1
        s, d = stable(rel), down(rel)
        bad += s and not d
        if transitive(rel):
            trans += 1
            bad += s != d
        else:
            split += d and not s
    check("fork stability and down-linearity on four states", bad == 0 and total == 4096,
          "%d transitive growths agree, %d others split" % (trans, split))
    path = {(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)}
    check("a short path is down-linear and not fork stable", down(path) and not stable(path))
    count = 0
    good = True
    for parent in product(range(5), repeat=5):
        rel = set()
        for c in range(5):
            a = c
            for _ in range(6):
                rel.add((a, c))
                a = parent[a]
        good = good and down(rel) and transitive(rel)
        count += 1
    check("every parent function on five states is down-linear", good, "%d functions" % count)
    diamond = {(a, b) for a in range(4) for b in range(4) if a == b or a == 0 or b == 3}
    check("the diamond is transitive and merges a divergence",
          transitive(diamond) and not cons(diamond, 1, 2) and not stable(diamond))


def main():
    closure_gap()
    cube()
    rank_three_condition()
    four_records_needed()
    coupled()
    budgets()
    reflectors()
    divergence()
    print("all %d checks passed" % len(DONE))


if __name__ == "__main__":
    main()
