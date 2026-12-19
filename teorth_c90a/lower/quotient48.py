"""Exact quotient verification for the Zhao-Bi minimum-48 table."""

import gzip
import sys
from collections import defaultdict
from functools import cache
from math import isqrt, prod
from pathlib import Path


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def parse(path):
    with path.open() as f:
        root = int(next(f))
        nodes = []
        for i, row in enumerate(f):
            p, arrow, *edges = map(int, row.split())
            check(len(edges) % 2 == 0 and bool(edges) == (i >= 2), "malformed node")
            check(
                (p == 0 and not arrow) or (prime(p) and p < 491 and arrow in (0, 1)),
                "bad axis",
            )
            e = dict(zip(edges[::2], edges[1::2]))
            check(
                len(e) * 2 == len(edges)
                and all(
                    0 < c < i and d >= 0 and (not p or d < p - arrow)
                    for d, c in e.items()
                ),
                "bad edges",
            )
            nodes.append((p, arrow, e))
        check(root == len(nodes) - 1 and nodes[root][:2] == (0, 0), "bad root")
    check(nodes[:2] == [(0, 0, {}), (0, 0, {})], "terminal nodes")
    return nodes


def axes(nodes):
    support = []
    low = [None, 1]
    ways = [0, 1]
    for i, (p, arrow, e) in enumerate(nodes):
        s = set().union(*(support[c] for c in e.values()))
        if p:
            check(not arrow or p not in s, "axis used after arrow")
            s.add(p)
        support.append(s)
        if i >= 2:
            low.append((p or 1) * min(low[c] for c in e.values()))
            ways.append(sum(ways[c] for c in e.values()))
    return support, low, ways


def distinct(nodes, support, path):
    buckets = defaultdict(list)

    def add(i, depths):
        if i == 1:
            k = tuple(sorted(depths))
            box = tuple(depths[p] for p in k)
            for other in buckets[k]:
                check(
                    any(
                        (a > 0 and a < abs(b)) or (b > 0 and b < abs(a))
                        for a, b in zip(box, other)
                    ),
                    "overlapping exponent boxes",
                )
            buckets[k].append(box)
        else:
            p, arrow, e = nodes[i]
            if p:
                depths = depths.copy()
                depths[p] = (depths.get(p, 0) + 1) * (-1 if arrow else 1)
            for c in e.values():
                add(c, depths)

    orders = iter(path.read_text().splitlines())
    prev = 83
    for r in nodes[-1][2].values():
        if max(support[r]) <= 83:
            add(r, {})
            continue
        top = nodes[r][0]
        check(top == max(support[r]) and top > prev, "outer labels")
        prev = top
        rows = {r}
        for p in map(int, next(orders).split()):
            following = set()
            while rows:
                ordinary, tails, fixed = [], [], []
                for i in rows:
                    a, b, e = nodes[i]
                    if a != p:
                        check(p not in support[i], "hidden prime")
                        fixed.append(i)
                    else:
                        (tails if b else ordinary).extend(e.values())
                check(not (ordinary and tails), "mixed step")
                check(
                    len(fixed) == len(set(fixed)) and len(tails) == len(set(tails)),
                    "outer duplicate",
                )
                following.update(fixed)
                following.update(tails)
                rows = ordinary
            rows = following
        check(rows == {1}, "incomplete order")
    check(not list(orders), "extra order")
    print("small families, radicals", sum(map(len, buckets.values())), len(buckets))


def contexts(nodes, support, labels=None):
    # A cursor consists of the ordinary digits read so far on each live prime.
    axes = defaultdict(set)
    graph = [(0, {}), (0, {})]

    @cache
    def compile_node(i, where):
        if i == 1:
            return 1
        p, a, e = nodes[i]
        w = dict(where).get(p, ())
        key = (p, w, a) if p else 0
        if p:
            axes[p].add((w, a))
        choices = {}
        for d, c in e.items():
            nex = tuple((r, u) for r, u in where if r != p and r in support[c])
            if p in support[c]:
                nex += ((p, w + (d,)),)
            choices[d] = compile_node(c, nex)
        if labels is not None:
            labels[len(graph)] = (i, where)
        graph.append((key, choices))
        return len(graph) - 1

    compile_node(len(nodes) - 1, ())
    return axes, graph


def finite(nodes, axes, q):
    check(prime(q) and q > max(axes), "invalid completion prime")
    counts = [0, 1]
    starts = {}
    maxdep = {}
    extras = 0
    for p, tests in sorted(axes.items()):
        words = sorted((w for w, a in tests if a), key=lambda w: (len(w), w))
        n = len(words) * q
        starts[p] = n
        high = max([len(w) + 1 for w, a in tests if not a] + [0])
        stop = 0
        for j, w in enumerate(words):
            fst = len(w) + q * j + 1
            stop_next = fst + q - 1
            check(
                fst > stop and stop_next <= len(w) + n and p * q >= 49,
                "invalid closure",
            )
            stop = stop_next
            high = max(high, len(w) + n)
        maxdep[p] = high
        extras += n
    maxdep[q] = 1
    for p, a, e in nodes[2:]:
        counts.append((starts[p] if a else 1) * sum(counts[c] for c in e.values()))
    print("added", extras, "total", counts[-1] + extras)
    from hashlib import sha256

    period = prod(p**h for p, h in maxdep.items())
    bits = period.bit_length()
    print(
        "LCM bits",
        bits,
        "sha256",
        sha256(period.to_bytes((bits + 7) // 8, "big")).hexdigest(),
    )


def symbols(axes):
    masks = {}
    values = {}
    for p, tests in sorted(axes.items()):
        ordinary = {w for w, a in tests if not a}
        arrows = {w for w, a in tests if a}

        def leaves(w, p=p, ordinary=ordinary, arrows=arrows):
            if w in ordinary:
                for d in range(p):
                    yield from leaves(w + (d,))
            else:
                # If any reachable arrow has yet to exit, all such arrows
                # will see the same next non-continuation digit.
                tail = w
                while tail and tail[-1] == p - 1 and tail not in arrows:
                    tail = tail[:-1]
                for b in range(p - 1 if tail in arrows else 1):
                    yield w + (b,)

        values[p] = list(leaves(()))
        for w, a in tests:
            m = [0] * (p - a)
            for j, v in enumerate(values[p]):
                if v[: len(w)] == w:
                    d = next(x for x in v[len(w) :] if not a or x < p - 1)
                    m[d] |= 1 << j
            masks[p, w, a] = m
    return masks, values


def replay(v, clauses, stream):
    steps = 0
    for row in stream:
        fields = row.split()
        if fields[1] == b"d":
            for h in map(int, fields[2:-1]):
                check(0 < h < len(clauses), "bad deletion")
                clauses[h] = None
            continue
        a = list(map(int, fields))
        j = a.index(0)
        check(a[0] == len(clauses) and j >= 1 and a[-1] == 0, "trace format")
        claim = a[1:j]
        check(all(0 < abs(i) <= v for i in claim), "literal out of range")
        # Assume the negation of this clause. Track literals proved false.
        dead = set(claim)
        for h in a[j + 1 : -1]:
            check(0 < h < len(clauses), "bad hint")
            candidate = 0
            for x in clauses[h]:
                if x not in dead:
                    if candidate and x != candidate:
                        raise ValueError("hint is not unit or empty")
                    candidate = x
            if not candidate:
                break
            dead.add(-candidate)
        else:
            raise ValueError("no contradiction")
        steps += 1
        if not claim:
            print("RUP additions", steps, "uncovered", 0)
            return
        clauses.append(claim)
    raise ValueError("no empty clause")


def validate(graph, labels, masks, values, stream):
    # Interpret each SAT variable directly on the finite symbol sets.
    # A gate is true precisely when the corresponding subexpression is
    # reached in the walk from the root. Multiple occurrences can share it.
    top = 1
    gates = {}
    by_tag = defaultdict(list)
    tag = {1: 1}
    atoms = {}
    allocated = set()
    full = {p: (1 << len(vals)) - 1 for p, vals in values.items()}

    def cursor(p, w):
        t = 0
        for d in reversed(w):
            if d != p - 1:
                break
            t += 1
        return sum(d < p - 1 for d in w), t

    @cache
    def run(p, j, k):
        # k=-1 denotes the next exit digit. Other k test run length > k.
        out = [0] * (p - 1 if k < 0 else 1)
        for r, word in enumerate(values[p]):
            pos = 0
            for a in range(j + 1):
                start = pos
                while pos < len(word) and word[pos] == p - 1:
                    pos += 1
                end = pos
                d = word[pos] if pos < len(word) else 0
                pos += 1
            if k < 0:
                out[d] |= 1 << r
            elif end - start > k:
                out[0] |= 1 << r
        return out

    def visit(i):
        nonlocal top
        if i == 1 or i in tag:
            return
        source, where = labels[i]
        address = source, tuple(sorted((p, *cursor(p, w)) for p, w in where))
        new = address not in gates
        if new:
            top += 1
            gates[address] = top
        tag[i] = gates[address]
        by_tag[tag[i]].append(i)
        key, edges = graph[i]
        if key:
            p, w, arrow = key
            j, t = cursor(p, w)

            def allocate(k):
                nonlocal top
                if (p, j, k) not in allocated:
                    allocated.add((p, j, k))
                    for mask in run(p, j, k):
                        top += 1
                        atoms[top] = p, mask

            if new:
                if p != 2:
                    allocate(-1)
                if not arrow:
                    for k in range(t, -1, -1):
                        allocate(k)
            if not arrow and p - 1 in edges:
                visit(edges[p - 1])
        for c in edges.values():
            visit(c)

    root = len(graph) - 1
    visit(root)
    print("variables", top, "contexts", len(graph) - 2, "gates", len(gates))
    header = next(stream).split()
    check(header[:2] == [b"p", b"cnf"] and int(header[2]) == top, "header")
    clauses = [None]

    # Under the restrictions from a falsified clause, a visit to source
    # forces a visit to destination (or to the unit if destination is 1).
    def forces(i, goal, box):
        if tag[i] == goal:
            return True
        if i == 1:
            return False
        key, e = graph[i]
        if not key:
            return any(forces(c, goal, box) for c in e.values())
        p = key[0]
        allowed = box.get(p, full[p])
        for d, selection in enumerate(masks[key]):
            active = allowed & selection
            if active and (d not in e or not forces(e[d], goal, box | {p: active})):
                return False
        return True

    def justified(clause):
        source = goal = None
        box = {}
        for lit in clause:
            n = abs(lit)
            if n == 1:
                if lit > 0:
                    return True
                continue
            if n in atoms:
                p, mask = atoms[n]
                active = box.get(p, full[p]) & (mask if lit < 0 else ~mask)
                if not active:
                    return True
                box[p] = active
            elif n in by_tag:
                if lit < 0:
                    check(source is None, "multiple sources")
                    source = n
                else:
                    check(goal is None, "multiple goals")
                    goal = n
            else:
                raise ValueError("unknown variable")
        if source is None:
            return goal == tag[root]
        return all(forces(i, goal or 1, box) for i in by_tag[source])

    for row in stream:
        *clause, zero = map(int, row.split())
        if zero or not justified(clause):
            raise ValueError(("unjustified", len(clauses), clause))
        clauses.append(tuple(clause))
    check(len(clauses) == 1 + int(header[3]), "clause count")
    print("validated clauses", len(clauses) - 1)
    return top, clauses


def main(path):
    nodes = parse(path / "tree.dat")
    support, mins, ways = axes(nodes)
    print("nodes", len(nodes), "minimum", mins[-1], "families", ways[-1])

    def minima(i, digits):
        if i == 1:
            yield from (
                x
                for x in range(48)
                if all(
                    x % p ** len(w) == sum(d * p**j for j, d in enumerate(w))
                    for p, w in digits.items()
                )
            )
            return
        p, _, edges = nodes[i]
        for d, c in edges.items():
            if mins[c] * (p or 1) == mins[i]:
                yield from minima(
                    c, digits | {p: digits.get(p, ()) + (d,)} if p else digits
                )

    check(
        mins[-1] == 48 and list(minima(len(nodes) - 1, {})) == [22], "minimum witness"
    )
    print("unique minimum residue", 22)
    distinct(nodes, support, path / "orders.txt")
    labels = {}
    cursors, graph = contexts(nodes, support, labels)
    finite(nodes, cursors, 491)
    masks, values = symbols(cursors)
    with gzip.open(path / "full.cnf.gz", "rb") as f:
        v, clauses = validate(graph, labels, masks, values, f)
    with gzip.open(path / "core.lrat.gz", "rb") as f:
        replay(v, clauses, f)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
