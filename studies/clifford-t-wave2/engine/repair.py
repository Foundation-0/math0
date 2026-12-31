"""Joint sign repair and phase folding across the complete HWB8 permutation."""

from collections import Counter, defaultdict
from functools import lru_cache

from core import ROOT, bits, cz, metrics, phase, reference, write
from gadgets import relative
from reversible import classical, combine, echo, pipeline, templates


@lru_cache(None)
def fixed(n, prep, control, act):
    return pipeline(echo(n, prep, list(control), list(act)), n)


def plan(w, raw):
    events = []
    program = [p for p, _ in classical(raw)]
    next_block = []
    for block, (prep, ctrl, act) in templates():
        if set("".join(block)).issubset(w):
            ids = lambda s: [w.index(a) for a in s]
            seq = [tuple(ids(p)) for p in block]
            if any(program[j : j + len(seq)] == seq for j in range(len(program))):
                out = fixed(
                    len(w),
                    tuple(tuple(ids(p)) for p in prep),
                    tuple(ids(ctrl)),
                    tuple(ids(act)),
                )
                next_block.append((seq, out))
    i = j = 0
    while i < len(program):
        for seq, out in next_block:
            if program[i : i + len(seq)] == seq:
                events.extend(([p], None) for p in combine(program[j:i]))
                events.append((seq, out))
                i += len(seq)
                j = i
                break
        else:
            i += 1
    events.extend(([p], None) for p in combine(program[j:]))
    return events


def reduce(x, r, table):
    while x and x.bit_length() in table:
        y, u = table[x.bit_length()]
        x ^= y
        r ^= u
    return x, r


def solve(n, events):
    active = sorted({i for ops, _ in events for q in ops for i in q})
    one = (1 << (1 << len(active))) - 1
    y = [0] * n
    for j, i in enumerate(active):
        y[i] = one // ((1 << (1 << j)) + 1) << (1 << j)
    basis, entries, sign, controls = {}, [], [], {}

    def offer(x, meta):
        x, r = reduce(x, 0, basis)
        if x:
            basis[x.bit_length()] = x, r ^ (1 << len(entries))
            entries.append(meta)

    def expose(j, k):
        offer(y[k], (j, k, k))
        for a in range(n):
            if a != k:
                offer(y[k] & y[a], (j, k, a))

    offer(one, None)
    for i in range(n):
        expose(0, i)
    for j, (ops, out) in enumerate(events):
        if out is None and len(ops[0]) == 3:
            a, b, t = ops[0]
            controls[j] = y[a], y[b]
            sign.append((y[t] & y[a] & y[b], j))
        changed = set()
        for q in ops:
            t = q[-1]
            if len(q) == 1:
                y[t] ^= one
            elif len(q) == 2:
                y[t] ^= y[q[0]]
            else:
                y[t] ^= y[q[0]] & y[q[1]]
                changed.add(t)
        for t in sorted(changed):
            expose(j + 1, t)
    syndrome = 0
    for x, j in sign:
        syndrome ^= x
        offer(x, j)
    err, m = reduce(syndrome, 0, basis)
    if err:
        raise ValueError("residual sign")
    exact, free, ph = set(), defaultdict(list), defaultdict(Counter)
    for i in bits(m):
        obj = entries[i]
        if isinstance(obj, int):
            exact.add(obj)
        elif obj:
            j, a, b = obj
            free[j] += [("Z", a)] if a == b else cz(a, b)
    # Controls of the remaining exact CCX rotations can carry their
    # omitted phase anywhere that the Boolean signal is available.
    signals = {}
    for j in sorted(exact):
        a, b, t = events[j][0][0]
        u, v = controls[j]
        for x, p, c in [(u, 1 << a, 1), (v, 1 << b, 1), (u ^ v, 1 << a | 1 << b, -1)]:
            k, z, h, c0 = signals.get(min(x, x ^ one), (j, p, (-1 if x & 1 else 1), 0))
            signals[min(x, x ^ one)] = k, z, h, c0 + (-c if x & 1 else c)
    for j, z, h, c in signals.values():
        ph[j][z] += c * h
    result = []
    for j, (ops, out) in enumerate(events):
        result.extend(free[j])
        if out is not None:
            result.extend(out)
            continue
        q = ops[0]
        if len(q) == 3:
            a, b, t = q
            if j not in exact:
                result.append(("S*", t))
            result.extend(phase(n, ph[j], 0))
            result.extend(relative(n, a, b, t))
            if j not in exact:
                result.append(("S", t))
        else:
            result.append(("X" if len(q) == 1 else "CNOT", *q))
    return result + free[len(events)]


def build():
    w, g = reference("hwb8")
    ops = solve(len(w), plan(w, g))
    write("hwb8", w, ops)


if __name__ == "__main__":
    build()


def slices(name):
    """Keep an entire ladder conjugation inside a proof window."""
    from reversible import sandwich

    w, g = reference(name)
    n = len(w)
    items = classical(g)
    chunks = []
    start = 0
    for j, (q, _) in enumerate(items):
        if len(q) == 3 and (j == 0 or len(items[j - 1][0]) != 3):
            end = j
            while end < len(items) and len(items[end][0]) == 3:
                end += 1
            if end - j >= 13:
                chunks.append((j, end))
    cuts = [0]
    for (_, end), (start, _) in zip(chunks, chunks[1:]):
        # Place a boundary in the affine portion between cycles.
        mid = (end + start) // 2
        if mid - cuts[-1] > 5:
            cuts.append(mid)
    cuts.append(len(items))
    parts = []
    final = []
    cache = {}
    for a, b in zip(cuts, cuts[1:]):
        seg = items[a:b]
        rawcount = sum(t for _, t in seg)
        label = tuple(p for p, _ in seg)
        if label not in cache:
            seq = []
            for q, _ in seg:
                if len(q) == 3:
                    seq.extend([("H", q[2]), ("CCZ", *q), ("H", q[2])])
                else:
                    seq.append(("X" if len(q) == 1 else "CNOT", *q))
            events = plan(w, seq)
            choice = (
                solve(n, events) if len({i for q in label for i in q}) <= 16 else None
            )
            old = []
            pending = []
            for ops, out in events:
                if out is None:
                    pending.extend(ops)
                else:
                    old.extend(sandwich(n, pending))
                    pending = []
                    old.extend(out)
            old.extend(sandwich(n, pending))
            cache[label] = (
                old
                if choice is None
                else min([old, choice], key=lambda x: metrics(n, x))
            )
        segout = cache[label]
        parts.append((rawcount, len(segout)))
        final.extend(segout)
    print("slices", len(parts), "distinct", len(cache), flush=True)
    write(name, w, final)
    (ROOT / f"splits/{name}.tsv").write_text("".join(f"{a}\t{b}\n" for a, b in parts))
