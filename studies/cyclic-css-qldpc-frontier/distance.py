"""Replayable exhaustive search with a separately checked logical witness."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

import subprocess
from codes import mask, echelon, reduce_row, quotient


def run(binary, rows, labels, roots, limit, costs=None):
    if not (max(labels).bit_length() <= 64):
        raise VerificationError("distance.py:8: max(labels).bit_length() <= 64")
    msg = [f"{len(labels)} {len(rows)} {limit} {len(roots)}"]
    msg.extend(" ".join(map(str, [len(r), *r])) for r in rows)
    msg.append(" ".join(map(str, labels)))
    msg.append(" ".join(map(str, costs or [1] * len(labels))))
    msg.extend(f"{a} {b}" for a, b in roots)
    out = subprocess.check_output([str(binary)], input="\n".join(msg) + "\n", text=True)
    nodes, zero, *word = map(int, out.split())
    return dict(limit=limit, calls=nodes, closed=zero, support=sorted(word))


def logical_labels(h, g, n):
    # The dual logicals span ker(G)/row(H). Their pairings separate
    # all words in ker(H)/row(G).
    dual = list(quotient(list(map(mask, g)), list(map(mask, h)), n))
    return [sum(((v >> i) & 1) << j for j, v in enumerate(dual)) for i in range(n)]


def check_word(word, h, g, n):
    if not (word and len(set(word)) == len(word) and 0 <= min(word) <= max(word) < n):
        raise VerificationError("distance.py:27: word and len(set(word)) == len(word) and 0 <= min(word) <= max(word) < n")
    v = mask(word)
    if not (all((mask(r) & v).bit_count() % 2 == 0 for r in h)):
        raise VerificationError("distance.py:29: all((mask(r) & v).bit_count() % 2 == 0 for r in h)")
    if not (reduce_row(v, echelon(map(mask, g))) != 0):
        raise VerificationError("distance.py:30: reduce_row(v, echelon(map(mask, g))) != 0")


def roots_for(a):
    roots = []
    for size in a["orbits"]:
        start = roots[-1][1] if roots else 0
        roots.append((start, start + size))
    if not (roots[-1][1] == a["n"]): raise VerificationError("distance.py:38: roots[-1][1] == a[\"n\"]")
    # Verify generators of the simultaneous translations on every block.
    if "shifts" in a:
        p = a["orbits"][0]
        generators = [(p, 1)]
    else:
        from codes import IBM

        l, m = next(v[:2] for v in IBM.values() if v[0] * v[1] * 2 == a["n"])
        generators = [(m, 1), (l * m, m)]
    for mod, step in generators:
        for checks in [a["X"], a["Z"]]:
            if not ({tuple(sorted(row)) for row in checks} == {
                tuple(sorted(q // mod * mod + (q + step) % mod for q in row))
                for row in checks
            }):
                raise VerificationError("distance.py:50: {tuple(sorted(row)) for row in checks} == { tuple(sorted(q // mod * m...")
    return roots


def proof(binary, a, sector):
    d, n = a["target"], a["n"]
    g, h = a[sector], a["Z" if sector == "X" else "X"]
    if "orbits" not in a:
        lines = [[i * d + j for j in range(d)] for i in range(d)]
        if sector == "Z":
            lines = list(map(list, zip(*lines)))
        for line in lines:
            check_word(line, h, g, n)
        if not (len(set(sum(lines, []))) == d * d):
            raise VerificationError("distance.py:66: len(set(sum(lines, []))) == d * d")
        return dict(lower=d, upper=d, disjoint_lines=lines, support=lines[0])
    labels = logical_labels(h, g, n)
    if not (len(echelon(labels)) == a["k"] <= 64):
        raise VerificationError("distance.py:69: len(echelon(labels)) == a[\"k\"] <= 64")
    roots = roots_for(a)
    low = run(binary, h, labels, roots, d - 1)
    if not (not low["support"]): raise VerificationError(low)
    high = run(binary, h, labels, roots, d)
    check_word(high["support"], h, g, n)
    if not (len(high["support"]) == d):
        raise VerificationError("distance.py:75: len(high[\"support\"]) == d")
    return dict(
        lower=d,
        upper=d,
        exclusion=low,
        support=high["support"],
        positive_calls=high["calls"],
    )
