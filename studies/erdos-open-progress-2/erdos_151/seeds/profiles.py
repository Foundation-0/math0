"""Capacity-constrained packing of lone-neighbour profiles for the 39-vertex seed."""
from collections import Counter
from itertools import chain, combinations
import json
from pathlib import Path


def bits(m):
    while m:
        v = m & -m
        m -= v
        yield v


def main():
    root = Path(__file__).resolve().parent
    adj = [int(row[::-1], 2) for row in (root / "3-10-39-1.adj").read_text().splitlines()]
    n, b = 39, 9
    allv = (1 << n) - 1
    ind = []

    def list_ind(m, r, s):
        if not r:
            ind.append(s)
            return
        while m.bit_count() >= r:
            v = m & -m
            m -= v
            list_ind(m & ~adj[v.bit_length()-1], r-1, s|v)

    list_ind(allv, b, 0)
    if len(ind) != 4511:
        raise ValueError("unexpected seed or independent-set family")
    slack = {(x, y): q for _, _, x, y, q, _, _ in
             (map(int, line.split()) for line in (root / "3-10-39-1.slack.tsv").read_text().splitlines())}
    result = []
    for ds in chain.from_iterable(combinations(range(n), i) for i in range(3)):
        d = sum(1 << x for x in ds)
        caps = [0 if d >> v & 1 else b-(a & ~d).bit_count() for v, a in enumerate(adj)]
        allowed = sum(1 << v for v, cap in enumerate(caps) if cap)
        clauses = sorted({s & allowed for s in ind if not s & d}, key=lambda s: (s.bit_count(), s))
        # Satisfying all inclusion-minimal clauses satisfies the whole family.
        small = []
        for c in clauses:
            if not any(c & q == q for q in small):
                small.append(c)
        hits = set()

        def find_profiles(left, s, missing):
            if not missing:
                hits.add(s)
                return
            if s.bit_count() == b:
                return
            pick = min((q & left for q in missing), key=int.bit_count)
            for v in bits(pick):
                left ^= v
                find_profiles(left & ~adj[v.bit_length()-1], s | v, [q for q in missing if not v & q])

        find_profiles(allowed, 0, small)
        minimal = []
        for h in sorted(hits, key=lambda h: (h.bit_count(), h)):
            if not any(h & p == p for p in minimal):
                minimal.append(h)
        profiles = [[v.bit_length()-1 for v in bits(h)] for h in minimal]

        def pack(t, start):
            if not t:
                return []
            for i in range(start, len(profiles)):
                p = profiles[i]
                if not all(caps[v] for v in p):
                    continue
                for v in p:
                    caps[v] -= 1
                rest = pack(t-1, i)
                for v in p:
                    caps[v] += 1
                if rest is not None:
                    return [p] + rest
            return None

        limit = slack[(ds+(-1, -1))[:2]]
        for t in range(limit, -1, -1):
            example = pack(t, 0)
            if example is not None:
                if t < len(ds):
                    raise ValueError("packing relaxation excludes the original seed")
                result.append({"deleted": ds, "max_profiles": t, "one_packing": example,
                               "minimal_profiles": len(minimal)})
                break
    hist = [dict(sorted(Counter(r["max_profiles"] for r in result if len(r["deleted"]) == d).items()))
            for d in range(3)]
    print(json.dumps({"packing_histogram_by_punctures": hist, "records": result}, separators=(",", ":")))


if __name__ == "__main__":
    main()
