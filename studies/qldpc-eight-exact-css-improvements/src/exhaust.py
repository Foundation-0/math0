"""Independent oracle A. Ascending root, exact integer span, odd-check DFS."""
import json
from collections import Counter
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pivots(values):
    basis = {}
    for v in values:
        while v:
            hi = v.bit_length() - 1
            if hi not in basis:
                basis[hi] = v
                break
            v ^= basis[hi]
    return basis


def check_sector(stabs, parity, n, witness):
    basis = pivots(stabs)

    def logical(v):
        while v:
            row = basis.get(v.bit_length() - 1)
            if row is None:
                return True
            v ^= row
        return False

    require(all((witness & r).bit_count() % 2 == 0 for r in parity), "syndrome")
    require(logical(witness), "trivial logical")
    columns = [sum(1 << i for i, h in enumerate(parity) if h >> q & 1)
               for q in range(n)]
    maximum = max(map(int.bit_count, columns))
    adjacent = []
    for row in parity:
        touched = 0
        for q, c in enumerate(columns):
            if row >> q & 1:
                touched |= c
        adjacent.append(touched)
    visits = 0
    trivial = Counter()

    def dfs(residual, support, excluded, remaining):
        nonlocal visits
        visits += 1
        if not residual:
            require(not logical(support), f"short logical {support:x}")
            trivial[support.bit_count()] += 1
            return
        if residual.bit_count() > maximum * remaining:
            return
        # Greedy packing in descending check order. One future flip per pack member.
        i = residual.bit_length() - 1
        work = residual & ~adjacent[i]
        budget = remaining - 1
        while work:
            if not budget:
                return
            budget -= 1
            work &= ~adjacent[work.bit_length() - 1]
        choices = parity[i] & ~excluded
        while choices:
            bit = choices & -choices
            choices -= bit
            excluded |= bit
            dfs(residual ^ columns[bit.bit_length() - 1], support | bit, excluded, remaining - 1)

    for q in range(n):
        dfs(columns[q], 1 << q, (2 << q) - 1, witness.bit_count() - 2)
    return {"rank": len(basis), "d": witness.bit_count(), "visits": visits,
            "zero_syndrome_stops": dict(sorted(trivial.items()))}


def audit(a):
    n = a["n"]

    def pack(row):
        mask = 0
        for j in row:
            require(type(j) is int and 0 <= j < n and not (mask >> j & 1), "bad index")
            mask |= 1 << j
        return mask

    x, z = [[pack(r) for r in a["checks"][s]] for s in "XZ"]
    require(all((u & v).bit_count() % 2 == 0 for u in x for v in z), "anticommuting")
    stats = {}
    for s, own, opp in [("X", x, z), ("Z", z, x)]:
        stats[s] = check_sector(own, opp, n, pack(a["witness"][s]))
        stats[s]["max_row"] = max(map(int.bit_count, own))
        stats[s]["max_col"] = max(sum(r >> j & 1 for r in own) for j in range(n))
        require(stats[s]["max_row"] == a["w"] and stats[s]["d"] == a["d"], s)
    k = n - stats["X"]["rank"] - stats["Z"]["rank"]
    require(k == a["k"] > 0, "dimension")
    degree = max(sum(r >> j & 1 for r in x + z) for j in range(n))
    return dict(n=n, k=k, max_total_degree=degree, **stats)


if __name__ == "__main__":
    for file in sorted(Path("data/codes").glob("*.json")):
        print(json.dumps(audit(json.loads(file.read_text()))), flush=True)
