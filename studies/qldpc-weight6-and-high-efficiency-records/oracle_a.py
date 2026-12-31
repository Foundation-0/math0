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


def check_sector(stabs, parity, n, witness, period, by_exchange):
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
    if by_exchange:
        return {"rank": len(basis), "d": witness.bit_count(), "visits": 0, "via": "X"}
    columns = [sum(1 << i for i, h in enumerate(parity) if h >> q & 1)
               for q in range(n)]
    maximum = max(map(int.bit_count, columns))
    adjacent = []
    for row in parity:
        touched = 0
        for q, c in enumerate(columns):
            if row >> q & 1:
                touched |= c
        adjacent.append(~touched)
    last = {}
    for index, syndrome in enumerate(columns):
        last[syndrome] = last.get(syndrome, 0) | (1 << index)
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
        if remaining == 1:
            pool = last.get(residual, 0) & ~excluded
            while pool:
                single = pool & -pool
                dfs(0, support | single, 0, 0)
                pool ^= single
            return
        # Greedy packing in descending check order. One future flip per pack member.
        i = residual.bit_length() - 1
        work = residual & adjacent[i]
        budget = remaining - 1
        while work:
            if not budget:
                return
            budget -= 1
            work &= adjacent[work.bit_length() - 1]
        choices = parity[i] & ~excluded
        while choices:
            bit = choices & -choices
            choices -= bit
            excluded |= bit
            dfs(residual ^ columns[bit.bit_length() - 1], support | bit, excluded, remaining - 1)

    cap = witness.bit_count() - 1
    if all(c.bit_count() % 2 for c in columns):
        cap -= cap % 2
    for q in range(0, n, period):
        dfs(columns[q], 1 << q, (2 << q) - 1, cap - 1)
    return {"rank": len(basis), "d": witness.bit_count(), "visits": visits,
            "zero_syndrome_stops": dict(sorted(trivial.items()))}


def audit(a):
    n = a["n"]
    p = a["period"]
    require(all(type(a[key]) is int and a[key] > 0
                for key in ("n", "period", "k", "d", "w", "dx", "dz")), "parameters")
    require(n % p == 0 and 5 <= a["w"] <= 8, "period or weight")
    require(a["d"] == min(a["dx"], a["dz"]) >= 8, "distance")
    require(set(a["checks"]) == set(a["witness"]) == {"X", "Z"}, "sectors")

    def pack(row):
        require(isinstance(row, list) and row, "empty support")
        mask = 0
        for j in row:
            require(type(j) is int and 0 <= j < n and not (mask >> j & 1), "bad index")
            mask |= 1 << j
        return mask

    x, z = [[pack(r) for r in a["checks"][s]] for s in "XZ"]
    require(all((u & v).bit_count() % 2 == 0 for u in x for v in z), "anticommuting")
    # Rotate each block by one position. Both multisets must be invariant.
    for matrix in (x, z):
        table = Counter(matrix)
        rotate = [1 << (i // p * p + (i + 1) % p) for i in range(n)]
        require(Counter(sum(rotate[q] for q in range(n) if row >> q & 1)
                        for row in matrix) == table, "broken rotation")
    move = a.get("exchange")
    if move is not None:
        require(sorted(move) == list(range(n)) and all(type(v) is int for v in move), "bijection")
        for side, dest in (("X", z), ("Z", x)):
            moved = Counter(pack([move[j] for j in row]) for row in a["checks"][side])
            require(moved == Counter(dest), "sector exchange")
        require(a["dx"] == a["dz"], "symmetry")
    stats = {}
    for s, own, opp in [("X", x, z), ("Z", z, x)]:
        require(len(a["witness"][s]) == a["d" + s.lower()], "weight")
        stats[s] = check_sector(own, opp, n, pack(a["witness"][s]), p,
                                s == "Z" and move is not None)
        stats[s]["max_row"] = max(map(int.bit_count, own))
        stats[s]["max_col"] = max(sum(r >> j & 1 for r in own) for j in range(n))
        require(stats[s]["max_row"] == a["w"] and stats[s]["d"] == a["d" + s.lower()], s)
    k = n - stats["X"]["rank"] - stats["Z"]["rank"]
    require(k == a["k"] > 0, "dimension")
    degree = max(sum(r >> j & 1 for r in x + z) for j in range(n))
    require(degree <= a["w"], "degree")
    return dict(n=n, k=k, max_total_degree=degree, **stats)


if __name__ == "__main__":
    import sys
    files = list(map(Path, sys.argv[1:])) or sorted(Path("data/codes").glob("*.json"))
    require(files, "no data")
    for file in files:
        print(json.dumps(audit(json.loads(file.read_text()))), flush=True)
