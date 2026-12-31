"""Reconstruct the selected rows with binomial coefficients and integer division."""
import json
from math import comb
from pathlib import Path
import sys


def classical(space, volume, shells, degree, r):
    # Chapter 6, Theorem 5. Find the threshold j* in decreasing order.
    trial = (space + volume - 1) // volume
    while True:
        surplus = trial * volume - space
        each = [max(0, trial * value - surplus) for value in shells]
        combined = max(0, trial * sum(shells[1:]) - surplus)
        pivot = r
        tail = each[r]
        while tail < surplus and pivot > 1:
            pivot -= 1
            tail += each[pivot]
        rhs = combined + sum((j - 1) * each[j] for j in range(1, pivot))
        rhs += (pivot - 1) * tail
        if (degree - r + pivot - 1) * surplus >= rhs:
            return trial
        trial += 1


def search(record):
    t, b, r, lo, hi = record
    if not (min(t, b, r, lo) > 0 and t + b <= 14 and r <= 4 and lo < hi):
        raise ValueError("invalid interval")
    space = 3**t * 2**b
    degree = 2*t + b
    volume = sum(comb(t, i)*2**i*comb(b, j)
                 for i in range(r+1) for j in range(r+1-i))
    counts = [comb(t, i)*2**i*comb(b, r-i) for i in range(r+1)]
    residues = [(r+i-degree) % (r+1) for i in range(r+1)]
    bins = [0]*(r+1)
    for residue, count in zip(residues, counts):
        bins[residue] += count
    old = classical(space, volume, bins, degree, r)
    best = 0
    for k in range(2*r+1):
        c = 2*(degree+k-r)
        costs = [min(k+i, 2*z) for i, z in enumerate(residues)]
        w = sum(a*y for a, y in zip(counts, costs))
        den = c*volume - w
        if den <= 0:
            raise ValueError("nonpositive denominator")
        lower = -((-space*c) // den)
        if lower > hi:
            raise ValueError("interval contradiction")
        if lower > best:
            best = lower
            row = [t, b, r, lo, hi, old, best, k, volume, w, c]
    if best > max(lo, old):
        return row
    return None


def require(cond):
    if not cond:
        raise ValueError("invalid uniform certificate")


def nat(part):
    value = int(part)
    require(0 <= value <= 10**15 and str(value) == part)
    return value


def uniform(intervals, table, tree):
    lines = Path(tree).read_bytes().decode("ascii").split("\n")
    require(len(lines) == 274 and lines[-1] == "")
    require(lines[0] == "q\tn\tR\tpath\tcosts\tleaves")
    pending = {}
    seen = set()
    keys = {tuple(item[:3]) for item in intervals}
    require(len(keys) == len(intervals) == 11)
    for line in lines[1:-1]:
        a, b, c, tag, raw, leaf = line.split("\t")
        key = q, n, r = (nat(a), nat(b), nat(c))
        require(key in keys and tag.startswith("r") and (key, tag) not in seen)
        seen.add((key, tag))
        width = q - sum(nat(i) for i in tag[1:])
        cols = r + 2 - len(tag)
        w = list(map(nat, raw.split(",")))
        require(3 <= cols <= 6 and len(w) == cols+1 and min(w[:2]) > 0)
        branches = (w[0]+w[1]-1)//w[1]
        require(1 <= branches <= min(10, width))
        if cols == 3:
            pairs = leaf.split(",")
            require(len(pairs) == branches)
        else:
            require(leaf == "-")
        for j in range(branches):
            deficit = w[0]-j*w[1]
            s = width-j
            if cols > 3:
                child = pending.pop((key, tag+str(j)))
                require(s*child[0] >= deficit)
                for i in range(2, cols+1):
                    rhs = child[i-1]+(s-1)*(child[i] if i < cols else 0)
                    require(w[i] >= rhs)
            else:
                lam, cost = map(nat, pairs[j].split(":"))
                require(lam <= w[3] and 2*deficit+s*cost <= 2*lam*s**3)
                # Enumerate every possible pair of incident degrees.
                required = max(lam*(3*s*(x+y)-4*x*y)-2*w[2]*max(x,y)
                               for x in range(s+1) for y in range(s+1))
                require(required == cost)
        pending[key, tag] = w
    rows = ["q\tn\tR\ttable\tupper\tlower\tm\tnumerator\tdenominator\n"]
    for q, n, r, lo, hi in intervals:
        w = pending.pop(((q, n, r), "r"))
        m = len(w)-1
        p = n-m
        num = q**p*w[0]
        den = sum(comb(p, j)*(q-1)**j*w[max(0, n-r-p+j)] for j in range(p+1)
                  if n-r-p+j <= m)
        lower = (num+den-1)//den
        require(lo < lower <= hi)
        rows.append("\t".join(map(str, (q,n,r,lo,hi,lower,m,num,den)))+"\n")
    out = "".join(rows)
    require(not pending and Path(table).read_bytes() == out.encode("ascii"))
    return out




def main():
    if len(sys.argv) != 5:
        raise ValueError("expected baselines.json mixed.tsv uniform.tsv tree.tsv")
    data = json.loads(Path(sys.argv[1]).read_bytes())
    intervals = data["intervals"]
    keys = [tuple(item[:3]) for item in intervals]
    if keys != sorted(set(keys)) or len(keys) != 260:
        raise ValueError("baseline index")
    result = [row for item in intervals if (row := search(item)) is not None]
    header = "t b R table upper classical lower k V W C".split()
    raw = "".join("\t".join(map(str, row)) + "\n" for row in [header, *result])
    if len(result) != 53 or Path(sys.argv[2]).read_bytes() != raw.encode("ascii"):
        raise ValueError("certificate mismatch")
    sys.stdout.write(raw + uniform(data["uniform"]["intervals"], *sys.argv[3:]))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, TypeError) as err:
        sys.exit(str(err))

