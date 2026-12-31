"""Recompute deficits of every saved generating set and summarize finite searches."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import json

root = Path(__file__).resolve().parent
tables = json.loads((root.parent / "sources/tables.json").read_text())


def require(test, message):
    if not test:
        raise ValueError(message)


def reference(degree, diameter, kind):
    data = tables[kind + "_Graphs"]["tables"][0]
    row = next(r for r in data if r[0] == str(degree))
    return int(row[diameter-1].replace(" ", ""))


def parse(line, triangle):
    if triangle:
        d, m, r, trials, missing, *labels = map(int, line)
        b = 3
        s = [(1, a) for a in labels] + [(2, -r*r*a % m) for a in labels]
        if d % 2:
            s.append((0, m//2))
    else:
        d, b, m, r, trials, missing, *labels = map(int, line)
        s = [divmod(a, m) for a in labels]
    return d, b, m, r, trials, missing, s


def candidates():
    for file in ("triangle", "refine", "offsets", "extended", "near"):
        rows = csv.reader((root / (file + ".csv")).read_text().splitlines())
        next(rows)
        for line in rows:
            yield file, parse(line, file in ("triangle", "refine"))


def walk(d, b, m, r, trials, missing, s):
    require(pow(r, b, m) == 1 and trials > 0, "incompatible action")
    require(len(set(s)) == len(s) == d and (0, 0) not in s, "duplicate or loop")
    for i, x in s:
        require(0 <= i < b and 0 <= x < m, "bad coordinate")
        require((-i % b, -pow(r, -i, m)*x % m) in s, "not inverse closed")
    seen = layer = {(0, 0)}
    layers = [1]
    for _ in range(3):
        layer = {((i+j) % b, (x + pow(r, i, m)*y) % m)
                 for i, x in layer for j, y in s} - seen
        seen = seen | layer
        layers.append(len(layer))
    require(missing == b*m-len(seen), "score discrepancy")
    return layers


def summarize():
    totals = Counter()
    stats = defaultdict(list)
    for file, row in candidates():
        d, b, m, r, trials, missing, s = row
        totals[file] += trials
        layers = walk(*row)
        stats[d].append((b*m, missing, layers))
        if not missing:
            require(layers[-1] > 0 and b*m > reference(d, 3, "Cayley"), "threshold")
    for name, trials in sorted(totals.items()):
        print(name, trials)
    for d, rows in sorted(stats.items()):
        print("degree", d, "min missing", min(x[1] for x in rows),
              "best order", max((n for n, e, _ in rows if e == 0), default=0))
    rows = csv.DictReader((root / "dense.csv").read_text().splitlines())
    cases = set()
    obs = Counter()
    for data in rows:
        name, method = data["base"], data["method"]
        degree, D, cap = (int(data[k]) for k in ("degree", "D", "cap"))
        m = int(data["m"])
        v = {"Petersen": 10, "McGee": 24, "TutteCoxeter": 30,
             "HoffmanSingleton": 50}.get(name, degree+1)
        if name.startswith("Polarity"):
            v = degree*(degree-1)+1
        cases.add((name, D))
        target = reference(degree, D, "General")
        require(target == int(data["reference"]), "general threshold")
        trials, size, count = (int(data[k]) for k in ("trials", "represented", "success"))
        require(count == 0, "unexpected positive")
        if method == "exhaustive":
            require(size == m ** (v*degree//2-v+1), "orbit coverage")
        if method == "capacity":
            require(cap*v <= target, "capacity")
        elif method == "size":
            require((target//v+1)*v > 8192, "size")
        else:
            require(target < m*v <= min(cap*v, 8192), "out of range")
        obs[method] += 1
        obs[method+"_trials"] += trials
        obs[method+"_represented"] += size
    require(len(cases) == 21*9, "incomplete base grid")
    for data in csv.DictReader((root / "small.csv").read_text().splitlines()):
        require(int(data["success"]) == 0, "unexpected small positive")
        require(int(data["trials"]) == int(data["m"])**6, "small coverage")
        obs["small_trials"] += int(data["trials"])
    for k, value in sorted(obs.items()):
        if value:
            print(k, value)


if __name__ == "__main__":
    summarize()
