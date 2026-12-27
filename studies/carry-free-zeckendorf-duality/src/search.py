"""Chart adapters. Assign opaque case numbers before scoring."""

import json
import random
import subprocess
import sys


def weights():
    systems = {}
    for b in (2, 3, 10):
        systems[f"base{b}"] = [b**i for i in range(5 if b == 10 else 10)]
    for name, v, taps in (
        ("zeckendorf", [1, 2], (1, 1)),
        ("lucas", [2, 1, 3], (1, 1)),
        ("pell", [1, 2], (2, 1)),
        ("tribonacci", [1, 2, 4], (1, 1, 1)),
        ("plastic", [1, 2, 3, 4, 5], (1, 0, 0, 0, 1)),
    ):
        while max(v) < 512:
            v.append(sum(a * b for a, b in zip(taps, reversed(v))))
        systems[name] = v
    return systems


def coefficients(name):
    if name.startswith("base"):
        return [int(name[4:])]
    return {
        "zeckendorf": [1, 1],
        "lucas": [1, 1],
        "pell": [2, 1],
        "plastic": [0, 1, 1],
        "tribonacci": [1, 1, 1],
    }[name]


def scan(binary):
    systems = weights()
    cases = [
        ("R", n, name)
        for name, w in systems.items()
        for n in sorted({8, 16, 24, 32, 64, 96, 128} | {v for v in w if 3 <= v <= 128})
    ]
    rng = random.Random(378)
    rng.shuffle(cases)
    rest = (
        [("L", 2**m, "") for m in range(1, 9)]
        + [("Q", 0, name) for name in systems if name != "lucas"]
        + [("U", n, "") for n in range(5, 20)]
        + [("A", n, name) for name in systems for n in range(5, 20)]
    )
    # The dense sweep was added after examining the first 101 cases.
    pilot = set(cases)
    rest += [
        ("R", n, name)
        for name in systems
        for n in range(3, 129)
        if ("R", n, name) not in pilot
    ]
    rng.shuffle(rest)
    cases.extend(rest)
    lines = []
    for mode, n, name in cases:
        row = [mode, n]
        if name:
            w, c = systems[name], coefficients(name)
            row.extend([len(w), *w, len(c), *c])
        lines.append(" ".join(map(str, row)))
    raw = subprocess.run(
        [binary],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    scores = [json.loads(line) for line in raw.stdout.splitlines()]
    return [(i, *job, s) for i, (job, s) in enumerate(zip(cases, scores, strict=True))]


def decode(cases):
    result = {"rectangles": {}, "towers": {}, "rows": {}, "progression_free": {}}
    for _, mode, n, name, score in cases:
        if mode == "Q":
            result["towers"][name] = score
        elif mode == "L":
            result["rows"][str(n)] = score
        else:
            tag = "rectangles" if mode == "R" else "progression_free"
            result[tag].setdefault(name or "unrestricted", {})[str(n)] = score
    hits = {}
    for name, grid in result["rectangles"].items():
        totals = [0, 0, 0]
        for key, row in grid.items():
            if int(key) < 4:
                continue
            area = row["plain"]["product"]
            totals[0] += int(area == row["plain"]["closed"])
            for i, filt in enumerate(("beatty", "laver"), 1):
                if filt in row:
                    totals[i] += int(row[filt]["score"]["product"] == area)
        hits[name] = totals
    result["hits"] = hits
    return result


if __name__ == "__main__":
    jobs = scan(sys.argv[1])
    if "--blind" in sys.argv:
        data = [[i, m, n, s] for i, m, n, _, s in jobs]
    elif "--key" in sys.argv:
        data = [[i, name] for i, _, _, name, _ in jobs]
    else:
        data = decode(jobs)
    print(json.dumps(data, sort_keys=True, separators=(",", ":")))
