"""Check links between independently computed sections of the corpus."""

import ast
from collections import Counter
from itertools import permutations
from pathlib import Path
from numbers import Number


def cycle_type(p):
    remaining = set(range(len(p)))
    sizes = []
    while remaining:
        x = min(remaining)
        count = 0
        while x in remaining:
            remaining.remove(x)
            x = p[x]
            count += 1
        sizes.append(count)
    return tuple(sorted(sizes, reverse=True))


def check_corpus(data):
    counts = Counter()
    blocks = {}
    shapes, characters = {}, {}
    degrees = {(): 1}
    involutions = [1, 2, 4, 10, 26, 76, 232, 764]
    factorials = [1, 2, 6, 24, 120, 720, 5040, 40320]
    parts = [1, 2, 3, 5, 7, 11, 15, 22]
    for line in data.splitlines():
        tag, *values = line.decode("ascii").split()
        fields = list(map(int, values))
        counts[tag] += 1
        if tag == "GROUP":
            group = blocks[fields[0]] = {"rows": [], "classes": []}
        elif tag == "GCLASS":
            group["classes"].append(fields[2:])
        elif tag == "GCHAR":
            group["rows"].append(line)
        elif tag == "YHOOK":
            n, i, length = fields[:3]
            s = tuple(fields[3:3 + length])
            shapes[n, i] = s
            # Remove the largest entry from each possible outside corner.
            d = 0
            for j, a in enumerate(s):
                if j + 1 == len(s) or s[j+1] < a:
                    smaller = s[:j] + ((a - 1,) if a > 1 else ()) + s[j+1:]
                    d += degrees[smaller]
            if d != fields[-2]:
                raise ValueError("standard tableaux recurrence")
            degrees[s] = d
        elif tag == "YCHAR":
            characters[tuple(fields[:2])] = fields[2:]
        elif tag == "YSUM":
            j = fields[0] - 1
            if fields[1:] != [parts[j], factorials[j], involutions[j]]:
                raise ValueError("unexpected Young totals")
    expected = dict(CERT=1, GROUP=9, GMULT=410, GPOWER=9, GCLASS=44, GCHAR=44,
                    GCONST=226, GFS=9, GISOM=1, YHOOK=66, YSUM=8, YCHAR=66,
                    YKRON=918, YRSK=720, MGROUP=8, MDET=35, MSERIES=8,
                    MALT=1, MFORM=3, END=1)
    if counts != expected:
        raise ValueError(f"unexpected coverage {counts}")
    if blocks[2]["rows"] != blocks[3]["rows"]:
        raise ValueError("D8 and Q8 character records are not byte-identical")
    for n, gid in ((3, 1), (4, 5), (5, 7)):
        block = blocks[gid]
        types = [cycle_type(p) for p in permutations(range(n))]
        columns = []
        labels = [shapes[n, i] for i in range(parts[n-1])]
        for members in block["classes"]:
            label, = {types[x] for x in members}
            columns.append(labels.index(label))
        central = [tuple(int(x) for x in row.split()[2::2]) for row in block["rows"]]
        mn = [tuple(characters[n, i][j] for j in columns) for i in range(len(labels))]
        if sorted(central) != sorted(mn):
            raise ValueError("class algebra and rim-hook tables disagree")
    print(f"{sum(counts.values())} records, {len(counts)} tags, 66 tableau recurrences, "
          "3 matched symmetric-group tables, D8/Q8 byte match")


def check_sources():
    for directory in ("python", "tests"):
        for path in Path(directory).glob("*.py"):
            for node in ast.walk(ast.parse(path.read_text(), str(path))):
                if directory == "python" and isinstance(node, ast.Div):
                    raise ValueError(f"true division in {path}")
                if isinstance(node, ast.Assert):
                    raise ValueError(f"optimization-sensitive assertion in {path}")
                if (isinstance(node, ast.Constant) and isinstance(node.value, Number)
                        and not isinstance(node.value, int)):
                    raise ValueError(f"inexact numeric literal in {path}")
