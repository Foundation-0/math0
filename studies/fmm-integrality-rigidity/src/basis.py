import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

out = Path(sys.argv[2])
out.mkdir(exist_ok=True)
seeds = {
    p.stem: json.loads(p.read_text())
    for p in sorted(Path("schemes").glob("[tqz]*.json"))
    if "_" not in p.stem
}
formats = {tuple(d["shape"]) for d in seeds.values()}
with open("results/basis.csv", "w") as g, open("results/project.csv", "w") as p:
    print(
        "seed,proposals,accepted,start_score,best_score,diagonals,min_fractional",
        file=g,
        flush=True,
    )
    print(
        "seed,axis,target,tested,oblique,min_raw,ternary,min_after_merge",
        file=p,
        flush=True,
    )
    for name, d in seeds.items():
        v = [Fraction(x) for t in zip(*map(d.get, "UVW")) for row in t for x in row]
        den = math.lcm(*(x.denominator for x in v))
        text = " ".join(
            map(str, d["shape"] + [d["rank"], den] + [int(x * den) for x in v])
        )
        if d["ring"] != "ZT":
            subprocess.run(
                [sys.argv[1], "gauge", name, out, "240000"],
                input=text,
                text=True,
                stdout=g,
                check=True,
            )
        else:
            for axis in range(3):
                target = d["shape"].copy()
                target[axis] -= 1
                if tuple(sorted(target)) in formats:
                    subprocess.run(
                        [sys.argv[1], "project", name, out, str(axis)],
                        input=text,
                        text=True,
                        stdout=p,
                        check=True,
                    )
