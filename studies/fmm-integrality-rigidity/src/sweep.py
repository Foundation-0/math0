import json
import sys
import subprocess
from pathlib import Path

dest = Path(sys.argv[2])
dest.mkdir(exist_ok=True)
print(
    "seed,island,budget,start,best,visits_at_best,flips,plus,splits,merges,zero_terms,shears,restarts,archive,nonzeros",
    flush=True,
)
paths = sorted(
    Path("schemes").glob("t*.json"), key=lambda p: (p.stem != "t444", p.stem)
)
if len(sys.argv) > 4:
    paths = [Path("schemes", s + ".json") for s in sys.argv[4:]]
for path in paths:
    d = json.loads(path.read_text())
    text = " ".join(map(str, d["shape"] + [d["rank"]])) + "\n"
    for row in zip(*map(d.get, "UVW")):
        text += " ".join(str(x) for v in row for x in v) + "\n"
    subprocess.run(
        [
            sys.argv[1],
            str(int(sys.argv[3]) * (8 if path.stem == "t444" else 1)),
            "8",
            path.stem,
            dest,
        ],
        input=text,
        text=True,
        check=True,
    )
