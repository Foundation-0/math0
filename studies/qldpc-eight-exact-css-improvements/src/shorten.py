"""Send the parent instances to the deletion search, one at a time."""
import json
from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    for slug, x, z, floor in json.loads(Path("data/cuts.json").read_text()):
        n, _, d = map(int, slug.split("-")[:3])
        a = json.loads(Path(f"data/parents/{slug}.json").read_text())
        rows = a["X"] + a["Z"]
        feed = [[n, len(a["X"]), len(a["Z"]), max(map(len, rows))]]
        feed.extend([len(r), *r] for r in rows)
        feed.extend([[d, floor], [len(x), *x], [len(z), *z]])
        subprocess.run(sys.argv[1:], input="".join(" ".join(map(str, r)) + "\n" for r in feed),
                       text=True, check=True)
