"""Run the heuristic search again from the recorded initial seeds."""
from pathlib import Path
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
for row in json.loads((here / "parameters.json").read_text()):
    if "parameters" not in row:
        continue
    n, k = row["n"], row["k"]
    name = f"n{n}k{k}"
    target = (here.parent / "data" / (name + ".txt")).read_bytes()
    m = max(map(int, target.split()))
    params = ' '.join([str(n), str(k), str(m), *row["parameters"]])
    run = subprocess.run([sys.argv[1]], input=params.encode(), stdout=subprocess.PIPE)
    if run.returncode or run.stdout != target:
        print("Diverged", name, flush=True)
        sys.exit(1)
    print("Matched", name, flush=True)
