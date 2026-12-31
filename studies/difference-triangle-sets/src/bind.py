"""Match Lean literals, the recorded bounds and the exported coordinates."""
import ast
import json
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1]
snapshot = json.loads((base / "sources.json").read_text())
source = (base / "lean/Triangles.lean").read_text()
indices = set()
live = {(n, k): value for n, k, value in snapshot["live"]["rows"]}
paper = {(n, k): value for n, k, _, value in snapshot["december"]["rows"]}
for cell in snapshot["comparisons"]:
    n, k = cell["n"], cell["k"]
    name = f"n{n}k{k}"
    journal = snapshot["journal"]["rows_k"][str(k)][n - 5]
    values = [journal, paper.get((n, k)), live.get((n, k))]
    if values != [cell[s] for s in ("journal", "december", "live")]:
        raise ValueError("citation mismatch for " + name)
    old = min(v for v in values if v is not None)
    m = cell["attained"]
    if old != cell["comparison"] or m >= old or name in indices:
        raise ValueError(name)
    indices.add(name)
    tag = f"def {name} : List (List Nat) :=\n"
    theorem = f"theorem bound_{name} : Improves {n} {k} {m} {old} := by\n  apply certify (rows := {name}) "
    if source.count(tag) != 1 or source.count(theorem) != 1:
        raise ValueError("missing declaration for " + name)
    literal = source.split(tag)[1].split(theorem)[0].strip()
    coords = ast.literal_eval(literal)
    raw = (base / "data" / (name + ".txt")).read_bytes()
    if "".join(" ".join(map(str, row)) + "\n" for row in coords).encode() != raw:
        raise ValueError("coordinate mismatch for " + name)
if indices != {file.stem for file in (base / "data").iterdir()}:
    raise ValueError("data inventory")
if indices != set(re.findall(r"^theorem bound_(\w+) ", source, re.M)):
    raise ValueError("Lean inventory")
print(f"Matched {len(indices)} literal families, comparisons and formal statements")
