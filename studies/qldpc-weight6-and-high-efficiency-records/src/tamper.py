"""Negative controls use the actual verifiers in the active interpreter mode."""
import ast
import copy
import json
from pathlib import Path
import runpy
import sys
import tempfile


def syntax(path):
    tree = ast.parse(path.read_bytes())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant) and
                                           type(node.value) in (float, complex)):
            raise ValueError(path)
        if isinstance(node, ast.Import):
            names = [a.name for a in node.names]
        elif isinstance(node, ast.ImportFrom):
            names = [node.module]
        else:
            continue
        if any(m.split(".")[0] not in sys.stdlib_module_names for m in names):
            raise ValueError(path)


for script in Path(".").rglob("*.py"):
    syntax(script)
left = runpy.run_path("oracle_a.py")["audit"]
right = runpy.run_path("oracle_b.py")["run"]
files = sorted(Path("data/codes").glob("*.json"))
small = json.loads(Path("data/codes/192-32-9.json").read_bytes())


def cases():
    for path in files:
        code = json.loads(path.read_bytes())
        for t in "XZ":
            broken = copy.deepcopy(code)
            broken["checks"][t][0].pop()
            yield path.stem+" missing "+t+" incidence", broken
        if "exchange" in code:
            code["exchange"][0] = code["exchange"][1]
            yield path.stem+" invalid permutation", code
    for key in ("k", "n", "w", "d", "dx", "dz"):
        yield "false "+key, dict(small, **{key: small[key]+1})
    yield "false translation", dict(small, period=small["n"])
    for t in "XZ":
        for val in ("duplicate", "outside", "wrong syndrome"):
            r = copy.deepcopy(small)
            indices = r["witness"][t]
            indices[0] = {"duplicate": indices[1], "outside": r["n"], "wrong syndrome": 1}[val]
            yield t+" "+val, r
        r = copy.deepcopy(small)
        a, b = r["checks"][t][:2]
        word = sorted(set(a) ^ set(b))
        r["witness"][t] = word
        r["d"+t.lower()] = len(word)
        yield t+" stabiliser", r
    # Raise both witness weights using stabilisers. The new witnesses still
    # commute and are nontrivial. Only a lower-weight search refutes the claim.
    r = copy.deepcopy(small)
    for side in "XZ":
        w = set(r["witness"][side])
        r["witness"][side] = next(sorted(w ^ set(h)) for h in r["checks"][side]
                                   if len(w ^ set(h)) == 11)
    r["d"] = r["dx"] = r["dz"] = 11
    yield "valid but nonminimum logicals", r


with tempfile.TemporaryDirectory() as tmp:
    f = Path(tmp, "changed.json")
    f.write_text(json.dumps(small))
    left(small)
    right(f)
    count = 0
    for name, specimen in cases():
        f.write_text(json.dumps(specimen))
        for check, obj, error in [(left, specimen, ValueError), (right, f, ArithmeticError)]:
            try:
                check(obj)
            except error:
                count += 1
            else:
                raise RuntimeError(f"accepted {name}")
    print(len(files), "codes", count//2, "mutations", count, "rejections")
