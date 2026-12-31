"""Repeat all proofs without translations. Exercise the C++ input checks."""
import copy
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys


def run(a, step):
    x, z = [a["checks"][t] for t in "XZ"]
    items = [[step, a["n"], len(x), len(z), a["w"]]]
    for row in x+z:
        items.append([len(row), *row])
    text = "".join(" ".join(map(str, r))+"\n" for r in items)
    return subprocess.run([sys.argv[1]], input=text, capture_output=True, text=True)


def reject(code, step):
    process = run(code, step)
    if process.returncode <= 0 or process.stdout:
        raise ValueError("expected a clean rejection")


def repeat(tag):
    code = json.loads(Path("data/codes", tag+".json").read_bytes())
    result = run(code, 1)
    result.check_returncode()
    for t, part in zip("XZ", result.stdout.split("\nX\n")[1].split("\nZ\n"), strict=True):
        lines = part.splitlines()
        if len(lines) != code["d"+t.lower()] or not all(l.endswith(" excluded") for l in lines[:-1]):
            raise ValueError(tag)
        if list(map(int, lines[-1].split(" logical ")[1].split())) != code["witness"][t]:
            raise ValueError(t)
    reject(code, code["n"])
    for side in "XZ":
        damaged = copy.deepcopy(code)
        damaged["checks"][side][0].pop()
        reject(damaged, 1)
    return tag+"\n"+result.stdout


tags = [path.stem for path in sorted(Path("data/codes").glob("*.json"))]
with ThreadPoolExecutor(max_workers=2) as pool:
    for log in pool.map(repeat, tags):
        print(log, end="", flush=True)
print(3*len(tags), "invalid C++ inputs rejected")
