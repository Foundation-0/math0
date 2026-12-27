"""Check the response to damaged copies of the evidence in an isolated directory."""

import json
import runpy
import shutil
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
work = Path(sys.argv[1]).resolve()
stage = work / "damaged"
stage.mkdir()
target = stage / "data"
shutil.copytree(root / "data", target)
(stage / "scripts").mkdir()
copy = shutil.copy(root / "scripts" / "verify.py", stage / "scripts")
tools = runpy.run_path(str(copy))
file = target / "code44.txt"
data = file.read_bytes()
first = int(data[:44], 2)
one = first & -first
zero = (first + 1) & ~first
close = f"{first - one + zero:044b}\n".encode("ascii")

for fault, damaged in [
    ("alphabet", b"?" + data[1:]),
    ("truncation", data[:-1]),
    ("weight", b"0" * 44 + data[44:]),
    ("duplicate", data[:45] + data[:45] + data[90:]),
    ("distance", data[:45] + close + data[90:]),
]:
    file.write_bytes(damaged)
    child = subprocess.run([work / "check"], cwd=stage, capture_output=True, check=False)
    if child.returncode != 1:
        raise ValueError(("C++ accepted or crashed", fault))
    try:
        tools["test_code"](44, 2498, 2497)
    except ValueError:
        continue
    raise ValueError(("Python accepted", fault))
file.write_bytes(data)
for file_name, verify, field, index in [
    ("counting.json", "counting", "rows", 3),
    ("duals.json", "duals", "certificates", 0),
]:
    path = target / file_name
    table = json.loads(path.read_text())
    if field == "rows":
        table[field][index][3] -= 1
    else:
        table[field][index]["fee"] = 0
    path.write_text(json.dumps(table))
    try:
        tools[verify]()
    except ValueError:
        continue
    raise ValueError(("Python accepted", field))
shutil.rmtree(stage)
print("Both checkers rejected five damaged witnesses. Python rejected two false bounds.")
