"""Replay the first accepted point in each successful cyclic search."""
import json
from pathlib import Path
import runpy
import subprocess
import sys

derive = runpy.run_path("src/lifts.py")["expressions"]
templates, choices, patterns = (json.loads(Path("data", key+".json").read_bytes())
                                for key in ("parents", "coordinates", "patterns"))
print("code,requested_floor,draws,tested,without_four_cycles")
for tag, settings in sorted(choices.items()):
    p = patterns[tag]["period"]
    n, k, _ = map(int, tag.split("-"))
    forms, _, count = derive(templates[settings["template"]], n//p)
    edges = [[i, j, *v] for i, row in enumerate(forms["X"]+forms["Z"]) for j, v in row]
    header = [n//p, len(forms["X"]), len(forms["Z"]), len(edges), count, p,
              settings["floor"], settings["limit"], settings["seed"], settings["unit"]]
    data = "".join(" ".join(map(str, row))+"\n" for row in [header, *edges])
    out = subprocess.check_output([sys.argv[1]], text=True, input=data)
    draws, tested, no_squares, dim, *point = map(int, out.split())
    if dim != k or point != settings["point"]:
        raise ValueError(tag)
    print(tag, settings["floor"], draws, tested, no_squares, sep=",", flush=True)
