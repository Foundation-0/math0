"""Map rational points from logs/C210.txt to the C10 modular chart."""

from fractions import Fraction as F
from pathlib import Path
import json
import runpy

here = Path(__file__).resolve().parent
row = runpy.run_path(str(here.parent / "hunt/families.py"))["row"]
item = row(210, "210/187")
item.update(id="targeted-210", source="C210.gp rational factor with t=210/187")
u, r, s, t = [
    F(c)
    for c in (
        "1/7244567",
        "-26776025444/52483751017489",
        "-3059588/7244567",
        "33699444661687805294/380222050657517232263",
    )
]
for x, y in [
    (-722227289056, 35830730630828313278),
    (
        F(147627917552792740616, 5442889),
        F(1581402951616639572707233825486, 12698260037),
    ),
    (
        F(32901271621354585245944, 3969126001),
        F(10312519950224662586196766788278, 250058907189001),
    ),
]:
    item["points"].append([str(u * u * x + r), str(u**3 * y + s * u * u * x + t)])
item["rank"] = len(item["points"])
runpy.run_path(str(here.parent / "verify_torsquad_exact.py"))["verify_curve"](item)
print(json.dumps([item], indent=2))
