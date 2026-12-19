"""Write the finite dual witness with integer masses, as used in Dual311.lean."""
from pathlib import Path
import json

a, b = 215217015056249937, 200000000000000000
unit = 6 * (a-b) * b**14
total = unit * 10**21
# Solve the two duration constraints exactly, after rounding four free masses.
early = (a**15 - 3*b**15) * 2 * 10**21
short = (a**10 - 2*b**10) * 3 * b**5 * 10**21
m3 = 11271420296107884895 * unit
m4 = 287834507584034725068 * unit
m5 = 114792792275615204585 * unit
m6 = 53000371892085060623 * unit
rows = [
    [9, "20202020231231", early],
    [9, "202020202312312", short-early-m3-m4-m5],
    [9, "202020202313231", m3],
    [9, "222222202312312", m4],
    [9, "220222202312312", m5],
    [10, "202020202231231", m6],
    [10, "220220220231231", total-short-m6],
]
sixths = [0,2,3,5,6,8,9,11]
table = [[next(x for x in sixths if x and x!=y and x!=z and
               x!=y+z and x+z!=y and x+y!=z)
          for z in sixths] for y in sixths]
witness = {
    "sixths": sixths,
    "next": table,
    "ratio": [a,b],
    "test_rate": [8127213450919989,10**16],
    "total": total,
    "support": rows
}
Path(__file__).with_name("dual.json").write_text(json.dumps(witness,indent=2)+"\n")
