"""Write an Init-only Lean 4.37.1 certificate skeleton after exact validation."""

import json
import sys
import runpy
import math
from fractions import Fraction
from pathlib import Path


def render(obj):
    check = runpy.run_path(str(Path(__file__).with_name("verify.py")))["check"]
    check(obj)
    n, m, p = obj["shape"]
    lines = [
        "import Init",
        "namespace ExactProduct",
        f"def terms : Nat := {obj['rank']}",
    ]
    D = 1
    for k in "UVW":
        rows = [[Fraction(x) for x in row] for row in obj[k]]
        den = math.lcm(*(x.denominator for row in rows for x in row))
        D *= den
        values = [int(x * den) for row in rows for x in row]
        lines.extend(
            [f"def den{k} : Nat := {den}", f"def {k} : Array Int := #{values}"]
        )
    lines.append(f"""def entry (i j k : Nat) : Int :=
  ((List.range terms).map fun r =>
    U[r * {n * m} + i]! * V[r * {m * p} + j]! * W[r * {p * n} + k]!).sum

def errorAt (i j k : Nat) : Int :=
  entry i j k - (if i % {m} = j / {p} ∧ j % {p} = k / {n} ∧ k % {n} = i / {m}
    then {D} else 0)

def brent : Bool :=
  (List.range {n * m}).all fun i =>
    (List.range {m * p}).all fun j =>
      (List.range {p * n}).all fun k =>
        errorAt i j k {"% 2 " if obj["ring"] == "F2" else ""}== 0

-- Proof target for the external kernel checker.
def certificate : Prop := brent = true
end ExactProduct
""")
    return "\n".join(lines)


if __name__ == "__main__":
    Path(sys.argv[2]).write_text(render(json.loads(Path(sys.argv[1]).read_text())))
