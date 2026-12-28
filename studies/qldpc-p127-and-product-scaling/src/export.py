"""Write exact support tables for Lean and dense binary witness strings."""
import json
import math
import sys
from pathlib import Path


def table(name, rows):
    body = ",\n  ".join(str(row) for row in rows)
    return f"def {name} : Array (List Nat) := #[\n  {body}]\n"


def export(path, base):
    code = json.loads(Path(path).read_bytes())
    n, w = code["n"], code["w"]
    u, v = (code["logical_witnesses"][key] for key in "XZ")
    with Path(base + ".bits").open("wb") as out:
        for indices in (u, v):
            raw = bytearray(b"0") * n
            for q in indices:
                raw[q] = 49
            out.write(raw + b"\n")
    ns = "Sparse" + str(n) + "W" + str(w)
    text = f"namespace {ns}\n\ndef n : Nat := {n}\ndef k : Nat := {code['k']}\n"
    if "multiplier" in code:
        m = math.isqrt(n // 2)
        h = code["H_X"]
        f = [[x//m for x in h[i*m] if x < m*m] for i in range(m)]
        t = [[x%m for x in h[j] if x >= m*m] for j in range(m)]
        text += f"def m : Nat := {m}\ndef rows : Nat := m*m\n"
        text += table("factor", f) + table("dual", t)
        text += """
def H_X (r : Nat) : List Nat :=
  let i := r / m
  let j := r % m
  (factor[i]!.map (fun a => a*m+j)) ++ (dual[j]!.map (fun b => m*m+i*m+b))

def H_Z (r : Nat) : List Nat :=
  let i := r / m
  let j := r % m
  (factor[i]!.map (fun a => j*m+a)) ++ (dual[j]!.map (fun b => m*m+b*m+i))
"""
    else:
        text += f"def rows : Nat := {len(code['H_X'])}\n"
        for key in ("H_X", "H_Z"):
            text += table(key+"Data", code[key])
            text += f"def {key} (r : Nat) : List Nat := {key}Data[r]!\n"
    text += f"\ndef logical_witnesses : List Nat × List Nat :=\n  ({u},\n   {v})\n\nend {ns}\n"
    Path(base + ".lean").write_text(text)


if __name__ == "__main__":
    export(*sys.argv[1:])
