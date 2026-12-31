"""Render the concrete Lean statements directly from the JSON support lists."""
import json
from fractions import Fraction
import sys
from pathlib import Path


def mask(row):
    return hex(sum(1 << i for i in row))


def block(a, stats):
    n, k, d, w = [a[key] for key in ("n", "k", "d", "w")]
    rows = a["checks"]
    out = [f"namespace N{n}K{k}D{d}"]
    for side in "XZ":
        bits = ",\n  ".join(map(mask, rows[side]))
        out.append(f"def h{side} : List Nat := [\n  {bits}]")
        out.append(f"def v{side} : Nat := {mask(a['witness'][side])}")
    rx, rz = stats["ranks"]
    cx, cz = stats["cols"]
    if a["dx"] != d or a["dz"] != d:
        raise ValueError("sector mismatch")
    ratio = Fraction(k*d*d, n)
    goals = {
        "ratio": f"score {n} {k} {d} {ratio.numerator} {ratio.denominator}",
        "orthogonal": "orth hX hZ = true",
        "weights": f"checks {n} {w} {cx} {cz} {stats['degree']} hX hZ = true",
        "triX": "triangular (echelon hX) = true",
        "triZ": "triangular (echelon hZ) = true",
        "ranks": f"rank hX = {rx} ∧ rank hZ = {rz} ∧ dimension {n} hX hZ = {k}",
        "witnessX": f"logical {n} {d} hX hZ vX = true",
        "witnessZ": f"logical {n} {d} hZ hX vZ = true",
    }
    for name, goal in goals.items():
        out.append(f"theorem {name} : {goal} := by decide +kernel")
        out.append(f"#print axioms {name}")
    out.extend([
        f"theorem bases : HasRank hX {rx} ∧ HasRank hZ {rz} :=",
        "  ⟨rankCertificate _ _ triX ranks.1, rankCertificate _ _ triZ ranks.2.1⟩",
        "#print axioms bases",
        "theorem nontrivial : ¬rowSpace hX vX ∧ ¬rowSpace hZ vZ := by",
        "  constructor",
        "  · exact outside _ _ triX (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp witnessX).2)",
        "  · exact outside _ _ triZ (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp witnessZ).2)",
        "#print axioms nontrivial",
    ])
    out.append(f"end N{n}K{k}D{d}")
    return "\n".join(out)


def measures(obj):
    def rank(rows):
        basis = {}
        for r in rows:
            v = int(mask(r), 16)
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if v:
                basis[v.bit_length()] = v
        return len(basis)
    x, z = [obj["checks"][t] for t in "XZ"]
    def degree(rr):
        return max(sum(j in row for row in rr) for j in range(obj["n"]))
    return dict(ranks=[rank(x), rank(z)], cols=[degree(x), degree(z)], degree=degree(x+z))


if __name__ == "__main__":
    path = Path("lean/Frontier.lean")
    marker = "-- BEGIN DATA\n"
    source = path.read_text().split(marker)[0] + marker
    for file in sorted(Path("data/codes").glob("*.json")):
        obj = json.loads(file.read_bytes())
        source += block(obj, measures(obj)) + "\n\n"
    source += "end Frontier\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(source)
    elif source != path.read_text():
        raise ValueError("Lean source out of sync")
