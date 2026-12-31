"""Render the concrete Lean statements directly from the JSON support lists."""
import json
import csv
from fractions import Fraction
import sys
from pathlib import Path


def mask(row):
    return hex(sum(1 << i for i in row))


def block(a, stats, point):
    n,k,d,w,p = a["n"],a["k"],a["distance"]["d"],point["w"],point["period"]
    b = n//p
    rows = a["checks"]
    out = [f"namespace N{n}K{k}D{d}"]
    for side in "XZ":
        bits = ",\n  ".join(map(mask, rows[side]))
        out.append(f"def h{side} : List Nat := [\n  {bits}]")
        out.append(f"def v{side} : Nat := {mask(a['distance'][side]['witness'])}")
    rx, rz = stats["ranks"]
    cx, cz = stats["cols"]
    if any(a["distance"][side]["value"] != d for side in "XZ"):
        raise ValueError("sector mismatch")
    ratio = Fraction(k*d*d, n)
    target={8:100,7:65,6:40,5:16}[w]
    sign=">" if k*d*d>target*n else "≤"
    with open("results/comparison.csv") as src:
        row=next(r for r in csv.DictReader(src) if (n,k,d)==tuple(int(r[t]) for t in "nkd"))
    prior, peers=map(int,(row["prior_sums"], row["other_sums"]))
    goals = {
        "threshold": f"{k} * {d}^2 {sign} {target} * {n}",
        "capacity": f"{k} > {peers} ∧ {peers} ≥ {prior} ∧ {k} * {d}^2 > {peers} * {d}^2",
        "budget": f"{n} ≤ 1000 ∧ {w} ≤ 8 ∧ {d} ≤ 40",
        "ratio": f"score {n} {k} {d} {ratio.numerator} {ratio.denominator}",
        "orthogonal": "orth hX hZ = true",
        "intersections": "pairTest hX hZ = true",
        "weights": f"checks {n} {w} {cx} {cz} {stats['degree']} hX hZ = true",
        "rotates": f"closedRows {p} {b} hX = true ∧ closedRows {p} {b} hZ = true",
        "proofX": f"triangular (echelon hX) = true ∧ rank hX = {rx} ∧ orbit {n} {p} {b} {d} hX hZ vX = true",
        "proofZ": f"triangular (echelon hZ) = true ∧ rank hZ = {rz} ∧ orbit {n} {p} {b} {d} hZ hX vZ = true",
    }
    for name, goal in goals.items():
        out.append(f"theorem {name} : {goal} := by decide +kernel")
        out.append(f"#print axioms {name}")
    out.extend([
        "theorem evenOverlap : ∀ x ∈ hX, ∀ y ∈ hZ, weight 24 (x &&& y) = 0 ∨ weight 24 (x &&& y) = 2 :=",
        "  pairwise hX hZ intersections",
        "#print axioms evenOverlap",
        f"theorem invariantX : ∀ v, rowSpace hX v → rowSpace hX (spin {p} {b} v) :=",
        f"  spinPreserves {p} {b} _ rotates.1",
        "#print axioms invariantX",
        f"theorem invariantZ : ∀ v, rowSpace hZ v → rowSpace hZ (spin {p} {b} v) :=",
        f"  spinPreserves {p} {b} _ rotates.2",
        "#print axioms invariantZ",
        f"theorem allX : ∀ i, i < {p} → logical {n} {d} hX hZ (iterate (spin {p} {b}) vX i) = true :=",
        f"  orbitSound {n} {p} {b} {d} hX hZ vX proofX.2.2",
        "#print axioms allX",
        f"theorem allZ : ∀ i, i < {p} → logical {n} {d} hZ hX (iterate (spin {p} {b}) vZ i) = true :=",
        f"  orbitSound {n} {p} {b} {d} hZ hX vZ proofZ.2.2",
        "#print axioms allZ",
        f"theorem ranks : rank hX = {rx} ∧ rank hZ = {rz} ∧ dimension {n} hX hZ = {k} := by",
        "  exact combine _ _ _ _ _ _ proofX.2.1 proofZ.2.1 rfl",
        "#print axioms ranks",
        f"theorem witnessX : logical {n} {d} hX hZ vX = true := allX 0 (by decide)",
        "#print axioms witnessX",
        f"theorem witnessZ : logical {n} {d} hZ hX vZ = true := allZ 0 (by decide)",
        "#print axioms witnessZ",
        f"theorem bases : HasRank hX {rx} ∧ HasRank hZ {rz} :=",
        "  ⟨rankCertificate _ _ proofX.1 proofX.2.1, rankCertificate _ _ proofZ.1 proofZ.2.1⟩",
        "#print axioms bases",
        "theorem nontrivial : ¬rowSpace hX vX ∧ ¬rowSpace hZ vZ := by",
        "  constructor",
        "  · exact outside _ _ proofX.1 (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp witnessX).2)",
        "  · exact outside _ _ proofZ.1 (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp witnessZ).2)",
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
    path = Path("lean/CyclicChecks.lean")
    marker = "-- BEGIN DATA\n"
    source = path.read_text().split(marker)[0] + marker
    points = json.loads(Path("data/points.json").read_bytes())
    for file in sorted(Path("data/codes").glob("*.json")):
        obj = json.loads(file.read_bytes())
        source += block(obj, measures(obj),points[file.stem]) + "\n\n"
    source += "end CyclicChecks\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(source)
    elif source != path.read_text():
        raise ValueError("Lean source out of sync")
