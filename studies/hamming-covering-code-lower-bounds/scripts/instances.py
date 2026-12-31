"""Match each displayed inequality, including its baseline, to a Lean theorem."""
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
file = root / "lean" / "Cubes.lean"
src = file.read_text(encoding="utf8")
start = "/- Numerical instances. -/"
base, sep, tail = src.partition(start)
out = [start, "#print axioms bound", "#print axioms certify", ""]
names = []
for line in (root / "data" / "bounds.tsv").read_text(encoding="ascii").splitlines()[1:]:
    q,n,r,old,new,l,h,d = map(int,line.split())
    name = f"K_{q}_{n}_{r}"
    names.append(name)
    out.extend([
        "set_option maxHeartbeats 3000000 in",
        f"theorem {name} : {old} < {new} ∧ Lower {q} {n} {r} {new} :=",
        f"  ⟨by decide, certify {q} {n-3} {r} {l} {h} {d} {new-1} (by decide +kernel) (by decide +kernel)⟩",
        f"#print axioms {name}", ""
    ])
if not names or len(names) != len(set(names)):
    raise ValueError("missing or duplicate theorem names")
result = base + "\n".join(out + ["end Cubes", ""])
if sys.argv[1:] == ["--write"]:
    file.write_text(result, encoding="utf8")
elif sys.argv[1:]:
    raise ValueError("expected --write or no arguments")
elif result != src:
    raise ValueError("the Lean instances differ from the data")
print(f"{len(names)} distinct Lean instances match bounds.tsv")
