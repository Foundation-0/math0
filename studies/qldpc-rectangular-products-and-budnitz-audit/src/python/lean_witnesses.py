"""Generate the concrete certificate section of Pairs.lean from sparse logicals."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
MARKER = "-- Concrete witnesses from data/witnesses.json"


def generate(entries):
    yield MARKER
    yield "namespace Pairs"
    yield "set_option maxHeartbeats 4000000"
    yield "set_option maxRecDepth 10000"
    for name, entry in sorted(entries.items()):
        w, p, *params = entry["spec"]
        if any(type(n) is not int for n in entry["spec"]) or p <= 0:
            raise ValueError("invalid period or shifts")
        if name != f"w{w}p{p}" or (w, len(params)) not in ((6, 4), (8, 6)):
            raise ValueError("unsupported template")
        family = "six" if w == 6 else "eight"
        t = tuple(params + [0]*(6-len(params)))
        yield ""
        yield f"def {name} : Code := {family}.instantiate {p} {t}"
        d = len(entry["X"])
        for key in ("X", "Z", "dualX", "dualZ"):
            if any(type(q) is not int or q < 0 for q in entry[key]):
                raise ValueError("invalid coordinate")
            row = [divmod(q, p) for q in entry[key]]
            yield f"def {name}_{key} : Row := {row}"
        yield f"theorem {name}_certificate : {name}.certified {d} {name}_X {name}_Z := by"
        yield f"  apply Code.sound (dx := {name}_dualX) (dz := {name}_dualZ)"
        yield "  decide +kernel"
        yield f"#print axioms {name}_certificate"
    yield ""
    yield "end Pairs"


if __name__ == "__main__":
    witnesses = ROOT / "data/witnesses.json"
    source = ROOT / "lean/Pairs.lean"
    data = json.loads(witnesses.read_text())
    data["w6p155"] = json.loads((ROOT/"data/optimal.json").read_text())
    section = "\n".join(generate(data)) + "\n"
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.write(section)
    elif sys.argv[1:]:
        raise SystemExit("Usage: lean_witnesses.py [--emit]")
    else:
        before, marker, body = source.read_text().partition(MARKER)
        if marker + body != section:
            raise SystemExit("Witness file and formal certificates differ")
        print(f"Matched {len(data)} formal certificates to the witness file")
