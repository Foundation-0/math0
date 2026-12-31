"""Match the three text inputs to the constants in the kernel proofs."""
import ast
from pathlib import Path
import re
import sys

folder = Path(__file__).resolve().parent
src = (folder / "Spherical.lean").read_text(encoding="utf-8")


def check(value, label):
    if not value:
        raise SystemExit("audit failed for " + label)


def extract(name):
    found = re.findall(r"^def " + name + r" : [^\n]+? := (.*(?:\n  .*)*)", src, re.M)
    check(len(found) == 1, name)
    return list(map(int, re.findall(r"-?\d+", found[0])))


def text_rows(filename):
    return [list(map(int, line.split())) for line in
            (folder / filename).read_text(encoding="ascii").splitlines()]


def data():
    check(re.findall(r"^import (.*)$", src, re.M) == ["Init"], "imports")
    points = text_rows("points.txt")
    check(all(len(v) == 4 for v in points), "coordinate width")
    check(sum(points, []) == sum((extract("code"+str(n)) for n in [16, 32, 64]), []),
          "shell data")
    data_rows = text_rows("factors.txt")
    check(len(data_rows) == 65, "matrix data")
    for i in range(1, 6):
        check(extract("d"+str(i))+extract("w"+str(i)) == data_rows[i-1], "weight")
    for i in range(60):
        check(extract("v"+str(i)) == data_rows[i+5], "Gram row")
    check(extract("reps") == list(range(60)), "order")
    for k, flag, *rest in text_rows("duals.txt"):
        name = ("dc" if flag else "hc")+str(k)
        check(extract(name) == [k]+rest, "dual")
        check("def "+name+" : Dual := ⟨"+str(k)+", "+str(bool(flag)).lower()+"," in src,
              "domain")
    for filename in ("oracle_a.py", "oracle_b.py"):
        tree = ast.parse((folder / filename).read_bytes())
        for node in ast.walk(tree):
            check(not isinstance(node, ast.Assert), "assertion")
            if isinstance(node, ast.Constant):
                check(not isinstance(node.value, (float, complex)), "literal")
    print("Certificate inputs agree with Lean")


def proof_log(log):
    expected = re.findall(r"^#print axioms (\w+)$", src, re.M)
    check(len(expected) == len(set(expected)) == 24, "proof inventory")
    checked = set()
    for name, result in re.findall(r"'Sphere\.(\w+)' (.*axioms.*)", log):
        if result != "does not depend on any axioms":
            match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", result)
            check(match is not None, "axiom report")
            check(set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                  name)
        checked.add(name)
    check(set(expected) == checked, "missing proof reports")
    print("Checked", len(checked), "axiom reports")


if len(sys.argv) == 1:
    data()
else:
    proof_log(Path(sys.argv[1]).read_text(encoding="utf-8"))
