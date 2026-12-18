"""Replay the two frozen solvers on corrupted copies, never on edited originals."""
import ast
import contextlib
import io
import os
from pathlib import Path
import re
import runpy
from tempfile import TemporaryDirectory


def demand(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def audit():
    for file in Path(".").glob("*.py"):
        tree = ast.parse(file.read_text())
        for expr in ast.walk(tree):
            if (isinstance(expr, ast.Assert) or
                isinstance(expr, ast.Constant) and type(expr.value).__name__ in {"float","complex"} or
                isinstance(expr, ast.Name) and expr.id in {"float","complex","eval","exec"}):
                raise ValueError((file, expr.lineno))
            if file.name == "integer.py":
                demand(not isinstance(expr, ast.Div), "integer division discipline")
    root = Path("..")
    lean = [f for f in root.rglob("*.lean") if ".lake" not in f.parts]
    demand(len(lean) == 8, ("lean sources", len(lean)))
    for file in lean:
        text = file.read_text()
        if file.name == "Challenge.lean":
            text = text.replace(":=\n  by sorry\n", ":=\n")
        demand(not re.search(r"\b(sorry|axiom|admit|native_decide|sorryAx)\b", text), file)
    for file in list(root.rglob("*.sh")) + list(root.rglob("*.yaml")) + list(root.rglob("*.md")):
        demand(not re.search(r"/(?:home|Users|opt)/", file.read_text()), file)
    demand(not any(f for f in root.rglob("*.pyc") if ".lake" not in f.parts) and
           not any(f for f in root.rglob("__pycache__") if ".lake" not in f.parts), "cache")
    challenge = (root/"Challenge.lean").read_text()
    defs = (root/"Erdos1082"/"Defs.lean").read_text()
    demand(challenge.startswith(defs[:defs.rindex("end Erdos1082")]), "Defs.lean prefix of Challenge.lean")
    tail = defs + (root/"Erdos1082"/"Internal"/"Tail.lean").read_text()
    ceiling = (root/"Erdos1082"/"Internal"/"Ceiling.lean").read_text()
    for line in Path("tails.tsv").read_text().splitlines()[1:]:
        d,n,m,steps = line.split("\t")
        expr = ",".join("("+pair+")" for pair in steps.split())
        demand(f"def row{d} : List Step := [{expr}]\n" in tail, d)
        demand(f"valid {d} {n} {m} row{d} = true := by decide +kernel" in tail, ("row",d))
    for line,d in zip(Path("ceiling.tsv").read_text().splitlines()[1:],(1,1,2,0),strict=True):
        n,m,bias,bonus,_,_,_,cuts = line.split("\t")
        expr = ",".join(cuts.split())
        demand(f"check 12 {n} {m} {d} {bias} {bonus} 0 {m} 0 [{expr}] = true" in ceiling,n)
    for row,d in zip(Path("affine.tsv").read_text().splitlines()[1:],(1,2,2,0),strict=True):
        n,m,cut = row.split("\t")
        expr = ",".join(cut.split())
        demand(f"check 11 {n} {m} {d} {int(not d)} {int(bool(d))} 0 {m} 0 [{expr}] = true" in ceiling,n)
    demand("witness 0 112 [20,19,17,15,13,11,8,5,3,1,0] = true" in ceiling, "witness")


def corruptions(source):
    for i,line in enumerate(source[1:],1):
        head, data = line.rsplit("\t",1)
        steps = data.split()
        for j, pair in enumerate(steps):
            l,a = map(int,pair.split(","))
            changed = steps.copy()
            changed[j] = f"{l-1},{a}"
            copy = source.copy()
            copy[i] = head+"\t"+" ".join(changed)
            yield copy, "radius", i, j
        changed = steps.copy()
        changed[-1] = changed[-1].split(",")[0]+",1"
        copy = source.copy()
        copy[i] = head+"\t"+" ".join(changed)
        yield copy, "terminal", i, len(steps)


def controls():
    original = Path.cwd()
    tables = Path("tails.tsv").read_text().splitlines()
    old = Path("ceiling.tsv").read_bytes()
    expectation = Path("expected.log").read_text()
    for file in ["rational.py","integer.py"]:
        solved = runpy.run_path(file)
        rejected = 0
        with TemporaryDirectory(dir=".") as temp:
            os.chdir(temp)
            try:
                Path("ceiling.tsv").write_bytes(old)
                Path("affine.tsv").write_bytes((original/"affine.tsv").read_bytes())
                target = Path("tails.tsv")
                target.write_text("\n".join(tables)+"\n")
                with contextlib.redirect_stdout(io.StringIO()) as good:
                    runpy.run_path(str(original/file),run_name="__main__")
                demand(good.getvalue()==expectation,"positive control")
                for altered,kind,i,j in corruptions(tables):
                    target.write_text("\n".join(altered)+"\n")
                    try:
                        with contextlib.redirect_stdout(io.StringIO()):
                            solved["tails" if file=="rational.py" else "verify_tails"]()
                    except ValueError as error:
                        demand(str(error) in {"shift","slope","quadratic","tail first slope",
                               "tail second slope","tail quadratic","tail conclusion",
                               "insufficient terminal mass"},(file,kind,i,j,error))
                        rejected += 1
                    else:
                        raise ArithmeticError((file,kind,i,j,"unexpected acceptance"))
            finally:
                os.chdir(original)
        demand(rejected == 166, (file,rejected))
        print(file, "PASS 160 unit decrements of L and 6 terminal undercharges rejected")


if __name__ == "__main__":
    controls()
    audit()
    print("PASS Lean table parity, no proof holes, core floats, bare assertions or bytecode")
