"""Run from the study root with a C++17 compiler and a standard Python installation."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile


def need(check, reason):
    if not check:
        raise RuntimeError(reason)


def lean_bindings(mixed, uniform, forest):
    source = Path("lean/Covering.lean").read_text("utf-8")
    public = re.findall(r"^theorem (\w+)", source, re.M)
    printed = re.findall(r"^#print axioms (\w+)", source, re.M)
    need(len(public) == 70 and sorted(public) == sorted(printed), "axiom report coverage")
    parts = []
    for row in mixed.decode().splitlines()[1:]:
        t,b,r,_,_,_,z,k,*_ = map(int,row.split())
        name = f"mixed_{t}_{b}_{r}"
        parts.append(f"theorem {name} : Bound {t} {b} {r} {z} :=\n"
                     f"  lower (box {t} {b}) {r} {k} {z-1} (by decide) (by decide) "
                     f"(by decide +kernel) (by decide +kernel)\n#print axioms {name}\n")
    need("\n".join(parts) in source, "mixed declarations")
    roots = {}
    for row in uniform.decode().splitlines()[1:]:
        q,n,r,_,_,z,m,*_ = map(int,row.split())
        name = f"uniform_{q}_{n}_{r}"
        roots[q,n,r] = (f"theorem {name} : Bound {q} {n} {r} {z} :=\n"
                        f"  finalBound (p := {n-m}) (r := {r}) (M := {z-1}) row_{q}_{n}_r "
                        f"(by decide +kernel)\n#print axioms {name}\n")
    bodies = []
    for row in forest.decode().splitlines()[1:]:
        a,b,c,path,rates,extra = row.split("\t")
        q,n,r = int(a),int(b),int(c)
        w = list(map(int,rates.split(",")))
        s = q-sum(map(int,path[1:]))
        name = f"row_{q}_{n}_{path}"
        proof = "(doneScore _ _ _)"
        for i in reversed(range((w[0]-1)//w[1]+1)):
            if extra == "-":
                rule = f"(push {name}{i} (by decide +kernel) (by decide +kernel))"
            else:
                scale,tax = extra.split(",")[i].split(":")
                rule = (f"(three (l := {scale}) (t := {tax}) (by decide +kernel) "
                        f"(by decide +kernel) (by decide +kernel))")
            proof = ("(branch (by decide +kernel) (by decide +kernel)\n  "
                     + proof + "\n  " + rule + ")")
        bodies.append(f"private theorem {name} : Score {s} {len(w)-1} {w[0]} "
                      f"(atCost {w}) :=\n  {proof}\n")
        if path == "r":
            bodies.append(roots.pop((q,n,r)))
    need(not roots and "\n".join(bodies) in source, "uniform declarations")
    print("Matched 64 statements, 272 weight lists and 70 axiom queries.")


def bad_inputs(blobs):
    changes = [(1, 1, 3, "18"), (1, 2, 5, "17"), (1, 3, 6, "381"),
               (1, 4, 7, "0"), (1, 6, 8, "771"), (1, 9, 9, "241"),
               (2, 1, 5, "269"), (2, 2, 3, "194"), (2, 3, 8, "0"),
               (3, 1, 4, "20408163253,1,1,1"), (3, 1, 5, "0:0"),
               (3, 2, 3, "r00")]
    for file_id, row, col, value in changes:
        lines = blobs[file_id].decode().splitlines()
        fields = lines[row].split("\t")
        need(fields[col] != value, "ineffective mutation")
        fields[col] = value
        lines[row] = "\t".join(fields)
        yield file_id, ("\n".join(lines)+"\n").encode()
    yield 1, blobs[1][:blobs[1].rindex(b"\n",0,-1)+1]
    yield 3, blobs[3][:-1]
    yield 0, blobs[0].replace(b"[1, 11, 3, 19, 32]",b"[1, 11, 3, 18, 32]")


def main():
    files = list(map(Path, ["evidence/baselines.json","data/mixed.tsv",
                           "data/uniform.tsv","data/tree.tsv"]))
    blobs = [p.read_bytes() for p in files]
    expected = blobs[1]+blobs[2]
    tests = list(bad_inputs(blobs))
    with tempfile.TemporaryDirectory(dir=".") as area:
        os.environ["TMPDIR"] = str(Path(area).resolve())
        binary = Path(area)/"oracle"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra","-Werror",
                        "verify/oracle.cpp","-o",binary],check=True)
        commands = [[binary]]
        for options in (["-I","-B"],["-I","-O","-B"],["-I","-B","-W","error"]):
            commands.append([sys.executable,*options,"verify/oracle.py"])
        for command in commands:
            proc = subprocess.run(command+files, capture_output=True, check=True)
            need(proc.stdout == expected and not proc.stderr, "nonidentical output")
            for i, bad in tests:
                need(bad != blobs[i], "bad test")
                temp = Path(area)/"mutant"
                temp.write_bytes(bad)
                args = files.copy()
                args[i] = temp
                trial = subprocess.run(command+args, capture_output=True)
                need(trial.returncode == 1 and not trial.stdout and
                     b"Traceback" not in trial.stderr, "mutation not rejected cleanly")
            label = "C++17" if len(command)==1 else "Python " + " ".join(command[1:-1])
            print(f"{label} matched all 64 rows and rejected {len(tests)} corruptions.")
    print("SHA-256 of stdout",hashlib.sha256(expected).hexdigest())
    lean_bindings(*blobs[1:])


if __name__ == "__main__":
    main()

