"""CPU tests. Compile in a temporary directory and never run a proof assistant."""
import ast
from copy import deepcopy
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import resource
from runpy import run_path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
DATA = ROOT / "codes"
TEST = ROOT / "tests"
verify = run_path(str(SRC/"verify.py"))
write = run_path(str(SRC/"product.py"))["write_product"]


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("accepted mutation")


def control(exe):
    raw = (TEST/"p61.txt").read_bytes()
    need(sha256(raw).hexdigest() == "af20bf8b7659564f3e76ec65f37f3ef56918b3eed58fd0145ccabdb8ee6c1961",
         "control matrix")
    out = subprocess.check_output([exe, "19", "0", "10", "0", "1"], input=raw)
    need(out == (TEST/"p61.expected").read_bytes(), "positive control")
    support = sorted(map(int, out.splitlines()[0].split()[1:]))
    rows = [list(map(int, r.split())) for r in raw.splitlines()[1:]]
    x, z = rows[:244], rows[244:]
    phase = [49, 6, 20, 2, 26]
    dual = sorted((q//61 ^ 1)*61+(phase[q//122]-q) % 61 for q in support)
    verify["audit"](dict(n=610, k=122, w=8, rank_X=244, rank_Z=244, H_X=x, H_Z=z,
                         upper_X=19, upper_Z=19, logical_witnesses=dict(X=dual, Z=support)))
    print("weight-19 control passed")


def brute_check(data):
    # Directly enumerate all supports below distance four on a 200-bit product.
    for key in ("X", "Z"):
        rows = data["H_"+key]
        packed, eliminate = verify["packed"], verify["eliminate"]
        need(len(eliminate(map(packed, rows))) == data["rank_"+key], "dense rank")
        cols = list(map(packed, verify["transpose"](rows, data["n"])))
        need(all(cols) and len(set(cols)) == len(cols), "small cycle")
        values = set(cols)
        need(all((a ^ b) not in values for a, b in combinations(cols, 2)), "triple")
        need(data["d_"+key] == 4, "tiny distance")


def products(work):
    for w in (6, 8):
        for p in (5, 7, 11):
            receipt = work/"small.search"
            code = work/"small.json"
            receipt.write_bytes(subprocess.check_output(
                [work/"layers", str(w), str(p), "2"], stderr=subprocess.DEVNULL))
            write(receipt, code)
            data = json.loads(code.read_bytes())
            verify["audit"](data)
            verify["product"](data, work/"gaps")
            if p == 5:
                brute_check(data)
            # Exhaust every seed without rotation or minimum-layer reductions.
            m = p*(p//2)
            h, _ = verify["check_square"](data["H_X"], m, False)
            weights = []
            for rows in (h, verify["transpose"](h, m)):
                basis = list(verify["images"](rows, p, w == 6))
                for seed in range(1, 1 << (p-int(w == 6))):
                    vector = [0]*(p//2)
                    for j, image in enumerate(basis):
                        if (seed >> j) & 1:
                            vector = [a ^ b for a, b in zip(vector, image)]
                    weights.append(sum(a.bit_count() for a in vector))
            need(min(weights) == data["d_X"], "full kernel enumeration")
            bad = deepcopy(data)
            bad["H_X"][0][0] = bad["H_X"][0][1]
            reject(verify["audit"], bad)
            bad = deepcopy(data)
            bad["rank_X"] += 1
            bad["rank_Z"] -= 1
            reject(verify["product"], bad, work/"gaps")
            # The gap verifier must find a word if the cutoff is too high.
            lines = [f"{p} {p//2} {min(weights)+1} {int(w == 6)}"]
            for rows in (h, verify["transpose"](h, m)):
                lines.extend(" ".join(map(str, r)) for r in verify["images"](rows, p, w == 6))
            run = subprocess.run([work/"gaps"], input="\n".join(lines), text=True,
                                 capture_output=True, check=False)
            need(run.returncode and "shorter kernel word" in run.stderr, "false bound")
    print("six product controls passed")


def rectangle():
    doc = json.loads((DATA/"p127.json").read_bytes())
    verify["audit"](doc)
    search = run_path(str(SRC/"rectangle.py"))
    need(search["shorten"]() == doc["logical_witnesses"]["Z"], "witness replay")
    need(search["expand"]() == (doc["H_X"], doc["H_Z"]), "reconstruction")
    for key in "XZ":
        bad = deepcopy(doc)
        bad["logical_witnesses"][key] = bad["H_"+key][0]
        bad["upper_"+key] = 8
        reject(verify["audit"], bad)
    bad = deepcopy(doc)
    bad["H_X"][0][0] -= 1
    reject(verify["audit"], bad)
    bad = deepcopy(doc)
    bad["logical_witnesses"]["Z"][0] -= 1
    reject(verify["audit"], bad)
    print("rectangle controls passed")


def artifacts(work):
    export = run_path(str(SRC/"export.py"))["export"]
    for name in ("w6", "w8", "p127"):
        path = DATA/(name+".json")
        export(path, str(work/name))
        for ext in (".bits", ".lean"):
            need((work/(name+ext)).read_bytes() == (DATA/(name+ext)).read_bytes(), "export")
        doc = json.loads(path.read_bytes())
        bits = (DATA/(name+".bits")).read_text().splitlines()
        need(len(bits) == 2, "binary directions")
        for vector, key in zip(bits, "XZ"):
            need(len(vector) == doc["n"] and set(vector) == {"0", "1"}, "binary size")
            need([i for i, c in enumerate(vector) if c == "1"] == doc["logical_witnesses"][key],
                 "binary support")
        del doc
        if name != "p127":
            write(DATA/(name+".search"), work/"regenerated")
            need((work/"regenerated").read_bytes() == path.read_bytes(), "product replay")
    print("sparse and dense exports passed")


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    for path in SRC.glob("*.py"):
        need(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))),
             "bare assertion")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ("layers", "gaps", "exclude"):
            subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", "-Wall", "-Wextra",
                            "-Werror", SRC/(name+".cpp"), "-o", work/name], check=True)
        products(work)
        rectangle()
        control(work/"exclude")
        artifacts(work)
    print("PASS")


if __name__ == "__main__":
    main()
