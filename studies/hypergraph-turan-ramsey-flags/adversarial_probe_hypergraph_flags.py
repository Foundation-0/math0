#!/usr/bin/env python3
"""Black-box CLI attacks. No imports from the target. Run from the study directory.
Optional arguments: target verifier and certificate directory. A successful
harness run reports all outcomes, including escapes, without masking crashes.
Defaults: the verifier and certificates next to this script."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROGRAM = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/"verify_hypergraph_flags.py"
DATA = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else ROOT/"certificates"
MODES = ["-I"] + (["-O"] if sys.flags.optimize else []) + ["-B"]
if "error" in sys.warnoptions:
    MODES += ["-W","error"]


def require(cond, message):
    if not cond:
        raise ValueError(message)


def encode(o):
    return json.dumps(o,ensure_ascii=True,separators=(",",":"),sort_keys=True).encode("ascii")


def cases():
    seeds = {p.name[:3]:json.loads(p.read_bytes()) for p in DATA.glob("*.json")}
    pending = []
    def add(name,base,payload,category="format"):
        raw = payload if type(payload) is bytes else encode(payload)
        require(raw != encode(seeds[base]),name)
        pending.append((name,base,category,raw))
    def edit(name, path, value, base="G03", category="format"):
        doc = deepcopy(seeds[base])
        loc = doc
        steps = [int(x) if x.isdecimal() else x for x in path.split(".")]
        for step in steps[:-1]:
            loc = loc[step]
        loc[steps[-1]] = value
        add(name,base,doc,category)
    def replace(name,before,after):
        src = encode(seeds["G03"])
        require(before in src,name)
        add(name,"G03",src.replace(before,after,1))

    replace("escaped duplicate denominator",b'"denominator":4',br'"denominat\u006fr":0,"denominator":4')
    replace("duplicate claim inside claims",b'"models":4',b'"models":0,"models":4')
    replace("escaped duplicate nested flag type",b'"type":{',br'"ty\u0070e":false,"type":{')
    replace("duplicate description",b'"description":',b'"description":[],"description":')
    replace("nested negative infinity",b'"vertices":1',b'"vertices":-Infinity')
    replace("subnormal exponent in Q",b'[3,-3]',b'[3,-3e-999999]')
    replace("exponent all zero in vertex",b'[[0,1]]',b'[[0E+00000,1]]')
    replace("negative zero decimal weight",b'"weight":"1"',b'"weight":-0.0')
    replace("integer string in type",b'"vertices":1',b'"vertices":"1"')
    replace("NUL after property",b'"bound":',b'"bound"\x00:')
    replace("invalid surrogate UTF8",b'"bound":',b'"\xed\xa0\x80":')
    replace("nested array limit",b'"vertices":1',b'"vertices":'+b'['*1500+b'1'+b']'*1500)
    replace("two concatenated texts",b'{"blocks"',b'{}{"blocks"')
    for name,loc,val in [
        ("newline after fraction","bound","1/4\n"),
        ("newline after integer","objective.0.weight","1\n"),
        ("negative zero with LF","claims.min_slack","-0\n"),
        ("newline in construction weight","construction.weights.1","1/2\n"),
        ("newline in claimed value","construction.claimed_density","1/4\n"),
        ("newline in identifier","id","G03_goodman_n3\n"),
        ("unpaired low surrogate","title","bad\udcaa"),
        ("unpaired high surrogate","construction.description","\ud800"),
        ("fraction CRLF","bound","1/4\r\n"),
        ("space-like slash","bound","1\u20444"),
        ("unicode fraction digits","bound","１/４"),
        ("leading denominator zero","bound","1/04"),
        ("denominator with sign","bound","1/+4"),
        ("rational as array","bound",["1","4"]),
        ("division by zero","construction.weights.0","1/0"),
        ("denominator one","objective.1.weight","1/1"),
        ("embedded zero byte","claims.min_slack","0\x00"),
        ("negated denominator","objective.0.weight","-1/-1"),
        ("zero rational at min","claims.min_slack","0/7"),
        ("oversize decimal integer string","bound","9"*5000),
        ("bool type cardinality","blocks.0.type.vertices",True),
        ("bool as flag point","blocks.0.flags.1.0.0",False),
        ("bool as target vertex","objective.0.graph.edges.0.1",True),
        ("bool as diagonal part","construction.pattern_edges.1.0",True),
        ("bool as recursive part","construction.recursive_parts",[False]),
        ("bool as Q denominator","blocks.0.Q.denominator",True),
        ("true weight","objective.0.weight",True),
        ("null rank","claims.psd_ranks.0",None),
        ("structured rank","claims.psd_ranks.0",[1,2]),
        ("array digest","claims.slack_digest",[]),
        ("flag dict","blocks.0.flags.1",{"0":[0,1]}),
        ("hidden type uniformity","blocks.0.type",{"edges":[],"vertices":1,"uniformity":3}),
        ("dual triangle","blocks.0.Q",{"denominator":4,"upper":[[3,-3],[3]],"lower":[[0],[1,0]]}),
        ("square nonsymmetric rows","blocks.0.Q.upper",[[3,-3],[7,3]]),
        ("extra upper column","blocks.0.Q.upper",[[3,-3,0],[3]]),
        ("empty row underflow","blocks.0.Q.upper",[[3,-3],[]]),
        ("fractional Q in list","blocks.0.Q.upper.1.0",[3,1]),
        ("root as string","blocks.0.flags.1.0.0","0"),
        ("untrusted model whitelist","claims",dict(seeds["G03"]["claims"],targets=[0,7])),
        ("recursion and clique","construction.recursive_parts",[1]),
        ("repeated part edge","construction.pattern_edges",[[0,0],[0,0],[1,1]]),
        ("noninteger part count","construction.parts","2"),
        ("weights as object","construction.weights",{"0":"1/2","1":"1/2"}),
        ("substitute false sharpness field","construction",dict(seeds["G03"]["construction"],sharp=False)),
        ("hidden extra objective graph key","objective.1.graph",{"vertices":3,"edges":[],"induced":False}),
    ]:
        edit(name,loc,val)
    for name,loc,val,base in [
        ("boolean zero type","blocks.0.type.vertices",False,"G01"),
        ("boolean forbidden point","forbidden.0.edges.0.0",False,"G01"),
        ("false as tight count","claims.tight_models",True,"H02"),
        ("recursive duplicate","construction.recursive_parts",[0,1,1,2,3,4,5],"H04"),
        ("iteration clash","construction.pattern_edges",[[0,0,0]],"H04"),
        ("weight as nested list","construction.weights.0",["1/6"],"H04"),
        ("illegal repeated vertex triple","blocks.1.flags.1.0",[0,0,3],"H02"),
        ("wrong fixed edge under relabelling","blocks.2.flags.0",[[0,2]],"G01"),
        ("nonminimal tail representative","blocks.0.flags.4",[[0,2],[1,2]],"G04"),
        ("type isomorphic root permutation","blocks.2.type.edges",[[0,1]],"G02"),
        ("two fixed labels identified","blocks.1.flags.2",[[0,2]],"G01"),
        ("drop forbidden vertex","forbidden.0.vertices",3,"H02"),
        ("twisted induced weight","objective.0.weight","-1/2","G04"),
        ("one-bit density perturbation","construction.claimed_density","16777217/33554432","G01"),
        ("forbidden triangle via loop","construction.pattern_edges",[[0,1],[1,1]],"G01"),
        ("clique hidden in recursive fiber","construction.recursive_parts",[0],"G01"),
    ]:
        edit(name,loc,val,base)
    for name,mat in [
        ("first zero pivot coupling",[[0,1],[1]]),
        ("both diagonals vanish",[[0,-1],[0]]),
        ("negative determinant unit",[[10**60-1,10**60],[10**60+1]]),
        ("negative last Schur pivot",[[1,1],[0]]),
    ]:
        edit(name,"blocks.0.Q",dict(denominator=1,upper=mat),category="PSD")
    edit("Schur zero row with later coupling","blocks.2.Q",
         dict(denominator=1,upper=[[1,1,0],[1,1],[4]]),"G01","PSD")
    edit("two null diagonals after elimination","blocks.1.Q",
         dict(denominator=1,upper=[[1,0,1,1],[1,0,0],[1,0],[1]]),"G01","PSD")
    # Recalculate metadata for omissions on the all-tight Goodman example.
    for name,represented in [("skip empty target",[4,6,7]),("double count triangle",[0,4,7,7])]:
        obj = deepcopy(seeds["G03"])
        obj["claims"].update(models=len(represented),tight_models=len(represented),
                             slack_digest=sha256("".join(f"{w}:0;" for w in represented).encode()).hexdigest())
        add(name,"G03",obj,"coverage")
    for name,loc,val in [
        ("invent N1 priority","novelty","N1"),("invent provisional priority","novelty","N2_provisional"),
        ("false theorem title","title","Every colouring has monochromatic triangle density at least 1/2"),
        ("false sharpness note","notes","This proves the new Ramsey K4 value 1/4."),
        ("description claims complete graph","construction.description","all red K_n"),
        ("ID collision with Ramsey","id",seeds["G05"]["id"]),
    ]:
        edit(name,loc,val,category="attribution")
    scaled = deepcopy(seeds["G03"])
    scaled["bound"] = scaled["construction"]["claimed_density"] = "1/2"
    scaled["blocks"][0]["Q"]["denominator"] = 2
    for t in scaled["objective"]:
        t["weight"] = "2"
    add("double unannounced objective and bound","G03",scaled,"attribution")
    fake = deepcopy(seeds["G01"])
    for field in ("title","id","notes"):
        fake[field] = seeds["G02"][field]
    add("Mantel data attributed to Turan","G01",fake,"attribution")
    return pending


def main():
    records = []
    known = {m["mutant_sha256"] for m in json.loads((ROOT/"mutation_report.json").read_bytes())["mutants_detail"]}
    seen = set()
    with TemporaryDirectory() as d:
        path = Path(d)/"challenge.json"
        def run(raw):
            path.write_bytes(raw)
            return subprocess.run([sys.executable,*MODES,str(PROGRAM),str(path)], cwd=d,
                                  stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=False)
        tests = cases()
        for base in sorted({b for _,b,_,_ in tests}):
            result = run(next(DATA.glob(base+"*.json")).read_bytes())
            require(result.returncode == 0 and not result.stderr and json.loads(result.stdout)["all_pass"],"baseline "+base)
        for name,base,category,raw in tests:
            h = sha256(raw).hexdigest()
            require(h not in seen and h not in known, name)
            seen.add(h)
            result = run(raw)
            reason = ""
            if result.stderr or not result.stdout:
                outcome = "crash"
                reason = result.stderr.decode("utf-8","replace").strip().splitlines()[-1] if result.stderr else "no output"
            else:
                report = json.loads(result.stdout)
                entry, = report["certificates"]
                require(entry["sha256"] == h, name)
                if result.returncode == 1 and not report["all_pass"] and entry["status"] == "FAIL" and entry.get("error"):
                    outcome,reason = "caught",entry["error"][:180]
                elif result.returncode == 0 and report["all_pass"] and entry["status"] == "PASS":
                    outcome = "escape"
                else:
                    raise ValueError("inconsistent response: "+name)
            records.append(dict(test=name,seed=base,category=category,sha256=h,exit=result.returncode,
                                outcome=outcome,reason=reason,child_stderr_bytes=len(result.stderr)))
    tally = {key:sum(x["outcome"] == key for x in records) for key in ("caught","escape","crash")}
    require(len(records) >= 40, "too few cases")
    print(json.dumps(dict(total=len(records),results=records,**tally),sort_keys=True,indent=1))


if __name__ == "__main__":
    main()
