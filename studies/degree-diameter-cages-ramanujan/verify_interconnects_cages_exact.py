"""Offline, CPU-only audit. Python standard library and a C11 compiler."""
import ast
from copy import deepcopy
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))

from graph_core import (RES, load, dump, digest, need, adjacency, measures, c_input,
                        claims, compile_c)
import degree
import expanders
import cages
from inventory import graphs, selected, check_names, CHECKS
from metrics import audit, csv_text
from spectra import certify, sturm, tails


def same(a,b,reason):
    need(dump(a)==dump(b),reason)


def syntax_checks():
    paths = sorted(ROOT.glob("*.py")) + sorted((ROOT/"degree_src").rglob("*.py"))
    for path in paths:
        tree = ast.parse(path.read_bytes(),filename=str(path))
        need(not any(isinstance(node,ast.Assert) for node in ast.walk(tree)), "bare assert")
        need(not any(isinstance(node,ast.Constant) and type(node.value) is float
                     for node in ast.walk(tree)), "floating literal")
    src = (ROOT/"MooreBounds.lean").read_text(encoding="utf8")
    need(re.findall(r"^import .*",src,re.M)==["import Init"],"Lean imports")
    need(not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide|Mathlib)\b",src),"Lean token")
    print(f"source audit: {len(paths)} Python files, 0 bare asserts, 0 float literals. Lean tokens clean, kernel build recorded in README")


def check_spec(doc,stats,stored,exe):
    sd,adj,blocks,reps = expanders.spectral_graph(doc)
    bip = stats["bipartite"]
    if doc["directed"]:
        bip = measures(sd,adj,exe)["bipartite"]
    cert = certify(sd,adj,bip,stored["factors"],blocks,reps)
    same(cert,stored,"spectral record mismatch")


def check_metric(doc,stats,spec,metric,bb):
    result = audit(doc,stats,spec,metric["bisection"]["side"],bb)
    same(metric,result,"distance or cut record mismatch")


def check_graph(doc,folder,bfs):
    need(set(doc)=={"id","directed","n","edges","claims","label","baseline","construction"}
         | ({"minima"} if doc["id"] in cages.QC else set()), "graph schema")
    a = adjacency(doc)
    stats = measures(doc,a,bfs)
    same(doc["claims"],claims(stats),"BFS claim")
    CHECKS[folder](doc)
    return a,stats


def mutations(bfs,bb):
    failed = []
    def reject(label,fn):
        try:
            fn()
        except ValueError:
            failed.append(label)
        else:
            raise RuntimeError("accepted mutation "+label)
    doc = load(RES/"expanders"/"mss_k44.json")
    def modify(path,value):
        out = deepcopy(doc)
        p = out
        for part in path[:-1]:
            p = p[part]
        p[path[-1]] = value
        return out
    for name,edge in [("loop",[0,0]), ("duplicate",doc["edges"][1]),
                      ("out of range",[0,doc["n"]]), ("reversed",doc["edges"][0][::-1]),
                      ("boolean vertex",[False,9])]:
        bad = modify(["edges",0],edge)
        reject(name, lambda:adjacency(bad))
        if name not in ("reversed","boolean vertex"):
            p = subprocess.run([bfs],input=c_input(bad),capture_output=True,check=False)
            need(p.returncode==2,"C accepted bad graph")
            failed.append("C "+name)
    reject("missing edge",lambda:check_graph(modify(["edges"],doc["edges"][1:]),"expanders",bfs))
    for k in ("degree","diameter","girth"):
        bad = modify(["claims",k],doc["claims"][k]+1)
        reject(k,lambda:check_graph(bad,"expanders",bfs))
    bad = modify(["construction","voltage",0,0],1)
    reject("voltage",lambda:expanders.verify_special(bad))
    altered = deepcopy(doc)
    # Relabel two vertices. All graph invariants survive, the lift labeling does not.
    perm = [1,0]+list(range(2,doc["n"]))
    altered["edges"] = sorted(sorted([perm[u],perm[v]]) for u,v in doc["edges"])
    reject("switched labels",lambda:check_graph(altered,"expanders",bfs))
    for k in ("order","wiki_order"):
        vt = load(RES/"degree_diameter"/"vt_directed_3_4.json")
        vt["baseline"][k] -= 1
        reject(k,lambda:degree.verify_special(vt))
    vt["baseline"]["wiki_order"] += 1
    vt["construction"]["cycles"][0][0].reverse()
    reject("group generator",lambda:degree.verify_special(vt))
    qc = load(RES/"cages"/"qc_3_4_g8.json")
    qc["minima"]["stopping"]["weight"] -= 1
    reject("stopping minimum",lambda:cages.verify_special(qc))
    spec = load(RES/"ramanujan_sturm"/"mss_k44.json")
    metric = load(RES/"metrics"/"mss_k44.json")
    stats = measures(doc,adjacency(doc),bfs)
    for k,change in [
        ("factor coefficient",lambda o:o["factors"][1][0].__setitem__(0,7)),
        ("factor exponent",lambda o:o["factors"][0].__setitem__(1,9)),
        ("Walsh block",lambda o:o["proof"]["blocks"][0].__setitem__(0,1)),
        ("Sturm signs",lambda o:o["sturm"][0]["variations"].__setitem__(0,77)),
        ("tail count",lambda o:o["strict_outside"].__setitem__(1,1)),
        ("threshold",lambda o:o.__setitem__("threshold_squared",11)),
        ("endpoint",lambda o:o["at_boundary"].__setitem__(1,7)),
        ("gap",lambda o:o["gap"][0].__setitem__(0,23)),
        ("Hashimoto",lambda o:o["hashimoto"]["factors"][0][0].__setitem__(0,0)),
        ("Ramanujan flag",lambda o:o.__setitem__("ramanujan",False))]:
        result = deepcopy(spec)
        change(result)
        reject(k,lambda:check_spec(doc,stats,result,bfs))
    ordinary = load(RES/"degree_diameter"/"slim_5.json")
    altered = load(RES/"ramanujan_sturm"/"slim_5.json")
    altered["factors"][1][0][0] -= 1
    reject("trace disagreement",lambda:check_spec(ordinary,{"bipartite":False},altered,bfs))
    for k in ("upper","lower","minimum_proved","side"):
        bad = deepcopy(metric)
        bad["bisection"][k] = [] if k=="side" else -1
        reject("cut "+k,lambda:check_metric(doc,stats,spec,bad,bb))
    reject("repeated polynomial",lambda:sturm([1,2,1]))
    t = tails(sturm([-8,0,1]),8)
    need(t["boundary"]==[1,1] and t["strict"]==[0,0],"irrational endpoints")
    need(tails(sturm([-9,0,1]),8)["strict"]==[1,1],"both exterior intervals")
    print("negative mutations rejected",len(failed),", ".join(failed))


def verify():
    syntax_checks()
    from obstruction import arithmetic
    same(load(RES/"moore_obstruction.json"),arithmetic(),"Moore obstruction")
    records, spectra = [],set()
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        bfs,bb = Path(tmp)/"bfs",Path(tmp)/"bisect"
        compile_c("bfs.c",bfs)
        compile_c("bisect_proof.c",bb)
        degree.audit_search(bfs)
        for folder,doc in graphs():
            name = doc["id"]
            a,stats = check_graph(doc,folder,bfs)
            spec = None
            if selected(doc,a):
                spec = load(RES/"ramanujan_sturm"/(name+".json"))
                check_spec(doc,stats,spec,bfs)
                spectra.add(name)
            metric = load(RES/"metrics"/(name+".json"))
            check_metric(doc,stats,spec,metric,bb)
            records.append((folder,doc,metric,spec))
            print(doc["label"],name,doc["n"],stats["degree"],stats["diameter"],stats["girth"],
                  "cut bounds",metric["bisection"]["lower"],metric["bisection"]["upper"],
                  "tails",spec["strict_outside"] if spec else "-",flush=True)
        check_names("ramanujan_sturm",spectra)
        check_names("metrics",[doc["id"] for _,doc,_,_ in records])
        need(len({doc["id"] for _,doc,_,_ in records})==len(records),"ID collision")
        summary = csv_text(records).encode()
        need(summary==(RES/"summary.csv").read_bytes(),"summary differs")
        mutations(bfs,bb)
    print("OBSTRUCTION split cyclic extension and opposite-center smoothing replays passed")
    print("PASS",len(records),"graphs",len(spectra),"spectra",
          sum(bool(s and s["ramanujan"]) for _,_,_,s in records),"Ramanujan",
          sum(m["bisection"]["minimum_proved"] for _,_,m,_ in records),"minimum bisections",
          sum(m["bisection"]["expansion_proved"] for _,_,m,_ in records),"exact expansion constants")
    print("summary SHA256",hashlib.sha256(summary).hexdigest())


if __name__ == "__main__":
    verify()
