"""Fault injection. All mutations use stdin or temporary copies. No release file is altered."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROGRAMS = ("verify_hr3519.py","independent_recheck.py")
RAW = ROOT.joinpath("claims.json").read_bytes()
ORIGINAL = json.loads(RAW)


def encode(data):
    return (json.dumps(data,sort_keys=True,separators=(",",":"))+"\n").encode()


def candidates():
    for key in ORIGINAL:
        d = deepcopy(ORIGINAL)
        del d[key]
        yield "drop "+key,encode(d)
    edits = [
        ("universal_gap",2),("first_rank",3),("tail_b",601),("delete_through",10),
        ("thresholds",2,10),("thresholds",3,14),("orbits",1,155),("sweeps",0,0,3963),
        ("sweeps",1,1,1),("lines",0,1,0),("lines",4,2,7),("examples",2,3,124),
        ("examples",1,4,29),("examples",3,2,3766),("edges",0,1,0),("edges",10,3,-1),
        ("edges",20,4,12),("edges",13,ORIGINAL["edges"][12]),("edges",1,[0,1,2,3]),
        ("edges",10,[7,8,9,10,11]),("rank_rows",0,1,1),("rank_rows",3,1,5),
        ("rank_rows",6,0,10),("rank_rows",7,1,7),("rank_rows",50,1,-1),
        ("rank_rows",300,1,100),("rank_rows",593,1,428),("rank_rows",593,0,599),
        ("rank_rows",1,0,True),("rank_rows",1,1,None),("rank_rows",0,1,"2"),
        ("thresholds",0,False),("extra",1)]
    for path in edits:
        d = deepcopy(ORIGINAL)
        target = d
        for part in path[:-2]:
            target = target[part]
        target[path[-2]] = path[-1]
        yield repr(path),encode(d)
    for field in ("edges","rank_rows","lines"):
        d = deepcopy(ORIGINAL)
        d[field].pop()
        yield "truncate "+field,encode(d)
    yield "duplicate key",b'{"universal_gap":3,'+RAW[1:]
    yield "fractional",RAW.replace(b'"first_rank":2',b'"first_rank":2.0')
    yield "NaN",RAW.replace(b'"tail_b":600',b'"tail_b":NaN')
    yield "truncated bytes",RAW[:-15]
    yield "invalid utf8",b'\xff'


def invoke(name,root,candidate=None):
    command = [sys.executable,"-I","-O","-B","-W","error",name]
    if candidate is not None:
        command.append("--candidate")
    return subprocess.run(command,cwd=root,input=candidate,capture_output=True,timeout=300,
                          env=dict(os.environ,CUDA_VISIBLE_DEVICES=""))


def attacks(name,root):
    for label,raw in candidates():
        if raw == RAW:
            raise ValueError("empty mutation "+label)
        yield label,invoke(name,ROOT,raw)
    for field,change,reseal in [
            ("SHA256SUMS",b"\n",False),("R4.json",b" ",False),
            ("CLAIMS_SPEC.md",b"changed",True),("claims.json",b" ",True),
            (name,b"\nif False: x = 1 / 2\n",True),
            (name,b"\nif False: x = 1.5\n",True),
            (name,b"\nif False: assert False\n",True)]:
        manifest = ROOT.joinpath("SHA256SUMS").read_text(encoding="ascii")
        entries = [line[66:] for line in manifest.splitlines()]
        for item in entries+["SHA256SUMS"]:
            shutil.copyfile(ROOT.joinpath(item),root.joinpath(item))
        with root.joinpath(field).open("ab") as f:
            f.write(change)
        if reseal:
            records = [sha256(root.joinpath(x).read_bytes()).hexdigest()+"  "+x+"\n" for x in entries]
            root.joinpath("SHA256SUMS").write_text("".join(records),encoding="ascii")
        yield "installed "+field+repr(change),invoke(name,root)


def main():
    failures = 0
    for name in PROGRAMS:
        control = invoke(name,ROOT,RAW)
        if control.returncode or control.stderr or not control.stdout.startswith(b"PASS "):
            raise ValueError("positive control failed")
        killed = survivors = crashes = 0
        with tempfile.TemporaryDirectory(prefix="fault-") as tmp:
            for label,proc in attacks(name,Path(tmp)):
                if proc.returncode==1 and proc.stdout.startswith(b"REJECT ") and not proc.stderr:
                    killed += 1
                    continue
                if proc.returncode==0:
                    survivors += 1
                else:
                    crashes += 1
                print("FAIL",label,proc.returncode,proc.stdout,proc.stderr)
        print(name,"killed",killed,"survivors",survivors,"crashes",crashes)
        failures += survivors+crashes
    return int(failures != 0)


if __name__=="__main__":
    sys.exit(main())
