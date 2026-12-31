"""Deterministic three-mode verification. Only --write changes the seals."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SCRIPTS = ("search_lonely_runner_spectrum.py","verify_lonely_runner_spectrum.py",
           "mutate_lonely_runner_spectrum.py","run_r4.py")
REPORT = "REPORT.md"
INPUTS = SCRIPTS + ("MANUSCRIPT.md",REPORT,
                   "witnesses.txt","sources/PRIOR_ART_SURVEY.md",
                   "sources/PROVENANCE.md")
MODES = (("-I","-B"), ("-I","-O","-B"), ("-I","-B","-W","error"))
RECEIPT = "R4_RECEIPT.json"
SUMS = "SHA256SUMS.txt"


def lint(source, name):
    tree = ast.parse(source, filename=name)
    for n in ast.walk(tree):
        if (isinstance(n,(ast.Div,ast.Assert)) or
                isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)) or
                isinstance(n,ast.Call) and (getattr(n.func,"id","") in ("float","complex")
                                         or getattr(n.func,"attr","") in ("float","complex","truediv"))):
            raise ValueError(f"forbidden arithmetic or assertion in {name}")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inputs():
    if sorted(x.name for x in ROOT.glob("*.py")) != sorted(SCRIPTS):
        raise ValueError("check exact script inventory")
    for path in SCRIPTS:
        lint(ROOT.joinpath(path).read_bytes(),path)
    return {n:digest(ROOT.joinpath(n).read_bytes()) for n in INPUTS}


def execute(mode, file):
    run = subprocess.run([sys.executable,*mode,str(ROOT.joinpath(file)),"--check"],
                         capture_output=True,check=False,cwd=ROOT)
    if run.returncode or run.stderr:
        sys.stderr.buffer.write(run.stderr)
        raise RuntimeError(f"{file} failed in {mode}")
    return run.stdout


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    group = parser.add_mutually_exclusive_group()
    for option in ("--write","--check"):
        group.add_argument(option, action="count", default=0)
    args = parser.parse_args()
    if max(args.write, args.check) > 1:
        parser.error("duplicate option")
    hashes = inputs()
    baseline = None
    for mode in MODES:
        outcome = tuple(execute(mode, script) for script in SCRIPTS[1:3])
        if baseline is None:
            baseline = outcome
        if outcome != baseline:
            raise RuntimeError("mode parity failure")
    verified, tested = map(json.loads,baseline)
    if tested["survivors"] or tested["misattributed"] or tested["total"] != sum(tested["tested"].values()):
        raise RuntimeError("mutations failed")
    if hashes != inputs():
        raise RuntimeError("inputs changed")
    obj = {"modes":MODES,"ast_checked":SCRIPTS,"inputs":hashes,"verification":verified,
           "mutations":tested,"output_hashes":list(map(digest,baseline))}
    data = (json.dumps(obj,sort_keys=True,indent=2)+"\n").encode()
    manifest = {**hashes,RECEIPT:digest(data)}
    sums = "".join(f"{v}  {k}\n" for k,v in sorted(manifest.items())).encode()
    for file, content in ((RECEIPT,data),(SUMS,sums)):
        target = ROOT.joinpath(file)
        if args.write:
            target.write_bytes(content)
        if target.read_bytes() != content:
            raise ValueError("seal mismatch in "+file)
    print("PASS 3 modes, byte parity, checksums,",tested["total"],"mutants rejected")


if __name__ == "__main__":
    main()
