"""Reproduce all nine paired runs in a disposable read-only release tree."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
PAIR = ("verify_hr3519.py", "independent_recheck.py")
MODES = (("-I","-B"), ("-I","-O","-B"), ("-I","-B","-W","error"))
MEMBERS = PAIR + ("SHA256SUMS", "claims.json", "CLAIMS_SPEC.md", "HR3519_ALL_RANKS_REPORT.md",
                  "PRIOR_ART_HR3519.md", "R4.json", "README.md", "mutate_hr3519.py", "run_r4.py")


def ensure(cond, message):
    if not cond:
        raise RuntimeError(message)


def snapshot(folder):
    return {p.name:(p.stat().st_mode,sha256(p.read_bytes()).hexdigest()) for p in folder.iterdir()}


def reproduce():
    records = []
    standard = None
    with tempfile.TemporaryDirectory(prefix="r4-") as tmp:
        root = Path(tmp)
        try:
            for name in MEMBERS:
                target = root.joinpath(name)
                shutil.copyfile(BASE.joinpath(name),target)
                target.chmod(0o444)
            root.chmod(0o555)
            ensure(not os.access(root,os.W_OK) and all(not os.access(f,os.W_OK) for f in root.iterdir()),
                   "Run as a nonprivileged user to test read-only permissions")
            before = snapshot(root)
            for cycle in range(1,4):
                for flags in MODES:
                    runs = {}
                    for name in PAIR:
                        p = subprocess.run([sys.executable,*flags,name],cwd=root,capture_output=True,
                                           env=dict(os.environ,CUDA_VISIBLE_DEVICES=""),timeout=300)
                        ensure(p.returncode==0 and not p.stderr and p.stdout.startswith(b"PASS "),
                               (name,p.returncode,p.stdout,p.stderr))
                        if standard is None:
                            standard = p.stdout
                        ensure(standard==p.stdout, "output mismatch")
                        runs[name] = dict(exit=p.returncode,stderr_bytes=len(p.stderr),
                                          stdout_sha256=sha256(p.stdout).hexdigest())
                        ensure(snapshot(root)==before, "read-only tree changed")
                    records.append(dict(repetition=cycle,flags=list(flags),checks=runs))
        finally:
            root.chmod(0o755)
    return dict(directory="0555",files="0444",unchanged=True,paired_passes=len(records),
                stdout=standard.decode("ascii"),runs=records)


if __name__=="__main__":
    ensure(sys.argv[1:] in ([],["--record"]), "usage: run_r4.py [--record]")
    output = (json.dumps(reproduce(),indent=2,sort_keys=True)+"\n").encode()
    path = BASE.joinpath("R4.json")
    if sys.argv[1:]:
        path.write_bytes(output)
    else:
        ensure(path.read_bytes()==output,"receipt mismatch")
    print("R4 PASS | 9/9 paired | 18/18 processes | read-only | identical stdout | no stderr")
