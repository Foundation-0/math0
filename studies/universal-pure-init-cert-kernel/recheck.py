"""Guarded rebuild in a disposable local directory. Supply the resource guard as argument one."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import select
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def guarded(args, directory, env, guard):
    busy = ("POOL_FULL", "INSUFFICIENT_CPU_RAM", "HIGH_MEMORY_PRESSURE",
            "COMPETING_LEAN_PROCESS", "HEAVY_LEAN_CONFLICT", "COMPETING_HEAVY_LOADER")
    for attempt in range(60):
        code, output = launch(args, directory, env, guard)
        if code == 0:
            return output.splitlines()
        if not any(output.startswith("ERROR[" + name + "]") for name in busy):
            print(output, file=sys.stderr)
            raise SystemExit(f"Guarded check failed with status {code}")
        if attempt == 0:
            print("Waiting for a resource slot", flush=True)
        select.poll().poll(5000)
    raise SystemExit("The guard could not admit this check")


def launch(args, directory, env, guard):
    cmd = ["python3", "-I", "-B", guard, "--exec", "--pool", "lean", "--min-mem-gib", "8",
           "--timeout-seconds", "600", "--", *args]
    output = Path(directory, "result.txt")
    with output.open("wb") as log, subprocess.Popen(cmd, cwd=directory, env=env, stdout=log,
                                                    stderr=subprocess.STDOUT) as p:
        timer = select.poll()
        while p.poll() is None:
            # Keep a margin for the monitor, guard and sampling interval.
            try:
                kids = Path(f"/proc/{p.pid}/task/{p.pid}/children").read_text().split()
                for pid in kids:
                    pages = int(Path(f"/proc/{pid}/statm").read_text().split()[1])
                    if pages * os.sysconf("SC_PAGE_SIZE") > 925000 * 1024:
                        os.kill(int(pid), signal.SIGKILL)
            except (FileNotFoundError, ProcessLookupError, IndexError):
                pass
            timer.poll(20)
    return p.returncode, output.read_text(encoding="utf-8")


def dependencies(work, compiler, env, guard, records):
    expected = records["core"]["dependencies"]["output"]
    targets = [s.split("'")[1] for s in expected]
    Path(work,"Dependencies.lean").write_text("import CoreCertKernel\n" +
        "".join(f"#print axioms {target}\n" for target in targets) +
        "example : CoreCert.gramCheck.check ⟨2, -1, 2, -1/2, 1/2⟩ = false := by decide +kernel\n",
        encoding="utf-8")
    if guarded([*compiler, "Dependencies.lean"], work, env, guard) != expected:
        raise ValueError("foundation dependencies changed")


def check():
    if len(sys.argv) not in (2,3) or (len(sys.argv) == 3 and sys.argv[2] != "--corpus"):
        raise SystemExit("Usage: recheck.py GUARD_PATH [--corpus]")
    guard = str(Path(sys.argv[1]).resolve(strict=True))
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    audit = runpy.run_path(str(ROOT / "audit_lean_corpus.py"))
    revised = runpy.run_path(str(ROOT / "compatibility.py"))["revised"]
    records = json.loads((ROOT / "checks.json").read_bytes())
    core = (ROOT / "CoreCertKernel.lean").read_bytes()
    if sha256(core).hexdigest() != records["core"]["compile"]["source"]:
        raise ValueError("core source drift")
    with TemporaryDirectory(dir=ROOT) as work:
        env = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", LEAN_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", LEAN_PATH=work, TMPDIR=work)
        compiler = ["lean", "-j1", "-M", "1500", "-DwarningAsError=true"]
        version = guarded(["lean", "--version"], work, env, guard)
        if not version or records["commit"] not in version[0]:
            raise ValueError("wrong compiler revision")
        Path(work,"CoreCertKernel.lean").write_bytes(core)
        guarded([*compiler, "-o", "CoreCertKernel.olean", "CoreCertKernel.lean"], work, env, guard)
        output = guarded([str(Path.home()/".local/bin/leanchecker"), "--fresh", "-v", "CoreCertKernel"],
                work, env, guard)
        if output != records["core"]["fresh"]["output"]:
            raise ValueError("unexpected kernel replay target")
        dependencies(work, compiler, env, guard, records)
        if "--corpus" in sys.argv:
            for name, rec in records["modules"].items():
                file = name + ".lean"
                source = audit["locate"](file).read_bytes()
                if sha256(source).hexdigest() != rec["original"]["sha256"]:
                    raise ValueError(name + " input drift")
                data = revised(name, source.decode()).encode()
                if sha256(data).hexdigest() != rec.get("revised",rec["original"])["sha256"]:
                    raise ValueError(name + " revision drift")
                Path(work, file).write_bytes(data)
                print("Checking", name, flush=True)
                guarded([*compiler, file], work, env, guard)
    print("Rebuild passed")


if __name__ == "__main__":
    check()
