"""Run the independent verifier in isolation and compare its complete output."""
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def demand(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    here = Path(__file__).resolve().parent
    files = sorted(here.rglob("*.py"))
    demand({p.name for p in files} == {"check.py", "verify.py"} and len(files) == 2,
           "unexpected source file set")
    stats = {}
    for path in files:
        tree = ast.parse(path.read_bytes(), filename=path.name)
        nodes = list(ast.walk(tree))
        bare = sum(isinstance(n, ast.Assert) for n in nodes)
        floats = sum(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in nodes)
        divisions = sum(isinstance(n, ast.Div) for n in nodes)
        demand(bare + floats + divisions == 0, f"non-exact operation or bare assertion in {path}")
        stats[path.name] = dict(assertions=bare, float_literals=floats, true_divisions=divisions)
    modes = ("-I -B", "-I -O -B", "-I -B -W error")
    results = {}
    baseline = None
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="4", PYTHONDONTWRITEBYTECODE="1")
    for mode in modes:
        run = subprocess.run([sys.executable, *mode.split(), "verify.py"], cwd=here,
                             capture_output=True, env=env, check=False)
        demand(run.returncode == 0 and not run.stderr, f"{mode} failed: {run.stderr!r}")
        if baseline is None:
            baseline = run.stdout
        demand(run.stdout == baseline, f"stdout differs under {mode}")
        results[mode] = dict(returncode=run.returncode, stderr_bytes=len(run.stderr),
                             stdout_bytes=len(run.stdout),
                             stdout_sha256=hashlib.sha256(run.stdout).hexdigest())
    report = json.loads(baseline)
    demand(report["status"] == "pass" and report["total"] == sum(report["checks"].values()),
           "missing verification evidence")
    data = dict(ast=stats, modes=results, byte_identical=True, verification=report)
    encoded = (json.dumps(data, sort_keys=True, indent=2) + "\n").encode("utf-8")
    target = here.joinpath("mode_checks.json")
    if sys.argv[1:] == ["--record"]:
        target.write_bytes(encoded)
    else:
        demand(len(sys.argv) == 1, "expected zero arguments or --record")
    demand(target.read_bytes() == encoded, "sealed mode report differs")
    print(f'{report["total"]} checks per mode, three identical outputs, zero bare assertions')


if __name__ == "__main__":
    main()
