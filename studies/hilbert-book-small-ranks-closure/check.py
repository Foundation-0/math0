"""Build in a temporary directory, audit dependencies and replay the proofs."""

import ast
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
MODULES = ("BookCore", "BookRows", "BookEnergy", "BookUpper",
           "BookLower", "BookSpectrum", "BookThreshold", "BookSchur")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, env=None):
    return subprocess.run(args, cwd=ROOT, env=env, check=True,
                          stdout=subprocess.PIPE, text=True).stdout


def proofs(build):
    version = run("lean", "--version")
    if "version 4.36.0," not in version:
        raise RuntimeError(version)
    print(version.strip())
    env = dict(os.environ, LEAN_PATH=str(build))
    names = []
    for module in MODULES:
        path = ROOT / (module + ".lean")
        source = path.read_text()
        names.extend(re.findall(r"^theorem (\w+)", source, re.MULTILINE))
        print("Checking", module, flush=True)
        print(run("lean", "-DwarningAsError=true", "-o", build / (module + ".olean"),
                  path.name, env=env), end="")
    audit = build / "Dependencies.lean"
    audit.write_text("import BookSchur\n" + "".join(
        f"#print axioms SmallBook.{name}\n" for name in names))
    report = run("lean", "-DwarningAsError=true", audit, env=env)
    for name in names:
        match = re.search(rf"^'SmallBook\.{name}' (?:does not depend on any axioms"
                          r"|depends on axioms: \[([^\]]+)\])$", report, re.MULTILINE)
        if not match or (match[1] and not set(match[1].split(", ")) <= STANDARD):
            raise RuntimeError((name, report))
    print(len(names), "public theorem dependencies checked", flush=True)
    for module in MODULES:
        print(run("leanchecker", "-v", module, env=env), end="", flush=True)
    print(run("leanchecker", "-v", "--fresh", MODULES[-1], env=env), end="")


def oracle():
    tree = ast.parse((ROOT / "verify.py").read_text())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert) or (
                isinstance(node, ast.Constant) and isinstance(node.value, float)):
            raise RuntimeError(ast.dump(node))
    outputs = [run(sys.executable, "-I", "-B", *flags, "verify.py")
               for _ in range(3)
               for flags in ((), ("-O",), ("-W", "error"), ("-OO", "-W", "error"))]
    if len(set(outputs)) != 1:
        raise RuntimeError(outputs)
    print("12 identical oracle runs")
    print(outputs[0], end="")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        proofs(Path(tmp))
    oracle()
