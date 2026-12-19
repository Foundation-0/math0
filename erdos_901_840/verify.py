"""Replay the certificate from a pinned text file of nonnegative integers."""

import ast
import json
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import contacts
import defect
import peak
import profiles
import tests

DIGEST = "501e3163689582f7b949842fbae83fce402efc9b753408fb53efdcb749112293"


def audit():
    for path in HERE.glob("*.py"):
        for node in ast.walk(ast.parse(path.read_bytes())):
            if isinstance(node, ast.Assert):
                raise ValueError(f"Assertion in {path.name}")
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                raise ValueError(f"Inexact literal in {path.name}")
            if isinstance(node, ast.Name) and node.id in {"float", "complex"} and path.name != "verify.py":
                raise ValueError(f"Inexact conversion in {path.name}")


def run(path):
    audit()
    raw = (HERE / "certificate.json").read_bytes()
    cert = json.loads(raw)
    canonical = json.dumps(cert, separators=(",", ":"), sort_keys=True).encode() + b"\n"
    if raw != canonical or sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Noncanonical or damaged certificate")
    checks = contacts.verify(cert["contacts"])
    checks += profiles.verify(cert["profiles"])
    checks += defect.verify(cert["defect"])
    checks += peak.verify(cert["peak"], peak.read(path))
    extra = profiles.crosscheck(cert["profiles"]) + defect.crosscheck(cert["defect"])
    extra += tests.exhaustive()
    print(f"Certificate SHA-256 {DIGEST}")
    print(f"Checks {checks}, crosschecks {extra}, executable mutations rejected {tests.mutations()}")
    print("Property B lower bounds", [data["m"]+1 for data in cert["contacts"].values()])
    print("Convolution bound", cert["peak"]["ratio"])


if __name__ == "__main__":
    run(*sys.argv[1:])
