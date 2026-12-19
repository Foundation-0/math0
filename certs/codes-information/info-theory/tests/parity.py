"""Regenerate the suite, check the public inventory and compare all six runs."""
import ast
from collections import Counter
from hashlib import sha256
from pathlib import Path
import resource
import subprocess
import sys

DATA = Path("data/certificates.itc")
DIGEST = "562a69830fa0930ab171e9fd0fd45c80732818616107eacb6c42fbf2cb4a67aa"
FLAGS = (("-I", "-B"), ("-I", "-O", "-B"),
         ("-I", "-B", "-W", "error"), ("-I", "-O", "-B", "-W", "error"))
INVENTORY = dict(dmc=5, dpi=2, fano=3, farkas=17, fourfun=2, huffman=4,
                 ingleton=1, kraft=5, nonlinear=1, pentagon=1, pinsker=4,
                 sandwich=4, shannon=4, subspace=6, theta=2, zy=1)


def run(command, expected):
    result = subprocess.run(command, capture_output=True, check=False)
    if result.returncode or result.stderr or result.stdout != expected:
        raise RuntimeError(f"{command!r} failed, {result.stderr!r}, {result.stdout[:128]!r}")


def custom_inputs():
    command = [sys.executable, *FLAGS[-1], "python/generate.py"]
    path = Path("build/custom.itc")
    for args, body in [
        ("cover 3 3 5 6", "farkas custom 3 3 2 3 3 5 6 0 0 1 0 1 1 -2 0 0 0 1 0 0 1 0 1"),
        ("shannon 2 1/3 1/2 2/3", "shannon custom 2 0 1/3 1/2 2/3 1/6 1/3 1/6"),
    ]:
        data = f"ITC1 1\n{body}\n".encode("ascii")
        run(command + args.split(), data)
        path.write_bytes(data)
        for binary in ["build/verify", "build/verify-san"]:
            run([binary, path], (sha256(data).hexdigest()+"\n").encode("ascii"))
    for args in ["cover 3 1 2", "shannon 2 1 1 20000001/10000000"]:
        check = subprocess.run(command + args.split(), capture_output=True, check=False)
        if check.returncode != 1 or check.stdout or not check.stderr.startswith(b"cannot certify"):
            raise ValueError("invalid input was not rejected cleanly")


def main():
    for path in [*Path("python").glob("*.py"), *Path("tests").glob("*.py")]:
        for node in ast.walk(ast.parse(path.read_bytes())):
            if isinstance(node, ast.Assert) or (
                isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
            ):
                raise ValueError(f"unexpected statement or literal in {path}:{node.lineno}")
    data = DATA.read_bytes()
    actual = Counter(row.split()[0] for row in data.decode("ascii").splitlines()[1:])
    if actual != INVENTORY or sha256(data).hexdigest() != DIGEST:
        raise ValueError("reference inventory or digest mismatch")
    run([sys.executable, *FLAGS[-1], "python/generate.py"], data)
    expected = (DIGEST + "\n").encode("ascii")
    for flags in FLAGS:
        run([sys.executable, *flags, "python/verify.py", DATA], expected)
    for binary in ["build/verify", "build/verify-san"]:
        run([binary, DATA], expected)
    if sys.platform.startswith("linux"):
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        if not 0 < peak < 250*1024:
            raise ValueError("verification RSS over budget")
        print(f"regeneration and parity peak {peak} KiB")
    custom_inputs()
    print(f"{sum(actual.values())} records, {len(actual)} kinds, 4 Python + 2 C runs")
    print(DIGEST)


if __name__ == "__main__":
    main()
