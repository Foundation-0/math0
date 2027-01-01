"""Check two-sided distance decisions and falsify an unsafe pruning rule."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/cpp"
FLAGS = ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror"]


def compile_run(folder, solver):
    (folder / "distance.cpp").write_text(solver)
    exe = folder / "oracle"
    run([*FLAGS, "oracle.cpp", "-o", str(exe)], cwd=folder, check=True)
    return run([str(exe)], cwd=folder, text=True, capture_output=True)


def test(folder):
    (folder / "oracle.cpp").write_bytes((SOURCE / "oracle.cpp").read_bytes())
    solver = (SOURCE / "distance.cpp").read_text()
    expected = (ROOT / "results/oracle.csv").read_text()
    result = compile_run(folder, solver)
    if (result.returncode or result.stdout != expected
            or not result.stderr.startswith("decisions=288 tamper_rejections=288 ")):
        raise RuntimeError("differential test failed", result.stdout, result.stderr)
    print(result.stderr.strip())
    # Requiring two cheap endpoints when there is one unit of slack can
    # discard a logical. The independent half-subset oracle must detect this.
    old = "o &= r | (r >> 8);"
    new = "o &= r & (r >> 8);"
    if solver.count(old) != 1:
        raise RuntimeError("pruning rule changed")
    mutation = compile_run(folder, solver.replace(old, new))
    if mutation.returncode != 2 or mutation.stderr.strip() != "oracle rejected: decision mismatch":
        raise RuntimeError("incorrect pruning survived", mutation.stdout, mutation.stderr)
    print("rejected the unsafe one-slack rule")


if __name__ == "__main__":
    base = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ROOT.parent
    with TemporaryDirectory(dir=base) as tmp:
        test(Path(tmp))
