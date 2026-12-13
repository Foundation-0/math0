"""Full local gate. Only the build directory contains persistent binaries."""
import ast
import hashlib
import json
import resource
import shutil
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import MODES, ROOT, compilers, configure, run, same


def check_sources():
    for directory in ("control_certs", "tests", "."):
        for path in (ROOT / directory).glob("*.py"):
            for node in ast.walk(ast.parse(path.read_bytes())):
                if isinstance(node, ast.Assert) or (
                    isinstance(node, ast.Constant) and isinstance(node.value, float)
                ):
                    raise RuntimeError(f"forbidden Python syntax in {path.name} at {node.lineno}")


def cli(cmd, good, bad, *, native):
    # Check exit status, verdict, strict framing and recovery after errors.
    expected = b"OK\n" * 3265 + b"NO\n" * 4140 + b"OK\n"
    last = b"CT 1 1 1 1\n"
    checks = [
        (good, 0, b"OK\n" * 3265),
        (good+bad+last, 1, expected),
        (b"", 1, b"NO\n"),
        (last[:-1], 1, b"NO\n"),
        (b"\xff\n"+last, 1, b"NO\nOK\n"),
    ]
    outputs = []
    for data, code, wanted in checks:
        result = run(cmd, data=data, status=code)
        same(result, wanted, str(cmd))
        outputs.append(result)
    # Outside the shared arithmetic domain, rejection must be explicit.
    wide = b"DT 8 -1 -12 -56 -112 0 448 896 768 256 1\n"
    maximum = str(2**127 - 1).encode()
    wide += b"CT 3 1 " + maximum + b" " + maximum + b" 1 1\n"
    result = run([*cmd, "--explain"], data=wide, status=int(native),
                 diagnostics=(b"line 1: product out of range\nline 2: product out of range\n"
                              if native else b""))
    same(result, b"NO\nNO\n" if native else b"OK\nOK\n", "checked range refusal")
    return b"".join(outputs)


def isolated(mode, executables):
    with TemporaryDirectory() as directory:
        base = Path(directory)
        # No previous reports, certificates, bytecode or build outputs are copied.
        for subdir in ("tests", "control_certs"):
            shutil.copytree(ROOT / subdir, base / subdir,
                            ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copyfile(ROOT / "verify.py", base / "verify.py")
        report = run([sys.executable, *mode, "tests/replay.py", "out"], cwd=base)
        data = {p.name: p.read_bytes() for p in (base / "out").iterdir()}
        for name in ("examples.cert", "grid.cert", "report.json"):
            same(data[name], (ROOT / "certificates" / name).read_bytes(), name)
        good = data["examples.cert"] + data["grid.cert"]
        bad = data["negative.txt"]
        output = cli([sys.executable, *mode, base / "verify.py"], good, bad, native=False)
        for cmd in executables:
            same(cli(cmd, good, bad, native=True), output, "cross-language decisions")
        return report, data, output


def main():
    configure()
    check_sources()
    executables = list(compilers(ROOT, ROOT / "build"))
    runs = [isolated(mode, executables) for mode in MODES]
    if not all(item == runs[0] for item in runs):
        raise RuntimeError("replay drift")
    print(f"3 isolated replays. Report SHA-256 {runs[0][0].decode().strip()}")
    stats = json.loads(runs[0][1]["report.json"])
    valid = sum(x["records"] for x in stats["corpora"].values())
    negatives = sum(x["records"] for x in stats["negative_controls"].values())
    print(f"{stats['unit_tests']} unit tests. {valid} valid records. "
          f"{negatives} negative controls. Five modes agree.")
    print("Verdict stream SHA-256", hashlib.sha256(runs[0][2]).hexdigest())
    print(run([sys.executable, "-I", "-B", ROOT / "tests/mutate.py"]).decode(), end="")
    # An exec can inherit a launcher's ru_maxrss. VmHWM measures this
    # process image. Child accounting includes compiler subprocesses.
    status = Path("/proc/self/status")
    own = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if status.is_file():
        own = next(int(row.split()[1]) for row in status.read_text().splitlines()
                   if row.startswith("VmHWM:"))
    peak = max(own, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print("Peak process RSS including compiler (KiB)", peak)
    if peak >= 250 * 1024:
        raise RuntimeError("memory limit exceeded")


if __name__ == "__main__":
    main()
