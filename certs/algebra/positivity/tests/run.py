"""Isolated test entry point. Only deterministic results go to stdout."""

from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from positivity.corpus import corpus
from positivity.wire import MAX_LINE, verify_line
from tests.vectors import boundaries, corruptions, differential, overflows


def require(value, message):
    if not value:
        raise RuntimeError(message)


def unit():
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"), top_level_dir=str(ROOT))
    result = unittest.TestResult()
    suite.run(result)
    for test, error in result.errors + result.failures:
        print(test, error, file=sys.stderr)
    require(result.testsRun > 0 and result.wasSuccessful() and not result.skipped, "unit failure")
    print(f"{result.testsRun} unit tests passed")


def compare(argv, data, expected, status=0):
    p = subprocess.run(argv, input=data, capture_output=True)
    require(p.returncode == status, (argv, p.returncode, p.stderr[:500]))
    if status != 2:
        require(not p.stderr, (argv, p.stderr[:500]))
    if p.stdout != expected:
        got = p.stdout.splitlines()
        for i, line in enumerate(expected.splitlines()):
            if i >= len(got) or line != got[i]:
                raise RuntimeError((argv, i+1, line, got[i:i+1]))
        raise RuntimeError((argv, "extra output or line ending"))


def examples():
    for mode in ([], ["-O"], ["-W", "error"], ["-O", "-W", "error"]):
        argv = [sys.executable, "-I", "-B", *mode, str(ROOT / "cert.py")]
        for op, path in (("examples", "certificates.txt"), ("report", "report.json")):
            compare([*argv, op], b"", (ROOT / "examples" / path).read_bytes())
    print("Four isolated CLI modes reproduce both example files")


def parity(binaries):
    rows = corpus()
    probes = [(x.line, x.expected) for x in rows] + list(boundaries())
    for s in differential():
        expected = verify_line(s)
        require(expected in {"PASS", "FAIL"}, "malformed differential probe")
        probes.append((s, expected))
    mutants = list(corruptions())
    count = len(mutants)
    require(count == len(set(s for _, s in mutants)) == 266, "changed mutation population")
    for kind, line in mutants:
        require(verify_line(line) == "FAIL", ("Python certificate survivor", kind, line))
        probes.append((line, "FAIL"))
    data = "".join(s + "\n" for s, _ in probes).encode()
    expected = "".join(v + "\n" for _, v in probes).encode()
    # A bad line is consumed in full. The next record must still verify.
    data += b" " * (MAX_LINE+1) + b"\nD 1 1 1"
    expected += b"INVALID\nPASS\n"
    py = [sys.executable, "-I", "-B", "-W", "error", str(ROOT / "cert.py"), "verify"]
    compare(py, data, expected, 1)
    for argv in (py, *([b] for b in binaries)):
        compare(argv, b"", b"", 2)
        compare(argv, b"D 1 1 1", b"PASS\n")
    for binary in binaries:
        compare([binary], data, expected)
        compare([binary, "--repeat", "0"], b"", b"", 2)
        overflow = "".join(s + "\nD 1 1 1\n" for s in overflows()).encode()
        compare([binary], overflow, b"OVERFLOW\nPASS\n" * len(overflows()))
    print(f"{len(probes)+2} identical verdicts per C build, {len(rows)} named cases")
    print("Verdict digest", hashlib.sha256(expected).hexdigest())
    print(f"{len(overflows())} checked range failures per C build with recovery")
    print("Rejected record changes", dict(sorted(Counter(k for k, _ in mutants).items())))
    return count


def gates(binaries):
    from tests import mutate_c, mutate_python
    require(len(binaries) == 2, "provide both builds")
    examples()
    count = parity(binaries)
    py = mutate_python.run()
    c = mutate_c.run(corpus())
    require(py == 100 and c == 60, "changed source mutation population")
    print(f"Source mutations killed {py+c}/{py+c} ({py} Python and {c} C)")
    print(f"Certificate mutations killed {count}/{count}, total {py+c+count}/{py+c+count}")


if __name__ == "__main__":
    if sys.argv[1:] == ["unit"]:
        unit()
    elif sys.argv[1:2] == ["gates"]:
        gates(sys.argv[2:])
    else:
        raise SystemExit("use unit or gates")
