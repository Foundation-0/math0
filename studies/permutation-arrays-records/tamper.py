"""Corrupt each certificate separately. A successful parse is a test failure."""
from pathlib import Path
from subprocess import run, DEVNULL, PIPE
from tempfile import TemporaryDirectory
import sys


def encode(row):
    return (" ".join(map(str, row)) + "\n").encode("ascii")


def attacks(raw):
    header, gen, first, second, tail = raw.split(b"\n", 4)
    a = list(map(int, first.split()))
    # The transposition must reduce some actual pair distance by one.
    target = None
    for line in tail.splitlines():
        b = list(map(int, line.split()))
        if sum(x == y for x, y in zip(a, b)) != 1:
            continue
        for i, y in enumerate(b):
            j = a.index(y)
            if i != j and b[j] != a[i]:
                target = a.copy()
                target[i], target[j] = target[j], target[i]
                break
        if target is not None:
            break
    if target is None or sum(x == y for x, y in zip(target, b)) != 2:
        raise RuntimeError("could not make a bad pair")
    prefix = header+b"\n"+gen+b"\n"
    yield "swap", prefix+encode(target)+second+b"\n"+tail
    yield "duplicate", prefix+(first+b"\n")*2+tail
    fields = list(map(int, header.split()))
    fields[1] -= 1
    yield "threshold", encode(fields)+gen+b"\n"+first+b"\n"+second+b"\n"+tail
    action = list(map(int, gen.split()))
    action[:3] = [1, 2, 0]
    yield "closure", header+b"\n"+encode(action)+first+b"\n"+second+b"\n"+tail


with TemporaryDirectory() as tmp:
    count = 0
    for path in sorted(Path("arrays").glob("*.pa")):
        test = Path(tmp)/path.name
        for label, damaged in attacks(path.read_bytes()):
            test.write_bytes(damaged)
            for program in ("oracle_a.py", "oracle_b.py"):
                for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
                    result = run([sys.executable, *flags, program, str(test)],
                                 stdout=DEVNULL, stderr=PIPE, check=False)
                    if result.returncode == 0 or b"ValueError:" not in result.stderr:
                        raise RuntimeError((path, label, program, flags, result.stderr))
                    count += 1
    if count != 264:
        raise RuntimeError("incomplete test suite")
    print(count, "mutations rejected")
