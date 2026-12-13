"""Run independent replays, mathematical mutations and parser probes."""

import ast
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from diophantine import abc, lattice, quadratic, records
from diophantine.common import require


MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"),
         ("-I", "-O", "-B", "-W", "error"))
CHECKERS = [ROOT / "build" / exe for exe in ("check", "check-san")]


def expect_invalid(data):
    try:
        records.verify(data)
    except ValueError:
        return
    raise RuntimeError(f"unexpected acceptance {data[:80]!r}")


def coverage(files):
    rows = [records.decode(data) for data in files.values()]
    require(Counter(k for k, _ in rows) == {"abc": 19, "quadratic": 26,
                                            "torsion": 15, "lattice": 11})
    pell = {v[1]: v for k, v in rows if k == "quadratic" and v[0] == 1}
    require({61, 109, 181, 313, 421, 661} <= pell.keys() and len(pell) == 12)
    require(sum(v[3] % 2 for v in pell.values()) == 9)
    require(records.decode(files["markov.cert"])[1][:3] == [3, 200, 9])
    groups = {tuple(v[:2]) for k, v in rows if k == "torsion"}
    require(groups == {(1, i) for i in (*range(1, 11), 12)} |
            {(2, i) for i in (2, 4, 6, 8)})
    require(sum((d*n)**2 for d, n in groups) == 1009)
    require(Counter(v[0] for k, v in rows if k == "lattice") == {0: 4, 1: 3, 2: 4})
    require({v[5] for k, v in rows if k == "abc"} == {0, 1, 3, 4, 5})
    require(sum(v[23] for k, v in rows if k == "abc") == 82)
    rey = records.decode(files["abc-reyssat.cert"])[1]
    require(rey[:4] == [2, 3**10 * 109, 23**5, 15042])
    require(rey[15] * 10000 > 16299 * rey[16])
    require(23**50000 > 15042**16299)
    # Common rational scaling must leave the unimodular transformation intact.
    basis = [[1, 1, 1], [-1, 0, 2], [3, 5, 6]]
    scale = Fraction(7, 19)
    u, r = lattice.lll(basis)
    transform = lambda mat: [[x * scale for x in row] for row in mat]
    require(lattice.lll(transform(basis)) == (u, transform(r)))


def emit():
    """Produce a byte stream of labelled cases. Exceptions never count as kills."""
    files = records.replay(ROOT / "certs")
    coverage(files)
    seen = set(files.values())
    require(len(seen) == len(files))
    for name, original in files.items():
        kind, values = records.decode(original)
        sys.stdout.buffer.write(f"+\t{name}\t".encode() + original)
        for label, changed in records.MODULES[kind].mutations(values):
            candidate = records.encode(kind, changed)
            require(candidate not in seen, f"duplicate mutation {name} {label}")
            seen.add(candidate)
            require(records.decode(candidate) == (kind, changed))
            expect_invalid(candidate)
            sys.stdout.buffer.write(f"-\t{name} {label}\t".encode() + candidate)


def child(command, cwd, data=None, code=0):
    result = subprocess.run(command, input=data, capture_output=True, cwd=cwd, timeout=90)
    if result.returncode != code or result.stderr:
        raise RuntimeError((command[:3], result.returncode, result.stderr[:2000]))
    return result.stdout


def compare(checker, directory, cases):
    batch = b"".join(row for _, _, row in cases)
    lines = child([checker, "--batch"], directory, batch).splitlines()
    require(len(lines) == len(cases), "missing C verdict")
    for (expected, name, _), got in zip(cases, lines, strict=True):
        require(got == (b"verified" if expected == b"+" else b"rejected"),
                f"{checker.name} mismatch on {name!r}")


def other_valid():
    # Exhaust every supported Pell radicand. These records do not rely on
    # the set of examples in the repository.
    for d in range(2, 1001):
        if isqrt(d)**2 != d:
            yield "quadratic", quadratic._pell(d)
    for d in (2, 5, 61, 661, 997):
        for q in (1, 2, 997, 10**6):
            p = isqrt(q*q*d)
            for x in (p, p+1, 10**8-1):
                if gcd(x, q) == 1:
                    yield "quadratic", quadratic._legendre(d, 0, 1, x, q)
    for c in range(2, 18):
        for a in range(1, c):
            if gcd(a, c) == 1:
                yield "abc", abc.certify(a, c-a)
    # A different primitive root at 109, using the inverse of the submitted one.
    alt = abc.certify(2, 3**10 * 109)
    require(alt[-10] == 109)
    alt[-9] = pow(alt[-9], -1, 109)
    yield "abc", alt
    # Check the full denominator-10000 comparison in both languages.
    alt[15:19] = [16299, 10000, 16300, 10000]
    yield "abc", alt
    for i in range(1, 25):
        basis = [[3, 2*i], [i, 1]]
        delta = Fraction(3, 4)
        yield "lattice", lattice._encode(0, delta, basis, *lattice.lll(basis, delta), [])


def parser_probes(directory, cases):
    sample = (ROOT / "certs" / "pell-2.cert").read_bytes()
    bad = [b"\n", b" abc 0\n", sample[:-1] + b" 0\n", sample.replace(b" ", b"  ", 1),
           sample.replace(b" ", b"\t", 1), sample.replace(b"1", b"-0", 1),
           sample.replace(b"1", b"+1", 1), sample.replace(b"1", b"01", 1),
           sample.replace(b"1", b"1.0", 1), sample.replace(b"1", b"\x001", 1),
           sample.replace(b"1", b"\xff", 1), b"abc " + b"1"*65536 + b"\n",
           sample.replace(b"1", str(1 << 127).encode(), 1),
           sample.replace(b"1", str(-(1 << 127)).encode(), 1)]
    for i, data in enumerate(bad):
        expect_invalid(data)
        cases.append((b"-", f"syntax {i}", data))

    fifo = directory / "fifo"
    os.mkfifo(fifo)
    link = directory / "link"
    link.symlink_to(ROOT / "certs" / "pell-2.cert")
    paths = [fifo, link, directory, directory / "missing"]
    negative = next(data for sign, _, data in cases if sign == b"-")
    for i, data in enumerate([b"", sample[:-1], sample*2, negative, bad[11]]):
        path = directory / str(i)
        path.write_bytes(data)
        paths.append(path)
    files = sorted((ROOT / "certs").glob("*.cert"))
    for cmd in ([sys.executable, "-I", "-B", ROOT / "run.py", "verify"],
                *([checker] for checker in CHECKERS)):
        require(child(cmd + paths, directory, code=1) == b"rejected\n" * len(paths))
        require(child(cmd + files, directory) == b"verified\n" * len(files))


def source_checks():
    for path in [ROOT / "run.py", *ROOT.glob("diophantine/*.py"), *ROOT.glob("tests/*.py")]:
        for node in ast.walk(ast.parse(path.read_bytes(), filename=str(path))):
            require(not isinstance(node, ast.Assert), str(path))
            if isinstance(node, ast.Constant):
                require(type(node.value) not in (float, complex), str(path))


def main():
    source_checks()
    reference = None
    for mode in MODES:
        with TemporaryDirectory() as tmp:
            data = child([sys.executable, *mode, Path(__file__).resolve(), "--emit"], tmp)
        if reference is None:
            reference = data
        require(data == reference, f"replay mismatch {mode}")
    print(f"{len(MODES)} byte-identical isolated streams, sha256 {sha256(reference).hexdigest()}")
    cases = [line.split(b"\t", 2) for line in reference.splitlines(keepends=True)]
    kills = Counter(row.split(b" ", 1)[0] for sign, _, row in cases if sign == b"-")
    require(sum(kills.values()) >= 120)
    print(f"{len(cases)-sum(kills.values())} valid records and {sum(kills.values())} distinct mutants")
    for kind, count in sorted(kills.items()):
        print(f"  {kind.decode()} {count}/{count} rejected in all Python modes")
    size = len(cases)
    for kind, values in other_valid():
        data = records.encode(kind, values)
        records.verify(data)
        cases.append((b"+", f"extra {kind} {len(cases)}", data))
    print(f"{len(cases)-size} additional positive checks including 969 nonsquare radicands")
    with TemporaryDirectory() as tmp:
        parser_probes(Path(tmp), cases)
        for checker in CHECKERS:
            compare(checker, tmp, cases)
            print(f"{checker.name} agreed on every verdict including {sum(kills.values())} kills")


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit"]:
        emit()
    else:
        main()
