"""Differential evidence corruption and single-row guard-deletion experiments."""

import argparse
from hashlib import sha256
from itertools import islice
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from galois import certificate

GOOD = (ROOT/"data"/"proof.txt").read_bytes()
LINES = GOOD.splitlines(keepends=True)


def change(i, row):
    return b"".join(LINES[:i] + [row] + LINES[i+1:])


def replace_token(fields, j, value):
    return b" ".join(fields[:j] + [value] + fields[j+1:]) + b"\n"


def wrong(word):
    if word.lstrip(b"-").isdigit():
        return str(1 - int(word) if word in (b"0", b"1") else int(word)+1).encode()
    return {b"S5": b"A5", b"A5": b"D5", b"D5": b"C5", b"C4": b"D4",
            b"C3": b"S3", b"F20": b"S5"}.get(word, word + b"X")


def corruptions():
    yield from (b"", b"\n", b"null\n", GOOD[:-1], GOOD+b"\n", GOOD+b"\0", GOOD*2,
                GOOD.replace(b"\n", b"\r\n"), GOOD.replace(b" ", b"  ", 1),
                b" " + GOOD, GOOD+b" " * certificate.LIMIT, GOOD.replace(b" 0 ", b" -0 ", 1),
                GOOD.replace(b" 1 ", b" 1.0 ", 1), GOOD.replace(b" 1 ", b" true ", 1),
                GOOD.replace(b" 1 ", b" 1\0 ", 1), GOOD.replace(b" 1 ", b" \xff ", 1))
    for i, line in enumerate(LINES):
        yield change(i, b"")
        yield change(i, line*2)
        fields = line.split()
        for j, word in enumerate(fields):
            yield change(i, replace_token(fields, j, wrong(word)))
            yield change(i, b" ".join(fields[:j] + fields[j+1:]) + b"\n")
            # Two directions. A noncanonical spelling on both a valid proof
            # and a proof with a separate, already incorrect claim.
            if word.lstrip(b"-").isdigit():
                alias = word.replace(b"-", b"-0") if word.startswith(b"-") else b"0"+word
            else:
                alias = word.swapcase()
            invalid = change(i, replace_token(fields, j, alias))
            yield invalid
            yield invalid.replace(b"DISC 8 2 0\n", b"DISC 9 2 0\n", 1) if i != 2 else b"X"+invalid
    # Preserve the modular product while falsifying irreducibility or ordering.
    for old, new in (
        (b"MOD 2 2 2 1 1 1 3 1 0 1 1", b"MOD 2 1 5 1 1 0 0 0 1"),
        (b"MOD 7 2 1 3 1 1 4 1", b"MOD 7 2 1 4 1 1 3 1"),
        (b"MOD 3 2 2 2 1 1 2 2 2 1", b"MOD 3 1 4 1 0 0 0 1"),
        (b"GROUP D5 1", b"GROUP A5 0"),
    ):
        if old not in GOOD:
            raise RuntimeError("missing control")
        yield GOOD.replace(old, new, 1)


def unique():
    seen = set()
    for data in corruptions():
        if data == GOOD:
            raise RuntimeError("no-op mutant")
        digest = sha256(data).digest()
        if digest not in seen:
            seen.add(digest)
            yield data


def triples():
    """One mutant per row. Probe its target and a different row as well."""
    bad = []
    for i, line in enumerate(LINES):
        fields = line.split()
        # The prime is pinned independently of all modular factor bytes.
        j = 1 if fields[0] == b"MOD" else len(fields)-1
        bad.append(change(i, replace_token(fields, j, wrong(fields[j]))))
    for i, item in enumerate(bad):
        yield GOOD
        yield item
        yield bad[i-1]


def edit(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError("mutation site drift")
    return source.replace(old, new)


def instrument_c():
    # Mutant schemata. Three files at a time exercise one omitted row.
    src = (ROOT/"csrc"/"galois_cert.c").read_text()
    src = edit(src, "static int first;", "static int first;\nstatic size_t omit;")
    src = edit(src, "require(match,", "require(row == omit || match,")
    src = edit(src, "int valid = verify();", "omit = (size_t)(i+2)/3;\n        int valid = verify();")
    sys.stdout.write(src)


def python_verdicts(samples, mutated):
    verifier = certificate.Verifier()
    if mutated:
        source = Path(certificate.__file__).read_text()
        source = edit(source, "if line != target:", "if i != self.omit and line != target:")
        scope = dict(vars(certificate))
        exec(compile(source, "<guard deletion>", "exec"), scope)
        verifier = scope["Verifier"]()
    for i, data in enumerate(samples):
        if mutated:
            verifier.omit = 1 + i//3
        try:
            verifier.check(data)
        except ValueError:
            yield False
        else:
            yield True


def c_verdicts(samples, binary, mutated):
    # Each process sees a bounded batch. No shell, exit-by-crash or sanitizer
    # error can be mistaken for a clean rejection.
    with TemporaryDirectory() as scratch:
        stream = iter(samples)
        width = 3*len(LINES) if mutated else 384
        while batch := list(islice(stream, width)):
            files = []
            for i, data in enumerate(batch):
                path = Path(scratch)/str(i)
                path.write_bytes(data)
                files.append(path)
            result = subprocess.run([binary, *files], capture_output=True)
            out = result.stdout.splitlines()
            if (len(out) != len(batch) or set(out) - {b"OK", b"REJECT"} or
                    result.returncode != int(b"REJECT" in out) or result.stderr):
                raise RuntimeError(f"invalid batch result {result.returncode} {result.stderr!r}")
            for line in out:
                yield line == b"OK"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instrument-c", action="store_true")
    parser.add_argument("--c", nargs=2, metavar=("NORMAL", "MUTATED"))
    args = parser.parse_args()
    if args.instrument_c:
        instrument_c()
        return

    def run(items, mutated=False):
        if args.c:
            return c_verdicts(items, args.c[int(mutated)], mutated)
        return python_verdicts(items, mutated)

    digest = sha256()

    def evidence():
        yield GOOD
        for item in unique():
            digest.update(sha256(item).digest())
            yield item
        yield GOOD

    verdicts = list(run(evidence()))
    count = len(verdicts)-2
    if count < 120 or verdicts != [True] + [False]*count + [True]:
        raise RuntimeError(f"evidence verdicts differ at {[i for i,x in enumerate(verdicts) if x]}")
    n = len(LINES)
    if n < 120 or list(run(triples())) != [True, False, False]*n:
        raise RuntimeError("guard controls did not isolate their rows")
    if list(run(triples(), True)) != [True, True, False]*n:
        raise RuntimeError("a guard mutant survived or changed a neighboring check")
    print(f"evidence {count}/{count} rejected, guard deletions {n}/{n} killed")
    print(f"corpus sha256 {digest.hexdigest()}")


if __name__ == "__main__":
    main()
