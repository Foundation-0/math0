"""Compare independent verdicts on altered witnesses and malformed records."""

import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from errorcodes import catalog
from errorcodes.common import require


def replace(fields, i, value):
    altered = fields.copy()
    altered[i] = value
    return altered


def shift_mass(fields, n):
    """Corrupt each histogram separately while preserving both group orders."""
    for offset in (len(fields) - 2 * (n + 1), len(fields) - n - 1):
        altered = fields.copy()
        weight = next(i for i in range(1, n + 1) if altered[offset + i])
        altered[offset + weight] -= 1
        altered[offset + weight % n + 1] += 1
        yield altered


def corrupt(tag, fields):
    """Keep the catalog key, length and unsigned decimal syntax intact."""
    if tag == "C":
        q, n, k, _, sd = fields[:5]
        yield replace(fields, 4, sd ^ 1)
        for i in (5, 5 + k * n):  # Change an entry, then break rank in each basis.
            yield replace(fields, i, (fields[i] + 1) % q)
            repeated = fields.copy()
            repeated[i:i + n] = fields[i + n:i + 2 * n]
            yield repeated
        yield from shift_mass(fields, n)
    elif tag in ("L", "R"):
        start = 6 if tag == "R" else 0
        n = fields[start + 1]
        # Include residual operands, every bound and each reduced fraction.
        for i in range(4, start + 14):
            yield replace(fields, i, fields[i] ^ 1)
        primal = start + 14
        dual = primal + n + 1
        yield replace(fields, primal + 1, 1)  # Forbidden distance.
        for i in (primal, dual):
            yield replace(fields, i, 0)  # Zero normalization.
            scaled = fields.copy()
            scaled[i:i + n + 1] = [2 * x for x in fields[i:i + n + 1]]
            yield scaled
        for i in (primal + fields[start + 3], dual, dual + 1, dual + n):
            yield replace(fields, i, fields[i] + 1)
    elif tag == "Q":
        n = fields[0]
        for i in (3, 4, 5):
            yield replace(fields, i, fields[i] ^ 1)
        yield replace(fields, 6, 1)  # Logical below the claimed distance.
        yield replace(fields, 7, fields[7] ^ 1)  # Breaks five-qubit commutation.
        yield replace(fields, 7, fields[8])  # Repeated generator.
        yield from shift_mass(fields, n)
    elif tag == "S":
        yield replace(fields, 3, fields[4])
        yield replace(fields, 4, fields[3])
    else:
        raise ValueError("unexpected record type")


def alternate_bases(lines):
    """Basis permutations preserve the codes and their claims."""
    for prefix, index, width in ((b"C 2 7 4 3 ", 5, 7), (b"Q 5 ", 7, 1)):
        tag, v = catalog.parse(next(row for row in lines if row.startswith(prefix)))
        mid = index + width
        v[index:mid + width] = v[mid:mid + width] + v[index:mid]
        yield catalog.encode(tag, v)


def malformed():
    valid = b"S 4 1 3 3 4\n"
    for token in (b"04", b"+4", b"-4", b"4.", b"4e0", b"4\x00", b"4\xff",
                  b"18446744073709551620", b"9999999999999999"):
        yield valid.replace(b"4", token, 1)
    yield b"\n"
    yield b"? " + valid[2:]
    yield b" " + valid
    yield valid.replace(b" ", b"  ", 1)
    yield valid.replace(b" ", b"\t", 1)
    yield valid[:-1] + b" \n"
    yield valid[:-1] + b"\r\n"
    yield valid[:-1] + b" 0\n"
    yield b"S" + b" 1" * 641 + b"\n"
    yield b"C" * (catalog.MAX_LINE + 1) + valid
    yield valid[:-1]  # Last in the batch. No terminating LF.


def cases():
    lines = (ROOT / "certs/catalog.txt").read_bytes().splitlines(keepends=True)
    require(len(lines) == len(catalog.KEYS), "incomplete input corpus")
    for line in lines:
        yield "positive", line
    for line in alternate_bases(lines):
        yield "positive", line
    omissions = {}
    for line in lines:
        tag, fields = catalog.parse(line)
        for v in corrupt(tag, fields):
            yield "semantic", catalog.encode(tag, v)
        # Deleting adjacent equal tokens can produce identical byte strings.
        # Project every position (including the tag), test each result once.
        tokens = line[:-1].split(b" ")
        for i in range(len(tokens)):
            omitted = b" ".join(tokens[:i] + tokens[i + 1:]) + b"\n"
            omissions[omitted] = None
    for line in omissions:
        yield "omission", line
    for line in malformed():
        yield "syntax", line


def main(executables):
    require(len(executables) == 2, "usage: inputs.py RELEASE SANITIZED")
    corpus = list(cases())
    counts = Counter(kind for kind, _ in corpus)
    require(counts["semantic"] >= 180, "insufficient semantic mutations")
    require(len(set(line for _, line in corpus)) == len(corpus), "duplicate input")
    batch = b"".join(line for _, line in corpus)
    expected = [b"OK\n" if kind == "positive" else b"REJECT\n" for kind, _ in corpus]
    # Preserve this test's interpreter flags, including optimization and warnings.
    python = [*sys.orig_argv[:-len(sys.argv)], str(ROOT / "verify.py")]
    for executable in (python, *([exe] for exe in executables)):
        command = [*executable, "--batch"]
        for source, status, answer in ((b"", 1, b""), (corpus[0][1], 0, b"OK\n")):
            probe = subprocess.run(command, input=source, capture_output=True)
            require((probe.returncode, probe.stdout, probe.stderr) == (status, answer, b""),
                    f"{executable} batch control failed")
        proc = subprocess.run(command, input=batch, capture_output=True)
        require(proc.returncode == 1 and not proc.stderr,
                f"{executable} exited {proc.returncode} with stderr {proc.stderr!r}")
        actual = proc.stdout.splitlines(keepends=True)
        require(len(actual) == len(expected), f"{executable} verdict count")
        for i, (got, want) in enumerate(zip(actual, expected)):
            if got != want:
                raise ValueError(f"{executable} gave {got!r} for case {i} {corpus[i]!r}")
    print("Input checks passed in Python and both C builds. " +
          ", ".join(f"{kind}={count}" for kind, count in counts.items()))


if __name__ == "__main__":
    main(sys.argv[1:])
