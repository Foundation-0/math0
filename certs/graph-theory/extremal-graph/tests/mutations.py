"""Replay adversarial data and one-edit source mutants in private build trees."""

import hashlib
import os
from pathlib import Path
import shlex
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import BUILD, C_VERIFY, CORPUS, DATA, DIGEST, PYTHON, PY_VERIFY, run


def change(prefix, edits):
    """Apply transformations by zero-based column, including the tag."""
    rows = DATA.splitlines()
    index, = [i for i, row in enumerate(rows) if row.startswith(prefix + b" ")]
    tokens = rows[index].split()
    for position, transform in edits.items():
        tokens[position] = str(transform(int(tokens[position]))).encode("ascii")
    rows[index] = b" ".join(tokens)
    return b"\n".join(rows) + b"\n"


def flip(prefix, first, i, j):
    return change(prefix, {first+i: lambda v: v ^ (1 << j),
                           first+j: lambda v: v ^ (1 << i)})


def malformed():
    first, rest = DATA.split(b"\n", 1)
    cases = {
        "empty": b"", "no LF": DATA[:-1], "short": DATA[:len(DATA)//2],
        "trailing": DATA + b"\n", "duplicate": first + b"\n" + DATA,
        "omitted": rest, "reordered": rest + first + b"\n",
        "wrong tag": b"schema 1\n" + rest, "nul": first + b"\x00\n" + rest,
        "CRLF": DATA.replace(b"\n", b"\r\n"),
        "4096 bytes": b"format " + b"1" * 4088 + b"\n" + rest,
        "4097 bytes": b"format " + b"1" * 4089 + b"\n" + rest,
        "extra": b"format 1 2\n" + rest, "missing": b"format\n" + rest,
        "tab": b"format\t1\n" + rest,
        "negative zero": DATA.replace(b" 0 ", b" -0 ", 1),
    }
    for name, token in (
        ("leading zero", b"01"), ("positive sign", b"+1"), ("two spaces", b" 1"),
        ("trailing space", b"1 "), ("non-ASCII", b"\xff"), ("minus", b"-"),
        ("max", str((1 << 127) - 1).encode()), ("min", str(-(1 << 127)).encode()),
        ("overflow", str(1 << 127).encode()), ("underflow", str(-(1 << 127) - 1).encode()),
    ):
        cases[name] = b"format " + token + b"\n" + rest
    return cases


def damaged():
    rows = DATA.splitlines(keepends=True)
    for i, row in enumerate(rows):
        prefix, value = row.rsplit(b" ", 1)
        edit = prefix + b" " + str(int(value) + 1).encode() + b"\n"
        yield f"row {i+1}", b"".join([*rows[:i], edit, *rows[i+1:]])
    yield "Paley flip", flip(b"ramsey 17", 9, 0, 1)
    yield "antipodal flip", flip(b"ramsey 8", 9, 0, 4)
    yield "Hoffman-Singleton insertion", flip(b"srg-graph 50", 3, 0, 2)
    yield "Petersen deletion", flip(b"srg-graph 10", 3, 0, 1)
    yield "saturation", flip(b"turan 15 5", 8, 0, 5)
    yield "self-complement", change(b"paley-map", {1: lambda x: x + 3})
    yield "handshake", change(b"ramsey-step 3 4", {6: lambda _: 0})
    yield "indefinite Gram", change(b"gram 1", {4: lambda _: -1})
    yield "zero denominator", change(b"gram 3", {3: lambda _: 0})
    yield "negative pivot", change(b"ldl 4", {4: lambda _: -1})
    yield "Goodman residual", change(b"flag4 12", {22: lambda x: x + 1})
    yield "Turan slack", change(b"flag4 3", {28: lambda x: -x})
    yield "Moore divisor", change(b"moore-divisors", {3: lambda _: 2})
    yield "Moore multiplicity", change(b"moore-degree 57", {4: lambda x: x + 1})
    yield "corrupted trace", change(b"srg-proof 50", {13: lambda x: x - 1})
    yield "friendship radicand", change(b"friendship-identity", {4: lambda _: -3})


# Most edits corrupt a proof on valid data. The last three weaken guards and
# must admit the named invalid fixture to demonstrate the test distinguishes them.
PY_EDITS = [
    ("ramsey.py", "hits != target", "hits == target"),
    ("ramsey.py", "n * possible[0] % 2 != 1", "n * possible[0] % 2 != 0"),
    ("ramsey.py", "red | blue != universe", "red & blue != universe"),
    ("ramsey.py", "count * sizes[i % r] != prod(sizes)", "count * sizes[i % r] == prod(sizes)"),
    ("ramsey.py", "p * w, z * w, p * h, w * h", "p * w, z * w, p * h, w + h"),
    ("flags.py", "if pivot < 0:", "if pivot < -3:"),
    ("flags.py", "d[3] - square - slack", "d[3] / 2 - square - slack"),
    ("flags.py", "2 * independent", "3 * independent"),
    ("flags.py", "Q(3, 2) * k4", "Q(2, 3) * k4"),
    ("srg.py", "bound % s == 0", "bound % s != 0"),
    ("srg.py", "square[i][j] != v * (i == j)", "square[i][j] != v * (i != j)"),
    ("srg.py", "n * d * lam]", "n * d * lam + 1]"),
    ("srg.py", "len(neighbors[i]) % 2 or", "len(neighbors[i]) % 2 == 0 or"),
    ("srg.py", "_product(radicand, (1, 1))", "_product(radicand, (1, 2))"),
    ("verify.py", "if fields != expected:", "if fields != expected and tag != 'format':", "version"),
    ("verify.py", "if not self.emit and self.stream.read(1):", "if False:", "trailing"),
    ("verify.py", 'if str(value).encode("ascii") != token:', "if False:", "leading zero"),
]

C_EDITS = [
    ("ramsey.h", "require(!rm_clique(&g, m, c),", "require(rm_clique(&g, m, c),"),
    ("ramsey.h", "(!forced || (degree_sum & 1))", "(!forced || !(degree_sum & 1))"),
    ("ramsey.h", "require(!outcomes[0],", "require(!outcomes[3],"),
    ("ramsey.h", "ways[i][j] == need && need > 0", "ways[i][j] != need && need > 0"),
    ("ramsey.h", "correction, r + 1 - 2 * b", "correction, r - 1 - 2 * b"),
    ("flags.h", "if (pivot.n < 0) return false;", "if (pivot.n < -3) return false;"),
    ("flags.h", "fl_sub(fl_q(1, 2), e), d[3]", "fl_sub(fl_q(1, 2), e), fl_mul(d[3], fl_q(1, 2))"),
    ("flags.h", "fl_add(independent, independent)", "fl_add(independent, zero)"),
    ("flags.h", "fl_q(3 * k4, 2)", "fl_q(2 * k4, 3)"),
    ("srg.h", "bound % s != 0", "bound % s == 0"),
    ("srg.h", "square.a[i][j] == count", "square.a[i][j] != count"),
    ("srg.h", "traces[3] == n * d * p.lambda", "traces[3] == n * d * p.lambda + 1"),
    ("srg.h", "matched % 2 == 0", "matched % 2 == 1"),
    ("srg.h", "mul(rad, d + 1)", "mul(rad, d + 2)"),
    ("reader.h", "if (actual != expected)", "if (records > 1 && actual != expected)", "version"),
    ("reader.h", "fgetc(input) == EOF && !ferror(input)", "!ferror(input)", "trailing"),
    ("reader.h", "!minus && !digit(line[cursor+1])", "!minus", "leading zero"),
]


def data_audit(path):
    cases = list(damaged())
    syntax = malformed()
    seen = {DATA}
    commands = [PY_VERIFY, *([exe] for exe in C_VERIFY)]
    for cmd in commands:
        run([*cmd, CORPUS], expected=DIGEST)
    for name, data in (*cases, *syntax.items()):
        if data in seen:
            raise ValueError(f"duplicate or unchanged mutant {name}")
        seen.add(data)
        path.write_bytes(data)
        for cmd in commands:
            try:
                run([*cmd, path], reject=True)
            except ValueError as error:
                raise ValueError(f"data mutant {name}") from error
    print(f"records killed={len(cases)}/{len(cases)} "
          f"syntax killed={len(syntax)}/{len(syntax)} verifiers={len(commands)}", flush=True)


def compile_mutant(tree, configuration):
    output = tree / configuration
    cmd = [*shlex.split(os.environ["CC"]), *shlex.split(os.environ[configuration]),
           tree / "verify.c", "-o", output]
    run(cmd, expected=b"")
    return [output]


def source_audit(base, language, edits):
    tree = base / language
    shutil.copytree(language, tree)
    fixtures = malformed()
    fixtures["version"] = DATA.replace(b"format 1\n", b"format 2\n", 1)
    path = base / "guard.txt"
    for filename, old, new, *guard in edits:
        target = tree / filename
        source = target.read_text(encoding="utf-8")
        if source.count(old) != 1 or old == new:
            raise ValueError(f"stale source mutation {filename} {old}")
        target.write_text(source.replace(old, new), encoding="utf-8")
        try:
            if language == "python":
                commands = [[*PYTHON, tree / "verify.py"]]
            else:
                commands = [compile_mutant(tree, mode) for mode in ("FAST", "SAN")]
            for command in commands:
                if guard:
                    data = fixtures[guard[0]]
                    path.write_bytes(data)
                    run([*command, CORPUS], expected=DIGEST)
                    # A disabled EOF guard leaves the trailing byte unread.
                    consumed = DATA if guard[0] == "trailing" else data
                    digest = hashlib.sha256(consumed).hexdigest().encode() + b"\n"
                    run([*command, path], expected=digest)
                else:
                    run([*command, CORPUS], reject=True)
        except ValueError as error:
            raise ValueError(f"source mutation {filename} {old}") from error
        target.write_text(source, encoding="utf-8")
    print(f"{language} source killed={len(edits)}/{len(edits)} builds={len(commands)}", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(dir=BUILD) as directory:
        base = Path(directory)
        data_audit(base / "corrupt.txt")
        source_audit(base, "python", PY_EDITS)
        source_audit(base, "c", C_EDITS)
