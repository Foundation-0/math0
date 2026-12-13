"""Matched proof controls, malformed inputs and arithmetic source mutations."""

from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from modular_certs import certificate

CLEAN = (ROOT / "certs/modular.txt").read_bytes()
SUCCESS = b"verified 832 records\n"
TARGETS = {
    "E4": range(41), "E6": range(41), "TAU": range(1, 41), "P": range(4, 151, 5),
}


def require(condition, description):
    if not condition:
        raise RuntimeError(description)


def alternatives():
    """Good evidence that differs from the canonical generator's output."""
    rows = CLEAN.splitlines()
    yield CLEAN
    for proof in (
        b"1 S 4",
        b"2 S -1 S 1",
        b"2 T -1000000000000000 T 1000000000000000",
        b"128" + b" S 1" * 128,
        # The largest prefix entry is 10^18 - 1. The full product is I.
        b"8 T 1000000000 S 1 T 1000000000 T -1000000000 S -1 T -1000000000 S 1 S -1",
    ):
        yield CLEAN.replace(rows[1], b"WORD 1 0 0 1 " + proof, 1)
    for i, row in enumerate(rows):
        if row.startswith(b"REDUCE "):
            parts = row.split()
            parts[-4:] = [str(-int(x)).encode() for x in parts[-4:]]
            rows[i] = b" ".join(parts)
    yield b"\n".join(rows) + b"\n"


def damaged():
    """Change every geometry record and sample each numerical block."""
    rows = CLEAN.splitlines(keepends=True)
    for i, row in enumerate(rows):
        yield b"".join(rows[:i] + rows[i + 1:])
        tag, index, *_ = row.split()
        if i <= 80 or int(index) % 7 == 0 or i + 1 == len(rows) or (
                i > 80 and (rows[i - 1].split()[0] != tag or rows[i + 1].split()[0] != tag)):
            prefix, value = row.rsplit(b" ", 1)
            changed = prefix + b" " + str(int(value) + 1).encode() + b"\n"
            yield b"".join(rows[:i] + [changed] + rows[i + 1:])

    for proof in (
        b"1 S 2", b"1 S 02", b"1 S +2", b"1 S false", b"1 S 2 ", b"1 T -0", b"1 T 00", b"1 T +0", b"1 X 0",
        b"1 S 1000000000000004", b"1 T " + b"9" * 4000,
        b"129" + b" T 0" * 129,
        b"6 T 10000000000 S 1 T 10000000000 T -10000000000 S -1 T -10000000000",
    ):
        yield CLEAN.replace(rows[1], b"WORD 1 0 0 1 " + proof + b"\n", 1)

    for sep in (b"  ", b"\t", b"\r", b"\0", b"\x0b", b"\xff"):
        yield CLEAN.replace(b" ", sep, 1)
    yield CLEAN[:-1]
    yield CLEAN + b"\n"
    yield CLEAN + b"\0" * 65537
    yield b"A" * 4097 + CLEAN
    yield CLEAN.replace(b"J -1 1\n", b"J -1 01\n")
    yield CLEAN.replace(b"J -1 1\n", b"J 0 1\n")
    yield CLEAN.replace(b"TAU 280 ", b"TAU 279 ")
    yield CLEAN.replace(b"FORM 1 1 1\n", b"FORM 1 -1 1\n")
    yield CLEAN.replace(b"REDUCE 7 23 19 1 1 1 -2 3 1 -2", b"REDUCE 7 23 19 1 1 1 1 0 0 1")
    yield CLEAN.replace(b"REDUCE 5 16 13 1 0 1 -2 3 1 -2", b"REDUCE 5 16 13 1 0 1 2 3 -1 -2")
    yield rows[0] + rows[2] + rows[1] + b"".join(rows[3:])
    yield b""
    yield b"".join(rows[:81])


def inputs(check):
    seen = set()
    for good in alternatives():
        require(check(good), "valid alternative rejected")
        seen.add(sha256(good).digest())
    positives = len(seen)
    require(positives == 7, "missing positive control")
    for bad in damaged():
        digest = sha256(bad).digest()
        require(digest not in seen, "duplicate damaged input")
        require(not check(bad), f"accepted damage {digest.hex()}")
        seen.add(digest)
    negatives = len(seen) - positives
    require(negatives == 1064, "missing evidence tests")
    print(f"accepted {positives} controls, rejected {negatives} damaged documents")


def mutations():
    before = {}
    for row in CLEAN.decode().splitlines()[81:]:
        tag, index, value = row.split()
        before[tag, int(index)] = int(value)
    for tag, degrees in TARGETS.items():
        for n in degrees:
            yield tag, n, before[tag, n]


def replace_once(source, anchor, replacement):
    require(source.count(anchor) == 1, f"source anchor changed: {anchor}")
    return source.replace(anchor, replacement)


def python_input(data):
    try:
        return certificate.verify(data) == 832
    except ValueError:
        return False


def python_mutants():
    """Compile a fresh module per mutant. Only the series provider is replaced."""
    src = (ROOT / "modular_certs/series.py").read_text(encoding="utf-8")
    sites = {
        "E4": ("e4", "e4 = _integral(4, 60)", "E4 squared"),
        "E6": ("e6", "e6 = _integral(6, 60)", "E4 times E6"),
        "TAU": ("tau", "tau = delta_product(280)", "independent Delta expansions"),
        "P": ("counts", "counts = partitions(150)", "partition counts"),
    }
    original = certificate.series_fields
    try:
        for tag, n, value in mutations():
            var, anchor, check = sites[tag]
            edit = (f"{anchor}\n"
                    f"    {var} = {var}[:{n}] + ({var}[{n}] + 1,) + {var}[{n + 1}:]\n"
                    f"    activated.append({var}[{n}])")
            changed = replace_once(src, anchor, edit)
            namespace = {"activated": []}
            exec(compile(changed, f"<{tag}_{n}>", "exec"), namespace)
            certificate.series_fields = namespace["series_fields"]
            try:
                certificate.verify(CLEAN)
            except ValueError as error:
                require(str(error).startswith(check + " failed"), f"wrong check: {error}")
                require(namespace["activated"] == [value + 1], "inactive or repeated mutation")
            else:
                raise RuntimeError(f"survived {tag} {n}")
            yield tag, n, value + 1
    finally:
        certificate.series_fields = original


def c_command(binary, data, mutant=""):
    env = dict(os.environ, MUTANT=mutant)
    return subprocess.run([binary, "-"], env=env, input=data, capture_output=True)


def c_input(binary, data):
    run = c_command(binary, data)
    if run.returncode == 0:
        require(run.stdout == SUCCESS and not run.stderr, f"unexpected output: {run}")
        return True
    require(run.returncode == 1 and not run.stdout and
            re.fullmatch(rb"verification failed near record [0-9]+\n", run.stderr),
            f"abnormal exit: {run}")
    return False


def c_source():
    """Mutant schemata. Each branch is a distinct indexed arithmetic edit."""
    src = (ROOT / "csrc/series.h").read_text(encoding="utf-8")
    src = """static bool selected(const char *id)
{
    const char *name = getenv("MUTANT");
    return name && strcmp(name, id) == 0;
}
""" + src
    edits = {}
    for tag, n, _ in mutations():
        var = tag.lower()
        test = "" if tag == "TAU" else f"n == {n} && "
        edits.setdefault(tag, []).append(
            f'        if ({test}selected("{tag}_{n}")) {{\n'
            f'            ++{var}[{n}];\n'
            f'            fprintf(stderr, "{tag}_{n} %lld\\n", (long long){var}[{n}]);\n'
            '        }\n'
        )
    anchor = "        tau[n] = (int64_t)quotient;\n    }\n"
    src = replace_once(src, anchor, anchor + "".join(edits["TAU"]))
    anchor = "        square[n] = product_coeff(e4, e4, n);"
    src = replace_once(src, anchor, "".join(edits["E4"] + edits["E6"]) + anchor)
    anchor = "        p[n] = (int64_t)total;\n"
    return replace_once(src, anchor, anchor + "".join(edits["P"]))


def c_mutants(compiler):
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        main = tmp / "modular_cert.c"
        main.write_bytes((ROOT / "csrc/modular_cert.c").read_bytes())
        (tmp / "series.h").write_text(c_source(), encoding="utf-8")
        binary = tmp / "mutants"
        subprocess.run([*compiler, main, "-o", binary], check=True)
        require(c_input(binary, CLEAN), "inactive mutant baseline failed")
        for tag, n, value in mutations():
            name = f"{tag}_{n}"
            run = c_command(binary, CLEAN, name)
            # No corrupted field has yet been read. The arithmetic must
            # detect the fault before the equality check against that field.
            last = 668 if tag == "P" else 81
            expected = f"{name} {value + 1}\nverification failed near record {last}\n"
            require(run.returncode == 1 and not run.stdout and run.stderr == expected.encode(),
                    f"missed, crashed or survived {name}: {run}")
            yield tag, n, value + 1


def main():
    if len(sys.argv) == 1:
        inputs(python_input)
        outcomes = list(python_mutants())
    else:
        inputs(lambda data: c_input(sys.argv[1], data))
        outcomes = list(c_mutants(sys.argv[2:]))
    require(len(outcomes) == len(set(outcomes)) == 152, "incomplete mutant corpus")
    log = "".join(f"{tag} {n} {v} rejected\n" for tag, n, v in outcomes)
    print("killed 152/152 arithmetic mutants", sha256(log.encode()).hexdigest())


if __name__ == "__main__":
    main()
