"""Single-field corruptions, missing evidence and refusal isolation."""
from pathlib import Path
import re
import subprocess

from ramcert import certificate


ROOT = Path(__file__).resolve().parents[1]


def _certificate(name):
    return (ROOT / "certs" / (name + ".rc")).read_bytes()


def _replace(data, i, j, word):
    lines = data.splitlines(keepends=True)
    fields = lines[i].rstrip(b"\n").split(b" ")
    if word is None:
        del fields[j]
    else:
        fields[j] = word
    lines[i] = b" ".join(fields) + b"\n"
    return b"".join(lines)


def corruptions():
    """Mutate every numeric field of a bipartite and a nonbipartite lift."""
    for name in ("K4", "K3_3"):
        data = _certificate(name)
        ordinal = 0
        for i, line in enumerate(data.splitlines()):
            fields = line.split()
            tag = fields[0].decode("ascii")
            rows = data.splitlines(keepends=True)
            yield f"{name} drop row {i}", b"".join(rows[:i] + rows[i+1:]), 0
            for j, word in enumerate(fields[1:], 1):
                ordinal += 1
                label = f"{name} {tag} {i}/{j}"
                # These fields have an individual equality guard in both
                # verifiers, independent of parsing or range validation.
                isolated = tag in {"incidence", "kernel", "sturm", "bass",
                                   "jury", "verdict", "floor", "signing"}
                altered = str(int(word) + 1).encode("ascii")
                yield label, _replace(data, i, j, altered), ordinal if isolated else 0
                yield label + " omitted", _replace(data, i, j, None), 0

    for name in ("Outside28", "Outside32", "Boundary24", "Mixed10"):
        data = _certificate(name)
        for i, line in enumerate(data.splitlines()):
            tag, *values = line.split()
            if tag not in (b"verdict", b"jury", b"sturm", b"kernel"):
                continue
            for j, value in enumerate(values, 1):
                yield f"{name} {i}/{j}", _replace(data, i, j, str(1-int(value)).encode()), 0

    data = _certificate("K4")
    for i, bad in enumerate((
        b"", b" ", b"\n", data + b"\n", data + data, data[:-1], data + b"\x00",
        data.replace(b"\n", b"\r\n"), data.replace(b" ", b"  ", 1),
        data.replace(b"edges", b"unknown"), data.replace(b"0 1", b"1 0", 1),
        data.replace(b"0 1 0 2", b"0 2 0 1", 1), data.replace(b"0 1", b"0 2", 1),
        data.replace(b"0 1", b"0 0", 1), data.replace(b"0 1", b"-1 1", 1),
        data.replace(b"0 1", b"0 4", 1), data.replace(b"graph 4", b"graph 04", 1),
        data.replace(b" 0 ", b" -0 ", 1), data.replace(b" 0 ", b" +0 ", 1),
        data.replace(b" 0 ", b" 0_0 ", 1), data.replace(b" 0 ", " ٠ ".encode(), 1),
        data.replace(b" 0 ", b" null ", 1), data.replace(b" 0 ", b" 0.0 ", 1),
        data.replace(b" 0 ", b" 0/1 ", 1), data.replace(b" 0 ", b" false ", 1),
        _replace(data, 4, 4, str(2**127-1).encode()),
        _replace(data, 4, 4, str(-(2**127)).encode()),
        _replace(data, 4, 4, b"9"*5000),
    )):
        yield f"syntax or range {i}", bad, 0

    # Rewire two edges while keeping every degree, vertex and edge count.
    # The triangular prism is connected, cubic and nonbipartite.
    data = _certificate("K3_3")
    pairs = [(0, 1), (0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4)]
    edges = b"edges " + b" ".join(str(x).encode() for pair in pairs for x in pair)
    yield "regular switch", data.replace(data.splitlines()[1], edges), 0
    # Same degree, radical, Jury tests and component data. Only the
    # power-sum check distinguishes these proposed multiplicities in C.
    data = _certificate("Petersen")
    yield "wrong multiplicities", data.replace(b"factor 4 1 1 2", b"factor 3 1 1 2", 1).replace(
        b"factor 5 1 1 -1", b"factor 6 1 1 -1", 1), 0
    # Replace a factor AND recompute every directly dependent local field.
    # The lie survives local spectral inequalities, but fails R(A) = 0.
    data = _certificate("K7")
    yield "consistent false factor", data.replace(b"factor 6 1 1 1", b"factor 6 1 1 0").replace(
        b"bass 1 1 5", b"bass 1 0 5"), 0


def check_c(executable, data, accepted, skip=0):
    args = [executable, str(skip)] if skip else [executable]
    p = subprocess.run(args, input=data, capture_output=True, timeout=20)
    expected = (0, b"verified\n", b"") if accepted else (1, b"", b"rejected\n")
    if (p.returncode, p.stdout, p.stderr) != expected:
        raise RuntimeError(f"C result mismatch {p.returncode} {p.stdout!r} {p.stderr!r}")


def _mutated_python():
    # Replace the canonical byte comparison by its one-field deletion.
    # The production checker has no bypass option.
    source = Path(certificate.__file__).read_text(encoding="utf-8")
    target = 'encode(g, mode == b"1") != data'
    if source.count(target) != 1:
        raise RuntimeError("comparison site changed")
    namespace = dict(vars(certificate))

    def differs(expected, actual):
        tokens = list(re.finditer(rb" -?[0-9]+", expected))
        i = namespace["omit"]-1
        a = tokens[i].span()
        b = list(re.finditer(rb" -?[0-9]+", actual))[i].span()
        return expected[:a[0]] + expected[a[1]:] != actual[:b[0]] + actual[b[1]:]

    namespace["differs"] = differs
    changed = source.replace(target, 'differs(encode(g, mode == b"1"), data)')
    exec(compile(changed, "<field deletion>", "exec"), namespace)
    return namespace


def build_mutated_c():
    source = (ROOT / "c/verify.c").read_text(encoding="utf-8")
    replacements = (
        ("static Z number(void)\n{", "static int ordinal, omit;\nstatic Z number(void)\n{\n    ++ordinal;"),
        ("if (number() != x)", "if (number() != x && ordinal != omit)"),
        ("int main(void)\n{", "int main(int argc, char **argv)\n{\n    omit = argc == 2 ? atoi(argv[1]) : 0;"),
    )
    for original, mutated in replacements:
        if source.count(original) != 1:
            raise RuntimeError("refusal site changed")
        source = source.replace(original, mutated)
    binary = ROOT / "build/omit"
    subprocess.run(["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-I", ROOT / "c", "-x", "c", "-", "-o", binary],
                   input=source.encode(), check=True)
    return binary


def run(executable):
    seen = set()
    mutated_c = build_mutated_c()
    mutated_python = _mutated_python()
    isolated = 0
    for label, data, ordinal in corruptions():
        if data in seen:
            continue
        seen.add(data)
        try:
            certificate.verify(data)
        except ValueError:
            pass
        else:
            raise RuntimeError("Python accepted " + label)
        try:
            check_c(executable, data, False)
            if ordinal:
                mutated_python["omit"] = ordinal
                mutated_python["verify"](data)
                check_c(mutated_c, data, True, ordinal)
                isolated += 1
        except (RuntimeError, ValueError) as exc:
            raise RuntimeError(f"mutation {label} failed") from exc
    if min(len(seen), isolated) < 80:
        raise RuntimeError("insufficient distinct mutations")
    return len(seen), isolated
