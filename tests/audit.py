"""End-to-end parity, mutation testing and Linux process measurements."""

import ast
import hashlib
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import tokenize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cases import C_EDITS, PYTHON_EDITS, records


CORPUS = Path("corpus/lie.cert")
BUILD = Path(".build")
PY = [sys.executable, "-I", "-B"]
MODES = [PY, [sys.executable, "-I", "-O", "-B"]]
MODES += [args + ["-W", "error"] for args in MODES]
FAST = [".build/verify"]
SAN = [".build/verify-san"]
SCRIPT = "python/verify.py"


def digest(data):
    return hashlib.sha256(data).hexdigest().encode() + b"\n"


def run(args, output=None):
    """Only an explicit, single-line rejection counts. Any crash fails the audit."""
    p = subprocess.run(args, capture_output=True, timeout=90)
    if output is None:
        ok = (p.returncode == 1 and not p.stdout and p.stderr.startswith(b"reject: ")
              and p.stderr.count(b"\n") == 1)
    else:
        ok = p.returncode == 0 and not p.stderr and p.stdout == output
    if not ok:
        raise ValueError(f"unexpected result for {args!r} exit {p.returncode}, "
                         f"stdout {p.stdout[:120]!r}, stderr {p.stderr[:500]!r}")


def parity():
    for folder in ("python", "tests"):
        for path in Path(folder).glob("*.py"):
            tree = ast.parse(path.read_bytes())
            if any(isinstance(t, ast.Assert) for t in ast.walk(tree)):
                raise ValueError(f"optimization-sensitive statement in {path}")
            with path.open("rb") as file:
                for tok in tokenize.tokenize(file.readline):
                    if tok.type == tokenize.NUMBER:
                        int(tok.string, 0)
    data = CORPUS.read_bytes()
    if len(data.splitlines()) != 4063 or not data.endswith(b"END 111 4063\n"):
        raise ValueError("unexpected inventory")
    run([*PY, SCRIPT, "--generate"], data)
    for cmd in [m + [SCRIPT] for m in MODES] + [FAST, SAN]:
        run([*cmd, CORPUS], digest(data))
        print(*cmd, digest(data).decode().strip(), flush=True)


def change(src, dest, before, after):
    original = src.read_text()
    if original.count(before) != 1 or before == after:
        raise ValueError(f"ambiguous edit in {src} at {before}")
    dest.write_text(original.replace(before, after))


def exercise(cmd, alternate, files):
    if alternate:
        path = files[alternate[0]]
        # Python hashes each consumed row. With the EOF check disabled,
        # a trailing byte remains outside that digest. C hashes the whole buffer.
        ignored_tail = alternate[0] == "tail" and cmd[0] == sys.executable
        run([*cmd, path], digest((CORPUS if ignored_tail else path).read_bytes()))
    else:
        run([*cmd, CORPUS])


def python_mutants(work, files):
    folder = work / "python"
    shutil.copytree("python", folder)
    for name, old, new, *alternate in PYTHON_EDITS:
        path = folder / (name + ".py")
        src = Path("python") / path.name
        change(src, path, old, new)
        exercise([*MODES[-1], folder / "verify.py"], alternate, files)
        shutil.copyfile(src, path)
    print(f"Python source mutants killed {len(PYTHON_EDITS)}/{len(PYTHON_EDITS)}", flush=True)


def c_mutants(work, files):
    cc = shlex.split(os.environ["AUDIT_CC"])
    flags = shlex.split(os.environ["AUDIT_FLAGS"])
    san = shlex.split(os.environ["AUDIT_SAN"])
    base = [*cc, *flags, "-Ic"]
    for options in ([], san):
        exe = work / "edges"
        run([*base, *options, "tests/boundary.c", "-o", exe], b"")
        run([exe, "edges"], b"")
        for case in ("add", "sub", "neg", "mul", "lo", "hi"):
            run([exe, case])
    print("C arithmetic boundaries passed in both builds", flush=True)
    # Compile unaffected translation units just once. All C mutants run under
    # the same sanitizers as the full instrumented verifier.
    objects = {}
    for src in sorted(Path("c").glob("*.c")):
        obj = work / (src.stem + ".o")
        run([*base, *san, "-c", src, "-o", obj], b"")
        objects[src.stem] = obj
    for name, old, new, *alternate in C_EDITS:
        path = work / (name + ".c")
        change(Path("c") / path.name, path, old, new)
        others = [obj for key, obj in objects.items() if key != name]
        exe = work / "mutant"
        run([*base, *san, path, *others, "-o", exe], b"")
        exercise([exe], alternate, files)
    print(f"C source mutants killed {len(C_EDITS)}/{len(C_EDITS)}", flush=True)


def mutate():
    data = CORPUS.read_bytes()
    commands = [MODES[-1] + [SCRIPT], FAST, SAN]
    for cmd in commands:
        run([*cmd, CORPUS], digest(data))
    with tempfile.TemporaryDirectory(dir=BUILD) as folder:
        work = Path(folder)
        files = {}
        for i, (name, value) in enumerate(records(data).items()):
            dest = work / f"{i}.cert"
            dest.write_bytes(value)
            files[name] = dest
            for cmd in commands:
                try:
                    run([*cmd, dest])
                except ValueError as error:
                    raise ValueError(f"record mutation {name}") from error
        print(f"record mutants killed {len(files)}/{len(files)} in all three modes", flush=True)
        python_mutants(work, files)
        c_mutants(work, files)
    count = len(files) + len(PYTHON_EDITS) + len(C_EDITS)
    print(f"total killed {count}/{count}, sanitizer errors 0")


def measure(cmd, expected):
    p = subprocess.run([".build/measure", *cmd, CORPUS], capture_output=True, timeout=90)
    if p.returncode or p.stderr or not p.stdout.startswith(expected):
        raise ValueError(f"failed benchmark validation {cmd}")
    duration, peak = map(int, p.stdout[len(expected):].split())
    if duration <= 0 or not 0 < peak < 250 * 1024:
        raise ValueError(f"invalid duration or RSS outside budget for {cmd}")
    return duration, peak


def bench():
    expected = digest(CORPUS.read_bytes())
    commands = {"Python": PY + [SCRIPT], "C": FAST}
    medians = {}
    peak = {}
    for name, cmd in commands.items():
        _, warm = measure(cmd, expected)
        runs = [measure(cmd, expected) for _ in range(3)]
        times = [ns for ns, _ in runs]
        medians[name] = sorted(times)[1]
        peak[name] = max(warm, *(rss for _, rss in runs))
        print(name, "runs_ns", *times, "median_ns", medians[name], "peak_KiB", peak[name])
    ratio = (100 * medians["Python"] + medians["C"] // 2) // medians["C"]
    print(f"C speedup {ratio // 100}.{ratio % 100:02d}x, peak {max(peak.values())} KiB")


if __name__ == "__main__":
    os.environ.update(OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
    {"parity": parity, "bench": bench, "mutate": mutate}[sys.argv[1]]()
