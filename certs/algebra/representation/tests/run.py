"""Run from the repository root via make. Only the test runner invokes compilers."""

from hashlib import sha256
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations
from readback import check_corpus, check_sources

BUILD = Path(".build")
FILE = Path("certs/representation.cert")
DATA = FILE.read_bytes()
DIGEST = sha256(DATA).hexdigest().encode() + b"\n"
PY = [sys.executable, "-I", "-B"]
SCRIPT = "python/verify.py"
STRICT = ["-O", "-W", "error"]
BINARIES = [[BUILD / name] for name in ("verify", "verify-san")]
os.environ.update(TMPDIR=str(BUILD.resolve()), CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1",
                  ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
                  UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")


def run(cmd, *, output=DIGEST, rejection=None):
    r = subprocess.run(cmd, capture_output=True, timeout=60)
    if rejection is None:
        passed = r.returncode == 0 and not r.stderr and r.stdout == output
    else:
        # Never count a crash, sanitizer report or compiler error as a kill.
        passed = (r.returncode == 1 and not r.stdout and r.stderr.startswith(b"reject")
                  and r.stderr.count(b"\n") == 1 and rejection.encode() in r.stderr)
    if not passed:
        raise ValueError(f"{cmd} returned {r.returncode}, stdout={r.stdout[:256]!r}, "
                         f"stderr={r.stderr[:1024]!r}, expected rejection={rejection!r}")


def parity(folder):
    check_sources()
    check_corpus(DATA)
    regenerated = folder / "fresh.cert"
    run(PY + [SCRIPT, "--generate", regenerated])
    if regenerated.read_bytes() != DATA:
        raise ValueError("corpus is not reproducible")
    for optimized in (False, True):
        for strict in (False, True):
            flags = (["-O"] if optimized else []) + ["-B"] + (["-W", "error"] if strict else [])
            run([sys.executable, "-I", *flags, SCRIPT, FILE])
    for command in BINARIES:
        run([*command, FILE])
    print("regenerated corpus and six verifier modes agree", DIGEST.decode().strip())


def exercise_records(folder):
    cases = mutations.records(DATA)
    for name, data in cases.items():
        path = folder / (name + ".cert")
        path.write_bytes(data)
        for command in ([*PY, *STRICT, SCRIPT], *BINARIES):
            try:
                run([*command, path], rejection="")
            except ValueError as error:
                raise ValueError(f"record mutant {name}") from error
    print(f"certificate mutants killed {len(cases)}/{len(cases)} in Python and both C builds",
          flush=True)


def probe_source(command, folder, target):
    if target.startswith("+"):
        # A weakened guard lets the malformed witness past the verifier.
        # Python hashes the reconstructed records. C hashes the input bytes.
        path = folder / (target[1:] + ".cert")
        output = DIGEST if command[0] == sys.executable else (
            sha256(path.read_bytes()).hexdigest().encode() + b"\n")
        run([*command, FILE])
        run([*command, path], output=output)
    else:
        run([*command, FILE], rejection=target)


def mutate(src, dest, before, after):
    text = src.read_text()
    if text.count(before) != 1 or before == after:
        raise ValueError(f"mutation anchor in {src} must be unique: {before}")
    dest.write_text(text.replace(before, after))


def python_mutants(folder):
    tree = folder / "python"
    shutil.copytree("python", tree)
    for module, before, after, result in mutations.PYTHON:
        src = Path("python") / (module + ".py")
        dest = tree / src.name
        mutate(src, dest, before, after)
        probe_source([*PY, *STRICT, tree / "verify.py"], folder, result)
        shutil.copyfile(src, dest)
    n = len(mutations.PYTHON)
    print(f"Python source mutants killed {n}/{n}", flush=True)


def boundaries(exe):
    run([exe, "limits"], output=b"")
    expected = b"".join(sha256(bytes(range(n))).hexdigest().encode() + b"\n"
                        for n in range(130))
    run([exe, "sha"], output=expected)
    cases = {"add-high": "addition overflow", "add-low": "addition overflow",
             "sub-high": "subtraction overflow", "sub-low": "subtraction overflow",
             "mul-high": "multiplication overflow", "mul-low": "multiplication overflow",
             "div-high": "division overflow", "div-zero": "division by zero",
             "remainder": "nonintegral quotient"}
    for op, reason in cases.items():
        run([exe, op], rejection=reason)


def c_mutants(folder):
    base = shlex.split(os.environ["CC"]) + shlex.split(os.environ["CFLAGS"]) + ["-Ic"]
    for flags in (["-O3"], shlex.split(os.environ["SAN"])):
        cc = base + flags
        # Reuse only unchanged object files. Always recompile the mutated unit.
        objects = {}
        for src in sorted(Path("c").glob("*.c")):
            obj = folder / (src.stem + ".o")
            run([*cc, "-c", src, "-o", obj], output=b"")
            objects[src.stem] = obj
        exe = folder / "bounds"
        run([*cc, "tests/bounds.c", objects["wide"], objects["sha256"], "-o", exe],
            output=b"")
        boundaries(exe)
        for module, before, after, result in mutations.C:
            src = Path("c") / (module + ".c")
            dest = folder / src.name
            mutate(src, dest, before, after)
            unchanged = [obj for name, obj in objects.items() if name != module]
            exe = folder / "mutant"
            run([*cc, dest, *unchanged, "-o", exe], output=b"")
            probe_source([exe], folder, result)
    n = len(mutations.C)
    print(f"C source mutants killed {n}/{n} in both builds")
    print("10 arithmetic cases and 130 SHA-256 lengths passed in both C builds")


def audit(folder):
    for command in ([*PY, *STRICT, SCRIPT], *BINARIES):
        run([*command, FILE])
    exercise_records(folder)
    python_mutants(folder)
    c_mutants(folder)


def measure(cmd):
    result = subprocess.run([BUILD / "measure", *cmd], capture_output=True, timeout=60)
    digest, _, timing = result.stdout.partition(b"\n")
    if result.returncode or result.stderr or digest + b"\n" != DIGEST:
        raise ValueError("benchmark verification failed")
    elapsed, rss = map(int, timing.split())
    if elapsed <= 0 or not 0 < rss < 250 * 1024:
        raise ValueError(f"invalid duration or peak RSS outside budget: {elapsed} ns, {rss} KiB")
    return elapsed, rss


def benchmark():
    commands = ([*PY, SCRIPT, FILE], [*BINARIES[0], FILE])
    samples = ([], [])
    peak = [0, 0]
    for i in range(4):
        for j, cmd in enumerate(commands):
            elapsed, rss = measure(cmd)
            peak[j] = max(peak[j], rss)
            if i:
                samples[j].append(elapsed)
    py, c = (sorted(group)[1] for group in samples)
    for name, values, median, rss in zip(("Python", "C11"), samples, (py, c), peak):
        print(f"{name} measured_ns={values} median_ns={median} peak_KiB={rss}")
    print(f"speedup={py}/{c} (approximately {(py + c//2)//c}x)")


if __name__ == "__main__":
    if sys.argv[1:] == ["benchmark"]:
        benchmark()
    elif sys.argv[1:] in (["parity"], ["audit"]):
        with TemporaryDirectory(dir=BUILD) as temp:
            {"parity": parity, "audit": audit}[sys.argv[1]](Path(temp))
    else:
        sys.exit("usage: run.py parity|audit|benchmark")
