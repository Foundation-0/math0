"""Exercise paired mathematical faults, damaged certificates, and live crashes."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory


FILES = (
    "README.md", "MANUSCRIPT.md", "verify_cubic_brauer_torsion.py", "independent_oracle.py",
    "mutate_cubic_brauer_torsion.py", "verify_bundle.py", "CERTIFICATES.json",
    "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)
ENGINES = FILES[2:4]
CHILD_SECONDS = 120
EXCEPTIONS = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError", "RuntimeError",
              "SyntaxError", "AssertionError", "AttributeError", "ZeroDivisionError", "RecursionError")

# Each edit changes the same mathematical datum in the two representations.
PAIRS = (
    ("shrink the coefficient box",
     ("S = box(15)", "S = box(14)"),
     ("tuples = coefficient_box(15)", "tuples = coefficient_box(14)")),
    ("weaken the ramified modulus",
     ("m = 9 if p == 3 else p", "m = 3 if p == 3 else p"),
     ("m = 9 if p == 3 else p", "m = 3 if p == 3 else p")),
    ("drop the height-100 search",
     ("for H in (3, 10, 30, 100):", "for H in (3, 10, 30):"),
     ("for H in (3, 10, 30, 100):", "for H in (3, 10, 30):")),
    ("weaken the conductor factor",
     ("N *= u * u * v * v * (3 if (u * u - v * v) % 9 == 0 else 27)",
      "N *= u * u * v * v * (3 if (u * u - v * v) % 9 == 0 else 9)"),
     ("total *= u * u * v * v * (3 if (u * u - v * v) % 9 == 0 else 27)",
      "total *= u * u * v * v * (3 if (u * u - v * v) % 9 == 0 else 9)")),
    ("corrupt a local certificate scale",
     ("(3, 4, 10, 15): {2: [1, [1, 1, 1, 1]]", "(3, 4, 10, 15): {2: [2, [1, 1, 1, 1]]"),
     ("(3, 4, 10, 15): {2: [1, [1, 1, 1, 1]]", "(3, 4, 10, 15): {2: [2, [1, 1, 1, 1]]")),
    ("alter the cubic form coefficient",
     ("a = cube(r - u) - cube(u) + 3 * A * u * s * h",
      "a = cube(r - u) - cube(u) + 2 * A * u * s * h"),
     ("p0 = cube(r - Z) - cube(Z) + 3 * A * Z * s * h - A * A * cube(h)",
      "p0 = cube(r - Z) - cube(Z) + 2 * A * Z * s * h - A * A * cube(h)")),
    ("flip a wild symbol sign",
     ("return (2 * (i * f - c * j) + a * e - b * d) % 3",
      "return (2 * (i * f - c * j) + a * e + b * d) % 3"),
     ("return (2 * (i * f - c * j) + a * e - b * d) % 3",
      "return (2 * (i * f - c * j) + a * e + b * d) % 3")),
    ("shift the wild unit labels",
     ("table[(s * x[0] % 9, s * x[1] % 9)] = (a, b, c)",
      "table[(s * x[0] % 9, s * x[1] % 9)] = (a, b, (c + 1) % 3)"),
     ("table[key] = (a, b, c)", "table[key] = (a, b, (c + 1) % 3)")),
    ("transpose the sigma action",
     ('require(vanishes(subv(shift(R, 0, 1), S)), "sigma R = S")',
      'require(vanishes(subv(shift(R, 1, 0), S)), "sigma R = S")'),
     ('check(in_span(vsub(shift(R, 0, 1), S)), "sigma R = S")',
      'check(in_span(vsub(shift(R, 1, 0), S)), "sigma R = S")')),
    ("drop a zeta prime",
     ("for p in (7, 11, 13, 17, 19, 23, 31, 37):", "for p in (7, 11, 13, 17, 19, 23, 31):"),
     ("for p in (7, 11, 13, 17, 19, 23, 31, 37):", "for p in (7, 11, 13, 17, 19, 23, 31):")),
    ("break the binary field construction",
     ("for n, M in enumerate((3, 7, 11, 19, 37, 67), 1):",
      "for n, M in enumerate((3, 7, 11, 19, 37, 65), 1):"),
     ("for poly in range((1 << n) | 1, 1 << (n + 1), 2):",
      "for poly in range((1 << n) | 1, 1 << (n + 1), 4):")),
    ("alter a model coefficient",
     ("models[17] = [qc(-9, 2), qc(-74, 18), qc(-74, 18), qc(0), qc(0)]",
      "models[17] = [qc(-9, 3), qc(-74, 18), qc(-74, 18), qc(0), qc(0)]"),
     ("return [kconst(-9, 2), kconst(-74, 18), kconst(-74, 18), kconst(0), kconst(0)]",
      "return [kconst(-9, 3), kconst(-74, 18), kconst(-74, 18), kconst(0), kconst(0)]")),
    ("invert the order test",
     ('require(times(D, E, n, P) is None, "generator order divides n")',
      'require(times(D, E, n, P) is not None, "generator order divides n")'),
     ('check(curve_mul(D, E, n, P) is None, "order divides n")',
      'check(curve_mul(D, E, n, P) is not None, "order divides n")')),
    ("flatten the split Tamagawa number",
     ("n if s else 2 - n % 2", "1 if s else 2 - n % 2"),
     ('out.append((p, r, "I" + str(n), n))', 'out.append((p, r, "I" + str(n), 1))')),
    ("drop the additive component count",
     ("tamagawa = 1 + roots", "tamagawa = roots"),
     ("tam = 1 + roots", "tam = roots")),
    ("drop the pairing sign",
     ("sign = qc(-1) if n == 3 else qc(1)", "sign = qc(1) if n == 3 else qc(1)"),
     ("sign = kconst(-1) if n == 3 else kconst(1)", "sign = kconst(1) if n == 3 else kconst(1)")),
    ("invert the isogeny exclusion",
     ('require(all((i * i - a * i + p) % ell for i in range(ell)), "isogeny exclusion")',
      'require(any((i * i - a * i + p) % ell == 0 for i in range(ell)), "isogeny exclusion")'),
     ('check(all((i * i - ap * i + p0) % ell != 0 for i in range(ell)), "isogeny edge")',
      'check(any((i * i - ap * i + p0) % ell == 0 for i in range(ell)), "isogeny edge")')),
    ("overstrip the tame valuation",
     ("while a % p == 0 and b % p == 0:", "while a % p == 0 or b % p == 0:"),
     ("while a % p == 0 and b % p == 0:", "while a % p == 0 or b % p == 0:")),
)


class GuardFailure(Exception):
    pass


class SuiteFailure(Exception):
    pass


class TimedOut(Exception):
    pass


def checked_path(path, directory=False):
    if ".." in path.parts:
        raise GuardFailure("parent traversal")
    path = Path.cwd().joinpath(path)
    try:
        for component in reversed(path.parents):
            if not stat.S_ISDIR(os.lstat(component).st_mode):
                raise GuardFailure("unsafe ancestor")
        mode = os.lstat(path).st_mode
    except OSError as error:
        raise GuardFailure("missing path") from error
    if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
        raise GuardFailure("unexpected path type")
    return path


def external_temp(root):
    candidates = [os.environ[k] for k in ("TMPDIR", "TEMP", "TMP") if os.environ.get(k)]
    usable = [checked_path(Path(p), True) for p in candidates or ["/tmp"]]
    if any(p.is_relative_to(root) for p in usable):
        raise GuardFailure("temporary directory is inside the bundle")
    return usable[0]


def check(condition, label):
    if not condition:
        raise SuiteFailure(label)


def reject_float(token):
    raise SuiteFailure("noninteger JSON number")


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def edit(program, changes):
    for old, new in changes:
        check(program.count(old) == 1, "mutation anchor must be unique")
        program = program.replace(old, new, 1)
    return program


def invoke(script, directory, *options, timeout=CHILD_SECONDS):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags += ["-W", "error"]
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    with subprocess.Popen([sys.executable, *flags, str(script), "--root", str(directory), *options],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env,
                          start_new_session=True) as child:
        try:
            out, err = child.communicate(timeout=timeout)
            return child.returncode, out, err
        except subprocess.TimeoutExpired:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            out, err = child.communicate()
            return 13, out, err


def tampered_certificates(raw):
    def transform(change):
        obj = json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
        parent, key, value = change
        document = obj
        for part in parent:
            obj = obj[part]
        obj[key] = value
        return encode(document)

    changes = (
        (("census",), "els", 2291),
        (("census",), "found", [2165, 2254, 2284, 2289]),
        (("census", "remaining", 0), 0, 4),
        (("families", "prime_product"), 1, 15),
        (("conductors",), "minimum", 28),
        (("conductors", "obstructed"), 0, 7873201),
        (("local", 0, 1, 0), 2, [1, 1, 1, 2]),
        (("symbols",), "unit_classes", 53),
        (("symbols", "brauer", 0), 3, [[1, 0, 1457]]),
        (("symbols",), "steinberg_grid", 358),
        (("identities",), "degree6_grid", 342),
        (("lattice", "subgrid_dets"), 0, 4),
        (("zeta", "cyclic", "counts"), 0, 12),
        (("torsion", 0), "order", 14),
        (("torsion", 0, "places", 0), 3, 12),
        (("torsion", 3), "pairing", [[-1, 2], [-1, 3]]),
        (("torsion", 4), "subgroup", 15),
    )
    data = [transform(change) for change in changes]
    marker = b'"els":2292'
    check(raw.count(marker) == 1, "certificate marker must be unique")
    return data + [b"\xef\xbb\xbf" + raw, b"\xff" + raw,
                   raw.replace(marker, b'"els":2292.0', 1),
                   raw.replace(marker, b'"els":NaN', 1),
                   raw[:-1], b'{"box":1,"box":2}\n',
                   raw.replace(marker, b'"els":' + b"9" * 5000, 1),
                   b"[" * 5000 + b"0" + b"]" * 5000 + b"\n",
                   b'{"box": [1, 2], "note": tru}\n']


def rejection(result, code, tag):
    actual, out, err = result
    return actual == code and not err and out.startswith(tag + b" ") and out.endswith(b"\n")


def score_crash(result):
    """Score an outcome as a rejection kill; call before authenticating crashes."""
    return int(rejection(result, 10, b"MATH-REJECT") or rejection(result, 11, b"CERT-REJECT"))


def authenticate_crash(result, stage, exception):
    code, out, err = result
    reached = ("REACHED-" + stage + "\n").encode()
    marker = (exception + ": ").encode()
    check(code == 1 and out == reached and b"Traceback" in err and marker in err and b"control" in err,
          "runtime crash failed stage or exception authentication")


def enforce_no_crash_kills(count):
    check(count == 0, "crash scored as a rejection")


def run_suite(root, work):
    sources = [(root.joinpath(name)).read_text(encoding="utf-8") for name in ENGINES]
    raw = (root.joinpath("CERTIFICATES.json")).read_bytes()
    marker = work.joinpath("descendant_survived")
    sleeper = work.joinpath("descendant_sleeper.py")
    sleeper.write_text(
        "import subprocess, sys, time\n"
        "subprocess.Popen([sys.executable, \"-c\", "
        "\"import sys, time; time.sleep(3); open(sys.argv[1], 'w').close()\", "
        + repr(str(marker)) + "])\n"
        "time.sleep(60)\n",
        encoding="utf-8")
    result = invoke(sleeper, work, timeout=1)
    check(result[0] == 13, "descendant sleeper was not timed out")
    with subprocess.Popen([sys.executable, "-c", "import time; time.sleep(4)"],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as nap:
        nap.communicate()
    check(not marker.exists(), "timed-out descendant survived")
    names = []
    jobs = []
    for index, (label, p, o) in enumerate(PAIRS):
        for engine, changes in enumerate(((p,), (o,))):
            script = work.joinpath(f"mutation_{index}_{engine}.py")
            script.write_text(edit(sources[engine], changes), encoding="utf-8")
            jobs.append((label, script, ("--math",)))
    cases = tampered_certificates(raw)
    check(len(set(cases)) == len(cases) and raw not in cases, "distinct certificate tampers")
    for index, data in enumerate(cases):
        name = f"case_{index}.json"
        (work.joinpath(name)).write_bytes(data)
        names.append(name)
    os.chmod(work.joinpath(names[-1]), 0)
    for name, source in zip(ENGINES, sources, strict=True):
        (work.joinpath(name)).write_text(source, encoding="utf-8")
    (work.joinpath("CERTIFICATES.json")).write_bytes(raw)
    crash_jobs = []
    for engine, source in enumerate(sources):
        for stage, signature in (("MATH", "def math_probe():\n"),
                                 ("CERT", "def certificate_probe(path, derived):\n")):
            for exception in EXCEPTIONS:
                script = work.joinpath(f"crash_{engine}_{stage}_{exception}.py")
                inject = (signature + f'    print("REACHED-{stage}", flush=True)\n'
                          f'    raise {exception}("control")\n')
                script.write_text(edit(source, [(signature, inject)]), encoding="utf-8")
                crash_jobs.append((stage, exception, script, ("--math",) if stage == "MATH" else ()))
    pool = ThreadPoolExecutor(max_workers=4)
    try:
        mutated = [(label, pool.submit(invoke, script, work, *options))
                   for label, script, options in jobs]
        certs = [pool.submit(invoke, work.joinpath(name), work, "--cases", *names, "CERTIFICATES.json")
                 for name in ENGINES]
        crashes = [((stage, exception), pool.submit(invoke, script, work, *options))
                   for stage, exception, script, options in crash_jobs]
        math_rejects = 0
        for label, job in mutated:
            result = job.result()
            if result[0] == 13:
                raise TimedOut
            check(rejection(result, 10, b"MATH-REJECT"), f"live mathematical rejection: {label}: {result}")
            math_rejects += 1
        cert_rejects = 0
        for job in certs:
            code, out, err = job.result()
            if code == 13:
                raise TimedOut
            lines = out.splitlines()
            check(code == 0 and not err and lines == [b"CERT-REJECT"] * len(cases) + [b"PASS"],
                  "certificate controls and clean baseline")
            cert_rejects += lines.count(b"CERT-REJECT")
        crash_kills = crash_count = 0
        for (stage, exception), job in crashes:
            result = job.result()
            if result[0] == 13:
                raise TimedOut
            crash_kills += score_crash(result)
            authenticate_crash(result, stage, exception)
            crash_count += 1
    except TimedOut:
        return 13, None
    finally:
        pool.shutdown(cancel_futures=True)
    enforce_no_crash_kills(crash_kills)
    wrong_kills = 0
    for engine, stage, tag, code in ((0, "MATH", "MATH-REJECT", 10), (1, "CERT", "CERT-REJECT", 11)):
        signature = "def math_probe():\n" if stage == "MATH" else "def certificate_probe(path, derived):\n"
        script = work.joinpath(f"misclassified_{stage}.py")
        inject = (signature + f'    print("{tag} misclassified", flush=True)\n'
                  f"    raise SystemExit({code})\n")
        script.write_text(edit(sources[engine], [(signature, inject)]), encoding="utf-8")
        options = ("--math",) if stage == "MATH" else ()
        result = invoke(script, work, *options)
        wrong_kills += score_crash(result)
    check(wrong_kills > 0, "misclassified crash escaped the live kill count")
    try:
        enforce_no_crash_kills(wrong_kills)
    except SuiteFailure:
        pass
    else:
        raise SuiteFailure("crash misclassification was accepted")
    return 0, {"mutation_pairs": math_rejects // len(ENGINES), "math_rejects": math_rejects,
               "certificate_cases": cert_rejects // len(ENGINES), "certificate_rejects": cert_rejects,
               "runtime_crashes": crash_count, "crash_as_kill": crash_kills,
               "wrongly_scored_crashes": wrong_kills, "descendant_reap_controls": 1,
               "misclassified_crash_controls": wrong_kills}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("."))
    args = parser.parse_args()
    try:
        root = checked_path(args.root, True)
        checked_path(Path(__file__))
        for name in FILES:
            if name in FILES[-2:]:
                try:
                    os.lstat(root.joinpath(name))
                except FileNotFoundError:
                    continue
            checked_path(root.joinpath(name))
        temp = external_temp(root)
        with TemporaryDirectory(dir=temp, prefix="brauer_mutation_") as staging:
            code, result = run_suite(root, Path(staging))
        if code:
            print("TIMEOUT")
            return code
        sys.stdout.buffer.write(encode(result))
    except GuardFailure as error:
        print("GUARD-REJECT", error)
        return 12
    except SuiteFailure as error:
        print("MATH-REJECT", error)
        return 10
    return 0


if __name__ == "__main__":
    sys.exit(main())
