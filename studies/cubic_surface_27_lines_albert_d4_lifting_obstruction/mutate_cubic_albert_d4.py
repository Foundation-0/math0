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
    "README.md", "MANUSCRIPT.md", "verify_cubic_albert_d4.py", "independent_oracle.py",
    "mutate_cubic_albert_d4.py", "verify_bundle.py", "CERTIFICATES.json",
    "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)
ENGINES = FILES[2:4]
CHILD_SECONDS = 120
EXCEPTIONS = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError", "RuntimeError",
              "SyntaxError", "AssertionError", "AttributeError", "ZeroDivisionError", "RecursionError")

# Each edit changes the same mathematical datum in the two representations.
PAIRS = (
    ("diagonal cubic sign",
     ("terms = {(0, 1, 2): 1}", "terms = {(0, 1, 2): -1}"),
     ("polynomial = {(0, 1, 2): 1}", "polynomial = {(0, 1, 2): -1}")),
    ("reverse the v1 v2 octonion product",
     ("    a, u, v, b = x[0]", "    if x == unit(8, 4) and y == unit(8, 5):\n"
      "        return unit(8, 3)\n    a, u, v, b = x[0]"),
     ("    a, b = x[:4], x[4:]", "    if x == (0, 1, 0, 0, 0, 1, 0, 0) and y == (0, 0, 1, 0, 0, 0, 1, 0):\n"
      "        return (0, 0, 0, -2, 0, 0, 0, 2)\n    a, b = x[:4], x[4:]")),
    ("change the exceptional–conic incidence rule",
     ("graph = [{j for j in v if intersection(x, lines[j]) == 1} for x in lines]",
      "graph = [{j for j in v if (i % 6 == j % 6 if (i < 6 <= j < 12 or j < 6 <= i < 12) "
      "else intersection(x, lines[j]) == 1)} for i, x in enumerate(lines)]"),
     ("    return x != y", "    return x == y")),
    ("remove tritangents through line zero",
     ("triangles = list(cliques(graph, 3, v))", "triangles = [t for t in cliques(graph, 3, v) if 0 not in t]"),
     ("if t[1] in incident[t[0]]", "if t[0] != 0 and t[1] in incident[t[0]]")),
    ("require four opposite-row meetings instead of five",
     ("len(graph[x] & set(b)) == 5", "len(graph[x] & set(b)) == 4"),
     ("sum(v in incident[u] for v in layer[j]) == 5", "sum(v in incident[u] for v in layer[j]) == 4")),
    ("replace the Cremona involution by the identity",
     ("    parity = {identity: 0}", "    moves[5] = identity\n    parity = {identity: 0}"),
     ("moves.append(tuple(cremona))", "moves.append(tuple(universe))")),
    ("exchange the Albert slots of the first two diagonal lines",
     ("SLOTS = (0, 19, 12, 13, 14, 18, 26, 1,", "SLOTS = (1, 19, 12, 13, 14, 18, 26, 0,"),
     ("INVERSE_SLOTS = (0, 7, 12,", "INVERSE_SLOTS = (7, 0, 12,")),
    ("alter the simple root system",
     ("roots = [add(e[i], e[i + 1], -1) for i in range(5)] + [(1, -1, -1, -1, 0, 0, 0)]",
      "roots = [add(e[i], e[i + 1], -1) for i in range(5)] + [(1, -1, -1, 0, -1, 0, 0)]"),
     ("edges = {(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)}",
      "edges = {(0, 1), (1, 2), (2, 3), (3, 4), (3, 5)}")),
    ("drop the commuting row R(3,1,3)",
     ('                rows["R", i, j, start] = bits, 0',
      '                if (i, j, start) != (3, 1, 3):\n                    rows["R", i, j, start] = bits, 0'),
     ("                equations[r, i, j, v] = trail, 0",
      "                if use_even or (i, j, v) != (3, 1, 3):\n                    equations[r, i, j, v] = trail, 0")),
    ("build the even generators from the wrong coset",
     ("    even = [tuple(moves[0][s[u]] for u in range(27)) for s in moves]",
      "    even = [tuple(moves[1][s[u]] for u in range(27)) for s in moves]"),
     ("        actions = [tuple(moves[0][u] for u in reflection) for reflection in moves]",
      "        actions = [tuple(moves[1][u] for u in reflection) for reflection in moves]")),
    ("fix D1 in place of the identity",
     ("for point in ((0, 1, 2), (0,), (0, 1)):", "for point in ((0,), (0,), (0, 1)):"),
     ("for fixed in ((0, 1, 2), (0,), (0, 1)):", "for fixed in ((0,), (0,), (0, 1)):")),
    ("replace the rank-two target by D2",
     ("for point in ((0, 1, 2), (0,), (0, 1)):", "for point in ((0, 1, 2), (0,), (1,)):"),
     ("for fixed in ((0, 1, 2), (0,), (0, 1)):", "for fixed in ((0, 1, 2), (0,), (1,)):")),
    ("invert the cubic preservation RHS P(1,0,8,13)",
     ("int(coefficient != coefficients[target])",
      'int(coefficient != coefficients[target]) ^ int((prefix, i, t) == ("P", 1, (0, 8, 13)))'),
     ("int(signed[t] != signed[image])",
      'int(signed[t] != signed[image]) ^ int((p, i, t) == ("P", 1, (0, 8, 13)))')),
    ("omit even relation ER(1,0,5)",
     ('                rows["ER", i, j, start] = bits, 0',
      '                if (i, j, start) != (1, 0, 5):\n                    rows["ER", i, j, start] = bits, 0'),
     ("                equations[r, i, j, v] = trail, 0",
      "                if not use_even or (i, j, v) != (1, 0, 5):\n                    equations[r, i, j, v] = trail, 0")),
    ("shift the even relation sign bits",
     ("                    bits ^= 1 << (27 * (i - 1) + u)",
      "                    bits ^= 1 << (27 * (i - 1) + (u + 1) % 27)"),
     ("                    trail.append(27 * (i - first) + u)",
      "                    trail.append(27 * (i - first) + (u + 1) % 27)")),
    ("remove the trace monomial on slots 3,11,19",
     ("    require(set(terms.values()) == {-1, 1}",
      "    del terms[3, 11, 19]\n    require(set(terms.values()) == {-1, 1}"),
     ("    expect(set(polynomial.values()) == {-1, 1}",
      "    del polynomial[3, 11, 19]\n    expect(set(polynomial.values()) == {-1, 1}")),
    ("replace even generator g1 by the identity",
     ("    inverses = [tuple(g.index(u)", "    even[1] = tuple(range(27))\n    inverses = [tuple(g.index(u)"),
     ("        inverse = [{u: v", "        actions[1] = tuple(range(27))\n        inverse = [{u: v")),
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
        (("geometry",), "meeting_edges", 136), (("geometry",), "skew_edges", 217),
        (("geometry",), "root_count", 70), (("geometry", "orders"), 0, 51841),
        (("geometry", "triangles", 0), 0, 26), (("geometry", "sixes"), 0, [0]),
        (("geometry", "double_sixes", 0), 1, 71), (("slots",), 0, 1),
        (("octonion_table", 1, 2), 6, -1), (("cubic", 0), 3, -1),
        (("stabilizer_ranks",), 1, 676), (("lifting", "individual_signs"), 0, []),
        (("lifting", "d4_proof", 0), 4, 12), (("lifting", "even_proof", 0), 4, 12),
        (("lifting", "even_ranks"), 1, 129), (("lifting", "subsets", 0), 2, 99),
    )
    data = [transform(change) for change in changes]
    return data + [b"\xef\xbb\xbf" + raw, b"\xff" + raw, raw.replace(b":21,", b":21.0,", 1),
                   raw.replace(b":21,", b":NaN,", 1), raw[:-1], b'{"slots":[],"slots":[]}\n',
                   raw.replace(b":21,", b":" + b"9" * 5000 + b",", 1),
                   b"[" * 5000 + b"0" + b"]" * 5000 + b"\n",
                   b'{"slots": [1, 2], "note": tru}\n']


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
    for index, (label, p, o, *extra) in enumerate(PAIRS):
        for engine, changes in enumerate(((p,), (o, *extra))):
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
        with TemporaryDirectory(dir=temp, prefix="cubic_mutation_") as staging:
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
