#!/usr/bin/env python3
"""Seal or verify the exact Hodge-Grothendieck computations.

--write validates staged certificate bytes before replacing the seal files.
--write records three interpreter modes and their byte parity. --check hashes
the entire seal first, recomputes the certificate and the active mode's record
in memory, and compares them without writing to the bundle.
"""
import ast
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import tokenize
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = "verify_hg_frontier.py"
INDEP = "independent_checks.py"
MUTATE = "mutate_hg_frontier.py"
SELF = "run_r4.py"
MANUSCRIPT = "MANUSCRIPT.md"
REPORT = "STUDY_REPORT.md"
README = "README.md"
CERTS = "hg_frontier_certificates.json"
RECEIPT = "R4_RECEIPT.json"
SUMS = "SHA256SUMS.txt"
FAILURE = "R4_FAILURE.json"
SANDBOX = ".r4_sandbox"
ARTIFACTS = (
    "vector1_strike3_jacobian.py", "vector1_unitcorner.py",
    "vector1_positivity.py", "vector1_q8sq_hunt.py", "stab_reverify.py",
    "vector2_rr3.py", "vector2_part5.py", "test_poly_pure_upgrade.py",
    "verify_vector3.py", "compute_3a.py", "compute_3a_cubic.py",
    "compute_3a_cubic2.py", "compute_3a_tiformula.py",
)
MODULES = ("explore_strike3.py", "rank_strike3.py", "tannakian_core.py")
CORE = (VERIFY, INDEP, MUTATE, SELF)
COMPANIONS = ARTIFACTS + MODULES
TRACKED = (MANUSCRIPT, REPORT, README, CERTS) + CORE + COMPANIONS
DELIVERABLES = TRACKED + (RECEIPT,)
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
PROGRAMS = (VERIFY, INDEP, MUTATE)
IMPORTS = {"os", "sys", "re", "ast", "json", "hashlib", "random", "subprocess",
           "itertools", "fractions", "concurrent.futures", "math", "collections",
           "io", "tokenize", "shutil", "tempfile", "time", "heapq", "copy"}
LOCAL_MODULES = {name[:-3] for name in (*COMPANIONS, *CORE)}
MATH = {"gcd", "comb", "isqrt", "lcm"}
BANNED_NAMES = {"float", "complex", "eval", "__import__", "exec"}

# generic cleanliness patterns: structural shapes only, no private wordlists
ID_SHAPE = re.compile(r"\b[A-Z]{1,6}-[0-9]{1,5}\b")
HOME_PATH = re.compile(r"/home/" + r"[^/\s]+/" + r"|/Users/" + r"[^/\s]+/")
DASHES = re.compile("[" + chr(0x2013) + chr(0x2014) + "]")
MENTION = re.compile(r"(?<![\w.\\/@])@[A-Za-z][A-Za-z0-9-]*")
FENCE = re.compile(r"^\s*```")
INLINE_CODE = re.compile(r"`[^`]*`")


def read(name):
    with open(os.path.join(HERE, name), "rb") as f:
        return f.read()


def digest(data):
    return hashlib.sha256(data).hexdigest()


# ------------------------------------------------------------------ hygiene
def lint(src, allow=(), strict=True):
    """AST hygiene gate. strict=True also bans true division (core files)."""
    out = []
    for n in ast.walk(ast.parse(src)):
        at = getattr(n, "lineno", 0)
        if isinstance(n, ast.Assert):
            out.append((at, "assert statement"))
        elif isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
            out.append((at, "inexact literal"))
        elif strict and isinstance(n, ast.Div):
            out.append((at, "true division"))
        elif isinstance(n, ast.Name) and n.id in BANNED_NAMES - set(allow):
            out.append((at, "name " + n.id))
        elif isinstance(n, ast.Import):
            out += [(at, "import " + a.name) for a in n.names
                    if a.name not in IMPORTS and a.name not in LOCAL_MODULES]
        elif isinstance(n, ast.ImportFrom):
            if n.level == 0 and n.module not in IMPORTS and n.module not in LOCAL_MODULES:
                out.append((at, "import " + str(n.module)))
            elif n.module == "math":
                out += [(at, "math." + a.name) for a in n.names if a.name not in MATH]
    return out


# --------------------------------------------------------------- cleanliness
def _scan_text(text, where, out):
    for name, pat in (("id-shape", ID_SHAPE), ("home-path", HOME_PATH),
                      ("em/en-dash", DASHES), ("at-mention", MENTION)):
        for m in pat.finditer(text):
            out.append("%s: %s %r" % (where, name, m.group(0)))


def scan_py_text(src, where, out):
    """AST-folded scan of a python file: string constants + comment tokens."""
    try:
        tree = ast.parse(src)
    except SyntaxError as err:
        out.append("%s: unparseable (%s)" % (where, err))
        return
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            _scan_text(node.value, where + " string", out)
    try:
        for tok in tokenize.generate_tokens(io.StringIO(src).readline):
            if tok.type == tokenize.COMMENT:
                _scan_text(tok.string, where + " comment", out)
    except tokenize.TokenError as err:
        out.append("%s: tokenize error %s" % (where, err))


def scan_md_text(text, where, out):
    in_fence = False
    for ln in text.split("\n"):
        if FENCE.match(ln):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        _scan_text(ln, where, out)          # dashes/paths/ids anywhere in prose
        _scan_text(INLINE_CODE.sub("", ln), where + " prose", out)  # mentions


def _json_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from _json_strings(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            yield key
            yield from _json_strings(item)


def _json_floats(value, where, out):
    if type(value).__name__ in ("float", "complex"):
        out.append("%s: inexact value %r" % (where, value))
    elif isinstance(value, list):
        for i, item in enumerate(value):
            _json_floats(item, "%s[%d]" % (where, i), out)
    elif isinstance(value, dict):
        for key, item in value.items():
            _json_floats(item, "%s.%s" % (where, key), out)


def scan_json_text(text, where, out):
    try:
        value = json.loads(text)
    except ValueError as err:
        out.append("%s: invalid JSON (%s)" % (where, err))
        return
    for s in _json_strings(value):
        _scan_text(s, where + " string", out)
    _json_floats(value, where, out)


def cleanliness(name, out):
    path = os.path.join(HERE, name)
    if not os.path.isfile(path):
        return
    text = read(name).decode("utf-8")
    if name.endswith(".py"):
        scan_py_text(text, name, out)
    elif name.endswith(".md"):
        scan_md_text(text, name, out)
    elif name.endswith(".json"):
        scan_json_text(text, name, out)
    else:
        _scan_text(text, name, out)


def bytecode():
    bad = []
    for root, dirs, files in os.walk(HERE):
        if SANDBOX in dirs:
            bad.append("leftover sandbox " + os.path.relpath(os.path.join(root, SANDBOX), HERE))
        if "__pycache__" in dirs:
            bad.append(os.path.relpath(os.path.join(root, "__pycache__"), HERE))
        for f in files:
            if f.endswith(".pyc"):
                bad.append(os.path.relpath(os.path.join(root, f), HERE))
    return bad


def gate(writing):
    err = ["missing deliverable " + name for name in TRACKED
           if not os.path.isfile(os.path.join(HERE, name)) and (name != CERTS or not writing)]
    # the bundle directory must contain no unlisted entry (sealed inventory)
    allowed = set(DELIVERABLES) | {SUMS, FAILURE}
    err += ["unlisted bundle entry " + name
            for name in sorted(set(os.listdir(HERE)) - allowed)]
    if err:
        return err
    # scanner self-tests: every gate must have teeth
    if not lint("assert x"):
        err.append("self-test: lint misses bare assert")
    if not lint("x = 1" + ".5"):
        err.append("self-test: lint misses float literal")
    if not lint("x = a / b"):
        err.append("self-test: lint misses true division")
    if not lint("import socket"):
        err.append("self-test: lint misses banned import")
    probe = []
    _scan_text("ABC" + "-" + "123", "self", probe)
    if not probe:
        err.append("self-test: cleanliness misses id-shape")
    probe = []
    _scan_text("a " + chr(0x2014) + " b", "self", probe)
    if not probe:
        err.append("self-test: cleanliness misses em dash")
    probe = []
    _scan_text("/home/" + "user/x", "self", probe)
    if not probe:
        err.append("self-test: cleanliness misses home path")
    probe = []
    _scan_text("hi @" + "bob", "self", probe)
    if not probe:
        err.append("self-test: cleanliness misses at-mention")
    # hygiene gates
    for name in CORE:
        err += ["%s:%s: %s" % (name, at, what)
                for at, what in lint(read(name).decode())]
    for name in COMPANIONS:
        err += ["%s:%s: %s" % (name, at, what)
                for at, what in lint(read(name).decode(), strict=False)]
    # cleanliness over all tracked files plus seals when present
    targets = list(TRACKED)
    for extra in (RECEIPT, SUMS):
        if os.path.isfile(os.path.join(HERE, extra)):
            targets.append(extra)
    for name in targets:
        cleanliness(name, err)
    err += ["bytecode: " + b for b in bytecode()]
    # certificates shape
    cpath = os.path.join(HERE, CERTS)
    if os.path.isfile(cpath):
        try:
            doc = json.loads(read(CERTS).decode())
            if not isinstance(doc, dict) or doc.get("scheme") != "hg-frontier-r4-certificates-v1":
                err.append("certificates: wrong scheme")
            elif not isinstance(doc.get("certificates"), dict) or not doc["certificates"]:
                err.append("certificates: empty")
        except ValueError as err2:
            err.append("certificates: invalid JSON (%s)" % err2)
    return err


# ------------------------------------------------------------------- runner
def launch(mode, name, args, timeout=3600):
    e = dict(os.environ)
    e["PYTHONDONTWRITEBYTECODE"] = "1"
    e["HG_R4_DEPTH"] = str(int(e.get("HG_R4_DEPTH", "0")) + 1)
    return subprocess.run([sys.executable, *mode, os.path.join(HERE, name), *args],
                          capture_output=True, cwd=HERE, timeout=timeout, env=e)


def usage_errors():
    """All three programs must reject bad CLI with exit 2, usage on stderr,
    empty stdout, no traceback."""
    err, cases = [], []
    for name in PROGRAMS:
        for args in (["--bogus"], ["--jobs"], ["--jobs", "x"], ["--jobs", "0"],
                     ["--jobs", "3"], ["extra"]):
            cases.append((name, args))
    for name, args in cases:
        p = launch(MODES[0], name, args, timeout=120)
        if p.returncode != 2 or p.stdout or not p.stderr or b"Traceback" in p.stderr:
            err.append("%s %r: exit %d stdout %dB stderr %dB" %
                       (name, args, p.returncode, len(p.stdout), len(p.stderr)))
    return err, len(cases)


def file_digests(names):
    return {name: digest(read(name)) for name in names
            if os.path.isfile(os.path.join(HERE, name))}


def bundle_state():
    """Full bundle state for check mode: listing plus (digest, mtime_ns) of
    every entry, so any file, mtime or listing mutation during --check fails."""
    state = {}
    for name in sorted(os.listdir(HERE)):
        path = os.path.join(HERE, name)
        if os.path.isfile(path):
            with open(path, "rb") as f:
                data = f.read()
                mtime = os.fstat(f.fileno()).st_mtime_ns
            state[name] = (digest(data), mtime)
        else:
            state[name] = ("directory", None)
    return state


def checksum_bytes(digests):
    return "".join("%s  %s\n" % (value, name)
                   for name, value in sorted(digests.items())).encode()


def preflight(snapshot):
    if FAILURE in snapshot:
        return ["stale " + FAILURE + " present"]
    # sealed inventory: the directory listing must equal DELIVERABLES + SUMS
    listing = set(os.listdir(HERE))
    expected = set(DELIVERABLES) | {SUMS}
    extra = sorted(listing - expected)
    if extra:
        return ["unlisted bundle entry " + name for name in extra]
    missing = sorted(expected - listing)
    if missing:
        return ["missing sealed file " + name for name in missing]
    manifest = read(SUMS)
    expected_bytes = checksum_bytes({n: snapshot[n] for n in DELIVERABLES})
    if manifest == expected_bytes:
        return []
    lines = manifest.splitlines()
    expected = expected_bytes.splitlines()
    if len(lines) != len(expected):
        return ["checksum manifest entry count differs"]
    errors = ["checksum mismatch: " + want.split(b"  ", 1)[1].decode()
              for got, want in zip(lines, expected) if got != want]
    return errors or ["checksum manifest line endings differ"]


def current_mode():
    if sys.flags.optimize:
        return MODES[1]
    return MODES[2] if "error" in sys.warnoptions else MODES[0]


def run_mode(mode, programs, jobs, stage):
    runs, last, certificate = [], {}, None
    for name in programs:
        args = ["--jobs", str(jobs)]
        if stage is not None and name == VERIFY:
            args += ["--write", stage]
        if stage is not None and name == INDEP:
            args += ["--certificate-file", stage]
        try:
            proc = launch(mode, name, args)
        except subprocess.TimeoutExpired:
            return ["%s %s: timed out" % (name, " ".join(mode))], None, None, None
        lines = proc.stdout.decode().splitlines()
        if proc.returncode or proc.stderr:
            failures = [line.strip() for line in lines if line.startswith(("FAIL", "ERROR", "     "))]
            detail = "\n".join(failures[-12:])
            if proc.stderr:
                detail += "\n" + proc.stderr.decode()[-900:]
            return ["%s %s: exit %d%s" % (name, " ".join(mode), proc.returncode,
                                         "\n" + detail if detail else "")], None, None, None
        runs.append({"mode": " ".join(mode), "program": name, "exit": proc.returncode,
                     "stdout_sha256": digest(proc.stdout), "summary": lines[-1] if lines else ""})
        last[name] = lines
        if stage is not None and name == VERIFY:
            with open(stage, "rb") as f:
                certificate = f.read()
    return [], runs, last, certificate


def run_all(jobs, writing, snapshot, work):
    err = gate(writing)
    if err:
        return err, None, None
    err, usages = usage_errors()
    if err:
        return err, None, None
    depth = int(os.environ.get("HG_R4_DEPTH", "0"))
    programs = PROGRAMS if depth == 0 else (VERIFY, INDEP)
    modes = MODES if writing and depth == 0 else (current_mode(),)
    runs, last = [], {}
    certificate = read(CERTS) if not writing else None
    stages = [os.path.join(work, "certificates-%d.json" % i) if writing else None
              for i in range(len(modes))]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = [pool.submit(run_mode, mode, programs, jobs, stage)
                   for mode, stage in zip(modes, stages)]
        for done in pending:
            error, records, output, fresh = done.result()
            if error:
                return error, None, None
            runs.extend(records)
            last.update(output)
            if writing:
                if certificate is not None and fresh != certificate:
                    return ["candidate certificate depends on interpreter mode"], None, None
                certificate = fresh
    for name in programs:
        if len({r["stdout_sha256"] for r in runs if r["program"] == name}) != 1:
            err.append(name + ": output depends on the mode")
    err += ["bytecode: " + b for b in bytecode()]
    verifier_summary = last[VERIFY][-1] if last[VERIFY] else ""
    m = re.fullmatch(r"PASS: (\d+)/(\d+) checks, (\d+) items, (\d+) groups", verifier_summary)
    if not m or m[1] != m[2]:
        return err + ["verifier summary unparseable"], None, None
    checks, items, groups = (int(m[i]) for i in (2, 3, 4))
    source_mutants = prose_mutants = refusals = controls = 0
    if MUTATE in programs:
        output = last[MUTATE]
        source_mutants = sum(line.startswith("killed math ") for line in output)
        prose_mutants = sum(line.startswith("killed prose ") for line in output)
        refusals = sum(line.startswith("refused ") for line in output)
        controls = sum(line.startswith("passed control ") for line in output)
        if not (source_mutants and prose_mutants and refusals == 12 and controls == 1):
            err.append("mutation result is incomplete")
    independent = last[INDEP][-1] if last[INDEP] else ""
    oracle = re.fullmatch(r"INDEPENDENT PASS: (\d+)/(\d+) values independently derived; (\d+) reference value checks",
                          independent)
    if not oracle or int(oracle[1]) + int(oracle[3]) != int(oracle[2]):
        return err + ["independent oracle summary unparseable"], None, None
    for doc in (MANUSCRIPT, REPORT):
        text = read(doc).decode()
        for token in ("%d checks" % checks, "{:,} items".format(items), "%d groups" % groups,
                      "%s of %s certificate values" % (oracle[1], oracle[2])):
            if token not in text:
                err.append("%s: does not state %r" % (doc, token))
    if MUTATE in programs:
        report = read(REPORT).decode()
        for token in ("%d mathematical mutants" % source_mutants,
                      "%d prose mutations" % prose_mutants, "%d fresh-write refusals" % refusals):
            if token not in report:
                err.append("%s: does not state %r" % (REPORT, token))
    sources = {n: snapshot[n] for n in TRACKED if n != CERTS}
    sources[CERTS] = digest(certificate)
    receipt = {"status": "PASS", "checks": checks, "items": items, "groups": groups,
               "mutants": source_mutants + prose_mutants + refusals,
               "source_mutants": source_mutants, "prose_mutants": prose_mutants,
               "refusal_tests": refusals, "pristine_controls": controls, "usage_tests": usages,
               "independent_summary": independent, "runs": runs, "sources": sources}
    return err, receipt, certificate


def check_receipt(actual):
    sealed = json.loads(read(RECEIPT))
    runs = sealed.get("runs", [])
    if [(r["mode"], r["program"]) for r in runs] != [
            (" ".join(mode), name) for mode in MODES for name in PROGRAMS]:
        return ["receipt mode or program set differs"]
    for name in PROGRAMS:
        if len({r["stdout_sha256"] for r in runs if r["program"] == name}) != 1:
            return ["sealed output differs across modes for " + name]
    selected = " ".join(current_mode())
    if [r for r in runs if r["mode"] == selected] != actual["runs"]:
        return ["receipt output differs for " + selected]
    actual["runs"] = runs
    canonical = (json.dumps(actual, indent=1, sort_keys=True) + "\n").encode()
    return [] if read(RECEIPT) == canonical else ["the receipt differs"]


def failure_usable(path):
    try:
        with open(path, encoding="utf-8") as f:
            rec = json.load(f)
    except (ValueError, OSError):
        return False
    return (isinstance(rec, dict) and rec.get("status") == "FAIL"
            and isinstance(rec.get("errors"), list) and len(rec["errors"]) > 0)


def atomic_write(name, data):
    tmp = os.path.join(HERE, name + ".tmp")
    final = os.path.join(HERE, name)
    with open(tmp, "wb") as f:
        f.write(data)
    os.replace(tmp, final)


def write_failure(err):
    rec = {"status": "FAIL", "errors": [str(e) for e in err]}
    payload = (json.dumps(rec, indent=1, sort_keys=True) + "\n").encode()
    atomic_write(FAILURE, payload)
    if not failure_usable(os.path.join(HERE, FAILURE)):
        print("FAIL: could not write a usable R4_FAILURE.json")


def main():
    argv = sys.argv[1:]
    if not argv or argv[0] not in ("--write", "--check") or not (
            len(argv) == 1 or len(argv) == 3 and argv[1] == "--jobs" and argv[2] in ("1", "2")):
        sys.stderr.write("usage: run_r4.py --write|--check [--jobs 1..2]\n")
        return 2
    jobs = int(argv[2]) if len(argv) == 3 else 2
    depth = int(os.environ.get("HG_R4_DEPTH", "0"))
    if depth >= 2:
        sys.stderr.write("run_r4.py: nesting guard\n")
        return 3
    writing = argv[0] == "--write"
    snapshot_names = DELIVERABLES + (SUMS, FAILURE)
    snapshot = file_digests(snapshot_names)
    state0 = None if writing else bundle_state()
    err = [] if writing else preflight(snapshot)
    if not err:
        with tempfile.TemporaryDirectory(prefix="hg_seal_") as work:
            err, receipt, certificate = run_all(jobs, writing, snapshot, work)
    if not err and file_digests(snapshot_names) != snapshot:
        err.append("bundle files changed during verification")
    if not err and state0 is not None and bundle_state() != state0:
        err.append("bundle listing or mtimes changed during verification")
    if not err:
        payload = (json.dumps(receipt, indent=1, sort_keys=True) + "\n").encode()
        for name, candidate in ((CERTS, certificate), (RECEIPT, payload)):
            scan_json_text(candidate.decode(), name, err)
        if writing and not err:
            sealed = dict(receipt["sources"], **{RECEIPT: digest(payload)})
            # Commit only after every candidate has passed.
            atomic_write(CERTS, certificate)
            atomic_write(RECEIPT, payload)
            atomic_write(SUMS, checksum_bytes(sealed))
            if FAILURE in snapshot:
                os.remove(os.path.join(HERE, FAILURE))
        elif not writing and not err:
            err += check_receipt(receipt)
    if err:
        if writing:
            write_failure(err)
        for e in err:
            print("FAIL:", e)
        return 1
    print("R4 PASS: %d checks, %d items, %d mutants+refusals, %d modes, %d usage tests"
          % (receipt["checks"], receipt["items"], receipt["mutants"],
             1 if depth else len(MODES), receipt["usage_tests"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
