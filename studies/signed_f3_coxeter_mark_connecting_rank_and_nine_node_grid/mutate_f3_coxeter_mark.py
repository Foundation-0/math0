"""Paired source mutations and live verifier controls."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import selectors
import signal
import stat
import subprocess
import sys
import tempfile


PRIMARY = "verify_f3_coxeter_mark.py"
ORACLE = "independent_oracle.py"
BUNDLE = "verify_bundle.py"
SELF = "mutate_f3_coxeter_mark.py"
CERTIFICATE = "CERTIFICATES.json"

RUN_TIMEOUT = 30  # inner deadline, strictly below the bundle runner's outer limit
GRACE = 1  # SIGTERM grace, strictly below RUN_TIMEOUT
TERM_SIGNALS = (signal.SIGHUP, signal.SIGINT, signal.SIGQUIT, signal.SIGTERM)


class Failure(ValueError):
    pass


def demand(condition, label):
    if not condition:
        raise Failure(label)


def reject_float(value):
    raise Failure("noninteger JSON number")


def decode(data):
    return json.loads(data, parse_float=reject_float, parse_constant=reject_float)


def inspected(path):
    path = Path(path).absolute()
    clean = Path(path.anchor)
    mode = os.lstat(clean).st_mode
    for name in path.parts[1:]:
        demand(stat.S_ISDIR(mode), "non-directory path component")
        clean = clean.parent if name == ".." else clean.joinpath(name)
        mode = os.lstat(clean).st_mode
        demand(not stat.S_ISLNK(mode), "symbolic path component")
    return clean


def scratch_parent(root):
    checked = []
    for name in ("TMPDIR", "TEMP", "TMP"):
        if os.environ.get(name):
            path = inspected(os.environ[name])
            demand(not path.is_relative_to(root), "temporary path inside root")
            demand(path.is_dir(), "temporary path directory")
            checked.append(path)
    if checked:
        return checked[0]
    for name in ("/tmp", "/dev/shm"):
        path = inspected(name)
        if not path.is_relative_to(root) and os.access(path, os.W_OK):
            return path
    raise Failure("external temporary directory")


def interpreter():
    flags = ["-I"]
    if sys.flags.optimize:
        flags.append("-O")
    flags.append("-B")
    if "error" in sys.warnoptions:
        flags.extend(("-W", "error"))
    return [sys.executable, *flags]


def command(script, *args):
    return [*interpreter(), str(script), *map(str, args)]


def source(root, name):
    filename = inspected(root.joinpath(name))
    demand(stat.S_ISREG(os.lstat(filename).st_mode), "regular input file")
    return filename


# Hardened process-group runner.  Each child starts a new session; the
# calling thread blocks termination signals across the whole wait and reap
# window (after the spawn, so children keep the default mask) so the runner
# always finishes killing its tree.  On timeout every descendant, including
# ones in nested sessions, receives SIGTERM and then an unconditional
# SIGKILL, and each PID is reaped and verified dead.  The process acts as a
# subreaper so orphaned grandchildren are adopted and reapable here.

_LIBC = ctypes.CDLL(None, use_errno=True)
_PR_SET_CHILD_SUBREAPER = 36


class _SigSet(ctypes.Structure):
    _fields_ = [("bits", ctypes.c_ulong * 16)]


def _block_terms():
    old = _SigSet()
    new = _SigSet()
    _LIBC.sigemptyset(ctypes.byref(new))
    for sig in TERM_SIGNALS:
        _LIBC.sigaddset(ctypes.byref(new), sig)
    if _LIBC.pthread_sigmask(signal.SIG_BLOCK, ctypes.byref(new), ctypes.byref(old)) != 0:
        raise Failure("signal mask")
    return old


def _restore_mask(old):
    if _LIBC.pthread_sigmask(signal.SIG_SETMASK, ctypes.byref(old), None) != 0:
        raise Failure("signal mask restore")


def _enable_subreaper():
    if _LIBC.prctl(_PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        raise Failure("subreaper")


def live(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def descendants(pid):
    found = []
    stack = [pid]
    while stack:
        current = stack.pop()
        try:
            with open(f"/proc/{current}/task/{current}/children") as handle:
                kids = [int(x) for x in handle.read().split()]
        except OSError:
            continue
        for kid in kids:
            if kid not in found:
                found.append(kid)
                stack.append(kid)
    return found


def spawn_group(argv, env=None):
    _enable_subreaper()
    return subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            env=env, start_new_session=True)


def reap_group(proc, extra=()):
    """SIGTERM, then unconditional SIGKILL, to the group and all descendants."""
    targets = descendants(proc.pid) + [pid for pid in extra if pid != proc.pid]
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(proc.pid, sig)
        except ProcessLookupError:
            pass
        for pid in targets:
            try:
                os.kill(pid, sig)
            except ProcessLookupError:
                pass
        if sig == signal.SIGTERM:
            try:
                proc.wait(timeout=GRACE)
            except subprocess.TimeoutExpired:
                pass
    try:
        proc.wait(timeout=GRACE)
    except subprocess.TimeoutExpired:
        pass
    for pid in targets:
        try:
            os.waitpid(pid, 0)
        except ChildProcessError:
            pass
    survivors = [pid for pid in [proc.pid, *targets] if live(pid)]
    demand(not survivors, "descendant survival")
    return targets


def run_group(argv, timeout, env=None):
    proc = spawn_group(argv, env=env)
    old = _block_terms()
    timed_out = False
    killed = []
    try:
        try:
            out, err = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            killed = reap_group(proc)
            out, err = proc.communicate()
    finally:
        _restore_mask(old)
        if proc.poll() is None:
            reap_group(proc)
        proc.communicate()
    result = subprocess.CompletedProcess(argv, proc.returncode, out, err)
    result.timed_out = timed_out
    result.killed = killed
    return result


def run(argv, env=None):
    return run_group(argv, RUN_TIMEOUT, env=env)


# Each row targets one mathematical rule in both implementations.
PAIRS = (
    ("cohomology",
     ("coxeter", (9,), "(3 if j == i + 1 else 2)", "(4 if j == i + 1 else 2)", "Coxeter action"),
     ("cohomology_size", (9,), "(i, j) * (3 if j == i + 1 else 2)",
      "(i, j) * (2 if j == i + 1 else 2)", "")),
    ("cohomology",
     ("coxeter", (9,), "u - vector[-2]", "u + vector[-2]", "Coxeter action"),
     ("cohomology_size", (9,), "R[n - 2][c] = 2", "R[n - 2][c] = 1", "")),
    ("cycles",
     ("cycles", (), "len(a) - rank(shifted(a, sign))", "len(a) - rank(shifted(a, 1))", ""),
     ("cycle_inventory", (), "row[r] = beta", "row[r] = (beta + 1) % 3", "")),
    ("connecting",
     ("connection_cases", (), "rows[i] = [x * rows[i][i] % 3 for x in rows[i]]",
      "rows[i] = [x % 3 for x in rows[i]]", ""),
     ("pairing_bounds", (), "(-t1[i][j] - t2[i][j]) % 3", "(t1[i][j] + t2[i][j]) % 3",
      "connecting pairing")),
    ("connecting",
     ("connection_cases", (), "ab - w for ab, w in zip(diagonal_nullities(a, b), eig(f)",
      "ab + w for ab, w in zip(diagonal_nullities(a, b), eig(f)", ""),
     ("pairing_bounds", (), "(ac[i][j] + cb[i][j]) % 3", "(ac[i][j] - cb[i][j]) % 3",
      "connecting pairing")),
    ("branch_rows",
     ("branch_cases", (), "len(f) - k)[::-1]", "len(f) - k)", ""),
     ("branch_columns", (), "col[axis] = (-active * (y[1] - y[2])) % 3",
      "col[1 - axis] = (-active * (y[1] - y[2])) % 3", "")),
    ("symplectic",
     ("symplectic", (), "compose(backward[x], backward[y])", "compose(tx, ty)",
      "orthogonal transvection identity"),
     ("symplectic_counts", (), "2 * form(axis, b)", "form(axis, b)", "rank one tensor identity")),
    ("translation",
     ("translation", (), "2 * v for v in row", "1 * v for v in row", ""),
     ("translation_data", (), "all(-x % 3 == x for x in v)", "all(x % 3 == x for x in v)", "")),
    ("margins",
     ("margins", (), "else x or y or -d", "else x or y or d", "margin sums"),
     ("margin_inventory", (), "residual[other] -= residual.pop(vertex)",
      "residual[other] += residual.pop(vertex)", "tree margin")),
    ("margins",
     ("margins", (), "matrix == tuple(target[g[i]] for i in range(9))", "matrix == target",
      "slot equivariance"),
     ("margin_inventory", (), "if tree_matrix(a2, b2) != permuted:",
      "if tree_matrix(a2, b2) == permuted:", "slot equivariance")),
    ("grid_groups",
     ("grid_groups", (), "actions[g][0] // 3 != actions[g][3] // 3",
      "actions[g][0] // 3 == actions[g][3] // 3", ""),
     ("grid_group_inventory", (), "if s:", "if not s:", "grid stabilizer")),
    ("grid_groups",
     ("grid_groups", (), "min(sizes) <= 3", "min(sizes) <= 2", "small grid orbit"),
     ("grid_group_inventory", (), "iso[a[i][j]] != b[iso[i]][iso[j]]",
      "iso[a[i][j]] != b[iso[i]][j]", "missing grid identity")),
    ("grid_groups",
     ("grid_groups", (), "if g in h:", "if g not in h:", ""),
     ("grid_group_inventory", (), "multiply_slots(g, g) not in h",
      "multiply_slots(g, g) in h", "nontransitive grid profile")),
    ("geometry",
     ("geometry", (), "planes[pair[1]]), rational=True) == 4",
      "planes[pair[1]]), rational=True) == 3", ""),
     ("geometry_counts", (), "(parity(a) + parity(b) + parity(p)) % 2",
      "(parity(a) + parity(p)) % 2", "permutation support parity")),
    ("inertia",
     ("inertia", (), "return counts[(1, (rhs_degree // 3) % 3)]",
      "return counts[(1, (rhs_degree // 3 + 1) % 3)]", ""),
     ("inertia_counts", (), "return counts[(1, (rhs_degree // 3) % 3)]",
      "return counts[(2, (rhs_degree // 3) % 3)]", "")),
)

WORKER = """
import json
import runpy
import sys

module = runpy.run_path(sys.argv[1])
name, args, exception = json.loads(sys.argv[2])
try:
    output = module[name](*args)
except module[exception] as failure:
    print("MATH REJECTION " + str(failure))
    sys.exit(3)
print(json.dumps(output, allow_nan=False, separators=(",", ":")))
"""

# A ready message traverses the actual parent-to-descendant pipe before timeout.
SLEEPER = """
import os
import subprocess
import sys
import time

sleeper = 'import os,time; print(os.getpid(), flush=True); time.sleep(90)'
child = subprocess.Popen([sys.executable, '-I', '-B', '-c', sleeper],
                         stdout=subprocess.PIPE)
print(os.getpid(), int(child.stdout.readline()), flush=True)
time.sleep(90)
"""


def clean_result(result):
    if result.returncode or result.stderr:
        return None
    try:
        return decode(result.stdout)
    except (Failure, UnicodeError, json.JSONDecodeError):
        return None


def semantic_score(result, expected, explanation):
    """Fine scorer: exact rejection signature or a type-matching value change."""
    if explanation:
        if (result.returncode, result.stdout, result.stderr) == (
                3, ("MATH REJECTION " + explanation + "\n").encode(), b""):
            return "kill"
    observed = clean_result(result)
    if observed is None:
        return "crash"
    if type(observed) is not type(expected):
        return "crash"
    return "survived" if observed == expected else "kill"


def coarse_score(result):
    """Intentionally wrong scorer: anything but clean valid output is a kill."""
    if result.returncode or result.stderr:
        return "kill"
    return "survived" if clean_result(result) is not None else "kill"


def source_mutations(root, scratch, certificate):
    """Run every paired mutant and collect outcomes without asserting yet."""
    outcomes = []
    sources = [source(root, name).read_text(encoding="utf-8") for name in (PRIMARY, ORACLE)]
    for idx, (field, *edits) in enumerate(PAIRS):
        expected = certificate[field]
        if field == "cohomology":
            expected = next(row for row in expected if row[0] == 9)
        for index, (name, inputs, before, after, reason) in enumerate(edits):
            code = sources[index]
            demand(code.count(before) == 1, "mutation anchor")
            filename = scratch.joinpath(f"mutation_{idx}_{index}.py")
            filename.write_text(code.replace(before, after, 1), encoding="utf-8")
            out = run([*interpreter(), "-c", WORKER, str(filename),
                       json.dumps([name, inputs, ("Invalid", "Rejected")[index]])])
            outcomes.append((semantic_score(out, expected, reason), coarse_score(out)))
    return outcomes


def crash_controls():
    """Injected math-stage crashes, scored by both scorers."""
    crashes = (
        "raise RuntimeError('staged failure')",
        "import sys; print('[1]'); sys.exit(7)",
        "import os,signal; os.kill(os.getpid(), signal.SIGTERM)",
        "print('invalid result')",
    )
    outcomes = []
    for code in crashes:
        out = run([*interpreter(), "-c", code])
        outcomes.append((semantic_score(out, [0], ""), coarse_score(out)))
    return outcomes


def cert_crash_controls(root, scratch):
    """Injected cert-stage crashes: a root with no certificate file."""
    empty = scratch.joinpath("empty_root")
    empty.mkdir()
    outcomes = []
    for name in (PRIMARY, ORACLE):
        out = run(command(source(root, name), "--root", empty))
        fine = "kill" if (out.returncode, out.stdout, out.stderr) in (
            (3, b"", b"REJECTED noninteger JSON number\n"),
            (3, b"", b"REJECTED JSON number outside the integers\n"),
            (3, b"", b"REJECTED JSONDecodeError\n"),
            (4, b"", b"CERTIFICATE MISMATCH\n")) else (
            "survived" if out.returncode == 0 and not out.stderr else "crash")
        outcomes.append((fine, coarse_score(out)))
    return outcomes


def timeout_control():
    # The sleeper control calls the same spawn and reap helpers as the
    # production runner and keeps the live PID-death verification.
    proc = spawn_group([*interpreter(), "-c", SLEEPER])
    old = _block_terms()
    pids = ()
    timed_out = 0
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(proc.stdout, selectors.EVENT_READ)
            demand(bool(selector.select(timeout=5)), "descendant handshake")
        pids = tuple(map(int, proc.stdout.readline().split()))
        demand(len(pids) == 2 and pids[0] == proc.pid and pids[0] != pids[1] and
               all(live(pid) and os.getpgid(pid) == proc.pid for pid in pids),
               "live child and grandchild")
        try:
            proc.communicate(timeout=GRACE)
        except subprocess.TimeoutExpired:
            timed_out = 1
        demand(timed_out, "live timeout")
        reap_group(proc, pids)
        proc.communicate()
        demand(proc.returncode in (-signal.SIGTERM, -signal.SIGKILL), "group kill status")
    finally:
        _restore_mask(old)
        if proc.poll() is None:
            reap_group(proc, pids)
        proc.communicate()
    deaths = sum(not live(pid) for pid in pids)
    demand(deaths == len(pids), "child and grandchild PID death")
    return {"live_timeouts": timed_out, "sleeper_pid_deaths": deaths}


def tamper_controls(root, scratch, raw, certificate):
    """Pinned exact diagnostics for every tamper variant and engine."""
    altered = dict(certificate)
    altered["symplectic"] = list(altered["symplectic"])
    altered["symplectic"][0] += 1
    canonical_alteration = (json.dumps(altered, sort_keys=True, separators=(",", ":")) + "\n").encode()
    primary_float = b"REJECTED noninteger JSON number\n"
    oracle_float = b"REJECTED JSON number outside the integers\n"
    variants = (
        (canonical_alteration, 4, b"CERTIFICATE MISMATCH\n", b"CERTIFICATE MISMATCH\n"),
        (raw.replace(b"\n", b"\r\n"), 4, b"CERTIFICATE MISMATCH\n", b"CERTIFICATE MISMATCH\n"),
        (b'{"tamper":1.5}\n', 3, primary_float, oracle_float),
        (b'{"tamper":NaN}\n', 3, primary_float, oracle_float),
        (b'{"tamper":\n', 3, b"REJECTED JSONDecodeError\n", b"REJECTED JSONDecodeError\n"),
    )
    controlled = scratch.joinpath("certificate")
    controlled.mkdir()
    target = controlled.joinpath(CERTIFICATE)
    outcomes = []
    count = 0
    for changed, code, primary_diag, oracle_diag in variants:
        target.write_bytes(changed)
        for name, diagnostic in ((PRIMARY, primary_diag), (ORACLE, oracle_diag)):
            result = run(command(source(root, name), "--root", controlled))
            pinned = (result.returncode, result.stdout, result.stderr) == (code, b"", diagnostic)
            fine = "kill" if pinned else (
                "survived" if result.returncode == 0 and not result.stderr else "crash")
            outcomes.append((fine, coarse_score(result)))
            count += int(pinned)
    return count, outcomes


def path_controls(root, scratch):
    backing = scratch.joinpath("backing")
    backing.mkdir()
    backing.joinpath("target").mkdir()
    alias = scratch.joinpath("alias")
    alias.symlink_to(backing.joinpath("target"), target_is_directory=True)
    decoy = scratch.joinpath("decoy")
    decoy.mkdir()
    malformed = str(alias) + "/../decoy"
    names = (PRIMARY, ORACLE, SELF, BUNDLE)
    cases = 0
    files = {name: source(root, name) for name in names}
    for name in names:
        flag = ("--check",) if name == BUNDLE else ()
        out = run(command(files[name], "--root", malformed, *flag))
        demand(out.returncode == 3 and out.stderr == b"REJECTED symbolic path component\n",
               "unresolved symbolic root component")
        cases += 1
        for variable in ("TMPDIR", "TEMP", "TMP"):
            env = {k: v for k, v in os.environ.items() if k not in ("TMPDIR", "TEMP", "TMP")}
            env[variable] = str(root)
            out = run(command(files[name], "--root", root, *flag), env)
            demand(out.returncode == 3 and out.stderr == b"REJECTED temporary path inside root\n",
                   "temporary environment inside root")
            cases += 1
    demand(not tuple(decoy.iterdir()), "path guard wrote to decoy")
    return cases


def survivor_control():
    clean = run([*interpreter(), "-c", "print('[0]')"])
    demand(semantic_score(clean, [0], "") == "survived", "survivor scorer control")
    demand(coarse_score(clean) == "survived", "survivor coarse control")
    return 1


def suite(root, scratch):
    raw = source(root, CERTIFICATE).read_bytes()
    certificate = decode(raw)
    # Collect every outcome first; assert only after all stages have run.
    mutant_results = source_mutations(root, scratch, certificate)
    staged_results = crash_controls()
    tamper_count, tamper_results = tamper_controls(root, scratch, raw, certificate)
    cert_results = cert_crash_controls(root, scratch)
    timeout_metrics = timeout_control()
    path_count = path_controls(root, scratch)
    survivors = survivor_control()

    paired = len(PAIRS)
    semantic_kills = sum(1 for fine, _ in mutant_results if fine == "kill")
    semantic_crashes = sum(1 for fine, _ in mutant_results if fine == "crash")
    mutant_survivors = sum(1 for fine, _ in mutant_results if fine == "survived")
    # crash_as_kill spans the math and cert stages: executions that crashed
    # yet a kill was tallied for them, plus injected crashes the fine scorer
    # mislabels as kills.
    crash_as_kill = sum(1 for fine, coarse in mutant_results + tamper_results
                        if fine == "crash" and coarse == "kill")
    crash_as_kill += sum(1 for fine, _ in staged_results + cert_results if fine == "kill")
    injected = staged_results + cert_results
    metrics = {
        "paired_mutations": paired,
        "semantic_kills": semantic_kills,
        "semantic_crashes": semantic_crashes,
        "crash_as_kill": crash_as_kill,
        "staged_crashes": sum(1 for fine, _ in staged_results if fine == "crash"),
        "cert_crash_controls": len(cert_results),
        "wrong_scorer_crash_kills": sum(1 for _, coarse in injected if coarse == "kill"),
        "certificate_tampers": tamper_count,
        "path_controls": path_count,
        "survivor_controls": survivors,
        **timeout_metrics,
    }
    demand(semantic_kills == 2 * paired and semantic_crashes == 0 and mutant_survivors == 0,
           f"semantic mutation outcomes {semantic_kills}/{semantic_crashes}/{mutant_survivors}")
    demand(crash_as_kill == 0, "crash accounting")
    demand(metrics["staged_crashes"] == len(staged_results), "staged crash scoring")
    demand(all(fine == "crash" for fine, _ in injected), "crash injection scoring")
    demand(metrics["wrong_scorer_crash_kills"] == len(injected), "wrong scorer self-check")
    demand(all(fine == "kill" for fine, _ in tamper_results), "certificate tamper rejection")
    demand(tamper_count == len(tamper_results), "tamper tally")
    return metrics


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(Path(__file__).parent))
    args = parser.parse_args()
    try:
        inspected(__file__)
        root = inspected(args.root)
        demand(root.is_dir(), "root directory")
        staging = scratch_parent(root)
        with tempfile.TemporaryDirectory(prefix="f3-mutations-", dir=staging) as scratch:
            result = suite(root, Path(scratch))
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
        return 0
    except (Failure, OSError, UnicodeError, json.JSONDecodeError, subprocess.TimeoutExpired) as error:
        message = str(error) if isinstance(error, Failure) else type(error).__name__
        print("REJECTED " + message, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
