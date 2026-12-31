"""Exercise live mathematics, certificate checks and crash classification."""

import argparse
import json
import os
import stat
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory


SCRIPTS = ("verify_hypergraph_bounds.py", "independent_oracle.py")
ENGINES = ("primary", "oracle")
CHILD_TIMEOUT = 60


class SuiteTimeout(Exception):
    pass


# Each row injects the same mathematical error into both engines at different source sites.
MUTATIONS = (
    ("four-set threshold",
     ("<= 2\n               for four", "< 2\n               for four", "four-set detector"),
     (">= 3:\n            return False", ">= 2:\n            return False", "four-vertex exhaustive check")),
    ("outside extension",
     ("sum(vertex in links[pair] for pair in edge_pairs) <= 1",
      "sum(vertex in links[pair] for pair in edge_pairs) == 0", "outside vertex"),
     ("confirm(hits < 2", "confirm(hits == 0", "unique extension")),
    ("codegree second moment",
     ("sum(d * d for d in degrees)", "sum(d for d in degrees)", "edge incidences"),
     ("sum(value ** 2 for value in table.values())", "sum(table.values())", "edge double count")),
    ("pairwise differences",
     ("combinations(degrees, 2)", "zip(degrees, degrees[1:])", "Cauchy-Schwarz"),
     ("for right in table.values()", "for right in list(table.values())[1:]", "variance identity")),
    ("ceiling in place of floor",
     ("return n * n * (n - 1) // 18", "return -(-n * n * (n - 1) // 18)", "finite sharpness"),
     ("return n * comb(n, 2) // 9", "return -(-n * comb(n, 2) // 9)", "floor calculation")),
    ("unlabelled roots",
     ("denominator = perm(n, k)", "denominator = comb(n, k)", "flag denominator"),
     ("falling = factorial(n) // factorial(n - roots)", "falling = comb(n, roots)", "flag sample space")),
    ("maximization sign",
     ("slack = 1 - density - q", "slack = 1 - density + q", "maximization sign"),
     ("residual = 1 - (objective + contribution)", "residual = 1 - (objective - contribution)",
      "flag residual")),
    ("radical reduction",
     ("a * c + 3 * b * d", "a * c - 3 * b * d", "square completion"),
     ("3 ** (power // 2)", "(-3) ** (power // 2)", "radical coefficients")),
    ("cyclic incidences",
     ("for v in edge) for edge in CYCLE]", "for v in edge[:-1]) for edge in CYCLE]", "cycle incidence"),
     ("& 1 for i in triple)", "& 1 for i in triple[1:])", "cyclic incidence")),
    ("missing closing edge",
     ("if e > a and e in links[a, d]:", "if e > a:", "cycle deletion control"),
     ("if any(induced & mask == mask for mask in masks):",
      "if any(induced & (mask & (mask - 1)) == (mask & (mask - 1)) for mask in masks):",
      "pentagon omission test")),
    ("reverse pattern",
     ("for u, v in combinations(range(start, end), 2):\n            edges.update((u, v, w) for w in range(end, end + b))",
      "for u in range(start, end):\n            for v, w in combinations(range(end, end + b), 2):\n                edges.add((u, v, w))",
      "explicit edge count"),
     ("if level[x] == level[y] < level[z]:", "if level[x] < level[y] == level[z]:",
      "explicit recurrence")),
    ("geometric denominator",
     ("q * q + p * q + p * p", "q * q + p * q", "reference density"),
     ("remaining_mass = 1 - Fraction(a ** 3, b ** 3)", "remaining_mass = 1 - Fraction(a ** 2, b ** 2)",
      "tenth convergent weight")),
    ("wrong convergent branch",
     ("p, q = 5, 3", "p, q = 2, 1", "Pell equation"),
     ("if index > 0 and index % 2 == 0:", "if index > 0 and index % 2 != 0:", "Pell residual")),
    ("finite density denominator",
     ("finite = Fraction(6 * edge_count, n ** 3)", "finite = Fraction(edge_count, comb(n, 3))",
      "finite convergence"),
     ("lower = Fraction(6 * count, vertices ** 3)", "lower = Fraction(count, comb(vertices, 3))",
      "integer limit")),
    ("reverse strict flag gap",
     ("gap = prior_flag_bound - Fraction(1, 3)", "gap = Fraction(1, 3) - prior_flag_bound", "flag comparison"),
     ("3 * prior_flag_bound.numerator - prior_flag_bound.denominator",
      "prior_flag_bound.denominator - 3 * prior_flag_bound.numerator", "strict flag gap")),
    ("drop final vertex from witness",
     ("edges = set(listed)", "edges = {edge for edge in listed if n != 6 or n - 1 not in edge}",
      "finite sharpness"),
     ("graph = set(as_edges(SMALL_GRAPHS[n - 3]))",
      "graph = {edge for edge in as_edges(SMALL_GRAPHS[n - 3]) if n != 6 or n - 1 not in edge}",
      "witness sharpness")),
    ("round B up",
     ("tail = n * numerator // denominator", "tail = -(-n * numerator // denominator)",
      "finite partition rounding"),
     ("a = size - (size * numerator // denominator)", "a = size + (-size * numerator // denominator)",
      "rounded parts")),
    ("induced cycle",
     ("    links = {pair: set() for pair in combinations(range(n), 2)}\n    for edge in edges:",
      "    if len(edges) != 5:\n        return False\n    links = {pair: set() for pair in combinations(range(n), 2)}\n    for edge in edges:",
      "non-induced cycle"),
     ("induced & mask == mask", "induced == mask", "non-induced pentagon")),
    ("same triple twice",
     ("if set(first).isdisjoint(second):", "if first == second:", "flag cell convention"),
     ("int(universe.difference(one) in host)", "int(one in host)", "flag residual")),
    ("discard recursion",
     ("        start = end\n    return edges", "        break\n    return edges", "explicit edge count"),
     ("    while end - start >= 3 and (depth is None or len(parts) < depth):",
      "    if end - start >= 3 and (depth is None or len(parts) < depth):", "explicit recurrence")),
    ("recursing on complementary weight",
     ("num, den = p - q, 2 * q", "num, den = 3 * q - p, 2 * q", "lower recursive weight"),
     ("num, den = p - q, 2 * q", "num, den = 3 * q - p, 2 * q", "recursive weight side")),
    ("strict local inequality",
     ("all(value <= n for value in local_sums)", "all(value < n for value in local_sums)", "local bound"),
     ("max(totals, default=0) <= n", "max(totals, default=0) < n", "edge double count")),
    ("label the extensions",
     ("count += sum(1 for _ in combinations", "count += sum(1 for _ in permutations", "flag denominator"),
     ("reverse_count *= comb(n - 2 * a, roots) * factorial(roots)",
      "reverse_count *= comb(n - 2 * a, roots) * factorial(roots) * factorial(a)", "flag sample space")),
    ("reverse optimum comparison",
     ("return value + 3 > 0 and (value + 3) ** 2 < 12",
      "return value + 3 > 0 and (value + 3) ** 2 > 12", "reference density"),
     ("(reference + 3) ** 2 < 12", "(reference + 3) ** 2 > 12", "tenth convergent weight")),
    ("complement flag category",
     ("[int(second in host)] += 1", "[int(second not in host)] += 1", "flag cell convention"),
     ("int(universe.difference(one) in host)", "int(universe.difference(one) not in host)", "flag residual")),
    ("restrict cycle labellings",
     ("if c not in links[a, b]:", "if b != a + 1 or c not in links[a, b]:", "cycle positive control"),
     ("for order in permutations(range(5)):", "for order in combinations(range(5), 5):",
      "permutation coverage")),
)

CRASHES = (
    ("OSError", 'raise OSError("crash control")'),
    ("SyntaxError", 'raise SyntaxError("crash control")'),
    ("NameError", "missing_crash_control()"),
    ("TypeError", '1 + "crash control"'),
    ("ZeroDivisionError", "1 // 0"),
    ("ImportError", "from fractions import missing_hypergraph_crash_control"),
)
TAMPERS = (
    ("schema", (), True),
    ("forbidden", (1, 4), [0, 2, 4]),
    ("local_patterns", (3,), 15),
    ("witnesses", (3, 1, 0), [0, 1, 5]),
    ("edge_bound", (3, 1), 11),
    ("flag_gap", (1,), "1/1500000000"),
    ("flag_samples", (0, 1, 3), 15),
    ("square_coefficients", (1, 1), "-2"),
    ("mixed_assignments", (), 32),
    ("recursive_examples", (2, 5), 43),
    ("convergents", (2, 7), 1),
    ("target", (1,), "1/1000000000"),
    ("reference_weight", (1,), "0"),
)


def reject_number(token):
    raise ValueError("noninteger JSON number")


def unique_object(pairs):
    obj = {}
    for name, value in pairs:
        if name in obj:
            raise ValueError("duplicate JSON key")
        obj[name] = value
    return obj


def checked_path(value):
    raw = Path(value)
    if not raw.is_absolute():
        raw = Path.cwd().joinpath(raw)
    built = Path(raw.anchor)
    components = [built]
    for part in raw.parts[1:]:
        built = built.joinpath(part)
        components.append(built)
    if any(stat.S_ISLNK(os.lstat(component).st_mode) for component in components):
        raise ValueError("symlink component")
    return raw, raw.resolve(strict=True)


def scratch_parent(root, raw_root):
    configured = []
    for variable in ("TMPDIR", "TEMP", "TMP"):
        if variable in os.environ:
            raw, actual = checked_path(os.environ[variable])
            if raw.is_relative_to(raw_root) or raw.is_relative_to(root) or actual.is_relative_to(root):
                raise ValueError("temporary path inside root")
            if not actual.is_dir():
                raise ValueError("temporary path must be a directory")
            configured.append(actual)
    if configured:
        return configured[0]
    for base in ("/dev/shm", "/tmp", "/var/tmp"):
        try:
            raw, actual = checked_path(base)
        except (ValueError, OSError, RuntimeError):
            continue
        if raw.is_relative_to(raw_root) or actual.is_relative_to(root):
            continue
        if actual.is_dir() and os.access(actual, os.W_OK):
            return actual
    raise ValueError("no temporary directory outside root")


def patch(source, old, new):
    if source.count(old) != 1:
        raise ValueError("mutation source site must be unique: " + old)
    return source.replace(old, new, 1)


def run(script, root, *args, optimize=None, timeout=CHILD_TIMEOUT):
    options = ["-I", "-B", *(["-O"] * (sys.flags.optimize if optimize is None else optimize))]
    for warning in sys.warnoptions:
        options.extend(("-W", warning))
    command = [sys.executable, *options, str(script), "--root", str(root), *args]
    try:
        return subprocess.run(command, capture_output=True, text=True, check=False, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise SuiteTimeout("TIMEOUT " + script.name + " exceeded " + str(timeout) + " seconds")


def is_kill(result):
    return (result.returncode == 2 and not result.stderr
            and result.stdout.startswith("MATH-REJECT ") and result.stdout.count("\n") == 1)


def require_result(label, result, status, output):
    if (result.returncode, result.stdout, result.stderr) != (status, output + "\n", ""):
        raise RuntimeError(f"{label} got {result.returncode} {result.stdout!r} {result.stderr!r}")


def mutation_trials(root, work, pool, sources):
    jobs = []
    for index, (label, *pair) in enumerate(MUTATIONS):
        for engine, (old, new, reason) in enumerate(pair):
            path = work.joinpath(f"mutation_{index}_{engine}.py")
            path.write_text(patch(sources[engine], old, new), encoding="utf-8")
            jobs.append((label, reason, pool.submit(run, path, root, "--pure-math")))
    killed = 0
    for label, reason, future in jobs:
        result = future.result()
        require_result(label, result, 2, "MATH-REJECT " + reason)
        killed += is_kill(result)
    if killed != len(jobs):
        raise RuntimeError("source mutation survived")
    return len(jobs), killed


def tamper_trials(root, work, pool, clean):
    records = [("round trip", json.dumps(clean, sort_keys=True), None)]
    for field, location, value in TAMPERS:
        edited = deepcopy(clean)
        container = edited
        component = field
        for step in location:
            container = container[component]
            component = step
        container[component] = value
        records.append((field, json.dumps(edited), field))
    records += [
        ("missing", "{}", "fields"),
        ("fractional", '{"schema":1.0}', "encoding"),
        ("nonfinite", '{"schema":NaN}', "encoding"),
        ("duplicate", '{"schema":1,"schema":1}', "encoding"),
        ("bom", b"\xef\xbb\xbf{}", "encoding"),
        ("utf16", "{}".encode("utf-16"), "encoding"),
    ]
    jobs = []
    for index, (label, payload, reason) in enumerate(records):
        path = work.joinpath(f"certificate_{index}.json")
        path.write_bytes(payload if isinstance(payload, bytes) else payload.encode("utf-8"))
        for engine, name in zip(ENGINES, SCRIPTS):
            jobs.append((label, reason, engine,
                         pool.submit(run, root.joinpath(name), root, "--certificate", str(path))))
    rejected = accepted = 0
    for label, reason, engine, future in jobs:
        if reason is None:
            require_result(label, future.result(), 0, "CERTIFICATE-PASS " + engine)
            accepted += 1
        else:
            require_result(label, future.result(), 3, "CERTIFICATE-REJECT " + reason)
            rejected += 1
    return len(records) - 1, rejected, accepted


def crash_trials(root, work, pool, sources):
    jobs = []
    math_sites = ("        result = mathematics()", "        records = recompute()")
    cert_sites = ("            data = read_certificate(cert)", "        problem = find_certificate_error(path, records)")
    for engine, source in enumerate(sources):
        for stage, site in (("math", math_sites[engine]), ("certificate", cert_sites[engine])):
            for kind, expression in CRASHES:
                path = work.joinpath(f"crash_{engine}_{stage}_{kind}.py")
                prefix = site[:len(site) - len(site.lstrip())]
                injected = "".join(prefix + line + "\n" for line in expression.splitlines())
                path.write_text(patch(source, site, injected + site), encoding="utf-8")
                mode = ("--pure-math",) if stage == "math" else ()
                jobs.append((kind, stage, str(path), pool.submit(run, path, root, *mode)))
    crash_as_kill = mathematics = certificate = 0
    for kind, stage, filename, future in jobs:
        result = future.result()
        crash_as_kill += is_kill(result)
        last = result.stderr.splitlines()
        correct_kind = bool(last) and last[-1].startswith(kind + ":")
        if result.returncode != 1 or result.stdout or not correct_kind or filename not in result.stderr:
            raise RuntimeError(f"crash control {stage} {kind} got {result.returncode} "
                               f"{result.stdout!r} {result.stderr!r}")
        mathematics += stage == "math"
        certificate += stage == "certificate"
    return mathematics, certificate, crash_as_kill


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path)
    args = parser.parse_args()
    try:
        source, _ = checked_path(__file__)
        raw, root = checked_path(args.root or source.parent)
        if not root.is_dir():
            raise ValueError("root must be a directory")
        parent = scratch_parent(root, raw)
        files = [checked_path(root.joinpath(name))[1] for name in (*SCRIPTS, "CERTIFICATES.json")]
        if not all(path.is_file() for path in files):
            raise ValueError("expected a regular file")
    except (OSError, ValueError) as error:
        detail = error if type(error) is ValueError else "path"
        print("GUARD-REJECT", type(error).__name__, detail)
        return 4
    try:
        clean = json.loads(files[-1].read_bytes().decode("utf-8"), parse_float=reject_number,
                           parse_constant=reject_number, object_pairs_hook=unique_object)
        sources = [path.read_text(encoding="utf-8") for path in files[:-1]]
        parity = 0
        for name, script in zip(ENGINES, files):
            baseline = run(script, root, "--pure-math")
            require_result(name, baseline, 0, "MATH-PASS " + name)
            for level in (0, 1):
                forced = run(script, root, "--pure-math", optimize=level)
                require_result(name + " optimize " + str(level), forced, 0, "MATH-PASS " + name)
                parity += 1
        with TemporaryDirectory(prefix="hypergraph-mutations-", dir=parent) as directory:
            with ThreadPoolExecutor(max_workers=4) as pool:
                work = Path(directory)
                source_count, kills = mutation_trials(root, work, pool, sources)
                cases, rejections, round_trips = tamper_trials(root, work, pool, clean)
                math_crashes, cert_crashes, crash_as_kill = crash_trials(root, work, pool, sources)
    except SuiteTimeout as error:
        print(str(error))
        return 5
    except RuntimeError as error:
        print("MATH-REJECT", error)
        return 2
    except ValueError as error:
        print("GUARD-REJECT", error)
        return 4
    print(json.dumps({
        "source_mutations": source_count, "source_kills": kills,
        "source_survivors": source_count - kills, "paired_mechanisms": len(MUTATIONS),
        "certificate_cases": cases, "certificate_rejections": rejections,
        "round_trip_acceptances": round_trips, "math_crashes": math_crashes,
        "certificate_crashes": cert_crashes, "crash_as_kill": crash_as_kill,
        "optimize_parity": parity,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
