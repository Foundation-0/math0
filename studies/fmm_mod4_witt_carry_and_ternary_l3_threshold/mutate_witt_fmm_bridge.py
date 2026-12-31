#!/usr/bin/env python3
"""Replay paired derivation changes, tampering and real process failures."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import runpy
import shutil
import stat
import sys
import tempfile


def reject_float(_):
    raise ValueError("noninteger JSON token")


def read_json(raw):
    return json.loads(raw, parse_float=reject_float, parse_constant=reject_float)


def find_path(raw, want):
    raw = os.fspath(raw)
    original = raw if raw.startswith("/") else os.getcwd() + "/" + raw
    parts = tuple(p for p in original.split("/") if p)
    prefix = "/"
    for part in parts:
        prefix = os.path.join(prefix, part)
        if stat.S_ISLNK(os.lstat(prefix).st_mode):
            raise ValueError("symbolic link")
    if not want(os.lstat(prefix).st_mode):
        raise ValueError("wrong file type")
    return Path(os.path.normpath(prefix))


def guarded_root(raw):
    own = find_path(sys.argv[0], stat.S_ISREG)
    root = find_path(own.parent if raw is None else raw, stat.S_ISDIR)
    temp = []
    for key in ("TMPDIR", "TEMP", "TMP"):
        if value := os.environ.get(key):
            if Path(os.path.abspath(value)).is_relative_to(root):
                raise ValueError("temp inside bundle")
            checked = find_path(value, stat.S_ISDIR)
            if checked.is_relative_to(root):
                raise ValueError("temp inside bundle")
            temp.append(checked)
    if not temp:
        temp.append(find_path("/dev/shm", stat.S_ISDIR))
    if temp[0].is_relative_to(root):
        raise ValueError("temp inside bundle")
    return root, temp[0]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


# Each edit changes the data or a mathematical operation used in the full calculation.
# Small probes take the same route through the affected derivation.
EDITS = (
    ("binary", "v // 2 % 2) << i for i, v in enumerate(entries)",
     "v // 4 % 2) << i for i, v in enumerate(entries)"),
    ("binary", "for e in units(d)\n    )\n    need(\n        len(T)",
     "for e in units(d)[:1]\n    )\n    need(\n        len(T)"),
    ("binary", "mul(2, x), transport(y), transport(z)",
     "mul(2, x), transport(y), z"),
    ("ternary", "(i - 1) % 3: 1, 7: 1", "(i + 1) % 3: 1, 7: 1"),
    ("ternary", "K = tuple(s // 3 % 3 for s in sums)", "K = tuple(s % 3 for s in sums)"),
    ("plane", "combinations(systems, 7)", "combinations(systems, 8)"),
    ("shapes", "min(12 - c, a * b - c)", "min(11 - c, a * b - c)"),
    ("pairs", "return tuple(packed(outer3(e, z)) for e in unit3(len(y)))",
     "return tuple(packed(outer3(e, z)) for e in unit3(len(y))[:1])"),
    ("rank-eight", "at = [ok] + [0] * 4", "at = [ok] + [0] * 5"),
    ("marked", "range(max(1, n - 6), 4)", "range(max(1, n - 6), 3)"),
    ("patterns", "if m.bit_count() < 2 or num > 1", "if m.bit_count() < 3 or num > 1"),
    ("moving", "for t in range(7)", "for t in range(6)"),
    ("fixed", "for W in product(sorted(allsub), repeat=3):",
     "for W in product(sorted(allsub)[:-1], repeat=3):"),
    ("detector", "if len(basis(i for i, s in A)) < 4:", "if len(basis(i for i, s in A)) < 3:"),
    ("detector", "live = full & ~(zero[H[0]] | zero[H[1]] | zero[H[2]] | zero[H[3]])",
     "live = full & ~(zero[H[0]] | zero[H[1]] | zero[H[2]])"),
    ("rank-seven", "for L in combinations(P, 7):", "for L in combinations(P, 6):"),
    ("cube", "for x, y in combinations(candidates, 2):", "for x, y in combinations(candidates[:-1], 2):"),
    ("small", "split = [(e, y, z), (x ^ e, y, z), *standard[1:]]",
     "split = [(e, y, z), (x, y, z), *standard[1:]]"),
    ("arbitrary", "(1, 2, 2), [(1, 1, 1)], 8", "(1, 2, 2), [(1, 1, 1)], 2"),
    ("matrix", "[(1, 3, 3), (1, 6, 6)], 0", "[(1, 3, 3), (1, 6, 4)], 0"),
    ("rectangular", "[(1, 3, 3), (3, 1, 6)], 0", "[(1, 3, 3), (3, 1, 4)], 0"),
    ("concise", "(4, 4, 4), (8, 8, 8)], 0", "(4, 4, 4), (8, 8, 4)], 0"),
    ("4", "phi |= 1 << (j - 1)", "phi &= ~(1 << (j - 1))"),
    ("4", "signs = [col(*t) for t in standard]",
     "signs = [col(*t) for t in standard[:1]]"),
    ("5", "g for t in standard for g in der(*t)", "g for t in standard for g in der(*t)[:1]"),
    ("5", "low, high = carry(scheme, col)", "low, high = carry(scheme[::-1], col)\n    high ^= low"),
    ("flips", "x[k - 2] ^= y[k - 2]", "x[k - 2] &= y[k - 2]"),
    ("flips", "J = basis(g for t in scheme for g in der(*t))",
     "J = basis(g for t in scheme for g in der(*t)[:-1])"),
)

CRASHES = (
    ("1 // 0", b"ZeroDivisionError"),
    ("int('invalid integer')", b"ValueError"),
    ("raise RuntimeError('injected')", b"RuntimeError"),
    ("object().nonexistent", b"AttributeError"),
    ("{}['absent']", b"KeyError"),
)

TAMPERS = (
    ("primary", "binary_endpoint", "length"),
    ("primary", "binary_endpoint", "pairing"),
    ("primary", "ternary_endpoint", 2),
    ("primary", "plane"),
    ("primary", "shapes", 0, 3),
    ("primary", "ternary_rows", 1, 4),
    ("primary", "rank_eight", 1, 4),
    ("primary", "marked", 1, 3),
    ("primary", "order_seven", "moving_models"),
    ("primary", "order_seven", "patterns"),
    ("primary", "order_seven", "fixed_models"),
    ("primary", "universal", "target_present"),
    ("primary", "universal", "representatives"),
    ("primary", "rank_seven", "schemes"),
    ("independent", "rank_seven", "orbit_size"),
    ("primary", "cube_pairs"),
    ("primary", "small_schemes", 0, "tangent_rank"),
    ("primary", "minimal", "arbitrary", "carry"),
    ("primary", "minimal", "matrix", "fixed_dual"),
    ("primary", "minimal", "rectangular", "fixed_pairing"),
    ("primary", "minimal", "concise", "tangent_rank"),
    ("primary", "square_obstructions", "4", "fixed_dual"),
    ("primary", "square_obstructions", "4", "sign_dual"),
    ("primary", "square_obstructions", "5", "sign_rank"),
    ("primary", "square_obstructions", "5", "free_lifts"),
    ("primary", "square_obstructions", "5", "carry"),
    ("primary", "flip_components", 0, "vertices"),
    ("primary", "flip_components", 1, "histogram", 0, 1),
    ("primary", "flip_components", 1, "incidences"),
    ("independent", "universal", "orbits"),
    ("independent", "order_seven", "moving_base_tests"),
    ("independent", "ternary_examples", 1, 3),
    ("independent", "marked", 0, 3),
    ("independent", "ternary_rank_five", 3),
    ("independent", "order_seven", "fixed_models"),
)


def edit(source, before, after):
    require(before != after and source.count(before) == 1, f"edit anchor: {before}")
    return source.replace(before, after, 1)


def status(result, baseline, stage):
    code, out, err, _ = result
    if code == 0 and not err:
        if stage == "math":
            try:
                read_json(out)
            except ValueError:
                return "crash"
            return "survived" if out == baseline else "killed"
        return "survived" if out == baseline else "crash"
    if not err and stage == "math" and code == 42:
        try:
            parsed = read_json(out)
            if isinstance(parsed, dict) and set(parsed) == {"rejected"} and parsed["rejected"]:
                return "killed"
        except ValueError:
            pass
    if not err and stage == "cert" and code == 43 and out.startswith(b"REJECT certificate "):
        return "killed"
    return "crash"


def wrong_status(result):
    return "killed" if result[0] else "survived"


def score(result, baseline, stage, tally, name, expected):
    verdict = status(result, baseline, stage)
    tally[f"{name}_{verdict}"] += 1
    require(verdict == expected, f"{name}: expected {expected}, got {verdict}: {result[2].decode(errors='replace')}")
    return verdict


def harness(root, scratch, folder, reference, api):
    tally = Counter()
    execute = api["execute"]
    python = api["python"]
    manifest_bytes = api["manifest_bytes"]
    canonical = api["canonical"]
    primary, bundle, manifest, cert = (api[s] for s in ("PRIMARY", "PROGRAM", "MANIFEST", "CERTIFICATE"))
    api["prepare_supervisor"]()
    base_env = os.environ.copy()
    base_env["TMPDIR"] = str(scratch)
    base_source = (root.joinpath(primary)).read_text(encoding="utf-8")
    bundle_source = (root.joinpath(bundle)).read_text(encoding="utf-8")
    copy = folder.joinpath("study")
    copy.mkdir()
    for name in (*api["DOCS"], *api["SCRIPTS"]):
        shutil.copyfile(root.joinpath(name), copy.joinpath(name))
    shutil.copyfile(reference, copy.joinpath(cert))
    (copy.joinpath(api["RECEIPT"])).write_bytes(canonical({"staging": 1}))
    (copy.joinpath(manifest)).write_bytes(manifest_bytes(copy))
    trial = folder.joinpath("trial.py")

    def launch(script, *args, optimized=False, env=None, seconds=12):
        return execute(python(script, "--root", copy, *args, optimized=optimized),
                       cwd=copy, env=base_env if env is None else env, seconds=seconds)

    def clean(result):
        require(result[0] == 0 and not result[2], f"baseline failed: {result[2].decode(errors='replace')}")
        return result[1]

    for piece, before, after in EDITS:
        pair = []
        mutant = edit(base_source, before, after)
        for optimized in (False, True):
            baseline = clean(launch(copy.joinpath(primary), "--piece", piece, optimized=optimized))
            tally["semantic_baselines"] += 1
            pair.append(baseline)
            trial.write_text(mutant, encoding="utf-8")
            result = launch(trial, "--piece", piece, optimized=optimized)
            try:
                score(result, baseline, "math", tally, "semantic", "killed")
            except RuntimeError as error:
                raise RuntimeError(f"{piece} with edit {before!r}: {error}") from error
        require(pair[0] == pair[1], f"optimization changed {piece}")
        tally["semantic_pairs"] += 1

    original = reference.read_bytes()
    candidate = folder.joinpath("candidate.json")
    candidate.write_bytes(original)
    checked = clean(launch(copy.joinpath(bundle), "--certificate-control", candidate, reference))
    for path in TAMPERS:
        modified = read_json(original)
        row = modified
        for name in path[:-1]:
            row = row[name]
        row[path[-1]] ^= 1
        candidate.write_bytes(canonical(modified))
        for optimized in (False, True):
            result = launch(copy.joinpath(bundle), "--certificate-control", candidate, reference, optimized=optimized)
            score(result, checked, "cert", tally, "certificate", "killed")
    boolean = read_json(original)
    boolean["primary"]["binary_endpoint"]["pairing"] = True
    for payload in (canonical(boolean), original.replace(b':', b':1.5,"extra":', 1),
                    original.replace(b':', b':NaN,"extra":', 1), original + b"\n",
                    b'{"repeat":0,"repeat":1}\n'):
        candidate.write_bytes(payload)
        result = launch(copy.joinpath(bundle), "--certificate-control", candidate, reference)
        score(result, checked, "cert", tally, "certificate", "killed")
    candidate.write_bytes(original)
    good_math = clean(launch(copy.joinpath(primary), "--piece", "concise"))
    anchors = (
        (base_source, "    target, _ = carry(scheme, op(d)[0])", ("--piece", "concise"), good_math, "math"),
        (bundle_source, "    parsed = unpack(candidate)", ("--certificate-control", candidate, reference),
         checked, "cert"),
    )
    for source, anchor, options, good, stage in anchors:
        for instruction, exception in CRASHES:
            trial.write_text(edit(source, anchor, "    " + instruction + "\n" + anchor), encoding="utf-8")
            for optimized in (False, True):
                result = launch(trial, *options, optimized=optimized)
                require(result[0] != "timeout" and exception + b":" in result[2], f"missing live {stage} exception")
                verdict = score(result, good, stage, tally, f"{stage}_injection", "crash")
                tally["crash_as_kill"] += int(verdict == "killed")
                tally["wrong_scorer_crash_as_kill"] += int(wrong_status(result) == "killed")

    control_env = base_env.copy()
    probe = copy.joinpath(bundle)
    clean(launch(probe, "--manifest-control"))
    manifest_path = copy.joinpath(manifest)
    correct = manifest_path.read_bytes()
    changed_digest = (b"1" if correct.startswith(b"0") else b"0") + correct[1:]
    for bad, expected in ((correct.replace(b"\n", b"\r\n"), b"manifest LF"),
                          (changed_digest, b"manifest digest mismatch"),
                          (correct + correct.splitlines()[0] + b"\n", b"manifest record count")):
        manifest_path.write_bytes(bad)
        result = launch(probe, "--manifest-control")
        require(result[:3] == (12, b"REJECT guard " + expected + b"\n", b""), "manifest control")
        tally["manifest_guards"] += 1
    manifest_path.write_bytes(correct)
    extra = copy.joinpath("extra")
    extra.touch()
    require(launch(probe, "--manifest-control")[:3] ==
            (12, b"REJECT guard member coverage\n", b""), "extra file control")
    extra.unlink()
    tally["manifest_guards"] += 1
    manifest_path.unlink()
    os.mkfifo(manifest_path)
    require(launch(probe, "--manifest-control")[:3] ==
            (12, b"REJECT guard unexpected path type\n", b""), "FIFO control")
    manifest_path.unlink()
    manifest_path.write_bytes(correct)
    tally["manifest_guards"] += 1

    link = folder.joinpath("alias")
    link.symlink_to(copy, target_is_directory=True)
    for name in api["SCRIPTS"]:
        script = copy.joinpath(name)
        flags = ("--manifest-control",) if name == bundle else ()
        for bad in (str(link), str(link) + "/../study"):
            bad_cmd = python(script, "--root", bad, *flags)
            require(execute(bad_cmd, cwd=copy, seconds=5, env=base_env)[:3] ==
                    (12, b"REJECT path\n", b""), f"root path: {name}")
            tally["path_guards"] += 1
        bad_cmd = python(link.joinpath(name), "--root", copy, *flags)
        require(execute(bad_cmd, cwd=copy, seconds=5, env=base_env)[:3] ==
                (12, b"REJECT path\n", b""), f"script path: {name}")
        tally["path_guards"] += 1
        for variable in ("TMPDIR", "TEMP", "TMP"):
            control_env[variable] = str(copy.joinpath("absent"))
            require(launch(script, *flags, env=control_env)[:3] ==
                    (12, b"REJECT path\n", b""), f"temp path: {name} {variable}")
            tally["temp_guards"] += 1
            control_env[variable] = str(link) + "/../study"
            require(launch(script, *flags, env=control_env)[:3] ==
                    (12, b"REJECT path\n", b""), f"temp symlink: {name} {variable}")
            tally["temp_guards"] += 1
            control_env = base_env.copy()
    proof = folder.joinpath("timeout")
    proof.mkdir()
    tally.update(api["timeout_control"](proof))
    return dict(tally)


def main():
    sys.set_int_max_str_digits(10000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    parser.add_argument("--reference")
    args = parser.parse_args()
    try:
        root, scratch = guarded_root(args.root)
        api_path = find_path(root.joinpath("verify_bundle.py"), stat.S_ISREG)
        reference = find_path(args.reference or (root.joinpath("CERTIFICATES.json")), stat.S_ISREG)
    except (ValueError, OSError):
        print("REJECT path")
        return 12
    api = runpy.run_path(str(api_path))
    with tempfile.TemporaryDirectory(prefix="witt-mutations-", dir=scratch) as temp:
        report = harness(root, scratch, Path(temp), reference, api)
    print(api["canonical"](report).decode(), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
