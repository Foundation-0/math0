"""Exercise source-logic faults, certificate corruption and crash accounting."""

import argparse
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

FILES = frozenset((
    "README.md", "MANUSCRIPT.md", "verify_weil_purity_hankel.py",
    "independent_oracle.py", "mutate_weil_purity_hankel.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
))


class GuardReject(Exception):
    pass


def walked_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    components = path.parts
    current = Path(components[0])
    positions = (current,) + tuple(Path(*components[:i]) for i in range(2, len(components) + 1))
    for index, current in enumerate(positions):
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise GuardReject("symbolic link in path")
        is_directory = directory or index < len(positions) - 1
        if not (stat.S_ISDIR(mode) if is_directory else stat.S_ISREG(mode)):
            raise GuardReject("unexpected path type")
    return current.resolve(strict=True)


def guard(raw):
    try:
        walked_path(__file__, False)
        root = walked_path(raw, True)
        for name in sorted(FILES):
            walked_path(Path(raw).joinpath(name), False)
        locations = [os.environ[key] for key in ("TMPDIR", "TEMP", "TMP")
                     if key in os.environ]
        if not locations:
            locations.append("/tmp")
        for raw_temp in locations:
            if not raw_temp:
                raise GuardReject("empty temporary directory")
            location = walked_path(raw_temp, True)
            if location == root or root in location.parents:
                raise GuardReject("temporary directory is inside bundle")
        if {entry.name for entry in root.iterdir()} != FILES:
            raise GuardReject("expected exactly nine bundle files")
        return root, walked_path(locations[0], True)
    except (OSError, RuntimeError, ValueError) as error:
        raise GuardReject("unusable bundle or temporary path") from error


PRIMARY = "verify_weil_purity_hankel.py"
ORACLE = "independent_oracle.py"
EXCEPTIONS = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError", "RuntimeError")
CHILD_TIMEOUT = 10

# In each row the two substitutions inject the same conceptual mathematical
# error into corresponding proof obligations of the two engines.
PAIRS = (
    ("reciprocity exponent",
     ("power(q, g-k) * coefficients[k]", "power(q, g-k+1) * coefficients[k]"),
     ("times_power(q, k)*p[g+k]", "times_power(q, k+1)*p[g+k]")),
    ("power recurrence sign",
     ("-tail - (k*p[n-k]", "tail - (k*p[n-k]"),
     ("line[1:] + [-sum", "line[1:] + [sum")),
    ("ordinary moment index",
     ("ordinary = [[u[i+j]", "ordinary = [[u[i]"),
     ("h = [[u[j+k]", "h = [[u[j]")),
    ("localizing factor",
     ("4*q*u[i+j]", "3*q*u[i+j]"),
     ("4*q*h[j][k]", "3*q*h[j][k]")),
    ("localizing sign",
     ("4*q*u[i+j] - u[i+j+2]", "4*q*u[i+j] + u[i+j+2]"),
     ("4*q*h[j][k] - u[j+k+2]", "4*q*h[j][k] + u[j+k+2]")),
    ("negative inertia",
     ("return first[2] == 0 and second[2] == 0", "return first[2] == 0"),
     ("pure = first[2] == 0 and second[2] == 0", "pure = first[2] == 0")),
    ("boundary endpoints",
     ("return first[2] == 0 and second[2] == 0",
      "return first[2] == 0 and second[2] == 0 and second[1] <= first[1]"),
     ("changes(low) - changes(high) + int(low[0] == 0)",
      "changes(low) - changes(high)")),
    ("sharp prefix",
     ('and good["s"][:g-1] == bad["s"][:g-1] and good["s"][-1] != bad["s"][-1]',
      'and good["s"][-1] != bad["s"][-1]'),
     ('and all(a["s"][i] == b["s"][i] for i in range(g-1))',
      'and True')),
    ("sharp escape sign",
     ("escape[0] -= Fraction", "escape[0] += Fraction"),
     ("product_poly[0] -= Fraction", "product_poly[0] += Fraction")),
    ("zero eigenvalues counted positive",
     ("sum(v > 0 for v in d)", "sum(v >= 0 for v in d)"),
     ("return [positives, zeros, negatives]", "return [positives + zeros, 0, negatives]")),
    ("negative count uses positive rule",
     ("sum(v < 0 for v in d)", "sum(v > 0 for v in d)"),
     ("negatives = changes(reversed(reflect(nonzero)))",
      "negatives = changes(reversed(nonzero))")),
    ("elimination negation dropped",
     ("change(j, pivot, Fraction(-a[pivot][j], d))",
      "change(j, pivot, Fraction(a[pivot][j], d))"),
     ("chain.append([-value for value in residual])", "chain.append(residual)")),
    ("reduction scale exponent",
     ("residual[g+k-2*j] -= reduced[k] * comb(k, j) * power(q, j)",
      "residual[g+k-2*j] -= reduced[k] * comb(k, j) * power(q, j+1)"),
     ("add([0] + current, [-q*a for a in prev])",
      "add([0] + current, [-a for a in prev])")),
    ("trace recovery sign",
     ("coefficients.append(Fraction(-total, k))",
      "coefficients.append(Fraction(total, k))"),
     ("factor[k*term] = Fraction(-factor[k*(term-1)]*traces[k-1], k*term)",
      "factor[k*term] = Fraction(factor[k*(term-1)]*traces[k-1], k*term)")),
    ("sharp pair scale check",
     ('good["q"] == bad["q"] and good["pure"]', 'good["pure"]'),
     ('a["q"] == b["q"] and a["pure"]', 'a["pure"]')),
)


class AuditReject(Exception):
    pass


def require(condition, message):
    if not condition:
        raise AuditReject(message)


def edit(source, old, new):
    require(source.count(old) == 1, "mutation anchor must occur once")
    return source.replace(old, new, 1)


def outcome(code, stdout, stderr):
    if stderr:
        return "crash"
    if code == 0 and stdout.startswith(("MATH PASS ", "CERTIFICATE PASS ")):
        return "pass"
    if code == 20 and stdout.startswith("MATH REJECT "):
        return "math"
    if code == 21 and stdout.startswith("CERTIFICATE REJECT "):
        return "certificate"
    if code == 22 and stdout.startswith("GUARD REJECT "):
        return "guard"
    return "crash"


def child(script, root, stage):
    flags = ["-I"]
    if sys.flags.optimize:
        flags.append("-O" if sys.flags.optimize == 1 else "-OO")
    flags.append("-B")
    for option in sys.warnoptions:
        flags.extend(("-W", option))
    run = subprocess.run([sys.executable, *flags, str(script), "--root", str(root),
                          "--stage", stage], capture_output=True, encoding="utf-8",
                          timeout=CHILD_TIMEOUT)
    return outcome(run.returncode, run.stdout, run.stderr), run.stdout


def tallies(results, kind, credit_crashes=False):
    # crash_as_kill counts the observed crashes that a policy crediting
    # crashes as kills would absorb into the kill tally.
    crashes = sum(result == "crash" for result in results)
    kills = sum(result == kind for result in results) + (crashes if credit_crashes else 0)
    return kills, crashes


def audit_tallies(results, kind, expected, credit_crashes=False):
    kills, crash_as_kill = tallies(results, kind, credit_crashes)
    require(crash_as_kill == 0, f"crash_as_kill={crash_as_kill}")
    require(kills == expected, f"{kind} kills {kills}/{expected}")
    return kills, crash_as_kill


def logic_mutations(root, workspace, sources):
    observed = []
    for label, primary, oracle in PAIRS:
        for script, (old, new) in zip((PRIMARY, ORACLE), (primary, oracle)):
            variant = workspace.joinpath(script)
            variant.write_text(edit(sources[script], old, new), encoding="utf-8")
            result, detail = child(variant, root, "math")
            observed.append((label, script, result, detail.strip()))
    results = [item[2] for item in observed]
    for label, script, result, detail in observed:
        require(result == "math" or result == "crash",
                f"{label}, {script}: unexpected {result} {detail}")
    return audit_tallies(results, "math", 2 * len(PAIRS))


def tamper(document, index):
    if index == 0:
        document["schema"] = True
    elif index == 1:
        document["cases"].pop()
    elif index == 2:
        document["curves"].reverse()
    elif index == 3:
        document["curves"][1]["points"][3] += 1
    elif index == 4:
        document["curves"][1]["f"][0] = 2
    elif index == 5:
        document["cases"][0]["s"][0] = "1"
    elif index == 6:
        document["cases"][1]["u"][0] = "0"
    elif index == 7:
        document["cases"][2]["Q"][1] = "-15"
    elif index == 8:
        document["cases"][2]["p"][0] = "0"
    elif index == 9:
        document["cases"][3]["q"] = "4"
    elif index == 10:
        document["cases"][3]["inertia"][1][1] -= 1
    elif index == 11:
        document["cases"][4]["pure"] = True
    elif index == 12:
        document["cases"][0]["extra"] = 1
    else:
        document["cases"][0]["q"] = 3


def reject_noninteger(value):
    raise AuditReject("non-integer JSON number in input")


def certificate_mutations(root, workspace):
    copy = workspace.joinpath("certificate")
    copy.mkdir()
    for name in FILES:
        shutil.copyfile(root.joinpath(name), copy.joinpath(name))
    raw = root.joinpath("CERTIFICATES.json").read_bytes()
    target = copy.joinpath("CERTIFICATES.json")
    observed = []
    for index in range(14):
        document = json.loads(raw, parse_float=reject_noninteger, parse_constant=reject_noninteger)
        tamper(document, index)
        body = json.dumps(document, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        target.write_bytes(body.encode() + b"\n")
        require(target.read_bytes() != raw, "certificate tamper must change bytes")
        for name in (PRIMARY, ORACLE):
            result, detail = child(copy.joinpath(name), copy, "certificate")
            observed.append((index, name, result, detail.strip()))
    results = [item[2] for item in observed]
    for index, name, result, detail in observed:
        require(result == "certificate" or result == "crash",
                f"tamper {index}, {name}: unexpected {result} {detail}")
    return audit_tallies(results, "certificate", 28)


def crash_controls(root, workspace, sources):
    results = {"math": [], "certificate": []}
    anchors = {
        PRIMARY: {
            "math": "        cases.append(record)",
            "certificate": "        records.append({\"f\": list(f), \"points\": points, \"result\": record})",
        },
        ORACLE: {
            "math": "        cases.append(claim)",
            "certificate": "        output.append({\"f\": f, \"points\": points, \"result\": result})",
        },
    }
    for name, source in sources.items():
        variant = workspace.joinpath(name)
        for stage in ("math", "certificate"):
            anchor = anchors[name][stage]
            for exception in EXCEPTIONS:
                insertion = anchor + f'\n        raise {exception}("audit control")'
                variant.write_text(edit(source, anchor, insertion), encoding="utf-8")
                result, detail = child(variant, root, stage)
                require(result == "crash" and detail == f"CRASH {stage} {exception}\n",
                        f"crash control {name} {stage} {exception}")
                results[stage].append(result)
    for stage, outcomes in results.items():
        kills, crash_as_kill = tallies(outcomes, stage)
        require(kills == 0, f"{stage} crashes scored as kills")
        require(crash_as_kill == len(outcomes), f"crash_as_kill={crash_as_kill}")
        try:
            audit_tallies(outcomes, stage, 0, credit_crashes=True)
        except AuditReject as error:
            require(str(error) == f"crash_as_kill={len(outcomes)}",
                    "live scoring self-check")
        else:
            raise AuditReject("crashes credited as kills")
    return sum(len(outcomes) for outcomes in results.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root, temporary = guard(args.root)
    except GuardReject as error:
        print(f"GUARD REJECT {error}")
        return 22
    try:
        with tempfile.TemporaryDirectory(dir=temporary, prefix="weil-audit-") as scratch:
            workspace = Path(scratch)
            sources = {name: root.joinpath(name).read_text(encoding="utf-8")
                       for name in (PRIMARY, ORACLE)}
            for name in sources:
                for stage in ("math", "certificate"):
                    result, detail = child(root.joinpath(name), root, stage)
                    require(result == "pass", f"unmutated {name} {stage}: {detail.strip()}")
            killed, logic_crashes = logic_mutations(root, workspace, sources)
            rejected, certificate_crashes = certificate_mutations(root, workspace)
            crashes = crash_controls(root, workspace, sources)
    except subprocess.TimeoutExpired:
        print("TIMEOUT mutation subprocess")
        return 25
    except OSError as error:
        print(f"CRASH audit {type(error).__name__}")
        return 23
    except AuditReject as error:
        print(f"AUDIT REJECT {error}")
        return 24
    crash_as_kill = logic_crashes + certificate_crashes
    print(f"AUDIT PASS paired={killed//2} math_kills={killed} "
          f"tamper_cases={rejected//2} certificate_refusals={rejected} "
          f"crash_controls={crashes} crash_as_kill={crash_as_kill}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
