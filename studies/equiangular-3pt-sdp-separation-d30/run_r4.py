"""Regenerate or check the deterministic audit. All subprocesses are isolated and CPU-only."""

import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
VERIFIER = "verify_c5_3pt_sdp.py"
MUTATOR = "mutate_c5_3pt_sdp.py"
REPORT = "REPORT.md"
RUNNER = "run_r4.py"
README = "README.md"
RECEIPT = "R4_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
FILES = [REPORT, VERIFIER, MUTATOR, RUNNER, README]
MODES = [("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error")]
PLAN = "c927af5eea019776515aaeb723f71f7454928ba3d55ff8de907716295ecd9a0c"
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")


def require(condition, what):
    if not condition:
        raise RuntimeError(what)


def digest(blob):
    return sha256(blob).hexdigest()


def files():
    require(not any(ROOT.rglob("__pycache__")), "bytecode cache")
    for name in FILES+[RECEIPT, MANIFEST]:
        require(not (ROOT/name).is_symlink(), "unexpected symlink " + name)
    return {name: digest((ROOT/name).read_bytes()) for name in FILES}


def ast_audit():
    nodes = list(ast.walk(ast.parse((ROOT/VERIFIER).read_bytes())))
    checks = {
        "bare_asserts": sum(isinstance(x, ast.Assert) for x in nodes),
        "float_literals": sum(isinstance(x, ast.Constant) and type(x.value) in (float, complex)
                              for x in nodes),
        "float_casts": sum((isinstance(x, ast.Name) and x.id in ("float", "complex"))
                           or (isinstance(x, ast.Attribute) and x.attr in ("float", "complex"))
                           for x in nodes),
        "true_divisions": sum(isinstance(x, ast.Div) for x in nodes),
        "negative_literal_powers": sum(isinstance(x, ast.BinOp) and isinstance(x.op, ast.Pow)
                                       and isinstance(x.right, ast.UnaryOp)
                                       and isinstance(x.right.op, ast.USub) for x in nodes),
    }
    require(not any(checks.values()), checks)
    return checks


def invoke(script, mode, args):
    return subprocess.run([sys.executable, *mode, script, *args], cwd=ROOT, env=ENV,
                          capture_output=True, check=False)


def execute(item):
    script, mode = item
    p = invoke(script, mode, [])
    require(p.returncode == 0 and p.stderr == b"", (item, p.returncode, p.stderr[:1000], p.stdout[-500:]))
    return p.stdout, dict(script=script, mode=list(mode), exit=p.returncode,
                          stdout_sha256=digest(p.stdout), stdout_bytes=len(p.stdout),
                          stderr_bytes=len(p.stderr))


def cli_checks():
    probes = []
    for script in (VERIFIER, MUTATOR, RUNNER):
        for args in (["--bogus"], ["--bogus", "--help"], ["-h", "--bad"],
                     ["--"], ["positional"], ["-h"], ["--help"]):
            p = invoke(script, MODES[0], args)
            valid = args in (["-h"], ["--help"])
            require(p.returncode == (0 if valid else 2) and bool(p.stdout) == valid
                    and bool(p.stderr) != valid, (script, args, p.returncode))
            probes.append([script, args, p.returncode])
    return probes


def check_report(data):
    report = (ROOT/REPORT).read_text(encoding="utf-8")
    rows = report.split("<!-- exact-rows -->")[1].splitlines()
    actual = [[v.strip() for v in line.strip("|").split("|")] for line in rows[3:] if line.startswith("|")]
    expected = []
    for d, r, b, q, w, old, route, count in data["rows"]:
        n, sep, den = r.partition("/")
        floor = int(n)//(int(den) if sep else 1)
        upper = data["new"]["ceiling"] if d == 30 else old
        expected.append(list(map(str, [d, r, b, q, w, floor, count, old, route, upper])))
    require(len(expected) == 27 and actual == expected, "report table differs from verifier")
    require(report.count("<!-- exact-rows -->") == 2, "table markers")
    return len(actual)


def run():
    before = files()
    checks = ast_audit()
    jobs = [(script, mode) for script in (VERIFIER, MUTATOR) for mode in MODES]
    with ThreadPoolExecutor(max_workers=6) as pool:
        runs = list(pool.map(execute, jobs))
    for i in (0, 3):
        require(len({out for out, _ in runs[i:i+3]}) == 1, "stdout mismatch")
    data, mutations = (json.loads(runs[i][0]) for i in (0, 3))
    require(data["status"] == "PASS" and data["degree"] == 64 and data["separations"] == 16
            and data["manuscript_gaps"] == 15 and data["spectra"] == 85
            and data["spectral_sizes"] == 1353 and data["tally"]["shell"] == 7020 and data["tally"]["star"] == 3510
            and data["controls"] == [[21, 36], [25, 50], [28, 64], [35, 120]], "proof inventory")
    require(data["new"]["ceiling"] == 74 and data["new"]["spectra"] == len(data["new"]["ledger"]) == 32
            and data["new"]["routes"] == {"subset": 14, "budget": 17, "isolated": 1},
            "dimension 30 proof")
    require(mutations["total"] == mutations["killed"] == len(mutations["diagnostics"]) == 83
            and len({x[0] for x in mutations["diagnostics"]}) == 83
            and mutations["plan_sha256"] == PLAN and mutations["survivors"] == []
            and mutations["misattributed"] == [], "mutation results")
    probes = cli_checks()
    table_rows = check_report(data)
    require(before == files(), "files changed during execution")
    result = dict(format=1, files=before, audit=checks, cpu_only=True, identical_stdout=True,
                  runs=[entry for _, entry in runs], cli=probes, verification=data,
                  mutations=mutations, report_rows_checked=table_rows)
    receipt = (json.dumps(result, ensure_ascii=True, indent=2, sort_keys=True)+"\n").encode("ascii")
    hashes = dict(before)
    hashes[RECEIPT] = digest(receipt)
    manifest = "".join(hashes[name]+"  "+name+"\n" for name in sorted(hashes)).encode("ascii")
    return receipt, manifest


def main(args):
    usage = "usage: run_r4.py (--write | --check)"
    if args in (["--help"], ["-h"]):
        print(usage)
        return 0
    if args not in (["--write"], ["--check"]):
        print(usage, file=sys.stderr)
        return 2
    try:
        receipt, manifest = run()
        if args == ["--write"]:
            (ROOT/RECEIPT).write_bytes(receipt)
            (ROOT/MANIFEST).write_bytes(manifest)
        require((ROOT/RECEIPT).read_bytes() == receipt, "receipt mismatch")
        require((ROOT/MANIFEST).read_bytes() == manifest, "hash manifest mismatch")
        for line in manifest.decode("ascii").splitlines():
            expected, name = line.split("  ")
            require(digest((ROOT/name).read_bytes()) == expected, name)
        files()
    except (OSError, RuntimeError, ValueError, IndexError, KeyError) as err:
        print("R4 FAIL", err, file=sys.stderr)
        return 1
    print("R4 PASS | 6 isolated runs | 27 table rows | 83/83 exact kills | 6 hashes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
