#!/usr/bin/env bash
# Rebuild the reports in a writable release tree. Fail closed on any discrepancy.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
/usr/bin/python3 -I -B -W error - <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

modes = {"IB": "-I -B", "IOB": "-I -O -B", "IBWerror": "-I -B -W error"}
scripts = {"verify_hypergraph_flags.py": "verification_report.json",
           "mutate_hypergraph_flags.py": "mutation_report.json",
           "independent_recheck.py": "independent_recheck_report.json"}
runs = {}
with TemporaryDirectory(dir=".") as tmp:
    jobs = {}
    for script in scripts:
        children = jobs[script] = {}
        for tag, flags in modes.items():
            with open(Path(tmp, script + tag + ".out"), "wb") as out, open(Path(tmp, script + tag + ".err"), "wb") as err:
                children[tag] = subprocess.Popen([sys.executable, *flags.split(), script],
                                                 stdout=out, stderr=err)
    for script, report in scripts.items():
        entry = runs[script] = {}
        children = jobs[script]
        failed = []
        for tag, child in children.items():
            rc = child.wait()
            data = Path(tmp, script + tag + ".out").read_bytes()
            errors = Path(tmp, script + tag + ".err").read_bytes()
            entry[tag] = dict(exit=rc, flags=modes[tag], stderr_bytes=len(errors),
                              stdout_bytes=len(data), stdout_sha256=hashlib.sha256(data).hexdigest())
            if rc or errors or not data:
                failed.append(tag)
                sys.stderr.buffer.write(errors)
        entry["byte_identical_stdout"] = len({entry[t]["stdout_sha256"] for t in modes}) == 1
        if failed or not entry["byte_identical_stdout"]:
            raise SystemExit("R4 failure for " + script + " " + str(failed))
        Path(tmp, script + "IB.out").replace(Path(tmp, report))
    result = dict(environment=dict(python=sys.version.split()[0], CUDA_VISIBLE_DEVICES="",
                                   PYTHONDONTWRITEBYTECODE="1", LC_ALL="C"), runs=runs, R4_pass=True)
    Path(tmp, "R4.json").write_text(json.dumps(result, indent=1, sort_keys=True)+"\n")
    for report in [*scripts.values(), "R4.json"]:
        Path(tmp, report).replace(report)
print("R4_pass", True)
PY
sha256sum README.md REPORT.md REPRODUCE.md PRIOR_ART.md \
  verify_hypergraph_flags.py mutate_hypergraph_flags.py generate_hypergraph_flags.py \
  independent_recheck.py independent_audit_hypergraph_flags.py \
  adversarial_probe_hypergraph_flags.py run_r4.sh \
  verification_report.json mutation_report.json \
  independent_recheck_report.json R4.json certificates/*.json > SHA256SUMS
sha256sum -c SHA256SUMS > /dev/null
echo "SHA256SUMS OK"
