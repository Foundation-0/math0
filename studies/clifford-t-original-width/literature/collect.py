"""Optional online provenance audit. Write TSV to stdout. Requires Python 3.10+."""
import csv
import hashlib
import os
import re
import sys
import urllib.parse
import subprocess

os.environ["CUDA_VISIBLE_DEVICES"] = ""
TFP = "https://www.tokensforprogress.org"
FEYNMAN = "meamy/feynman/cbf70f6ba1dd743c929f838cf1482f83407ee170"
PYZX = "Quantomatic/pyzx/ded8379b438fb1f8431154cd4f49276bfef2d709"
PROBLEMS = {
    "qcla_adder_10": "euad78pqmp",
    "qcla_com_7": "emtkkuknwm",
    "qcla_mod_7": "2jg7707zmb",
    "csla_mux_3": "faw21mbata",
    "adder_8": "3aq0ssfqdc",
    "gf2^8_mult": "tkfpfz775a",
    "gf2^16_mult": "ksrv4afya2",
    "mod_mult_55": "ge2o5n633f",
    "rc_adder_6": "un4tpun8pw",
    "hwb6": "bmuc636n5m",
    "ham15-low": "xyxvz80x4m",
    "ham15-med": "ni9zkuxrln",
    "ham15-high": "y0b6sfuh70",
}


def read(url):
    return subprocess.check_output(["curl", "-fsSL", "--max-time", "40", "--retry", "2", url])


def github(repo, relative_path):
    return read("https://raw.githubusercontent.com/" + repo + "/" +
                urllib.parse.quote(relative_path))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def expand(qc):
    """Map just this subset of Feynman QC to literal OpenQASM 2.0 instructions."""
    output = ["OPENQASM 2.0;", 'include "qelib1.inc";']
    t_count = 0
    for line in qc.decode().splitlines():
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        op, *names = fields
        if op == ".v":
            wires = names
            output.append(f"qreg qubits[{len(wires)}];")
        elif op not in [".i", ".c", ".o", "BEGIN", "END"]:
            args = [f"qubits[{wires.index(name)}]" for name in names]
            operands = ",".join(args)
            if op in ("Z", "Zd") and len(args) == 3:
                output.extend([f"h {args[2]};", f"ccx {operands};", f"h {args[2]};"])
                t_count += 7
            else:
                gate = {("H", 1): "h", ("X", 1): "x", ("tof", 2): "cx"}[op, len(args)]
                output.append(f"{gate} {operands};")
    return len(wires), t_count, output


def audit(name, uid):
    url = f"{TFP}/problems/prb_{uid}"
    page = read(url).decode()
    path = re.search(r'href="(/api/problem-revisions/prv_\w+/reference/reference_circuit)"', page)
    if not path:
        raise RuntimeError(f"{name} reference link missing")
    scores = re.findall(r'href="(/verifications/vrn_\w+)"[^>]*>verified</a> · (\d+) T gates', page)
    best, verification = min((int(t), proof) for proof, t in scores)
    remote = read(TFP + path[1])
    qc = github(FEYNMAN, f"benchmarks/qc/{name}.qc")
    qasm = github(FEYNMAN, f"benchmarks/qasm/{name}.qasm")
    width, cost, lines = expand(qc)
    if remote != qasm or qasm.decode().splitlines() != lines:
        raise ValueError(f"{name} benchmark mismatch")
    stem = name + ("_original" if name == "csla_mux_3" else "")
    pyzx = github(PYZX, f"circuits/optimized/{stem}_pyzx.qc")
    p_count = len(re.findall(rb"^T\*?\s+\S+\s*$", pyzx, re.M))
    if len(pyzx.splitlines()[0].split()) != width + 1:
        raise ValueError(f"{name} PyZX width mismatch")
    return [name, width, cost, p_count, best, url, TFP + verification,
            TFP + path[1], digest(qc), digest(qasm), digest(pyzx)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["name", "width", "expanded_T", "PyZX_file_T", "TfP_T", "problem",
                     "verification", "reference", "QC_sha256", "QASM_sha256", "PyZX_sha256"])
    for key, problem in PROBLEMS.items():
        writer.writerow(audit(key, problem))
        sys.stdout.flush()
