"""Replay the reviewed statement crosswalk. Only --audit reads remote sources."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from shutil import which
import subprocess
import tarfile
from urllib.request import Request, urlopen

DATA = Path(__file__).resolve().parent / "data"
SOURCE = "2e8a9f6a9c2e280b448530402d148d9451bfcdba"
RELEASE = "0a7d702ba75db81ba09de7600adeefcd637588c1"
PACKAGING = "2c4c41bc28c6b9ea621a8ca587988cfff55c269c"
ARCHIVE = "8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796"
PAPER = "preprints/The-abc-conjecture-December-11-2026/build/main.tex"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
LOCK = "7b769e4f086aeac4563434caee2f374160145826bb81fef3d648c83fa0757b8c"
LABELS = ("UNMATCHED_OPEN", "STRONGER", "EQUIVALENT_UP_TO_PARAM",
          "WEAKER_TOWER_HEIGHT", "MISNOMER_DETECTED")


def require(condition, context):
    if not condition:
        raise ValueError(f"statement audit failed at {context}")


def table(name):
    with (DATA / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


def anchors(record):
    return [s.split(":", 1) for s in record["evidence"].split("~")]


def classify(row, targets):
    """Recognise only the reviewed projections. A related subject is insufficient."""
    facts = {phrase for _, phrase in anchors(row)}
    nearby = set()
    for link in row["comparator"].split():
        if link == "-":
            continue
        name, lines = link.split(":")
        target = targets[name]
        declarations = {i for i, s in anchors(target) if s.startswith("theorem ")}
        selected = set(lines.split(","))
        require(selected <= declarations, link)
        nearby.update(s for i, s in anchors(target) if i in selected or i not in declarations)
    if "Differentiable ℂ f" in facts:
        require({"W = ⊥ ∨ W = ⊤", "ρ g ≠ 1"} <= facts and
                {"theorem exists_artinLFunction", "RegularOffCriticalLine",
                 "AnalyticAt ℂ L s ∧ L s ≠ 0", "∀ S, ∃ L"} <= nearby, "pole projection")
        return 1
    if "(s - 1) * NumberField.dedekindZeta" in facts:
        require("0 < s.re → Z s = 0 → s.re = 1 / 2" in facts and
                {"theorem extended_riemann_hypothesis",
                 "0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2"} <= nearby, "strip")
        return 2
    if "tower 3 (12 * n + 90)" in facts:
        require({"NaturalInequalityAt", "1 / (n + 1)", "2 ^ tower h x"} <= facts and
                {"δ / (1 + 2 * δ)", "2 ^ ⌈64000 / η⌉₊", "2 ^ ((wittLength η) ^ 50)",
                 "2 ^ ((digitCount η) ^ 3)", "3 ^ heightThreshold (eta δ)", "(cutoff δ : ℝ) *",
                 "theorem explicit_abc_bound", "theorem optimal_multiplier",
                 "theorem primrec_maximizers", "theorem primrec_optimum"} <= nearby,
                "multiplier")
        return 3
    if "InjectiveFrom 421" in facts:
        require({"Odd n", "^[6] z ≤ n", "ℚ × ℚ", "p.1 ^ n + 3 * p.2 ^ n"} <= facts
                and "PairingUnique" not in row["definition"], "rational injection")
        return 4
    return 0


def codes():
    targets = {Path(r["path"]).stem: r for r in table("taxonomy.tsv")
               if r["path"].endswith(".lean")}
    return [classify(r, targets) for r in table("ledger.tsv")]


def verify():
    rows, taxonomy = table("ledger.tsv"), table("taxonomy.tsv")
    names = [r["source"] for r in rows]
    require(len(rows) == 41 and names == sorted(set(names)), "inventory")
    require(sum(int(r["lines"]) for r in rows) == 7424, "line count")
    for row, code in zip(rows, codes(), strict=True):
        require(row["relation"] == LABELS[code] and row["reading"], row["source"])
        require(0 < int(row["statement"]) < int(row["sorry"]) <= int(row["lines"]),
                row["source"])
    pairing, = [r for r in rows if r["source"] == "FueterPolyaConjecture.lean"]
    require({"PairingUnique", "RatInjective"} <= {s for _, s in anchors(pairing)},
            "pairing and rational injection")
    challenges = [r for r in taxonomy if r["path"].endswith(".lean")]
    families = Counter(r["family"] for r in challenges)
    require(families == {"382": 17, "383": 8, "384": 2}, "families")
    evidence = {r["path"]: dict(anchors(r)) for r in taxonomy}
    require({"125", "126", "129", "132", "134", "135", "136"} <= evidence[PAPER].keys(),
            "paper threshold and multiplier")
    require("Lean and Comparator were not run" in evidence["pull/8"]["9"], "packaging")
    digest = sha256((DATA / "ledger.tsv").read_bytes() +
                    (DATA / "taxonomy.tsv").read_bytes()).hexdigest()
    require(digest == LOCK, "reviewed data digest")
    return {
        "sha256": digest, "source": SOURCE, "release": RELEASE, "files": len(rows),
        "lines": sum(int(r["lines"]) for r in rows),
        "sorry_slots": sum(bool(r["sorry"]) for r in rows),
        "archive_mathlib_pin": None, "release_mathlib_pin": MATHLIB,
        "release_toolchain": TOOLCHAIN, "packaging_run": False,
        "challenge_files": dict(families),
        "challenge_templates": sum(s.startswith("theorem ") for r in challenges
                                   for _, s in anchors(r)),
        "relations": dict(Counter(r["relation"] for r in rows)),
        "with_comparator": sum(r["comparator"] != "-" for r in rows),
    }


def fetch(url):
    query = Request(url, headers={"User-Agent": "math0-statement-audit/1.0"})
    with urlopen(query, timeout=30) as response:
        data = response.read(1_000_001)
    require(len(data) <= 1_000_000, "response size")
    return data


def check_bytes(record, data):
    require(sha256(data).hexdigest() == record["sha256"], record["sha256"])
    lines = data.decode("utf-8").splitlines()
    require(len(lines) == int(record["lines"]), record["sha256"])
    for line, phrase in anchors(record):
        require(0 < int(line) <= len(lines) and phrase in lines[int(line)-1], phrase)
    return lines


def audit_source(rows):
    """Check archive bytes against the pinned PR tree without checking it out."""
    raw = fetch("https://alpo.ge/statements_only.tar.gz")
    require(sha256(raw).hexdigest() == ARCHIVE, "archive hash")
    prefix = "statements_only/"
    expected = sorted(prefix + row["source"] for row in rows)
    git = ["git", "-C", str(DATA)]
    local = which("git") and subprocess.run(
        git + ["cat-file", "-e", SOURCE], stderr=subprocess.DEVNULL
    ).returncode == 0
    if local:
        names = subprocess.check_output(
            git + ["ls-tree", "-r", "--full-tree", "--name-only", SOURCE, "--", prefix]
        ).decode().splitlines()
    else:
        api = "https://api.github.com/repos/Foundation-0/math0/contents/"
        entries = json.loads(fetch(f"{api}statements_only?ref={SOURCE}"))
        names = sorted(e["path"] for e in entries)
    require(names == expected, "source tree")
    with tarfile.open(fileobj=BytesIO(raw), mode="r:gz") as archive:
        require(sorted(m.name for m in archive if not m.isdir()) == expected, "archive tree")
        for row, path in zip(rows, names, strict=True):
            data = archive.extractfile(path).read()
            peer = (subprocess.check_output(git + ["show", f"{SOURCE}:{path}"])
                    if local else
                    fetch(f"https://raw.githubusercontent.com/Foundation-0/math0/{SOURCE}/{path}"))
            require(data == peer, path)
            lines = check_bytes(row, data)
            text = "\n".join(lines)
            require(text.count("sorry") == 1 and not re.search(r"\baxiom\b", text), path)
            require(lines[int(row["sorry"])-1] == "theorem statement : Statement := sorry", path)
            require(f"namespace {Path(path).stem}" in lines, path)
            match, = re.finditer(r"^def Statement : Prop :=(.*?)\n\n", text, re.M | re.S)
            require(text.count("\n", 0, match.start()) + 1 == int(row["statement"]), path)
            require(" ".join(match[1].split()) == row["definition"], path)
            require("import Mathlib" in lines or
                    any(s.startswith("public import Mathlib.") for s in lines), path)


def audit_release(taxonomy):
    """Rebuild the challenge inventory from the three published scope notes."""
    targets, documented = {}, {}
    for row in taxonomy:
        path = row["path"]
        if path == "pull/8":
            pr = json.loads(fetch("https://api.github.com/repos/openai/math/pulls/8"))
            require(pr["head"]["sha"] == PACKAGING, path)
            data = pr["body"].encode()
        else:
            data = fetch(f"https://raw.githubusercontent.com/openai/math/{RELEASE}/{path}")
        lines = check_bytes(row, data)
        if path.startswith("lean/docs/"):
            links = re.findall(r"ComparatorChallenges/(\w+\.lean)#", data.decode())
            documented.update({f"lean/ComparatorChallenges/{f}": Path(path).stem for f in links})
        elif path.endswith(".lean"):
            targets[path] = row["family"]
            theorem_lines = [str(i) for i, s in enumerate(lines, 1) if s.startswith("theorem ")]
            require(theorem_lines == [i for i, s in anchors(row) if s.startswith("theorem ")], path)
            require(lines.count("  sorry") == len(theorem_lines), path)
        elif path == "lean/lake-manifest.json":
            lib, = [p for p in json.loads(data)["packages"] if p["name"] == "mathlib"]
            require(lib["rev"] == MATHLIB, path)
        elif path == "lean/lean-toolchain":
            require(lines == [TOOLCHAIN], path)
    require(targets == documented, "challenge coverage")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="compare with upstream files")
    args = parser.parse_args()
    result = verify()
    if args.audit:
        audit_source(table("ledger.tsv"))
        audit_release(table("taxonomy.tsv"))
    print(json.dumps(result, sort_keys=True))
