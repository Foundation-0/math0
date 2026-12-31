"""Attributed fault injection on exact inputs and the two sealed texts."""

import argparse
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("verify", ROOT / "verify_grothendieck_bridge.py")
V = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(V)


def alter(value, path=()):
    if isinstance(value, (int, str)):
        x = Fraction(value)
        changed = x + 1 if x >= 0 else x - 1
        return str(changed) if isinstance(value, str) else int(changed)
    if path:
        i = path[0]
    elif isinstance(value, dict):
        i = min(value)
    else:
        i = len(value) - 1
    result = value.copy()
    result[i] = alter(value[i], path[1:])
    return result


def trials(cert, pages):
    def field(section, key, path=()):
        c = cert.copy()
        c[section] = cert[section].copy()
        c[section][key] = alter(cert[section][key], path)
        return section + "." + key, c, pages

    for section, group in cert.items():
        for key in group:
            yield field(section, key)
    for section, key, path in [
        ("four", "weights", (0,)),
        ("four", "counts", (1,)),
        ("four", "primitive", (0,)),
        ("four", "anchor2", (0, 1)),
        ("four", "eigen", (0,)),
        ("four", "spectrum", (0,)),
        ("albert", "chart1", (10,)),
        ("albert", "dataset", (18,)),
        ("albert", "grid", (9, 7)),
        ("albert", "L", (3, 4)),
        ("albert", "H", (6, 3)),
        ("cone", "rays", (2, 2)),
        ("cone", "normals", (0, 0, 1)),
        ("cone", "flop", (2,)),
        ("cone", "periods", (0,)),
        ("local", "legs3", (2, 2, 0)),
        ("local", "legs5", (3, 0, 1)),
        ("local", "bost", (1, 1)),
        ("local", "extension3", (2, 2)),
        ("integral", "sym3", (3, 1)),
        ("integral", "sym4", (2,)),
        ("integral", "joint8_4", (1, 3)),
        ("integral", "cyc8", (0, 2, 2)),
        ("motives", "adams", (3,)),
    ]:
        yield field(section, key, path)
    for name, page in pages.items():
        for before, after in [(b"75", b"76"), (b"primitive", b"arbitrary"), (b"51", b"52")]:
            V.require(before in page, "text_target")
            labels = {
                "MANUSCRIPT.md": {b"75": "abstract", b"51": "counts"},
                "STUDY_REPORT.md": {b"75": "counts", b"51": "determinants"},
            }
            tag = (
                "text." + name
                if before == b"primitive"
                else "prose." + name + "." + labels[name][before]
            )
            yield tag, cert, {**pages, name: page.replace(before, after, 1)}
    for section in cert:
        x = cert[section].copy()
        x.pop(min(x))
        yield section + ".keys", {**cert, section: x}, pages
    for blob, expected in [
        (b'{"x":1,"x":2}', "duplicate"),
        (b'{"x":0.0}', "number"),
        (b'{"x":NaN}', "number"),
        (b'{"x":true}', "schema"),
    ]:
        yield expected, blob, pages


PRIMARY = "verify_grothendieck_bridge.py"
OTHER = "independent_checks.py"
DATA = "grothendieck_bridge_certificates.json"


def fresh_trials():
    # Exercise the actual derivations, including both arithmetic routes.
    for before, after, tag in [
        ("for f in SECTIONS}", "for f in SECTIONS[:-1]}", "section_counts"),
        ("- sum(seq[j][-k:])", "+ sum(seq[j][-k:])", "fusion"),
        ("(-2 * b) % p", "(-3 * b) % p", "cocycle"),
        ("p ** (a - j - 1)", "p ** (a - j)", "gluing"),
        ("+ 3 * (1 - s) ** 2", "+ 2 * (1 - s) ** 2", "four.tail30"),
        ("(75 - 115) * j", "(75 - 114) * j", "four.margin"),
        ("-512 * h**3", "-521 * h**3", "reconstruction"),
        ("-8192 * h**3", "-8191 * h**3", "reconstruction"),
        ("return 4 * h * h", "return 3 * h * h", "dense reconstruction"),
        (
            "if pair is None:\n        return 0",
            "if pair is None:\n        return 1",
            "rotated recovery",
        ),
        ("computed = recovered(d)", "computed = recovered([5] + d[1:])", "unit normalization"),
        ("range(len(left) * len(right))", "range(len(left) * len(right) // 2)", "facet coverage"),
        ("mask >> 8", "mask >> 9", "facet coverage"),
        ("costs[seed % 3] + side", "costs[seed % 3] + abs(side)", "ray membership"),
        ("minima == expected", "minima == expected[::-1]", "facet membership"),
        (
            'ray_count = len(c["rays"])',
            'ray_count = len(c["rays"]) + 1',
            "prose.MANUSCRIPT.md.lattice",
        ),
    ]:
        yield PRIMARY, before, after, tag
    for before, after, tag in [
        ("- 14 * h *", "- 13 * h *", "Weyl"),
        ("-512 * h**3", "-511 * h**3", "linear determinant"),
        ("-8192 * h**3", "-8190 * h**3", "Gram determinant"),
        ("if pair is None:\n        return 0", "if pair is None:\n        return 1", "recovery"),
        ("(2 * h) ** 2", "(3 * h) ** 2", "Glennie"),
        ("range(1 << len(cols))", "range(1 << (len(cols)-1))", "facets"),
        ("v > 128", "v > 129", "inequalities"),
    ]:
        yield OTHER, before, after, "independent." + tag
    for page in V.TEXT:
        for before, after, label in [
            ("-512", "-521", "determinants"),
            ("630", "640", "margin"),
            (" 51 ", " 53 ", "cone"),
            ("If $h=0$, return zero.", "If $h=0$, continue.", "singular"),
        ]:
            yield page, before, after, "prose." + page + "." + label


def write_trial(row):
    name, before, after, tag = row
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        for file in [PRIMARY, OTHER, DATA, "run_r4.py", Path(__file__).name, *V.TEXT]:
            shutil.copyfile(ROOT / file, base / file)
        path = base / name
        source = path.read_text()
        V.require(source.count(before) == 1, "target " + before)
        path.write_text(source.replace(before, after))
        if name in V.TEXT:
            # Reseal the edited document so digest drift cannot kill this mutant.
            verifier = base / PRIMARY
            seal = hashlib.sha256(path.read_bytes()).hexdigest()
            verifier.write_text(verifier.read_text().replace(V.TEXT[name], seal))
        result = subprocess.run(
            [sys.executable, "-I", "-B", "run_r4.py", "--write", "--jobs", "1"],
            cwd=base,
            capture_output=True,
            text=True,
            timeout=90,
            env=dict(os.environ, MUTATION_CHILD="1"),
        )
        if not result.returncode or "nested mutation" in result.stderr:
            return "survived"
        if "Traceback" in result.stderr:
            return "exception"
        if (
            result.returncode == 1
            and result.stderr.strip() == "FAIL -I -B " + PRIMARY + " FAIL " + tag
            and not result.stdout
            and not (base / "R4_RECEIPT.json").exists()
        ):
            return "killed"
        print(name, before, result.stderr.strip())
        return "misattributed"


def run(jobs):
    # A surviving child must never recursively launch its own fault suite.
    V.require(os.environ.get("MUTATION_CHILD") != "1", "nested mutation")
    cert, pages = V.inputs()
    reference = V.derive()
    V.compare(cert, pages, reference)
    V.second(cert)

    def judge(row):
        tag, c, p = row
        try:
            obj = V.decode(c if isinstance(c, bytes) else json.dumps(c))
            V.compare(obj, p, reference)
        except V.Failure as exc:
            return "killed" if exc.args == (tag,) else "misattributed"
        except Exception:  # noqa: BLE001 -- exceptions are failures, never credited
            return "exception"
        return "survived"

    cases = list(trials(cert, pages))
    V.require(len(cases) == 181, "mutant_count")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        verdicts = list(pool.map(judge, cases))
        edits = list(fresh_trials())
        verdicts.extend(pool.map(write_trial, edits))
        cases.extend((edit[-1],) for edit in edits)
    for case, result in zip(cases, verdicts):
        if result != "killed":
            print(case[0], result)
    print(
        f"mutants={len(cases)} killed={verdicts.count('killed')} survivors={verdicts.count('survived')} "
        f"misattributions={verdicts.count('misattributed')} exception_only={verdicts.count('exception')}"
    )
    V.require(set(verdicts) == {"killed"}, "mutation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    run(parser.parse_args().jobs)
