#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed coverage and axiom gate for SumOrGap.lean, UlasStern18.lean,
VerifyAxioms.lean, and axioms_manifest.txt.

Checks:
1. Extracts every theorem/lemma declaration (public and private, namespace-aware)
   from SumOrGap.lean and UlasStern18.lean.
2. Enforces 0 private theorems, 0 imports in the two target modules (Pure-Init),
   and 0 banned tokens (sorry, admit, native_decide, axiom declarations).
3. Verifies 1-to-1 exact coverage in VerifyAxioms.lean (#print axioms <thm>).
4. Verifies 1-to-1 exact coverage in axioms_manifest.txt and enforces every theorem's
   axiom set is a subset of {propext, Quot.sound} (0 Classical.choice,
   0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler, 0 custom axioms).
5. Runs 4 adversarial R5 negative controls confirming the gate fails closed.
6. Optional `--live-lean` runs isolated `lake build`, live `VerifyAxioms.lean`
   byte-exact comparison with `axioms_manifest.txt`, and `leanchecker --fresh` (RC=0).
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
BANNED_COMMENT_FREE_PATTERNS = (
    ("import_stmt", re.compile(r"^\s*import\s+", re.M)),
    ("axiom_decl", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.M)),
    ("sorry_token", re.compile(r"\bsorry\b")),
    ("admit_token", re.compile(r"\badmit\b")),
    ("native_decide_token", re.compile(r"\bnative_decide\b")),
)


def _fail(msg: str) -> None:
    raise RuntimeError(msg)


def _strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def extract_theorems(src: str) -> tuple[list[str], list[str]]:
    clean = _strip_lean_comments(src)
    ns_stack: list[str] = []
    public_thms: list[str] = []
    private_thms: list[str] = []
    for line in clean.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)", line)
        if m_end:
            if ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
            continue
        m_priv = re.match(r"^\s*private\s+(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", line)
        if m_priv:
            prefix = ".".join(ns_stack)
            full = f"{prefix}.{m_priv.group(1)}" if prefix else m_priv.group(1)
            private_thms.append(full)
            continue
        m_pub = re.match(r"^\s*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", line)
        if m_pub:
            prefix = ".".join(ns_stack)
            full = f"{prefix}.{m_pub.group(1)}" if prefix else m_pub.group(1)
            public_thms.append(full)
    return public_thms, private_thms


def check_pure_init_source(mod_name: str, src: str) -> None:
    clean = _strip_lean_comments(src)
    for label, pat in BANNED_COMMENT_FREE_PATTERNS:
        m = pat.search(clean)
        if m is not None:
            _fail(f"{mod_name}: banned Pure-Init construct '{label}' matched: {m.group(0)!r}")


def parse_verify_axioms_file(src: str) -> list[str]:
    clean = _strip_lean_comments(src)
    printed: list[str] = []
    for line in clean.splitlines():
        m = re.match(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", line)
        if m:
            printed.append(m.group(1))
    return printed


def parse_axioms_log(log_text: str) -> dict[str, list[str]]:
    result: dict[str, list[str]] = {}
    for raw_line in log_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_empty = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_empty:
            name = m_empty.group(1)
            if name in result:
                _fail(f"Duplicate theorem in axioms_manifest.txt: {name}")
            result[name] = []
            continue
        m_deps = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if m_deps:
            name = m_deps.group(1)
            if name in result:
                _fail(f"Duplicate theorem in axioms_manifest.txt: {name}")
            axs = sorted(a.strip() for a in m_deps.group(2).split(",") if a.strip())
            result[name] = axs
            continue
        _fail(f"Unexpected non-axiom line in axioms_manifest.txt: {line!r}")
    return result


def validate_all(
    sum_src: str,
    ulas_src: str,
    verify_src: str,
    axioms_log_text: str,
) -> dict[str, object]:
    check_pure_init_source("SumOrGap.lean", sum_src)
    check_pure_init_source("UlasStern18.lean", ulas_src)

    sum_pub, sum_priv = extract_theorems(sum_src)
    ulas_pub, ulas_priv = extract_theorems(ulas_src)
    if sum_priv or ulas_priv:
        _fail(f"Found unaudited private theorems: SumOrGap={sum_priv}, UlasStern18={ulas_priv}")

    expected = sum_pub + ulas_pub
    if len(expected) != len(set(expected)):
        _fail("Duplicate public theorem name detected across modules")

    printed = parse_verify_axioms_file(verify_src)
    if len(printed) != len(set(printed)):
        _fail("Duplicate #print axioms entry in VerifyAxioms.lean")

    expected_set = set(expected)
    printed_set = set(printed)
    missing_in_verify = sorted(expected_set - printed_set)
    extra_in_verify = sorted(printed_set - expected_set)
    if missing_in_verify or extra_in_verify:
        _fail(
            f"VerifyAxioms.lean coverage mismatch: "
            f"missing={missing_in_verify[:5]} ({len(missing_in_verify)}), "
            f"extra={extra_in_verify[:5]} ({len(extra_in_verify)})"
        )

    parsed_log = parse_axioms_log(axioms_log_text)
    log_set = set(parsed_log.keys())
    missing_in_log = sorted(expected_set - log_set)
    extra_in_log = sorted(log_set - expected_set)
    if missing_in_log or extra_in_log:
        _fail(
            f"axioms_manifest.txt coverage mismatch: "
            f"missing={missing_in_log[:5]} ({len(missing_in_log)}), "
            f"extra={extra_in_log[:5]} ({len(extra_in_log)})"
        )

    breakdown: dict[str, dict[str, int]] = {
        "SumOrGap": {"[]": 0, "[propext]": 0, "[Quot.sound, propext]": 0},
        "UlasStern18": {"[]": 0, "[propext]": 0, "[Quot.sound, propext]": 0},
    }
    for name, axs in parsed_log.items():
        disallowed = [a for a in axs if a not in ALLOWED_AXIOMS]
        if disallowed:
            _fail(f"Disallowed axiom(s) on {name}: {disallowed}")
        mod = name.split(".", 1)[0]
        if mod not in breakdown:
            _fail(f"Unexpected module prefix in axioms_manifest.txt: {mod}")
        key = "[]" if not axs else "[" + ", ".join(axs) + "]"
        if key not in breakdown[mod]:
            breakdown[mod][key] = 0
        breakdown[mod][key] += 1

    return {
        "sum_or_gap_theorems": len(sum_pub),
        "ulas_stern18_theorems": len(ulas_pub),
        "total_theorems": len(expected),
        "verify_axioms_covered": len(printed),
        "axioms_log_covered": len(parsed_log),
        "disallowed_axiom_hits": 0,
        "breakdown": breakdown,
    }


def _replace_once(text: str, old: str, new: str) -> str:
    if old not in text:
        _fail(f"R5 fixture pattern not found: {old!r}")
    return text.replace(old, new, 1)


def run_r5_controls(
    sum_src: str,
    ulas_src: str,
    verify_src: str,
    axioms_log_text: str,
) -> dict[str, bool]:
    controls: dict[str, tuple[str, str, str, str]] = {
        "R5_1_drop_one_verify_entry": (
            sum_src,
            ulas_src,
            "\n".join(verify_src.splitlines()[:-2]) + "\n",
            axioms_log_text,
        ),
        "R5_2_inject_classical_choice": (
            sum_src,
            ulas_src,
            verify_src,
            _replace_once(
                axioms_log_text,
                "'SumOrGap.find_q1_q157_equal_certified' depends on axioms: [propext, Quot.sound]",
                "'SumOrGap.find_q1_q157_equal_certified' depends on axioms: [propext, Classical.choice, Quot.sound]",
            ),
        ),
        "R5_3_inject_sorry_ax": (
            sum_src,
            ulas_src,
            verify_src,
            _replace_once(
                axioms_log_text,
                "'UlasStern18.ulas_k18_nonmonotone_all_ge_4' depends on axioms: [propext, Quot.sound]",
                "'UlasStern18.ulas_k18_nonmonotone_all_ge_4' depends on axioms: [propext, sorryAx, Quot.sound]",
            ),
        ),
        "R5_4_inject_of_reduce_bool": (
            sum_src,
            ulas_src,
            verify_src,
            _replace_once(
                axioms_log_text,
                "'SumOrGap.watsonBB_partition24' depends on axioms: [propext]",
                "'SumOrGap.watsonBB_partition24' depends on axioms: [propext, Lean.ofReduceBool]",
            ),
        ),
    }

    caught: dict[str, bool] = {}
    for cid, args in controls.items():
        did_fail = False
        try:
            validate_all(*args)
        except RuntimeError:
            did_fail = True
        if not did_fail:
            _fail(f"Adversarial control {cid} was NOT caught!")
        caught[cid] = True
    return caught


def _find_leanchecker() -> str:
    candidates = [
        shutil.which("leanchecker"),
        str(pathlib.Path.home() / ".elan" / "bin" / "leanchecker"),
        str(pathlib.Path.home() / ".local" / "bin" / "leanchecker"),
    ]
    for cand in candidates:
        if cand and pathlib.Path(cand).is_file() and os.access(cand, os.X_OK):
            return cand
    _fail("leanchecker binary not found")
    return ""


def run_live_lean(root: pathlib.Path, axioms_log_text: str) -> dict[str, object]:
    leanchecker = _find_leanchecker()
    env = dict(os.environ)
    elan_bin = pathlib.Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    env["OMP_NUM_THREADS"] = "1"
    env["LEAN_NUM_THREADS"] = "1"

    req = (
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "SumOrGap.lean",
        "UlasStern18.lean",
        "VerifyAxioms.lean",
    )
    with tempfile.TemporaryDirectory(prefix="sumorgap_live_") as td:
        work = pathlib.Path(td)
        for rel in req:
            shutil.copy2(root / rel, work / rel)
        build = subprocess.run(
            ["lake", "build"],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if build.returncode != 0:
            _fail(f"lake build failed: {build.stderr or build.stdout}")
        if "warning:" in (build.stdout + "\n" + build.stderr).lower():
            _fail(f"lake build emitted warnings:\n{build.stdout}\n{build.stderr}")

        ax = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if ax.returncode != 0 or ax.stderr.strip():
            _fail(f"VerifyAxioms.lean failed: {ax.stderr or ax.stdout}")
        if ax.stdout != axioms_log_text:
            _fail("Live VerifyAxioms output differs from axioms_manifest.txt")

        mods = ("SumOrGap", "UlasStern18", "VerifyAxioms")
        for mod in mods:
            chk = subprocess.run(
                ["lake", "env", leanchecker, "--fresh", mod],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if chk.returncode != 0:
                _fail(f"leanchecker --fresh {mod} failed: {chk.stderr or chk.stdout}")

    return {
        "lake_build_rc": 0,
        "lake_build_warnings": 0,
        "live_axioms_log_exact_match": True,
        "leanchecker_fresh_rc": 0,
        "modules_checked": list(mods),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Fail-closed coverage and axiom gate")
    ap.add_argument("--live-lean", action="store_true", help="Run isolated lake build, VerifyAxioms, and leanchecker --fresh")
    args = ap.parse_args(argv)

    root = pathlib.Path(__file__).resolve().parent
    sum_src = (root / "SumOrGap.lean").read_text(encoding="utf-8")
    ulas_src = (root / "UlasStern18.lean").read_text(encoding="utf-8")
    verify_src = (root / "VerifyAxioms.lean").read_text(encoding="utf-8")
    axioms_log_text = (root / "axioms_manifest.txt").read_text(encoding="utf-8")

    summary = validate_all(sum_src, ulas_src, verify_src, axioms_log_text)
    r5 = run_r5_controls(sum_src, ulas_src, verify_src, axioms_log_text)

    out: dict[str, object] = {
        "gate": "verify_lean_axioms_coverage",
        "status": "PASS",
        "summary": summary,
        "r5_controls_caught": r5,
        "r5_caught_count": sum(1 for v in r5.values() if v),
        "r5_total_count": len(r5),
    }
    if args.live_lean:
        out["live_lean"] = run_live_lean(root, axioms_log_text)
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
