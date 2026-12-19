#!/usr/bin/env python3
"""
Standalone Fail-Closed Verifier for Ultrametric, 2-Adic, and Tensor-Rank Pure-Z/Q
Exact Witnesses and the 12-Theorem Pure-Init Lean 4.36.0 Companion (`UltrametricExactCompanion.lean`).

Standard library only. Zero float literals, zero bare asserts, ancestor-to-leaf
O_NOFOLLOW | O_DIRECTORY | O_NONBLOCK regular-file I/O, strict JSON checks, and
optional isolated live Lean 4.36.0 kernel + `lake build` verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any

_UT_HERE = Path(__file__).resolve().parent
if str(_UT_HERE) not in sys.path:
    sys.path.insert(0, str(_UT_HERE))

from safe_io import (  # noqa: E402
    ExactMathError,
    parse_strict_json_nofollow,
    read_regular_utf8_nofollow,
    require_ok,
    write_lf_text,
)
from small_index_mirage_detector import run_mirage_benchmark_suite  # noqa: E402
from ultrametric_tensor_oracles import run_all_exact_oracles  # noqa: E402

UT_SCHEMA_VERSION = "math0.ultrametric_tensor_rank_witnesses.v1"
UT_CERT_NAME = "ultrametric_tensor_certificate.json"
UT_LEAN_FILE_NAME = "UltrametricExactCompanion.lean"
UT_LEAN_MODULE = "UltrametricExactCompanion"
UT_EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
UT_EXPECTED_THEOREM_COUNT = 12
UT_ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
UT_MAX_FILE_BYTES = 4 * 1024 * 1024

UT_EXPECTED_AXIOM_MAP: dict[str, list[str]] = {
    "UltrametricExactCompanion.revBin_succ": ["propext"],
    "UltrametricExactCompanion.revBin_lt": ["propext"],
    "UltrametricExactCompanion.monna_involution_universal": ["propext", "Quot.sound"],
    "UltrametricExactCompanion.monna_ball_contiguity_universal": ["propext", "Quot.sound"],
    "UltrametricExactCompanion.tree_schur_elim_and_pivot_pos": ["propext", "Quot.sound"],
    "UltrametricExactCompanion.gaogu_k2_2adic_impossibility": ["propext", "Quot.sound"],
    "UltrametricExactCompanion.oam_rank_floor_81_and_256_witnesses": [],
    "UltrametricExactCompanion.oam_rank_floor_dominates_quadratic": ["propext"],
    "UltrametricExactCompanion.oam_rectangular_core_nonneg": ["propext", "Quot.sound"],
    "UltrametricExactCompanion.cat0_tripod_vs_cat1_s3_wall": ["propext", "Quot.sound"],
    "UltrametricExactCompanion.samawal_geom_series_exact": ["propext", "Quot.sound"],
    "UltrametricExactCompanion.nafis_positive_schur": ["propext"],
}

_UT_FORBIDDEN_LEAN_RE = re.compile(
    r'["«»]'
    r"|(?<![A-Za-z0-9_])(?:sorry|admit|sorryAx|mkSorry|unsafe|partial|opaque|noncomputable|native_decide|bv_decide|bv_check"
    r"|Classical|ofReduceBool|ofReduceNat|trustCompiler|implemented_by|extern|csimp|export|initialize|builtin_initialize"
    r"|macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|notation|prefix|infix|infixl|infixr|postfix"
    r"|set_option|dbg_trace|dbg_sleep|dbg_stack_trace|panic|unreachable|run_cmd|run_meta|run_elab|run_tac|by_elab|skipKernelTC)(?![A-Za-z0-9_])"
    r"|\bdebug\s*\.\s*skipKernelTC\b"
    r"|(?<![A-Za-z0-9_.])axiom(?![A-Za-z0-9_])"
    r"|(?<![A-Za-z0-9_])import(?![A-Za-z0-9_])"
    r"|#\s*(?:eval|reduce|exit|check_failure|check|synth|guard_msgs|guard_expr|guard)(?![A-Za-z0-9_])"
    r"|(?<!\w)\+\s*native(?![A-Za-z0-9_])"
    r"|(?<![A-Za-z0-9_])native\s*:="
)
_UT_PUB_THM_RE = re.compile(r"(?:^|\n)[ \t]*(?:@\[[^\]]*\][ \t\n]*)*(?:private[ \t]+)?theorem[ \t]+([A-Za-z0-9_.']+)")
_UT_PUBLIC_ONLY_THM_RE = re.compile(r"(?:^|\n)[ \t]*(?:@\[[^\]]*\][ \t\n]*)*theorem[ \t]+([A-Za-z0-9_.']+)")
_UT_PRINT_AXIOMS_RE = re.compile(r"(?:^|\n)[ \t]*#print[ \t]+axioms[ \t]+UltrametricExactCompanion\.([A-Za-z0-9_.']+)")
_UT_RAW_PRINT_RE = re.compile(r"(?:^|\n)[ \t]*#[ \t]*print\b")
_UT_TOML_FORBIDDEN_RE = re.compile(
    r"(?:^|\n)[ \t]*(?:\[\[?\s*(?:require|extern_lib|lean_exe|target)\s*\]?\]"
    r"|(?:require|precompileModules|moreLeanArgs|moreLeancArgs|moreLinkArgs|moreServerArgs|moreGlobalServerArgs|extraDepTargets|needs)\s*=)"
)


def ut_base_dir() -> Path:
    here = Path(__file__).parent
    return here if here.is_absolute() else (Path(os.getcwd()) / here)


def ut_strict_json_equal(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(ut_strict_json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(ut_strict_json_equal(x, y) for x, y in zip(a, b))
    return a == b


def ut_strip_lean_comments(src: str) -> str:
    """Strip `--` and nested `/- -/` comments while preserving string/guillemet literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        out.append(ch)
        i += 1
    require_ok(depth == 0, "UNTERMINATED_BLOCK_COMMENT", "unterminated Lean block comment")
    return "".join(out)


def ut_parse_axiom_lines(lines: list[str], expected_map: dict[str, list[str]]) -> dict[str, list[str]]:
    non_empty = [ln.strip() for ln in lines if ln.strip()]
    require_ok(
        len(non_empty) == len(expected_map),
        "AXIOM_LINE_COUNT",
        f"expected {len(expected_map)} axiom lines, got {len(non_empty)}",
    )
    observed: dict[str, list[str]] = {}
    for ln in non_empty:
        require_ok(ln.startswith("'"), "AXIOM_THM_PREFIX", f"missing leading quote in {ln!r}")
        end_q = ln.find("' ", 1)
        require_ok(end_q > 1, "AXIOM_THM_PREFIX", f"invalid theorem quote in {ln!r}")
        thm_name = ln[1:end_q]
        rest = ln[end_q + 2 :]
        if rest == "does not depend on any axioms":
            observed[thm_name] = []
            continue
        require_ok(rest.startswith("depends on axioms:"), "AXIOM_LINE_FORMAT", f"unrecognized axiom line: {ln!r}")
        rhs = rest.split("depends on axioms:", 1)[1].strip()
        require_ok(rhs.startswith("[") and rhs.endswith("]"), "AXIOM_BRACKETS", f"bad brackets in {ln!r}")
        deps = [part.strip() for part in rhs[1:-1].split(",") if part.strip()]
        for dep in deps:
            require_ok(dep in UT_ALLOWED_AXIOMS, "FORBIDDEN_AXIOM", f"disallowed axiom {dep!r} in {thm_name}")
        observed[thm_name] = deps
    require_ok(observed == expected_map, "AXIOM_SPLIT_MISMATCH", f"observed={observed} vs expected={expected_map}")
    return observed


def ut_run_live_lean(staged_files: dict[str, bytes]) -> dict[str, Any]:
    lean_bin = shutil.which("lean")
    lake_bin = shutil.which("lake")
    home = os.path.expanduser("~")
    env = {
        "PATH": f"{home}/.local/bin:{home}/.elan/bin:{os.environ.get('PATH', '/usr/bin:/bin')}",
        "HOME": home,
        "CUDA_VISIBLE_DEVICES": "",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    lean_cmd = lean_bin or "lean"
    lake_cmd = lake_bin or "lake"
    with tempfile.TemporaryDirectory(prefix="ut_live_lean_") as td:
        tmp_path = Path(td)
        os.chmod(tmp_path, 0o755)
        for fname, raw_bytes in staged_files.items():
            dst_fd = os.open(str(tmp_path / fname), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
            try:
                view = memoryview(raw_bytes)
                written = 0
                while written < len(raw_bytes):
                    written += os.write(dst_fd, view[written:])
            finally:
                os.close(dst_fd)
        ver = subprocess.run([lean_cmd, "--version"], cwd=td, env=env, capture_output=True, text=True, timeout=60, check=False)
        build = subprocess.run([lake_cmd, "build"], cwd=td, env=env, capture_output=True, text=True, timeout=180, check=False)
        audit = subprocess.run([lean_cmd, UT_LEAN_FILE_NAME], cwd=td, env=env, capture_output=True, text=True, timeout=180, check=False)
    return {
        "version_rc": ver.returncode,
        "version_output": ver.stdout + ver.stderr,
        "build_rc": build.returncode,
        "build_output": build.stdout + build.stderr,
        "axiom_rc": audit.returncode,
        "axiom_stderr": audit.stderr,
        "axiom_stdout": audit.stdout,
    }


def ut_audit_lean_package(base: Path, *, run_live_lean: bool = False, live_runner: Any = None) -> dict[str, Any]:
    tc_text, tc_sha = read_regular_utf8_nofollow(base / "lean-toolchain", max_bytes=UT_MAX_FILE_BYTES)
    tc_stripped = tc_text.strip()
    require_ok(tc_stripped == UT_EXPECTED_TOOLCHAIN, "BAD_TOOLCHAIN", f"expected {UT_EXPECTED_TOOLCHAIN}, got {tc_stripped!r}")

    lf_text, lf_sha = read_regular_utf8_nofollow(base / "lakefile.toml", max_bytes=UT_MAX_FILE_BYTES)
    require_ok(_UT_TOML_FORBIDDEN_RE.search(lf_text) is None, "LAKEFILE_FORBIDDEN", "external dependency forbidden in lakefile.toml")

    mf_text, mf_sha = read_regular_utf8_nofollow(base / "lake-manifest.json", max_bytes=UT_MAX_FILE_BYTES)
    mf_data = parse_strict_json_nofollow(base / "lake-manifest.json", allow_float=False)
    require_ok(mf_data.get("packages") == [], "NONEMPTY_PACKAGES", "lake-manifest packages must be empty")

    lean_files = [p for p in sorted(base.rglob("*.lean")) if ".lake" not in p.parts]
    require_ok(len(lean_files) == 1 and lean_files[0].name == UT_LEAN_FILE_NAME, "LEAN_FILE_MISMATCH", f"found {lean_files}")

    lean_src, lean_sha = read_regular_utf8_nofollow(lean_files[0], max_bytes=UT_MAX_FILE_BYTES)
    cleaned = ut_strip_lean_comments(lean_src)
    require_ok(_UT_FORBIDDEN_LEAN_RE.search(cleaned) is None, "LEAN_TRUST_ESCAPE", "forbidden construct in Lean source")

    pub_thms = _UT_PUBLIC_ONLY_THM_RE.findall(cleaned)
    audited = _UT_PRINT_AXIOMS_RE.findall(cleaned)
    raw_prints = _UT_RAW_PRINT_RE.findall(cleaned)
    require_ok(len(raw_prints) == len(audited), "UNEXPECTED_PRINT_CMD", "non-axiom #print forbidden")
    require_ok(len(pub_thms) == UT_EXPECTED_THEOREM_COUNT, "THM_COUNT", f"expected {UT_EXPECTED_THEOREM_COUNT}, got {len(pub_thms)}")
    require_ok(len(audited) == UT_EXPECTED_THEOREM_COUNT, "AUDIT_COUNT", f"expected {UT_EXPECTED_THEOREM_COUNT}, got {len(audited)}")
    require_ok(set(pub_thms) == set(audited), "AUDIT_SET_MISMATCH", "theorem names vs #print axioms mismatch")
    qualified = [f"{UT_LEAN_MODULE}.{t}" for t in audited]
    require_ok(set(qualified) == set(UT_EXPECTED_AXIOM_MAP.keys()), "EXPECTED_THEOREMS_MISMATCH", "theorem set mismatch")

    if live_runner is not None:
        res = live_runner(base)
    elif run_live_lean:
        res = ut_run_live_lean(
            {
                UT_LEAN_FILE_NAME: lean_src.encode("utf-8"),
                "lean-toolchain": tc_text.encode("utf-8"),
                "lakefile.toml": lf_text.encode("utf-8"),
                "lake-manifest.json": mf_text.encode("utf-8"),
            }
        )
    else:
        res = None

    if res is not None:
        require_ok(res["version_rc"] == 0 and "4.36.0" in res["version_output"], "BAD_LEAN_VERSION", res["version_output"])
        require_ok(res["build_rc"] == 0, "LAKE_BUILD_FAIL", res["build_output"])
        require_ok("warning:" not in res["build_output"].lower(), "LAKE_BUILD_WARNING", res["build_output"])
        require_ok(res["axiom_rc"] == 0 and res["axiom_stderr"] == "", "LEAN_COMPILE_FAIL", res["axiom_stderr"] + res["axiom_stdout"])
        require_ok("warning:" not in res["axiom_stdout"].lower(), "LEAN_WARNINGS", res["axiom_stdout"])
        ut_parse_axiom_lines(res["axiom_stdout"].splitlines(), UT_EXPECTED_AXIOM_MAP)

    zero_ax = sorted(k for k, v in UT_EXPECTED_AXIOM_MAP.items() if v == [])
    propext_only = sorted(k for k, v in UT_EXPECTED_AXIOM_MAP.items() if v == ["propext"])
    propext_quot = sorted(k for k, v in UT_EXPECTED_AXIOM_MAP.items() if v == ["propext", "Quot.sound"])
    return {
        "toolchain": tc_stripped,
        "lean_module": UT_LEAN_MODULE,
        "lean_file": UT_LEAN_FILE_NAME,
        "lean_files": 1,
        "lean_loc": len(lean_src.splitlines()),
        "public_theorems": len(pub_thms),
        "zero_axiom_theorems": len(zero_ax),
        "propext_only_theorems": len(propext_only),
        "propext_and_quot_sound_theorems": len(propext_quot),
        "classical_choice_theorems": 0,
        "sorry_axiom_theorems": 0,
        "per_theorem_axioms": UT_EXPECTED_AXIOM_MAP,
        "lean_sha256": lean_sha,
        "toolchain_sha256": tc_sha,
        "lakefile_sha256": lf_sha,
        "manifest_sha256": mf_sha,
    }


def ut_build_certificate_payload(
    base: Path | None = None,
    *,
    run_live_lean: bool = False,
    live_runner: Any = None,
) -> dict[str, Any]:
    if base is None:
        base = ut_base_dir()
    oracles_res = run_all_exact_oracles()
    mirage_res = run_mirage_benchmark_suite()
    lean_info = ut_audit_lean_package(base, run_live_lean=run_live_lean, live_runner=live_runner)
    payload: dict[str, Any] = {
        "schema": UT_SCHEMA_VERSION,
        "oracle_class": "exact",
        "lean": lean_info,
        "oracles": oracles_res,
        "small_index_mirage_suite": mirage_res,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


class _UtFailClosedParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        raise ExactMathError("BAD_CLI_ARGS", message)


def ut_verify_cli(argv: list[str] | None = None) -> int:
    parser = _UtFailClosedParser(
        description="Ultrametric, 2-Adic, and Tensor-Rank Exact Witnesses Verifier",
        add_help=False,
        allow_abbrev=False,
    )
    parser.add_argument("--check", nargs="?", const=UT_CERT_NAME, default=None)
    parser.add_argument("--write", nargs="?", const=UT_CERT_NAME, default=None)
    parser.add_argument("--standalone", action="store_true")
    parser.add_argument("--json", action="store_true", dest="json_out")
    parser.add_argument("--live-lean", action="store_true")
    args, unknown = parser.parse_known_args(argv)
    require_ok(len(unknown) == 0, "BAD_CLI_ARGS", f"unknown CLI arguments: {unknown}")

    modes = int(args.check is not None) + int(args.write is not None) + int(bool(args.standalone))
    require_ok(modes <= 1, "MODE_COUNT", "at most one of --check, --write, --standalone allowed")

    base = ut_base_dir()
    payload = ut_build_certificate_payload(base=base, run_live_lean=args.live_lean)
    if args.write is not None:
        target = Path(args.write)
        cert_path = target if target.is_absolute() else (base / target)
        write_lf_text(cert_path, json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n")
    elif not args.standalone:
        target_name = UT_CERT_NAME if args.check is None else args.check
        target = Path(target_name)
        cert_path = target if target.is_absolute() else (base / target)
        cert_data = parse_strict_json_nofollow(cert_path, allow_float=False)
        require_ok(ut_strict_json_equal(cert_data, payload), "CERT_MISMATCH", "certificate mismatch")

    if args.json_out:
        os.write(1, (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode("utf-8"))
    else:
        os.write(1, f"PASS {UT_SCHEMA_VERSION} sha256={payload['payload_sha256'][:16]}...\n".encode("utf-8"))
    return 0


def ut_main(argv: list[str] | None = None) -> int:
    try:
        return ut_verify_cli(argv)
    except ExactMathError as exc:
        line = json.dumps({"status": "FAIL", "code": exc.code, "message": exc.message}, sort_keys=True, separators=(",", ":")) + "\n"
        os.write(2, line.encode("utf-8"))
        return 2
    except (OSError, UnicodeDecodeError, subprocess.SubprocessError, RecursionError) as exc:
        line = json.dumps({"status": "FAIL", "code": type(exc).__name__, "message": str(exc)}, sort_keys=True, separators=(",", ":")) + "\n"
        os.write(2, line.encode("utf-8"))
        return 2


if __name__ == "__main__":
    raise SystemExit(ut_main())
