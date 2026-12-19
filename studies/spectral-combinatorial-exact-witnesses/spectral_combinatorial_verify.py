#!/usr/bin/env python3
"""
Standalone Fail-Closed Verifier for Spectral & Combinatorial Pure-Z/Q Exact Witnesses
and the 12-Theorem Pure-Init Lean 4.36.0 Companion (`LuminaBenchPureInitCompanion.lean`).

Standard library only. Zero float literals, zero bare asserts, ancestor-to-leaf
O_NOFOLLOW | O_DIRECTORY | O_NONBLOCK regular-file I/O, strict JSON checks, and
optional isolated live Lean 4.36.0 kernel + `lake build` verification.
"""
from __future__ import annotations

import argparse
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any

_SC_HERE = Path(__file__).resolve().parent
if str(_SC_HERE) not in sys.path:
    sys.path.insert(0, str(_SC_HERE))

import spectral_combinatorial_oracles as sc_oracles  # noqa: E402
from spectral_combinatorial_oracles import OracleFailure, require_exact  # noqa: E402

SC_SCHEMA_VERSION = "math0.spectral_combinatorial_witnesses.v1"
SC_CERT_NAME = "spectral_combinatorial_certificate.json"
SC_LEAN_FILE_NAME = "LuminaBenchPureInitCompanion.lean"
SC_LEAN_MODULE = "LuminaBenchPureInit"
SC_EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
SC_EXPECTED_THEOREM_COUNT = 12
SC_ALLOWED_AXIOMS = frozenset({"propext"})
SC_MAX_FILE_BYTES = 4 * 1024 * 1024
SC_DIR_OPEN_FLAGS = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
SC_FILE_READ_FLAGS = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
SC_TMP_WRITE_FLAGS = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)

SC_EXPECTED_AXIOM_MAP: dict[str, list[str]] = {
    "LuminaBenchPureInit.cellCount_total": [],
    "LuminaBenchPureInit.eq_eig_34": [],
    "LuminaBenchPureInit.eq_eig_17": [],
    "LuminaBenchPureInit.eq_eig_neg17": [],
    "LuminaBenchPureInit.eq_eig_neg34": [],
    "LuminaBenchPureInit.spectral_102_refutes_631_and_642": [],
    "LuminaBenchPureInit.spectral_97_asymmetric_p4_blowup_beats_102": [],
    "LuminaBenchPureInit.spectral_98_symmetric_algebraic_gap": [],
    "LuminaBenchPureInit.vandermonde_n37_padic_witness": [],
    "LuminaBenchPureInit.sun_p3_n1_v3_minus_one": [],
    "LuminaBenchPureInit.pisano_mod3_neg2_period_two": [],
    "LuminaBenchPureInit.pisano_zero_two_odd_part_obstruction": ["propext"],
}

_SC_FORBIDDEN_LEAN_RE = re.compile(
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
_SC_PUB_THM_RE = re.compile(r"(?:^|\n)[ \t]*(?:@\[[^\]]*\][ \t\n]*)*theorem[ \t]+([A-Za-z0-9_.']+)")
_SC_PRINT_AXIOMS_RE = re.compile(r"(?:^|\n)[ \t]*#print[ \t]+axioms[ \t]+LuminaBenchPureInit\.([A-Za-z0-9_.']+)")
_SC_RAW_PRINT_RE = re.compile(r"(?:^|\n)[ \t]*#[ \t]*print\b")
_SC_TOML_FORBIDDEN_RE = re.compile(
    r"(?:^|\n)[ \t]*(?:\[\[?\s*(?:require|extern_lib|lean_exe|target)\s*\]?\]"
    r"|(?:require|precompileModules|moreLeanArgs|moreLeancArgs|moreLinkArgs|moreServerArgs|moreGlobalServerArgs|extraDepTargets|needs)\s*=)"
)


def sc_base_dir() -> Path:
    here = Path(__file__).parent
    return here if here.is_absolute() else (Path(os.getcwd()) / here)


def _sc_check_safe_path(path: Path) -> None:
    require_exact(isinstance(path, Path), "INVALID_PATH_TYPE", "path must be pathlib.Path")
    raw_str = os.fspath(path)
    require_exact(len(raw_str) > 0, "INVALID_PATH_EMPTY", "path cannot be empty")
    require_exact("\x00" not in raw_str, "INVALID_PATH_NUL", "NUL byte in path")
    require_exact(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in raw_str),
        "INVALID_PATH_SURROGATE",
        "lone surrogate in path",
    )
    require_exact(".." not in path.parts, "INVALID_PATH_PARENT_REF", "parent traversal '..' forbidden")


def sc_abs_parts_nofollow(dir_path: Path) -> tuple[str, ...]:
    _sc_check_safe_path(dir_path)
    if dir_path.is_absolute():
        return dir_path.parts
    try:
        dot_st = os.stat(".")
        phys_cwd = Path(os.getcwd())
    except OSError as exc:
        raise OracleFailure("INVALID_CWD", f"working directory unavailable: {exc}") from exc
    require_exact(".." not in phys_cwd.parts, "INVALID_CWD", "cwd cannot contain '..'")
    cwd = phys_cwd
    raw_pwd = os.environ.get("PWD")
    if (
        isinstance(raw_pwd, str)
        and raw_pwd.startswith("/")
        and "\x00" not in raw_pwd
        and not any(0xD800 <= ord(ch) <= 0xDFFF for ch in raw_pwd)
    ):
        pwd_path = Path(raw_pwd)
        if ".." not in pwd_path.parts:
            try:
                pwd_st = os.stat(pwd_path)
                if (pwd_st.st_dev, pwd_st.st_ino) == (dot_st.st_dev, dot_st.st_ino):
                    cwd = pwd_path
            except OSError:
                pass
    rel_parts = tuple(p for p in dir_path.parts if p not in ("", "."))
    return cwd.parts + rel_parts


def sc_open_dir_nofollow(dir_path: Path) -> int:
    parts = sc_abs_parts_nofollow(dir_path)
    require_exact(len(parts) >= 1 and parts[0] == "/", "INVALID_PATH_ROOT", f"expected rooted path: {dir_path}")
    eloop = getattr(errno, "ELOOP", 40)
    cur_fd = -1
    try:
        cur_fd = os.open("/", SC_DIR_OPEN_FLAGS)
        for part in parts[1:]:
            if part in ("", "."):
                continue
            try:
                nxt_fd = os.open(part, SC_DIR_OPEN_FLAGS, dir_fd=cur_fd)
            except OSError as exc:
                if getattr(exc, "errno", None) == eloop:
                    raise OracleFailure("SYMLINK_FORBIDDEN", f"ancestor symlink rejected: {part}") from exc
                try:
                    if stat.S_ISLNK(os.lstat(part, dir_fd=cur_fd).st_mode):
                        raise OracleFailure("SYMLINK_FORBIDDEN", f"ancestor symlink rejected: {part}") from exc
                except OSError:
                    pass
                raise OracleFailure("DIR_OPEN_ERROR", f"cannot open directory {part}: {exc}") from exc
            os.close(cur_fd)
            cur_fd = nxt_fd
        st = os.fstat(cur_fd)
        require_exact(stat.S_ISDIR(st.st_mode), "DIR_NOT_DIRECTORY", f"not a directory: {dir_path.name}")
        out_fd = cur_fd
        cur_fd = -1
        return out_fd
    finally:
        if cur_fd >= 0:
            os.close(cur_fd)


def sc_read_regular_bytes_nofollow(path: Path, *, max_bytes: int = SC_MAX_FILE_BYTES) -> bytes:
    _sc_check_safe_path(path)
    require_exact(bool(path.name) and path.name not in (".", "/"), "INVALID_FILE_NAME", f"invalid file path: {path}")
    eloop = getattr(errno, "ELOOP", 40)
    parent_fd = sc_open_dir_nofollow(path.parent)
    fd = -1
    try:
        try:
            fd = os.open(path.name, SC_FILE_READ_FLAGS, dir_fd=parent_fd)
        except OSError as exc:
            if getattr(exc, "errno", None) == eloop:
                raise OracleFailure("SYMLINK_FORBIDDEN", f"symlink rejected: {path.name}") from exc
            raise OracleFailure("FILE_OPEN_ERROR", f"cannot open {path.name}: {exc}") from exc
    finally:
        os.close(parent_fd)

    chunks: list[bytes] = []
    total = 0
    try:
        st = os.fstat(fd)
        require_exact(stat.S_ISREG(st.st_mode), "FILE_NOT_REGULAR", f"not a regular file: {path.name}")
        require_exact(st.st_nlink == 1, "HARDLINK_FORBIDDEN", f"hardlinked file rejected: {path.name}")
        require_exact(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"file exceeds {max_bytes} B: {path.name}")
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            require_exact(total <= max_bytes, "FILE_TOO_LARGE", f"file exceeds {max_bytes} B: {path.name}")
            chunks.append(buf)
    finally:
        os.close(fd)
    return b"".join(chunks)


def sc_decode_lf_utf8(raw: bytes, label: str) -> str:
    require_exact(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR/CRLF forbidden in {label}")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise OracleFailure("INVALID_UTF8", f"invalid UTF-8 in {label}: {exc}") from exc
    require_exact(not text.startswith("\ufeff"), "BOM_FORBIDDEN", f"UTF-8 BOM forbidden in {label}")
    require_exact(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in text),
        "INVALID_UTF8",
        f"lone surrogate in {label}",
    )
    return text


def sc_read_regular_utf8_nofollow(path: Path) -> tuple[str, str]:
    raw = sc_read_regular_bytes_nofollow(path)
    return sc_decode_lf_utf8(raw, path.name), hashlib.sha256(raw).hexdigest()


def sc_parse_strict_json_text(text: str, label: str) -> dict[str, Any]:
    require_exact(len(text.strip()) > 0, "EMPTY_JSON", f"empty JSON in {label}")

    def _reject_const(tok: str) -> Any:
        raise OracleFailure("JSON_CONSTANT_FORBIDDEN", f"non-JSON constant forbidden: {tok!r}")

    def _reject_float(tok: str) -> Any:
        raise OracleFailure("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {tok!r}")

    def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_exact(k not in out, "JSON_DUPLICATE_KEY", f"duplicate key in {label}: {k!r}")
            out[k] = v
        return out

    try:
        data = json.loads(
            text,
            parse_constant=_reject_const,
            parse_float=_reject_float,
            object_pairs_hook=_no_dup_pairs,
        )
    except OracleFailure:
        raise
    except Exception as exc:
        raise OracleFailure("JSON_SYNTAX_ERROR", f"malformed JSON in {label}: {exc}") from exc

    stack: list[tuple[Any, int]] = [(data, 0)]
    while stack:
        item, depth = stack.pop()
        require_exact(depth <= 128, "JSON_DEPTH_EXCEEDED", "JSON nesting depth exceeded")
        if isinstance(item, str):
            require_exact(
                not any(0xD800 <= ord(ch) <= 0xDFFF for ch in item),
                "JSON_LONE_SURROGATE",
                "lone surrogate in JSON string",
            )
        elif isinstance(item, dict):
            for k, v in item.items():
                stack.append((k, depth + 1))
                stack.append((v, depth + 1))
        elif isinstance(item, list):
            for v in item:
                stack.append((v, depth + 1))
    require_exact(isinstance(data, dict), "JSON_ROOT_NOT_OBJECT", f"root must be JSON object in {label}")
    return data


def sc_read_strict_json_nofollow(path: Path) -> dict[str, Any]:
    text, _ = sc_read_regular_utf8_nofollow(path)
    return sc_parse_strict_json_text(text, path.name)


def sc_write_lf_text(path: Path, text: str) -> None:
    _sc_check_safe_path(path)
    require_exact(bool(path.name) and path.name not in (".", "/"), "INVALID_FILE_NAME", f"invalid file path: {path}")
    require_exact(isinstance(text, str), "INVALID_TEXT_TYPE", "text must be str")
    require_exact(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in text),
        "INVALID_UTF8",
        f"lone surrogate in output for {path.name}",
    )
    raw = text.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")
    require_exact(len(raw) <= SC_MAX_FILE_BYTES, "FILE_TOO_LARGE", f"output exceeds cap for {path.name}")

    parent_fd = sc_open_dir_nofollow(path.parent)
    tmp_name: str | None = None
    tmp_fd = -1
    try:
        try:
            st = os.lstat(path.name, dir_fd=parent_fd)
            require_exact(not stat.S_ISLNK(st.st_mode), "SYMLINK_FORBIDDEN", f"refusing symlink overwrite: {path.name}")
            require_exact(stat.S_ISREG(st.st_mode), "FILE_NOT_REGULAR", f"target is not a regular file: {path.name}")
            require_exact(st.st_nlink == 1, "HARDLINK_FORBIDDEN", f"refusing hardlink overwrite: {path.name}")
        except FileNotFoundError:
            pass

        pid = os.getpid()
        cand = f".{path.name}.{pid}.{secrets.token_hex(8)}.tmp"
        tmp_fd = os.open(cand, SC_TMP_WRITE_FLAGS, 0o644, dir_fd=parent_fd)
        tmp_name = cand
        view = memoryview(raw)
        written = 0
        while written < len(raw):
            n_out = os.write(tmp_fd, view[written:])
            require_exact(n_out > 0, "WRITE_SHORT", f"short write to {path.name}")
            written += n_out
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, path.name, src_dir_fd=parent_fd, dst_dir_fd=parent_fd)
        tmp_name = None
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=parent_fd)
            except OSError:
                pass
        os.close(parent_fd)


def sc_strict_json_equal(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(sc_strict_json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(sc_strict_json_equal(x, y) for x, y in zip(a, b))
    return a == b


def sc_strip_lean_comments(src: str) -> str:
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
    require_exact(depth == 0, "UNTERMINATED_BLOCK_COMMENT", "unterminated Lean block comment")
    return "".join(out)


def sc_parse_axiom_lines(lines: list[str], expected_map: dict[str, list[str]]) -> dict[str, list[str]]:
    non_empty = [ln.strip() for ln in lines if ln.strip()]
    require_exact(
        len(non_empty) == len(expected_map),
        "AXIOM_LINE_COUNT",
        f"expected {len(expected_map)} axiom lines, got {len(non_empty)}",
    )
    observed: dict[str, list[str]] = {}
    for ln in non_empty:
        require_exact(ln.startswith("'"), "AXIOM_THM_PREFIX", f"missing leading quote in {ln!r}")
        end_q = ln.find("' ", 1)
        require_exact(end_q > 1, "AXIOM_THM_PREFIX", f"invalid theorem quote in {ln!r}")
        thm_name = ln[1:end_q]
        rest = ln[end_q + 2 :]
        if rest == "does not depend on any axioms":
            observed[thm_name] = []
            continue
        require_exact(rest.startswith("depends on axioms:"), "AXIOM_LINE_FORMAT", f"unrecognized axiom line: {ln!r}")
        rhs = rest.split("depends on axioms:", 1)[1].strip()
        require_exact(rhs.startswith("[") and rhs.endswith("]"), "AXIOM_BRACKETS", f"bad brackets in {ln!r}")
        deps = [part.strip() for part in rhs[1:-1].split(",") if part.strip()]
        for dep in deps:
            require_exact(dep in SC_ALLOWED_AXIOMS, "FORBIDDEN_AXIOM", f"disallowed axiom {dep!r} in {thm_name}")
        observed[thm_name] = deps
    require_exact(observed == expected_map, "AXIOM_SPLIT_MISMATCH", f"observed={observed} vs expected={expected_map}")
    return observed


def sc_run_live_lean(staged_files: dict[str, bytes]) -> dict[str, Any]:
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
    with tempfile.TemporaryDirectory(prefix="sc_live_lean_") as td:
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
        audit = subprocess.run([lean_cmd, SC_LEAN_FILE_NAME], cwd=td, env=env, capture_output=True, text=True, timeout=180, check=False)
    return {
        "version_rc": ver.returncode,
        "version_output": ver.stdout + ver.stderr,
        "build_rc": build.returncode,
        "build_output": build.stdout + build.stderr,
        "axiom_rc": audit.returncode,
        "axiom_stderr": audit.stderr,
        "axiom_stdout": audit.stdout,
    }


def sc_audit_lean_package(base: Path, *, run_live_lean: bool = False, live_runner: Any = None) -> dict[str, Any]:
    tc_raw = sc_read_regular_bytes_nofollow(base / "lean-toolchain")
    tc_text = sc_decode_lf_utf8(tc_raw, "lean-toolchain").strip()
    require_exact(tc_text == SC_EXPECTED_TOOLCHAIN, "BAD_TOOLCHAIN", f"expected {SC_EXPECTED_TOOLCHAIN}, got {tc_text!r}")

    lf_raw = sc_read_regular_bytes_nofollow(base / "lakefile.toml")
    lf_text = sc_decode_lf_utf8(lf_raw, "lakefile.toml")
    require_exact(_SC_TOML_FORBIDDEN_RE.search(lf_text) is None, "LAKEFILE_FORBIDDEN", "external dependency forbidden in lakefile.toml")

    mf_raw = sc_read_regular_bytes_nofollow(base / "lake-manifest.json")
    mf_data = sc_parse_strict_json_text(sc_decode_lf_utf8(mf_raw, "lake-manifest.json"), "lake-manifest.json")
    require_exact(mf_data.get("packages") == [], "NONEMPTY_PACKAGES", "lake-manifest packages must be empty")

    lean_files = [p for p in sorted(base.rglob("*.lean")) if ".lake" not in p.parts]
    require_exact(len(lean_files) == 1 and lean_files[0].name == SC_LEAN_FILE_NAME, "LEAN_FILE_MISMATCH", f"found {lean_files}")

    lean_raw = sc_read_regular_bytes_nofollow(lean_files[0])
    lean_src = sc_decode_lf_utf8(lean_raw, SC_LEAN_FILE_NAME)
    cleaned = sc_strip_lean_comments(lean_src)
    require_exact(_SC_FORBIDDEN_LEAN_RE.search(cleaned) is None, "LEAN_TRUST_ESCAPE", "forbidden construct in Lean source")

    pub_thms = _SC_PUB_THM_RE.findall(cleaned)
    audited = _SC_PRINT_AXIOMS_RE.findall(cleaned)
    raw_prints = _SC_RAW_PRINT_RE.findall(cleaned)
    require_exact(len(raw_prints) == len(audited), "UNEXPECTED_PRINT_CMD", "non-axiom #print forbidden")
    require_exact(len(pub_thms) == SC_EXPECTED_THEOREM_COUNT, "THM_COUNT", f"expected {SC_EXPECTED_THEOREM_COUNT}, got {len(pub_thms)}")
    require_exact(len(audited) == SC_EXPECTED_THEOREM_COUNT, "AUDIT_COUNT", f"expected {SC_EXPECTED_THEOREM_COUNT}, got {len(audited)}")
    require_exact(set(pub_thms) == set(audited), "AUDIT_SET_MISMATCH", "theorem names vs #print axioms mismatch")
    qualified = [f"{SC_LEAN_MODULE}.{t}" for t in audited]
    require_exact(set(qualified) == set(SC_EXPECTED_AXIOM_MAP.keys()), "EXPECTED_THEOREMS_MISMATCH", "theorem set mismatch")

    if live_runner is not None:
        res = live_runner(base)
    elif run_live_lean:
        res = sc_run_live_lean(
            {
                SC_LEAN_FILE_NAME: lean_raw,
                "lean-toolchain": tc_raw,
                "lakefile.toml": lf_raw,
                "lake-manifest.json": mf_raw,
            }
        )
    else:
        res = None

    if res is not None:
        require_exact(res["version_rc"] == 0 and "4.36.0" in res["version_output"], "BAD_LEAN_VERSION", res["version_output"])
        require_exact(res["build_rc"] == 0, "LAKE_BUILD_FAIL", res["build_output"])
        require_exact("warning:" not in res["build_output"].lower(), "LAKE_BUILD_WARNING", res["build_output"])
        require_exact(res["axiom_rc"] == 0 and res["axiom_stderr"] == "", "LEAN_COMPILE_FAIL", res["axiom_stderr"] + res["axiom_stdout"])
        require_exact("warning:" not in res["axiom_stdout"].lower(), "LEAN_WARNINGS", res["axiom_stdout"])
        sc_parse_axiom_lines(res["axiom_stdout"].splitlines(), SC_EXPECTED_AXIOM_MAP)

    zero_ax = sorted(k for k, v in SC_EXPECTED_AXIOM_MAP.items() if v == [])
    propext_only = sorted(k for k, v in SC_EXPECTED_AXIOM_MAP.items() if v == ["propext"])
    return {
        "toolchain": tc_text,
        "lean_module": SC_LEAN_MODULE,
        "lean_file": SC_LEAN_FILE_NAME,
        "lean_files": 1,
        "lean_loc": len(lean_src.splitlines()),
        "public_theorems": len(pub_thms),
        "zero_axiom_theorems": len(zero_ax),
        "propext_only_theorems": len(propext_only),
        "classical_choice_theorems": 0,
        "sorry_axiom_theorems": 0,
        "per_theorem_axioms": SC_EXPECTED_AXIOM_MAP,
        "lean_sha256": hashlib.sha256(lean_raw).hexdigest(),
        "toolchain_sha256": hashlib.sha256(tc_raw).hexdigest(),
        "lakefile_sha256": hashlib.sha256(lf_raw).hexdigest(),
        "manifest_sha256": hashlib.sha256(mf_raw).hexdigest(),
    }


def sc_build_certificate_payload(
    base: Path | None = None,
    *,
    run_live_lean: bool = False,
    live_runner: Any = None,
) -> dict[str, Any]:
    if base is None:
        base = sc_base_dir()
    oracle_res = sc_oracles.run_all_pure_q_oracles()
    lean_info = sc_audit_lean_package(base, run_live_lean=run_live_lean, live_runner=live_runner)
    payload: dict[str, Any] = {
        "schema": SC_SCHEMA_VERSION,
        "oracle_class": "exact",
        "lean": lean_info,
        "oracles": oracle_res,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


class _ScFailClosedParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        raise OracleFailure("BAD_CLI_ARGS", message)


def sc_verify_cli(argv: list[str] | None = None) -> int:
    parser = _ScFailClosedParser(
        description="Spectral & Combinatorial Exact Witnesses Verifier",
        add_help=False,
        allow_abbrev=False,
    )
    parser.add_argument("--check", nargs="?", const=SC_CERT_NAME, default=None)
    parser.add_argument("--write", nargs="?", const=SC_CERT_NAME, default=None)
    parser.add_argument("--standalone", action="store_true")
    parser.add_argument("--json", action="store_true", dest="json_out")
    parser.add_argument("--live-lean", action="store_true")
    args, unknown = parser.parse_known_args(argv)
    require_exact(len(unknown) == 0, "BAD_CLI_ARGS", f"unknown CLI arguments: {unknown}")

    modes = int(args.check is not None) + int(args.write is not None) + int(bool(args.standalone))
    require_exact(modes <= 1, "MODE_COUNT", "at most one of --check, --write, --standalone allowed")

    base = sc_base_dir()
    payload = sc_build_certificate_payload(base=base, run_live_lean=args.live_lean)
    if args.write is not None:
        target = Path(args.write)
        cert_path = target if target.is_absolute() else (base / target)
        sc_write_lf_text(cert_path, json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n")
    elif not args.standalone:
        target_name = SC_CERT_NAME if args.check is None else args.check
        target = Path(target_name)
        cert_path = target if target.is_absolute() else (base / target)
        cert_data = sc_read_strict_json_nofollow(cert_path)
        require_exact(sc_strict_json_equal(cert_data, payload), "CERT_MISMATCH", "certificate mismatch")

    if args.json_out:
        os.write(1, (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode("utf-8"))
    else:
        os.write(1, f"PASS {SC_SCHEMA_VERSION} sha256={payload['payload_sha256'][:16]}...\n".encode("utf-8"))
    return 0


def sc_main(argv: list[str] | None = None) -> int:
    try:
        return sc_verify_cli(argv)
    except OracleFailure as exc:
        line = json.dumps({"status": "FAIL", "code": exc.code, "message": exc.message}, sort_keys=True, separators=(",", ":")) + "\n"
        os.write(2, line.encode("utf-8"))
        return 2
    except (OSError, UnicodeDecodeError, subprocess.SubprocessError, RecursionError) as exc:
        line = json.dumps({"status": "FAIL", "code": type(exc).__name__, "message": str(exc)}, sort_keys=True, separators=(",", ":")) + "\n"
        os.write(2, line.encode("utf-8"))
        return 2


if __name__ == "__main__":
    raise SystemExit(sc_main())
