"""Exact Python Fraction companion verifier for QuasimetricHolonomy & UniversalJerkConservation.

Pure Python standard library (zero external dependencies, zero bare asserts):
1. Exact Fraction discrete Helmholtz-Hodge decomposition on K_n (divergence-free curl, exact
   <A_grad, A_curl>_F = 0, exact 3-cycle holonomy preservation, and iso-duration Morse witness).
2. Exact Fraction Snowflake metric transform (beta = 0.55 = 11/20) rational 20th-power bracket
   verification proving strict sub-additivity and triangle-inequality restoration.
3. Exact Fraction Universal Minimum-Jerk verification (Flash-Hogan quintic in ker(-d6),
   discrete Euler-Lagrange summation-by-parts residual = 0, sawtooth 4/16/64 amplification,
   and Parseval white-noise obstruction).
4. Optional `--live-lean` mode running `lake build`, `VerifyAxioms.lean` literal `[]` axiom check,
   and `leanchecker --fresh` (RC=0) across all Lean modules.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"HOLONOMY_JERK_VERIFY_FAILED: {msg}")


def _hodge_decompose_exact(d_mat: list[list[Fraction]]) -> dict[str, object]:
    """Exact Fraction discrete Helmholtz-Hodge decomposition on complete graph K_n."""
    n = len(d_mat)
    _check(n >= 3 and all(len(row) == n for row in d_mat), "matrix must be n x n with n >= 3")

    skew = [[d_mat[i][j] - d_mat[j][i] for j in range(n)] for i in range(n)]
    sym = [[d_mat[i][j] + d_mat[j][i] for j in range(n)] for i in range(n)]

    # Verify exact decomposition sym + skew = 2 * D
    for i in range(n):
        for j in range(n):
            _check(sym[i][j] + skew[i][j] == 2 * d_mat[i][j], "sym+skew decomposition mismatch")
            _check(skew[i][j] == -skew[j][i], "skew antisymmetry failed")

    # Hodge potential phi_i = -(1/n) sum_k skew[i][k]
    phi = [-sum(skew[i], Fraction(0)) / n for i in range(n)]
    a_grad = [[phi[j] - phi[i] for j in range(n)] for i in range(n)]
    a_curl = [[skew[i][j] - a_grad[i][j] for j in range(n)] for i in range(n)]

    # Verify divergence-free row sums = 0
    for i in range(n):
        _check(sum(a_curl[i], Fraction(0)) == 0, f"curl row {i} not divergence-free")

    # Verify exact Frobenius orthogonality <A_grad, A_curl>_F == 0
    inner = sum(a_grad[i][j] * a_curl[i][j] for i in range(n) for j in range(n))
    _check(inner == 0, f"Hodge orthogonality failed: {inner}")

    # Verify exact 3-cycle holonomy preservation: delta1(A_curl) == delta1(skew) == holonomy3(D)
    max_holonomy = Fraction(0)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                h_d = (d_mat[i][j] + d_mat[j][k] + d_mat[k][i]) - (d_mat[i][k] + d_mat[k][j] + d_mat[j][i])
                c_skew = skew[i][j] + skew[j][k] + skew[k][i]
                c_curl = a_curl[i][j] + a_curl[j][k] + a_curl[k][i]
                c_grad = a_grad[i][j] + a_grad[j][k] + a_grad[k][i]
                _check(c_grad == 0, "delta1(A_grad) must vanish")
                _check(h_d == c_skew == c_curl, "holonomy3 preservation failed")
                if abs(h_d) > max_holonomy:
                    max_holonomy = abs(h_d)

    norm_skew_sq = sum(skew[i][j] * skew[i][j] for i in range(n) for j in range(n))
    norm_grad_sq = sum(a_grad[i][j] * a_grad[i][j] for i in range(n) for j in range(n))
    norm_curl_sq = sum(a_curl[i][j] * a_curl[i][j] for i in range(n) for j in range(n))
    _check(norm_grad_sq + norm_curl_sq == norm_skew_sq, "Pythagorean Hodge energy failed")

    return {
        "n": n,
        "inner_grad_curl": str(inner),
        "norm_skew_sq": str(norm_skew_sq),
        "norm_grad_sq": str(norm_grad_sq),
        "norm_curl_sq": str(norm_curl_sq),
        "curl_energy_fraction": str(norm_curl_sq / norm_skew_sq) if norm_skew_sq > 0 else "0",
        "max_abs_holonomy3": str(max_holonomy),
    }


def verify_hodge_curl_exact() -> dict[str, object]:
    """Verify exact Fraction Hodge decomposition on the iso-duration Rothkopf (1957) B-L-V witness."""
    # Exact rational Morse confusion dissimilarities on iso-duration triple (B, L, V)
    # Forward loop: (0.60, 0.81, 0.83) -> sum 2.24; reverse loop: (0.66, 0.57, 0.31) -> sum 1.54; H = 7/10
    d_blv = [
        [Fraction(0), Fraction(60, 100), Fraction(66, 100)],
        [Fraction(31, 100), Fraction(0), Fraction(81, 100)],
        [Fraction(83, 100), Fraction(57, 100), Fraction(0)],
    ]
    res_blv = _hodge_decompose_exact(d_blv)
    _check(res_blv["max_abs_holonomy3"] == "7/10", f"unexpected B-L-V holonomy: {res_blv['max_abs_holonomy3']}")

    # 4-node non-trivial mixed gradient + curl exact witness
    d_4 = [
        [Fraction(0), Fraction(10, 10), Fraction(14, 10), Fraction(9, 10)],
        [Fraction(4, 10), Fraction(0), Fraction(13, 10), Fraction(7, 10)],
        [Fraction(12, 10), Fraction(5, 10), Fraction(0), Fraction(15, 10)],
        [Fraction(11, 10), Fraction(8, 10), Fraction(6, 10), Fraction(0)],
    ]
    res_4 = _hodge_decompose_exact(d_4)
    _check(res_4["inner_grad_curl"] == "0", "4-node Hodge orthogonality failed")
    return {"pass": True, "blv_witness": res_blv, "k4_witness": res_4}


def _rational_pow_11_20_bracket(x: Fraction, steps: int = 60) -> tuple[Fraction, Fraction]:
    """Exact binary-search rational bracket [lo, hi] such that lo^20 <= x^11 <= hi^20 (exact beta = 0.55)."""
    _check(x > 0, "snowflake argument must be positive")
    target = x ** 11
    lo = Fraction(0, 1)
    hi = max(Fraction(1, 1), x)
    while (hi ** 20) < target:
        hi *= 2
    for _ in range(steps):
        mid = (lo + hi) / 2
        if (mid ** 20) <= target:
            lo = mid
        else:
            hi = mid
    _check((lo ** 20) <= target <= (hi ** 20), "snowflake bracket invariant violated")
    return lo, hi


def verify_snowflake_beta_055_exact() -> dict[str, object]:
    """Verify exact strict sub-additivity and triangle-inequality restoration for snowflake beta = 11/20 = 0.55."""
    beta = Fraction(11, 20)
    # 1. Strict sub-additivity witness: f(p + q) < f(p) + f(q) for (p, q) in {(1, 1), (1, 2), (2, 3), (3, 5)}
    pairs = ((Fraction(1), Fraction(1)), (Fraction(1), Fraction(2)), (Fraction(2), Fraction(3)), (Fraction(3), Fraction(5)))
    gaps: list[str] = []
    for p, q in pairs:
        lo_p, _ = _rational_pow_11_20_bracket(p)
        lo_q, _ = _rational_pow_11_20_bracket(q)
        _, hi_pq = _rational_pow_11_20_bracket(p + q)
        _check(hi_pq < lo_p + lo_q, f"strict sub-additivity bracket failed for ({p}, {q})")
        gaps.append(f"{float(lo_p + lo_q - hi_pq):.6f}")

    # 2. Non-metric triangle violation repaired by snowflake beta = 11/20:
    # Raw distances (d_xy, d_yz, d_xz) = (1, 1, 3) violate triangle inequality (3 > 1 + 1),
    # whereas 3^(11/20) < 1^(11/20) + 1^(11/20) = 2 because 3^11 = 177147 < 2^20 = 1048576!
    lhs_pow20 = Fraction(3) ** 11
    rhs_pow20 = Fraction(2) ** 20
    _check(lhs_pow20 < rhs_pow20, "exact snowflake triangle restoration failed")
    return {
        "pass": True,
        "beta_exact": str(beta),
        "strict_subadditivity_pairs_verified": len(pairs),
        "min_subadditivity_gaps": gaps,
        "triangle_restoration_exact": {"3^11": int(lhs_pow20), "2^20": int(rhs_pow20), "restored": True},
    }


def verify_universal_jerk_exact() -> dict[str, object]:
    """Verify exact Fraction minimum-jerk laws matching UniversalJerkConservation.lean."""

    def d1(u, t: int) -> Fraction:
        return u(t + 1) - u(t)

    def d2(u, t: int) -> Fraction:
        return u(t + 2) - 2 * u(t + 1) + u(t)

    def d3(u, t: int) -> Fraction:
        return u(t + 3) - 3 * u(t + 2) + 3 * u(t + 1) - u(t)

    def d6(u, t: int) -> Fraction:
        return (
            u(t + 6)
            - 6 * u(t + 5)
            + 15 * u(t + 4)
            - 20 * u(t + 3)
            + 15 * u(t + 2)
            - 6 * u(t + 1)
            + u(t)
        )

    # 1. Flash-Hogan quintic s(t) = 10*(t/N)^3 - 15*(t/N)^4 + 6*(t/N)^5 in ker(-d6)
    n_grid = 16

    def flash_hogan(k: int) -> Fraction:
        tau = Fraction(k, n_grid)
        return 10 * (tau ** 3) - 15 * (tau ** 4) + 6 * (tau ** 5)

    for t in range(-4, n_grid + 2):
        _check(d6(flash_hogan, t) == 0, f"Flash-Hogan d6 nonzero at t={t}")

    # 2. Exact discrete Euler-Lagrange summation-by-parts: <d3 u, d3 v> == <-d6 u, v_int>
    # Choose degree-6 test sequence u (outside ker d6) and compactly-supported interior test v
    u_vals = [Fraction((k * k * k * k * k * k) + 7 * k - 3, 5) for k in range(20)]
    v_vals = [Fraction(0)] * 20
    for k in range(3, 17):
        v_vals[k] = Fraction((k - 2) * (17 - k), 11)
    lhs = sum(d3(lambda i: u_vals[i], t) * d3(lambda i: v_vals[i], t) for t in range(17))
    rhs = sum((-d6(lambda i: u_vals[i], k - 3)) * v_vals[k] for k in range(3, 17))
    _check(lhs == rhs, f"discrete Euler-Lagrange residual nonzero: {lhs - rhs}")

    # 3. Stride-2 sawtooth amplification (4, 16, 64)
    def saw(k: int) -> Fraction:
        return Fraction(1) if (k % 2 == 0) else Fraction(-1)

    for t in (-3, -2, -1, 0, 1, 2, 3):
        _check(d1(saw, t) ** 2 == 4, "sawtooth d1^2 != 4")
        _check(d2(saw, t) ** 2 == 16, "sawtooth d2^2 != 16")
        _check(d3(saw, t) ** 2 == 64, "sawtooth d3^2 != 64")

    # 4. Parseval white-noise obstruction across exact rational alpha in (0, 1)
    alphas = (Fraction(1, 10), Fraction(3, 10), Fraction(1, 2), Fraction(4, 5), Fraction(9, 10))
    parseval_ratios: dict[str, str] = {}
    for alpha in alphas:
        h3_sq = (1 + alpha) / (1 + 3 * alpha)
        h2_sq = (1 - alpha) / (1 + alpha)
        _check(h3_sq > h2_sq, f"Parseval obstruction failed at alpha={alpha}")
        parseval_ratios[str(alpha)] = f"{h3_sq}>{h2_sq}"

    return {
        "pass": True,
        "flash_hogan_max_d6": "0",
        "euler_lagrange_residual": str(lhs - rhs),
        "sawtooth_gains": [4, 16, 64],
        "parseval_obstruction": parseval_ratios,
    }


_LEAN_SOURCE_FILES: tuple[str, ...] = (
    "IntRingZeroAxiom.lean",
    "QuasimetricHolonomy.lean",
    "UniversalJerkConservation.lean",
)

_EXPECTED_PUBLIC_DECL_COUNT = 127

_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(theorem|def|lemma|abbrev|inductive|structure|class|instance|axiom|opaque)\s+"
    r"([A-Za-z0-9_'.]+)"
)
_PRIVATE_RE = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)*private\b")
_NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)\b")
_END_RE = re.compile(r"^\s*end\s+([A-Za-z0-9_.]+)\b")
_PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
_EMPTY_AXIOM_OUT_RE = re.compile(r"^'([A-Za-z0-9_.']+)' does not depend on any axioms$")


def _strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character Lean 4 nested block-comment, line-comment, and string stripper."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    _check(block_depth == 0, "unterminated Lean block comment")
    _check(not in_string, "unterminated Lean string literal")
    return "".join(out)


def _discover_public_lean_declarations(pkg_dir: Path) -> list[str]:
    """Enumerate every non-private top-level/namespaced Lean declaration across all package modules."""
    decls: list[str] = []
    for fname in _LEAN_SOURCE_FILES:
        src_path = pkg_dir / fname
        _check(src_path.is_file() and not src_path.is_symlink(), f"missing Lean source: {fname}")
        cleaned = _strip_lean_comments_and_strings(src_path.read_text(encoding="utf-8"))
        ns_stack: list[str] = []
        for line in cleaned.splitlines():
            m_ns = _NS_RE.match(line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = _END_RE.match(line)
            if m_end:
                if ns_stack and ns_stack[-1] == m_end.group(1):
                    ns_stack.pop()
                continue
            m_decl = _DECL_RE.match(line)
            if m_decl and not _PRIVATE_RE.match(line):
                name = m_decl.group(2)
                full_name = ".".join(ns_stack + [name]) if ns_stack else name
                decls.append(full_name)
    _check(len(decls) == len(set(decls)), "duplicate public Lean declaration discovered")
    _check(
        len(decls) == _EXPECTED_PUBLIC_DECL_COUNT,
        f"expected {_EXPECTED_PUBLIC_DECL_COUNT} public Lean declarations, discovered {len(decls)}",
    )
    return decls


def verify_axioms_static_coverage(pkg_dir: Path) -> dict[str, object]:
    """Statically verify VerifyAxioms.lean lists every public Lean declaration (127/127) with exact name parity."""
    expected_decls = _discover_public_lean_declarations(pkg_dir)
    verify_path = pkg_dir / "VerifyAxioms.lean"
    _check(verify_path.is_file() and not verify_path.is_symlink(), "missing VerifyAxioms.lean")
    cleaned = _strip_lean_comments_and_strings(verify_path.read_text(encoding="utf-8"))
    listed: list[str] = []
    for line in cleaned.splitlines():
        m = _PRINT_AXIOMS_RE.match(line)
        if m:
            listed.append(m.group(1))
    _check(len(listed) == len(set(listed)), "duplicate #print axioms entries in VerifyAxioms.lean")
    expected_set = set(expected_decls)
    listed_set = set(listed)
    missing = sorted(expected_set - listed_set)
    extra = sorted(listed_set - expected_set)
    _check(not missing, f"VerifyAxioms.lean missing public declarations: {missing[:5]}")
    _check(not extra, f"VerifyAxioms.lean has unexpected declarations: {extra[:5]}")
    _check(len(listed) == _EXPECTED_PUBLIC_DECL_COUNT, f"expected {_EXPECTED_PUBLIC_DECL_COUNT} entries, got {len(listed)}")
    return {
        "pass": True,
        "scope": "static_declaration_coverage_only",
        "public_declarations_discovered": len(expected_decls),
        "verify_axioms_entries": len(listed),
        "exact_name_parity": True,
    }


def verify_live_lean_package(pkg_dir: Path) -> dict[str, object]:
    """Run isolated lake build, VerifyAxioms literal-[] audit (127/127 exact names), and leanchecker --fresh RC=0."""
    expected_decls = _discover_public_lean_declarations(pkg_dir)
    verify_axioms_static_coverage(pkg_dir)

    env = dict(os.environ)
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="math0_lean_live_") as tmp:
        work = Path(tmp) / "pkg"
        shutil.copytree(
            pkg_dir,
            work,
            ignore=shutil.ignore_patterns(".lake", "__pycache__", "*.pyc"),
        )
        build_res = subprocess.run(
            ["lake", "build"],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        _check(build_res.returncode == 0, f"lake build failed: {build_res.stderr or build_res.stdout}")

        ax_res = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        _check(ax_res.returncode == 0, f"VerifyAxioms.lean failed: {ax_res.stderr or ax_res.stdout}")
        ax_lines = [ln.strip() for ln in ax_res.stdout.splitlines() if ln.strip()]
        audited_names: list[str] = []
        bad_lines: list[str] = []
        for ln in ax_lines:
            m = _EMPTY_AXIOM_OUT_RE.match(ln)
            if m:
                audited_names.append(m.group(1))
            else:
                bad_lines.append(ln)
        _check(len(bad_lines) == 0, f"non-empty or malformed axiom output lines: {bad_lines[:5]}")
        _check(len(audited_names) == len(set(audited_names)), "duplicate declarations in VerifyAxioms output")
        expected_set = set(expected_decls)
        audited_set = set(audited_names)
        missing = sorted(expected_set - audited_set)
        extra = sorted(audited_set - expected_set)
        _check(not missing, f"live VerifyAxioms missing declarations: {missing[:5]}")
        _check(not extra, f"live VerifyAxioms extra declarations: {extra[:5]}")
        _check(
            len(audited_names) == _EXPECTED_PUBLIC_DECL_COUNT,
            f"expected {_EXPECTED_PUBLIC_DECL_COUNT} audited declarations, got {len(audited_names)}",
        )

        modules = (
            "IntRingZeroAxiom",
            "QuasimetricHolonomy",
            "UniversalJerkConservation",
            "QuasimetricHolonomyUniversalJerk",
        )
        for mod in modules:
            chk = subprocess.run(
                ["lake", "env", "leanchecker", "--fresh", mod],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            _check(chk.returncode == 0, f"leanchecker --fresh {mod} failed: {chk.stderr or chk.stdout}")

    return {
        "pass": True,
        "lake_build_rc": 0,
        "expected_public_declarations": len(expected_decls),
        "axiom_lines_audited": len(audited_names),
        "all_public_declarations_covered": True,
        "all_literal_empty_axioms": True,
        "leanchecker_fresh_rc": 0,
        "modules_checked": list(modules),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify QuasimetricHolonomy & UniversalJerkConservation.")
    parser.add_argument("--live-lean", action="store_true", help="Also run lake build + VerifyAxioms + leanchecker --fresh.")
    args = parser.parse_args(argv)

    pkg_dir = Path(__file__).resolve().parent
    checks: dict[str, object] = {
        "hodge_curl_exact": verify_hodge_curl_exact(),
        "snowflake_beta_055_exact": verify_snowflake_beta_055_exact(),
        "universal_jerk_exact": verify_universal_jerk_exact(),
        "verify_axioms_static_coverage": verify_axioms_static_coverage(pkg_dir),
    }
    if args.live_lean:
        checks["live_lean"] = verify_live_lean_package(pkg_dir)

    overall = all(bool(v.get("pass")) for v in checks.values() if isinstance(v, dict))
    _check(overall, "one or more verification checks failed")
    report = {
        "schema": "quasimetric_holonomy_universal_jerk.v1",
        "overall_pass": overall,
        "checks": checks,
    }
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
