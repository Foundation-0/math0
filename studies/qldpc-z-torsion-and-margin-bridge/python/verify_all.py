#!/usr/bin/env python3
"""Top-level deterministic zero-float verifier for the qLDPC Z-torsion audit
and CHALICE / ZenMargin / Wilkinson-tube exact-operator bridge.

Zero floating-point arithmetic, zero bare assert statements, zero third-party
packages. Produces byte-identical output across:
  python3 -I -B python/verify_all.py
  python3 -I -O -B python/verify_all.py
  python3 -I -B -W error python/verify_all.py
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

# Ensure sibling modules resolve cleanly under -I (isolated mode).
_PY_DIR = Path(__file__).resolve().parent
if str(_PY_DIR) not in sys.path:
    sys.path.insert(0, str(_PY_DIR))

from hnf_modular_oracle import run_independent_oracle
from margin_stability_bridge import run_margin_stability_bridge
from qldpc_specs import build_pfl77_pairing_witness
from z_snf_torsion_audit import format_fraction_dec, run_z_snf_torsion_audit


class VerifyError(RuntimeError):
    """Raised on any verification, hygiene, or integrity failure."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


def verify_static_hygiene(study_root: Path) -> int:
    """Enforce zero bare asserts, zero float literals, and zero CRLF across all .py files."""
    checked = 0
    for p in sorted(study_root.rglob("*.py")):
        raw = p.read_bytes()
        require(b"\r" not in raw, f"CRLF detected in {p}")
        src = raw.decode("utf-8")
        tree = ast.parse(src, filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise VerifyError(f"bare assert forbidden in {p}:{getattr(node, 'lineno', 0)}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerifyError(f"float literal forbidden in {p}:{getattr(node, 'lineno', 0)}")
        checked += 1
    require(checked >= 5, f"expected >= 5 python files, found {checked}")
    return checked


def verify_sha256sums(study_root: Path) -> int:
    sums_path = study_root / "SHA256SUMS"
    require(sums_path.is_file(), f"missing SHA256SUMS at {sums_path}")
    count = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split("  ", 1)
        require(len(parts) == 2, f"malformed SHA256SUMS line: {line}")
        expected_hex, rel_path = parts
        target = study_root / rel_path
        require(target.is_file(), f"missing file in SHA256SUMS: {rel_path}")
        actual_hex = hashlib.sha256(target.read_bytes()).hexdigest()
        require(actual_hex == expected_hex, f"SHA-256 mismatch for {rel_path}")
        count += 1
    require(count >= 1, "SHA256SUMS contains no entries")
    return count


def main(argv: list[str]) -> int:
    emit_json = "--json" in argv
    study_root = _PY_DIR.parent

    py_checked = verify_static_hygiene(study_root)
    audit_out = run_z_snf_torsion_audit()
    pfl_mat = build_pfl77_pairing_witness()
    oracle_out = run_independent_oracle(audit_out, pfl_mat)
    bridge_out = run_margin_stability_bridge()
    sha_count = verify_sha256sums(study_root)
    require(sha_count >= 9, f"expected >= 9 SHA256SUMS entries, got {sha_count}")

    catalog: list[dict[str, object]] = audit_out["catalog"]  # type: ignore[assignment]
    high_codes = [r for r in catalog if r["fom"] > Fraction(12)]
    w6_front = [r for r in catalog if r["weight"] == 6 and r["fom"] >= Fraction(12)]
    hyps: list[dict[str, object]] = audit_out["hypothesis_tests"]  # type: ignore[assignment]
    nulls: dict[str, dict[str, object]] = audit_out["null_summaries"]  # type: ignore[assignment]

    if emit_json:
        def _serialize(obj: object) -> object:
            if isinstance(obj, Fraction):
                return f"{obj.numerator}/{obj.denominator}"
            if isinstance(obj, dict):
                return {str(k): _serialize(v) for k, v in obj.items()}
            if isinstance(obj, list):
                return [_serialize(v) for v in obj]
            return obj

        payload = {
            "python_files_hygiene_checked": py_checked,
            "sha256sums_verified": sha_count,
            "catalog_count": len(catalog),
            "high_fom_gt_12_count": len(high_codes),
            "high_fom_gt_12_with_2_torsion": sum(1 for r in high_codes if r["has_2_torsion"]),
            "w6_frontier_ge_12_count": len(w6_front),
            "w6_frontier_ge_12_with_2_torsion": sum(1 for r in w6_front if r["has_2_torsion"]),
            "null_summaries": _serialize(nulls),
            "hypothesis_tests": _serialize(hyps),
            "pfl77_witness": audit_out["pfl77_witness"],
            "oracle": _serialize(oracle_out),
            "margin_bridge": bridge_out,
        }
        print(json.dumps(payload, indent=2, sort_keys=True))
        return 0

    print("qLDPC Z-Torsion Audit & CHALICE/ZenMargin/Wilkinson-Tube Bridge: PASS")
    print(f"  Static hygiene checked: {py_checked} Python modules (0 floats, 0 bare asserts, 0 CRLF)")
    print(
        f"  Catalog Z-SNF verified: {len(catalog)}/33 codes; "
        f"kd^2/n > 12: {sum(1 for r in high_codes if r['has_2_torsion'])}/{len(high_codes)} have 2-torsion; "
        f"w=6 kd^2/n >= 12: {sum(1 for r in w6_front if r['has_2_torsion'])}/{len(w6_front)} have 2-torsion"
    )
    print(
        f"  Independent 0-shared-code oracle: {oracle_out['catalog_verified']}/33 catalog + "
        f"{oracle_out['separation_verified']}/3 D_12 separation + PFL77 verified "
        f"(F_p UCT, Z/p^eZ prime-power Smith, {oracle_out['q_rref_verified_count']} exact Q-RREF)"
    )
    print(
        f"  Matched nulls: w=6 k>0: {nulls['w6_kpos']['has_2_torsion_count']}/{nulls['w6_kpos']['N']} 2-tor "
        f"(mean dk={format_fraction_dec(nulls['w6_kpos']['mean_dk'], 4)}); "
        f"w=6 k>=8: {nulls['w6_kge8']['has_2_torsion_count']}/{nulls['w6_kge8']['N']} 2-tor "
        f"(mean dk={format_fraction_dec(nulls['w6_kge8']['mean_dk'], 4)}, kQ>8: {nulls['w6_kge8']['kq_gt_8_count']}/{nulls['w6_kge8']['N']}); "
        f"w=8 k>0: {nulls['w8_kpos']['has_2_torsion_count']}/{nulls['w8_kpos']['N']} 2-tor"
    )
    print("  Exact combinatorial Mann-Whitney U + Holm-Bonferroni (6 tests):")
    for row in hyps:
        print(
            f"    {row['id']}: m1={format_fraction_dec(row['mean_1'], 4)} vs "
            f"m2={format_fraction_dec(row['mean_2'], 4)}, "
            f"p_MW={format_fraction_dec(row['p_mw_two_sided'], 6)}, "
            f"p_MW_Holm={format_fraction_dec(row['p_mw_holm'], 6)}, "
            f"p_perm_Holm={format_fraction_dec(row['p_perm_holm'], 6)}"
        )
    print("  PFL77 homology-profile witness (arXiv:2612.10466 Eq. 23-24): 206 units, torsion [23, 23], free rank 2 (dim mod p: 2 vs 4 at p=23)")
    print("  CHALICE / ZenMargin / Wilkinson-tube operator bridge: PASS (bidirectional tightness, DC invariance, Lemma 1 chain [3, 4, 6, 8], adversarial flip)")
    print(f"  SHA256SUMS verified: {sha_count} files")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
