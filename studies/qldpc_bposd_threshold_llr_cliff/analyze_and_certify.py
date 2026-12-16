#!/usr/bin/env python3
"""Deterministic statistical analyzer for the qLDPC BP+OSD threshold and
LLR Wilkinson-tube cliff study.

Zero third-party dependencies (pure Python stdlib).
Computes exact per-logical-qubit rates, exact Clopper-Pearson and Wilson 95%
confidence intervals, effective pseudo-threshold brackets/crossings, exact
two-sided Fisher p-values with exact Holm-Bonferroni adjustment, and exact
two-sided paired McNemar p-values, emitting bposd_threshold_certificate.json.
"""

from __future__ import annotations

import csv
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from verify_bposd_oracle import CODE_SPECS, fisher_two_sided_exact, mcnemar_two_sided_exact


def _fraction_log10(fr: Fraction) -> float:
    """Exact log10 of a positive Fraction without float64 underflow."""
    def _ilog10(n: int) -> float:
        bl = n.bit_length()
        if bl <= 500:
            return math.log10(n)
        shift = bl - 100
        return math.log10(n >> shift) + shift * math.log10(2.0)

    return _ilog10(fr.numerator) - _ilog10(fr.denominator)


def _betacf(a: float, b: float, x: float) -> float:
    """Lentz continued fraction for regularized incomplete beta I_x(a, b)."""
    max_iter = 400
    eps = 3.0e-14
    fpmin = 1.0e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def betainc(a: float, b: float, x: float) -> float:
    """Regularized incomplete beta function I_x(a, b) = P(Bin(a+b-1, x) >= a)."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    log_bt = (
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log(1.0 - x)
    )
    bt = math.exp(log_bt)
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def clopper_pearson_95(k: int, n: int) -> list[float]:
    """Exact two-sided 95% Clopper-Pearson confidence interval for k/n."""
    alpha = 0.05
    if k <= 0:
        lo = 0.0
    else:
        a, b = 0.0, k / n
        for _ in range(70):
            mid = 0.5 * (a + b)
            if betainc(float(k), float(n - k + 1), mid) < alpha / 2.0:
                a = mid
            else:
                b = mid
        lo = 0.5 * (a + b)

    if k >= n:
        hi = 1.0
    elif k == 0:
        hi = 1.0 - (alpha / 2.0) ** (1.0 / n)
    else:
        a, b = k / n, 1.0
        for _ in range(70):
            mid = 0.5 * (a + b)
            if 1.0 - betainc(float(k + 1), float(n - k), mid) < alpha / 2.0:
                b = mid
            else:
                a = mid
        hi = 0.5 * (a + b)
    return [round(lo, 10), round(hi, 10)]


def wilson_95(k: int, n: int) -> list[float]:
    """95% Wilson score confidence interval (z = 1.959963984540054)."""
    z = 1.959963984540054
    p = k / n
    z2 = z * z
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)
    return [round(max(0.0, center - half), 10), round(min(1.0, center + half), 10)]


def per_logical_qubit(p_frame: float, k: int) -> float:
    if p_frame <= 0.0:
        return 0.0
    if p_frame >= 1.0:
        return 1.0
    return 1.0 - (1.0 - p_frame) ** (1.0 / k)


def load_mc_csv(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        for r in reader:
            cname = r["code"]
            spec = CODE_SPECS[cname]
            k = spec["k"]
            shots = int(r["shots"])
            x_conv = int(r["x_bp_conv"])
            z_conv = int(r["z_bp_conv"])
            x0 = int(r["x_osd0_err"])
            xcs = int(r["x_osdcs_err"])
            z0 = int(r["z_osd0_err"])
            zcs = int(r["z_osdcs_err"])
            f0 = int(r["frame_osd0_err"])
            fcs = int(r["frame_osdcs_err"])

            rows.append({
                "code": cname,
                "role": r["role"],
                "n": int(r["n"]),
                "k": k,
                "d": int(r["d"]),
                "w": int(r["w"]),
                "channel": r["channel"],
                "p": float(r["p"]),
                "shots": shots,
                "x_bp_conv": x_conv,
                "z_bp_conv": z_conv,
                "bp_conv_rate": (x_conv + z_conv) / (2.0 * shots),
                "osd_fallback_rate": 1.0 - (x_conv + z_conv) / (2.0 * shots),
                "x_osd0_err": x0,
                "x_osd0_rate": x0 / shots,
                "x_per_lq_osd0": per_logical_qubit(x0 / shots, k),
                "x_osd0_wilson95": wilson_95(x0, shots),
                "x_osd0_cp95": clopper_pearson_95(x0, shots),
                "x_osdcs_err": xcs,
                "x_osdcs_rate": xcs / shots,
                "x_per_lq_osdcs": per_logical_qubit(xcs / shots, k),
                "x_osdcs_wilson95": wilson_95(xcs, shots),
                "x_osdcs_cp95": clopper_pearson_95(xcs, shots),
                "z_osd0_err": z0,
                "z_osdcs_err": zcs,
                "frame_osd0_err": f0,
                "frame_osd0_rate": f0 / shots,
                "per_lq_osd0": per_logical_qubit(f0 / shots, k),
                "frame_osd0_wilson95": wilson_95(f0, shots),
                "frame_osd0_cp95": clopper_pearson_95(f0, shots),
                "frame_osdcs_err": fcs,
                "frame_osdcs_rate": fcs / shots,
                "per_lq_osdcs": per_logical_qubit(fcs / shots, k),
                "frame_osdcs_wilson95": wilson_95(fcs, shots),
                "frame_osdcs_cp95": clopper_pearson_95(fcs, shots),
                "us_per_shot": float(r["us_per_shot"]),
            })
    return rows


def estimate_pseudothreshold(rows_for_code: list[dict[str, Any]], rate_key: str,
                             bare_fn) -> dict[str, Any]:
    """Find exact crossing where rate_key(p) crosses bare_fn(p) via linear interpolation."""
    pts = sorted(rows_for_code, key=lambda r: r["p"])
    last_below = None
    first_above = None
    for r in pts:
        p = r["p"]
        y = r[rate_key]
        bare = bare_fn(p)
        if y < bare:
            last_below = (p, y, bare)
        elif first_above is None and last_below is not None:
            first_above = (p, y, bare)
            break
    if last_below is None:
        return {"status": "below_grid_min", "p_cross_est": None, "bracket": [None, pts[0]["p"]]}
    if first_above is None:
        return {"status": "above_grid_max", "p_cross_est": None, "bracket": [last_below[0], None]}
    p1, y1, b1 = last_below
    p2, y2, b2 = first_above
    d1 = y1 - b1
    d2 = y2 - b2
    frac = -d1 / (d2 - d1) if d2 != d1 else 0.5
    p_est = p1 + frac * (p2 - p1)
    return {
        "status": "bracketed",
        "p_cross_est": round(p_est, 5),
        "bracket": [p1, p2],
    }


def build_certificate(indep_csv: Path, depol_csv: Path, llr_csv: Path, out_json: Path) -> None:
    indep_rows = load_mc_csv(indep_csv)
    depol_rows = load_mc_csv(depol_csv)

    codes_summary: list[dict[str, Any]] = []
    for cname, spec in CODE_SPECS.items():
        fom = Fraction(spec["k"] * spec["d"] * spec["d"], spec["n"])
        c_indep = [r for r in indep_rows if r["code"] == cname]
        c_depol = [r for r in depol_rows if r["code"] == cname]
        codes_summary.append({
            "name": cname,
            "role": spec["role"],
            "n": spec["n"],
            "k": spec["k"],
            "d": spec["d"],
            "w": spec["w"],
            "g": spec["g"],
            "kd2_over_n_exact": f"{fom.numerator}/{fom.denominator}",
            "kd2_over_n_float": round(float(fom), 6),
            "pseudothreshold_indep_x_osd0": estimate_pseudothreshold(
                c_indep, "x_per_lq_osd0", lambda p: p
            ),
            "pseudothreshold_indep_x_osdcs": estimate_pseudothreshold(
                c_indep, "x_per_lq_osdcs", lambda p: p
            ),
            "pseudothreshold_indep_frame_osdcs_vs_bare2": estimate_pseudothreshold(
                c_indep, "per_lq_osdcs", lambda p: 1.0 - (1.0 - p) ** 2
            ),
            "pseudothreshold_indep_frame_osdcs_vs_p": estimate_pseudothreshold(
                c_indep, "per_lq_osdcs", lambda p: p
            ),
            "pseudothreshold_depol_frame_osdcs_vs_p": estimate_pseudothreshold(
                c_depol, "per_lq_osdcs", lambda p: p
            ),
        })

    # Head-to-head exact Fisher + Holm-Bonferroni vs IBM_GROSS_144_12_12 on primary grid (p=0.02..0.07)
    indep_by_cp = {(r["code"], r["p"]): r for r in indep_rows}
    depol_by_cp = {(r["code"], r["p"]): r for r in depol_rows}
    champions = [
        "BB_Z36xZ4_288_12_18",
        "NA_Z42rt25Z3_252_10_18",
        "BRAVYI_288_12_18",
        "NA_Z15rt4Z6_180_12_15_w8",
        "BB_192_18_14_w8",
        "NULL_BB_144_12_6",
    ]
    p_comp_grid = [0.02, 0.03, 0.04, 0.05, 0.06, 0.07]
    comps: list[dict[str, Any]] = []
    raw_ps: list[Fraction] = []

    for chan_name, lookup in (("indep_xz", indep_by_cp), ("depol", depol_by_cp)):
        for champ in champions:
            for p in p_comp_grid:
                rc = lookup[(champ, p)]
                rb = lookup[("IBM_GROSS_144_12_12", p)]
                for dec_name, err_key in (("osd0", "frame_osd0_err"), ("osdcs", "frame_osdcs_err")):
                    a = rc[err_key]
                    sc = rc["shots"]
                    c = rb[err_key]
                    sb = rb["shots"]
                    fp = fisher_two_sided_exact(a, sc - a, c, sb - c)
                    raw_ps.append(fp)
                    rate_c = a / sc
                    rate_b = c / sb
                    ratio = (rate_b / rate_c) if rate_c > 0 else None
                    comps.append({
                        "channel": chan_name,
                        "decoder": dec_name,
                        "champion": champ,
                        "baseline": "IBM_GROSS_144_12_12",
                        "p": p,
                        "champion_err": a,
                        "champion_shots": sc,
                        "baseline_err": c,
                        "baseline_shots": sb,
                        "champion_rate": rate_c,
                        "baseline_rate": rate_b,
                        "baseline_over_champion_ratio": round(ratio, 4) if ratio is not None else None,
                        "direction": "champion_better" if a < c else ("champion_worse" if a > c else "tie"),
                        "fisher_p_two_sided": float(fp),
                        "fisher_log10_p": round(_fraction_log10(fp), 6),
                        "holm_p_adjusted": 0.0,
                        "holm_log10_p": 0.0,
                    })

    # Exact Holm-Bonferroni step-down across all comparisons
    m_tests = len(raw_ps)
    order = sorted(range(m_tests), key=lambda idx: raw_ps[idx])
    running_max = Fraction(0, 1)
    for rank, idx in enumerate(order):
        adj = min(Fraction(1, 1), raw_ps[idx] * (m_tests - rank))
        if adj > running_max:
            running_max = adj
        comps[idx]["holm_p_adjusted"] = float(running_max)
        comps[idx]["holm_log10_p"] = round(_fraction_log10(running_max), 6)

    # Parse LLR Wilkinson-tube audit CSV + exact paired McNemar p-values + Holm adjustment
    llr_rows: list[dict[str, Any]] = []
    mcn_osd0_raw: list[Fraction] = []
    mcn_pure_raw: list[Fraction] = []
    with llr_csv.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        for r in reader:
            n01_0 = int(r["osd0_n01_worse"])
            n10_0 = int(r["osd0_n10_better"])
            n01_cs = int(r["osdcs_n01_worse"])
            n10_cs = int(r["osdcs_n10_better"])
            p_n01 = int(r["pure_osd0_n01"])
            p_n10 = int(r["pure_osd0_n10"])
            p_cs_n01 = int(r["pure_osdcs_n01"])
            p_cs_n10 = int(r["pure_osdcs_n10"])

            mp0 = mcnemar_two_sided_exact(n01_0, n10_0)
            mpcs = mcnemar_two_sided_exact(n01_cs, n10_cs)
            mpp0 = mcnemar_two_sided_exact(p_n01, p_n10)
            mppcs = mcnemar_two_sided_exact(p_cs_n01, p_cs_n10)
            mcn_osd0_raw.append(mp0)
            mcn_pure_raw.append(mpp0)

            osd_ref = int(r["osd_calls_ref"])
            safe_c = int(r["guard_safe_cmps"])
            tube_c = int(r["guard_tube_cmps"])
            tot_c = safe_c + tube_c

            llr_rows.append({
                "code": r["code"],
                "p": float(r["p"]),
                "arith": r["arith"],
                "shots": int(r["shots"]),
                "osd_calls_ref": osd_ref,
                "osd_calls_alt": int(r["osd_calls_alt"]),
                "order_flips": int(r["order_flips"]),
                "pivset_flips": int(r["pivset_flips"]),
                "pivset_flip_rate": round(int(r["pivset_flips"]) / osd_ref, 6) if osd_ref > 0 else 0.0,
                "osd0_ref_err": int(r["osd0_ref_err"]),
                "osd0_alt_err": int(r["osd0_alt_err"]),
                "osd0_n01_worse": n01_0,
                "osd0_n10_better": n10_0,
                "osd0_vec_div": int(r["osd0_vec_div"]),
                "mcnemar_p_osd0": float(mp0),
                "osdcs_ref_err": int(r["osdcs_ref_err"]),
                "osdcs_alt_err": int(r["osdcs_alt_err"]),
                "osdcs_n01_worse": n01_cs,
                "osdcs_n10_better": n10_cs,
                "mcnemar_p_osdcs": float(mpcs),
                "pure_pivset_flips": int(r["pure_pivset_flips"]),
                "pure_pivset_flip_rate": round(int(r["pure_pivset_flips"]) / osd_ref, 6) if osd_ref > 0 else 0.0,
                "pure_osd0_n01": p_n01,
                "pure_osd0_n10": p_n10,
                "mcnemar_p_pure_osd0": float(mpp0),
                "pure_osdcs_n01": p_cs_n01,
                "pure_osdcs_n10": p_cs_n10,
                "mcnemar_p_pure_osdcs": float(mppcs),
                "outside_tube_inversions": int(r["outside_tube_inversions"]),
                "guard_pivset_flips": int(r["guard_pivset_flips"]),
                "guard_osd0_n01": int(r["guard_osd0_n01"]),
                "guard_osd0_n10": int(r["guard_osd0_n10"]),
                "guard_safe_cmps": safe_c,
                "guard_tube_cmps": tube_c,
                "guard_safe_cmp_frac": round(safe_c / tot_c, 6) if tot_c > 0 else 1.0,
            })

    # Holm-adjust McNemar p-values across LLR rows
    for raw_list, key_out in ((mcn_osd0_raw, "mcnemar_holm_osd0"), (mcn_pure_raw, "mcnemar_holm_pure_osd0")):
        ml = len(raw_list)
        ord_l = sorted(range(ml), key=lambda idx: raw_list[idx])
        rmax = Fraction(0, 1)
        for rank, idx in enumerate(ord_l):
            adj = min(Fraction(1, 1), raw_list[idx] * (ml - rank))
            if adj > rmax:
                rmax = adj
            llr_rows[idx][key_out] = float(rmax)

    cert = {
        "schema": "qldpc-bposd-threshold-cert-v1",
        "scope_note": (
            "Code-capacity independent X/Z and depolarizing noise models "
            "(perfect syndrome extraction; not full circuit-level noise with CNOT hook errors). "
            "Identical normalized min-sum BP (alpha = 5/8, max_iter = 60) + OSD-0 and "
            "OSD-CS order-2 (lambda = 40) across all seven codes with zero per-code tuning."
        ),
        "decoder_config": {
            "bp_algorithm": "parallel_normalized_min_sum",
            "alpha_exact": "5/8",
            "max_iter": 60,
            "osd_modes": ["osd0", "osd_cs_order2_lambda40"],
            "int_llr_shift": 16,
            "master_seed_hex": "0x20261214CAFEBABE",
        },
        "total_dual_channel_mc_shots": sum(r["shots"] for r in indep_rows) + sum(r["shots"] for r in depol_rows),
        "total_llr_audit_paired_shots": sum(r["shots"] for r in llr_rows),
        "codes": codes_summary,
        "mc_indep_xz": indep_rows,
        "mc_depol": depol_rows,
        "head_to_head_vs_ibm_gross": comps,
        "llr_wilkinson_audit": llr_rows,
    }
    out_json.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit("Usage: analyze_and_certify.py <indep.csv> <depol.csv> <llr.csv> <out.json>")
    build_certificate(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]))
