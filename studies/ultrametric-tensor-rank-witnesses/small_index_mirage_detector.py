"""
Small-Index & Support-Truncation Mirage Detector.

Reusable pure-stdlib exact-integer/Fraction detector identifying finite-window
congruence and threshold extrapolation mirages before universal claims are made.
Zero bare asserts, zero float literals, strict input type/shift guards, deterministic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
from typing import Any, Callable

_MODULE_DIR = Path(__file__).resolve().parent
if str(_MODULE_DIR) not in sys.path:
    sys.path.insert(0, str(_MODULE_DIR))

from safe_io import require_ok


MAX_MOD_EXP = 4096
MAX_CATALAN_N = 4096
MAX_KARATSUBA_N = 100000
MAX_AG4_Q = 1024
MAX_THRESHOLD_SPAN = 100000


def _is_true_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def v2_int(x: int) -> int:
    """Exact 2-adic valuation v_2(x) for nonzero integer x."""
    require_ok(_is_true_int(x), "INVALID_INT", "x must be int")
    require_ok(x != 0, "ZERO_VALUATION", "v2(0) is infinity")
    val = 0
    y = abs(x)
    while (y & 1) == 0:
        y >>= 1
        val += 1
    return val


def s2_int(n: int) -> int:
    """Exact binary digit sum s_2(n) for nonnegative integer n."""
    require_ok(_is_true_int(n) and n >= 0, "INVALID_NAT", "n must be >= 0")
    return n.bit_count()


def weighted_catalan_dp(weight_fn: Callable[[int], int], max_n: int) -> list[int]:
    """Exact height-transfer DP computing [C_0^b, ..., C_{max_n}^b] over integers."""
    require_ok(_is_true_int(max_n) and 0 <= max_n <= MAX_CATALAN_N, "INVALID_MAX_N", f"0 <= max_n <= {MAX_CATALAN_N}")
    require_ok(callable(weight_fn), "INVALID_WEIGHT_FN", "weight_fn must be callable")
    cur: dict[int, int] = {0: 1}
    out = [1]
    for step in range(1, 2 * max_n + 1):
        nxt: dict[int, int] = {}
        rem_steps = 2 * max_n - step
        for h, cnt in cur.items():
            if h + 1 <= rem_steps:
                w_val = weight_fn(h)
                require_ok(_is_true_int(w_val), "INVALID_WEIGHT_TYPE", f"weight_fn({h}) must return int")
                nxt[h + 1] = nxt.get(h + 1, 0) + cnt * w_val
            if h > 0:
                nxt[h - 1] = nxt.get(h - 1, 0) + cnt
        cur = nxt
        if step % 2 == 0:
            out.append(cur.get(0, 0))
    return out


def detect_two_adic_congruence_mirage(
    d_values: dict[int, int | None],
    *,
    n_min: int,
    n_max: int,
    short_window_limit: int = 24,
) -> dict[str, Any]:
    """
    Test whether d(n) = v_2(n - alpha) + c holds over [n_min, n_max] (with n_min < n_max).

    Explicitly detects small-index mirages where an initial plateau of
    indices forces a unique (alpha mod 2^M, c) only to collide at a later index,
    and flags short spans (`span = n_max - n_min + 1 < short_window_limit`) as
    SHORT_WINDOW_CONGRUENCE_WARNING rather than proven.
    """
    require_ok(isinstance(d_values, dict) and len(d_values) > 0, "INVALID_D_VALUES", "d_values must be non-empty dict")
    require_ok(_is_true_int(n_min) and _is_true_int(n_max), "INVALID_RANGE_TYPE", "n_min and n_max must be int")
    require_ok(_is_true_int(short_window_limit) and short_window_limit >= 2, "INVALID_WINDOW_LIMIT", "short_window_limit >= 2")
    require_ok(2 <= n_min < n_max, "INVALID_RANGE", "require 2 <= n_min < n_max")
    for n in range(n_min, n_max + 1):
        require_ok(n in d_values, "MISSING_INDEX", f"missing d({n})")
        dv = d_values[n]
        require_ok(dv is None or _is_true_int(dv), "INVALID_D_VAL_TYPE", f"d({n}) must be int or None")

    parity_reports: list[dict[str, Any]] = []
    for alpha_parity in (0, 1):
        opposite_indices = [n for n in range(n_min, n_max + 1) if (n & 1) != alpha_parity]
        opposite_vals = [d_values[n] for n in opposite_indices]
        if any(v is None for v in opposite_vals) or len(set(opposite_vals)) != 1:
            first_bad_n: int | None = None
            first_conflict_n: int | None = None
            base_val = opposite_vals[0]
            for n_opp in opposite_indices:
                v_opp = d_values[n_opp]
                if v_opp is None:
                    first_bad_n = n_opp
                    break
                if base_val is None:
                    base_val = v_opp
                elif v_opp != base_val:
                    first_bad_n = n_opp
                    first_conflict_n = opposite_indices[0]
                    break
            if first_bad_n is None:
                first_bad_n = opposite_indices[0]
            plateau_end = max(n_min - 1, first_bad_n - 1)
            parity_reports.append(
                {
                    "alpha_parity": alpha_parity,
                    "c": None,
                    "consistent": False,
                    "plateau_end": plateau_end,
                    "plateau_length": max(0, plateau_end - n_min + 1),
                    "first_failure_n": first_bad_n,
                    "reason": "OPPOSITE_PARITY_NOT_CONSTANT",
                    "failure": {
                        "n": first_bad_n,
                        "reason": "OPPOSITE_PARITY_NOT_CONSTANT",
                        "conflict_with_n": first_conflict_n,
                    },
                }
            )
            continue

        c_val = opposite_vals[0]
        require_ok(c_val is not None and _is_true_int(c_val), "NULL_C", "opposite parity value cannot be None")
        constraints: list[tuple[int, int, int]] = []
        max_mod_exp = 1
        current_residue = alpha_parity
        plateau_end = n_min - 1
        failure_info: dict[str, Any] | None = None

        for n in range(n_min, n_max + 1):
            if (n & 1) != alpha_parity:
                if failure_info is None:
                    plateau_end = n
                continue
            dn = d_values[n]
            if dn is None:
                failure_info = {"n": n, "reason": "ZERO_DIFFERENCE", "conflict_with_n": None}
                break
            e_val = dn - c_val
            if e_val < 1:
                failure_info = {"n": n, "reason": "EXPONENT_BELOW_ONE", "e": e_val, "conflict_with_n": None}
                break
            mod_exp = e_val + 1
            require_ok(mod_exp <= MAX_MOD_EXP, "SHIFT_EXPONENT_TOO_LARGE", f"mod_exp {mod_exp} exceeds {MAX_MOD_EXP}")
            mod_pow = 1 << mod_exp
            residue = (n + (1 << e_val)) % mod_pow

            # Check new constraint against ALL prior constraints BEFORE appending (fixes self-conflict bug)
            conflict_n: int | None = None
            for m_prev, r_prev, n_prev in constraints:
                m_cmp = min(mod_exp, m_prev)
                mask = (1 << m_cmp) - 1
                if (residue & mask) != (r_prev & mask):
                    conflict_n = n_prev
                    break

            if conflict_n is not None:
                failure_info = {
                    "n": n,
                    "reason": "TWO_ADIC_CONGRUENCE_CONFLICT",
                    "conflict_with_n": conflict_n,
                    "d_n": dn,
                    "d_conflict": d_values[conflict_n],
                }
                break

            constraints.append((mod_exp, residue, n))
            if mod_exp >= max_mod_exp:
                max_mod_exp = mod_exp
                current_residue = residue
            plateau_end = n

        parity_reports.append(
            {
                "alpha_parity": alpha_parity,
                "c": c_val,
                "consistent": failure_info is None,
                "forced_modulus_exp": max_mod_exp,
                "forced_alpha_residue_mod_2pM": current_residue,
                "plateau_end": plateau_end,
                "plateau_length": max(0, plateau_end - n_min + 1),
                "failure": failure_info,
            }
        )

    consistent_reports = [r for r in parity_reports if r["consistent"]]
    if consistent_reports:
        ranked_consistent = sorted(
            consistent_reports,
            key=lambda r: (-r["forced_modulus_exp"], r["alpha_parity"]),
        )
        best = ranked_consistent[0]
        span = n_max - n_min + 1
        is_short = span < short_window_limit
        status = "SHORT_WINDOW_CONGRUENCE_WARNING" if is_short else "HORIZON_CONSISTENT_UNPROVED"
        return {
            "status": status,
            "mirage_detected": False,
            "short_window_warning": is_short,
            "short_window_limit": short_window_limit,
            "n_min": n_min,
            "n_max": n_max,
            "checked_count": span,
            "winning_parity": best["alpha_parity"],
            "consistent_parities": [r["alpha_parity"] for r in ranked_consistent],
            "ambiguous_both_parities": len(ranked_consistent) > 1,
            "tie_break_rule": "max_forced_modulus_exp_then_min_alpha_parity",
            "c": best["c"],
            "forced_modulus_exp": best["forced_modulus_exp"],
            "forced_alpha_residue": best["forced_alpha_residue_mod_2pM"],
            "parity_reports": parity_reports,
        }

    ranked = sorted(
        parity_reports,
        key=lambda r: (r["plateau_length"], -r["alpha_parity"]),
        reverse=True,
    )
    lead = ranked[0]
    return {
        "status": "MIRAGE_REFUTED_AT_BOUNDARY",
        "mirage_detected": True,
        "n_min": n_min,
        "n_max": n_max,
        "checked_count": n_max - n_min + 1,
        "longest_plateau_end": lead["plateau_end"],
        "longest_plateau_length": lead["plateau_length"],
        "failure": lead["failure"],
        "parity_reports": parity_reports,
    }


def detect_threshold_recrossing_mirage(
    advantages: dict[int, bool],
    *,
    start_n: int,
    end_n: int,
) -> dict[str, Any]:
    """
    Detect threshold-recrossing mirages in discrete sequence inequalities.

    An initial consecutive run [n_first .. plateau_end] where advantage(n) is True
    followed by a re-crossing interval where advantage(n) is False indicates a
    truncated-window mirage if an experiment stops inside [n_first .. plateau_end].
    """
    require_ok(isinstance(advantages, dict) and len(advantages) > 0, "INVALID_ADVANTAGES", "advantages must be non-empty dict")
    require_ok(_is_true_int(start_n) and _is_true_int(end_n), "INVALID_RANGE_TYPE", "start_n and end_n must be int")
    require_ok(start_n < end_n, "INVALID_RANGE", "start_n < end_n required")
    require_ok(end_n - start_n <= MAX_THRESHOLD_SPAN, "RANGE_TOO_LARGE", f"span <= {MAX_THRESHOLD_SPAN} required")
    for n in range(start_n, end_n + 1):
        require_ok(n in advantages, "MISSING_N", f"missing n={n}")
        require_ok(isinstance(advantages[n], bool), "INVALID_ADV_BOOL", f"advantages[{n}] must be bool")

    first_win = next((n for n in range(start_n, end_n + 1) if advantages[n]), None)
    if first_win is None:
        return {
            "status": "NO_ADVANTAGE_IN_HORIZON",
            "mirage_detected": False,
            "start_n": start_n,
            "end_n": end_n,
        }

    plateau_end = first_win
    while plateau_end + 1 <= end_n and advantages[plateau_end + 1]:
        plateau_end += 1

    if plateau_end == end_n:
        return {
            "status": "MONOTONE_CROSSOVER_IN_HORIZON",
            "mirage_detected": False,
            "first_win_n": first_win,
            "start_n": start_n,
            "end_n": end_n,
        }

    recrossing_failures = [n for n in range(plateau_end + 1, end_n + 1) if not advantages[n]]
    last_failure = recrossing_failures[-1]
    stable_after = last_failure + 1 if last_failure < end_n else None
    return {
        "status": "THRESHOLD_RECROSSING_MIRAGE",
        "mirage_detected": True,
        "first_win_n": first_win,
        "false_plateau_end": plateau_end,
        "false_plateau_length": plateau_end - first_win + 1,
        "recrossing_failure_count": len(recrossing_failures),
        "recrossing_first_failure": recrossing_failures[0],
        "recrossing_last_failure": last_failure,
        "horizon_local_crossover": stable_after,
        "horizon_end_n": end_n,
    }


def karatsuba_exact_steps(max_n: int) -> dict[int, int]:
    """Exact Karatsuba multiplication step recurrence T(1)=2, T(n)=3*T(ceil(n/2))+4*n."""
    require_ok(_is_true_int(max_n) and 1 <= max_n <= MAX_KARATSUBA_N, "INVALID_MAX_N", f"1 <= max_n <= {MAX_KARATSUBA_N}")
    t: dict[int, int] = {1: 2}
    for n in range(2, max_n + 1):
        half_ceil = (n + 1) // 2
        t[n] = 3 * t[half_ceil] + 4 * n
    return t


def _qbin_int(n: int, k: int, q: int) -> int:
    num = 1
    den = 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def _rk7_pair_weights(terms: list[tuple[int, tuple[int, ...]]]) -> list[tuple[tuple[int, ...], tuple[int, ...], int]]:
    acc: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    for sgn, ranks in terms:
        for left in itertools.product(range(5), repeat=len(ranks)):
            if list(left) != sorted(left):
                continue
            right = tuple(s - i for s, i in zip(ranks, left))
            if any(not (0 <= j <= 4) for j in right) or list(right) != sorted(right):
                continue
            pl = tuple(sorted({r for r in left if 0 < r < 4}))
            pr = tuple(sorted({r for r in right if 0 < r < 4}))
            acc[(pl, pr)] = acc.get((pl, pr), 0) + sgn
    return [(pl, pr, c) for (pl, pr), c in sorted(acc.items()) if c != 0]


_AG4_RK7_W1 = _rk7_pair_weights([(1, (6,))])
_AG4_RK7_W2 = _rk7_pair_weights([(1, (5,)), (1, (4, 6)), (-1, (4, 5))])
_AG4_RK7_W3 = _rk7_pair_weights(
    [
        (1, (4,)),
        (1, (3, 6)),
        (-1, (3, 4)),
        (1, (2, 5)),
        (-1, (2, 4)),
        (1, (2, 4, 6)),
        (-1, (2, 4, 5)),
        (-1, (2, 3, 6)),
        (1, (2, 3, 4)),
    ]
)


def _ag4_spread_flag_vector(q: int, m: int) -> dict[tuple[int, ...], int]:
    """Closed-form rank-4 coalesced AG(4, q) spread flag f-vector for 0 <= m <= q^2+q+1."""
    s_dirs = q * q + 1
    n1 = q**4
    n2 = (q**3) * _qbin_int(4, 1, q)
    n3 = (q**2) * _qbin_int(4, 2, q)
    b_val = m * (q**2) * s_dirs
    htypes = (
        (n1 * math.comb(m, 2) + math.comb(m, 3), 3, 3, 6),
        (b_val, q * q + 1, 2 * q * q + q, q**3 + 3 * q * q),
        (m * n2 - b_val * q * (q + 1), q + 1, q + 1, 3 * q),
        (n3 - b_val, q * q, q * (q + 1), q * q * (q + 1)),
    )
    return {
        (): 1,
        (1,): n1 + m,
        (2,): n2 + n1 * m + math.comb(m, 2),
        (3,): sum(cnt for cnt, _, _, _ in htypes),
        (1, 2): q * n2 + 2 * (n1 * m + math.comb(m, 2)),
        (1, 3): sum(cnt * pts for cnt, pts, _, _ in htypes),
        (2, 3): sum(cnt * lns for cnt, _, lns, _ in htypes),
        (1, 2, 3): sum(cnt * flg for cnt, _, _, flg in htypes),
    }


def _ag4_rk7_z123_from_flags(g: dict[tuple[int, ...], int]) -> tuple[int, int, int]:
    z1 = sum(c * g[pl] * g[pr] for pl, pr, c in _AG4_RK7_W1)
    z2 = sum(c * g[pl] * g[pr] for pl, pr, c in _AG4_RK7_W2)
    z3 = sum(c * g[pl] * g[pr] for pl, pr, c in _AG4_RK7_W3)
    return z1, z2, z3


def verify_ag4_spread_q2_brute_force() -> dict[str, Any]:
    """
    Independent enumerative AG(4, 2) / PG(3, 2) 7-spread parallelism anchor:
    builds the explicit rank-4 coalesced matroid on 16+m elements for all m in 0..7 and
    verifies exact agreement with closed-form g and rank-7 (Z_1, Z_2, Z_3) coefficients.
    """
    pts3 = list(range(1, 16))
    lines3 = sorted({tuple(sorted((a, b, a ^ b))) for a in pts3 for b in pts3 if a < b})
    spreads_q2 = [list(c) for c in itertools.combinations(lines3, 5) if len({p for ln in c for p in ln}) == 15]

    def _find_par7(
        used: set[tuple[int, int, int]],
        chosen: list[list[tuple[int, int, int]]],
        idx_s: int,
    ) -> list[list[tuple[int, int, int]]] | None:
        if len(chosen) == 7:
            return chosen
        for i_sp in range(idx_s, len(spreads_q2)):
            sp = spreads_q2[i_sp]
            if all(ln not in used for ln in sp):
                res = _find_par7(used | set(sp), chosen + [sp], i_sp + 1)
                if res is not None:
                    return res
        return None

    par7 = _find_par7(set(), [], 0)
    require_ok(par7 is not None and len(par7) == 7, "AG4_Q2_PAR7_ERR", "failed to find PG(3,2) 7-spread parallelism")
    aff_p2 = {frozenset((i, j, k, i ^ j ^ k)) for i in range(16) for j in range(i + 1, 16) for k in range(j + 1, 16)}

    per_m_z: list[dict[str, int]] = []
    for m in range(8):
        pl_by_c = [
            {frozenset(v0 ^ w for w in (0, ln[0], ln[1], ln[2])) for ln in par7[c_idx] for v0 in range(16)}  # type: ignore[index]
            for c_idx in range(m)
        ]
        chosen_pl = set().union(*pl_by_c) if pl_by_c else set()
        hyps = set(aff_p2 - chosen_pl)
        for c_idx in range(m):
            pc = 16 + c_idx
            for pl in pl_by_c[c_idx]:
                hyps.add(pl | {pc})
        for x in range(16):
            for a in range(m):
                for b in range(a + 1, m):
                    hyps.add(frozenset((x, 16 + a, 16 + b)))
        for a in range(m):
            for b in range(a + 1, m):
                for c in range(b + 1, m):
                    hyps.add(frozenset((16 + a, 16 + b, 16 + c)))

        hyp_list = list(hyps)
        n_elems = 16 + m
        flats2: set[frozenset[int]] = set()
        for u in range(n_elems):
            for v in range(u + 1, n_elems):
                containing = [h for h in hyp_list if u in h and v in h]
                if containing:
                    inter = set(containing[0])
                    for h in containing[1:]:
                        inter &= h
                    flats2.add(frozenset(inter))
                else:
                    flats2.add(frozenset((u, v)))

        g_brute = {
            (): 1,
            (1,): n_elems,
            (2,): len(flats2),
            (3,): len(hyp_list),
            (1, 2): sum(len(f) for f in flats2),
            (1, 3): sum(len(h) for h in hyp_list),
            (2, 3): sum(sum(1 for f in flats2 if f.issubset(h)) for h in hyp_list),
            (1, 2, 3): sum(len(f) for h in hyp_list for f in flats2 if f.issubset(h)),
        }
        g_closed = _ag4_spread_flag_vector(2, m)
        require_ok(g_brute == g_closed, "AG4_Q2_FLAG_MISMATCH", f"m={m}: {g_brute} != {g_closed}")
        z_brute = _ag4_rk7_z123_from_flags(g_brute)
        z_closed = _ag4_rk7_z123_from_flags(g_closed)
        require_ok(z_brute == z_closed, "AG4_Q2_Z_MISMATCH", f"m={m}: {z_brute} != {z_closed}")
        require_ok(z_brute[1] ** 2 >= z_brute[0] * z_brute[2], "AG4_Q2_LC_FAIL", f"m={m}: {z_brute}")
        per_m_z.append({"m": m, "z1": z_brute[0], "z2": z_brute[1], "z3": z_brute[2]})

    return {
        "pg32_spreads_enumerated": len(spreads_q2),
        "parallelism_spreads_used": 7,
        "m_values_exact_matched": len(per_m_z),
        "per_m_z123": per_m_z,
    }


def ag4_spread_z2_log_concave(q: int) -> bool:
    """
    Exact pure-integer AG(4, q) spread rank-7 Z-polynomial log-concavity check:
    returns True iff Z_2^2 >= Z_1 * Z_3 across all coalesced spread counts m in [0 .. q^2+q+1].
    """
    require_ok(_is_true_int(q) and 2 <= q <= MAX_AG4_Q, "AG4_Q_RANGE", f"2 <= q <= {MAX_AG4_Q} required")
    for m in range(q * q + q + 2):
        g = _ag4_spread_flag_vector(q, m)
        z1, z2, z3 = _ag4_rk7_z123_from_flags(g)
        if z2 * z2 < z1 * z3:
            return False
    return True


def run_mirage_benchmark_suite() -> dict[str, Any]:
    """Run small-index mirage detections (k=1..22, Karatsuba [1..512], AG(4,q)) and negative controls."""
    max_n = 60
    c_seq = weighted_catalan_dp(lambda _h: 1, max_n)
    l2_seq = weighted_catalan_dp(lambda h: (2 * h + 1) ** 4, max_n)
    d_k2 = {n: (None if l2_seq[n] == c_seq[n] else v2_int(l2_seq[n] - c_seq[n]) - s2_int(n)) for n in range(2, max_n + 1)}

    # 1. Gao-Gu k=2 full [2..40] mirage vs truncated [2..18] warning vs [4..60] horizon consistency
    k2_full = detect_two_adic_congruence_mirage(d_k2, n_min=2, n_max=40)
    require_ok(k2_full["mirage_detected"] is True, "MIRAGE_K2_FAIL", "expected mirage for k=2 on [2..40]")
    require_ok(k2_full["longest_plateau_end"] == 18, "MIRAGE_K2_PLATEAU_ERR", f"got {k2_full['longest_plateau_end']}")
    require_ok(k2_full["failure"]["n"] == 19, "MIRAGE_K2_FAIL_N", f"got {k2_full['failure']}")
    require_ok(
        k2_full["failure"]["conflict_with_n"] == 3,
        "MIRAGE_K2_CONFLICT_PROVENANCE",
        f"expected conflict_with_n=3, got {k2_full['failure']}",
    )

    k2_trunc_18 = detect_two_adic_congruence_mirage(d_k2, n_min=2, n_max=18)
    require_ok(
        k2_trunc_18["status"] == "SHORT_WINDOW_CONGRUENCE_WARNING" and k2_trunc_18["short_window_warning"] is True,
        "MIRAGE_TRUNC18_FAIL",
        f"expected short-window warning, got {k2_trunc_18}",
    )
    require_ok(k2_trunc_18["c"] == 3 and k2_trunc_18["forced_alpha_residue"] == 3 + 256, "MIRAGE_TRUNC18_FORCED", "bad fit")

    k2_from_4 = detect_two_adic_congruence_mirage(d_k2, n_min=4, n_max=60)
    require_ok(
        k2_from_4["status"] == "HORIZON_CONSISTENT_UNPROVED",
        "MIRAGE_FROM4_FAIL",
        f"expected horizon-consistent unproved, got {k2_from_4['status']}",
    )

    # 2. Survey k=1..22 over n=2..60 confirming k = 2 mod 4 (incl. {2,6,10,14,18,22}) fails n >= 2 while n >= 4 passes
    survey_k1_22: list[dict[str, Any]] = []
    for k in range(1, 23):
        lk = weighted_catalan_dp(lambda h, kk=k: (2 * h + 1) ** (2 * kk), max_n)
        dk = {n: (None if lk[n] == c_seq[n] else v2_int(lk[n] - c_seq[n]) - s2_int(n)) for n in range(2, max_n + 1)}
        r2 = detect_two_adic_congruence_mirage(dk, n_min=2, n_max=max_n)
        r4 = detect_two_adic_congruence_mirage(dk, n_min=4, n_max=max_n)
        expected_n2_fail = (k % 4) == 2
        require_ok(r2["mirage_detected"] == expected_n2_fail, "MIRAGE_MOD4_MISMATCH", f"k={k} r2={r2}")
        require_ok(r4["mirage_detected"] is False, "MIRAGE_N4_MISMATCH", f"k={k} r4={r4}")
        survey_k1_22.append(
            {
                "k": k,
                "k_mod_4": k % 4,
                "d3": dk[3],
                "n_ge_2_mirage": r2["mirage_detected"],
                "n_ge_2_failure_n": r2["failure"]["n"] if r2["mirage_detected"] else None,
                "n_ge_2_conflict_with_n": r2["failure"]["conflict_with_n"] if r2["mirage_detected"] else None,
                "n_ge_4_status": r4["status"],
                "n_ge_4_c": r4.get("c"),
            }
        )

    # 3. Karatsuba threshold recrossing mirage:
    #    Full [1..512] detects earliest dyadic plateau [58..64], plus [164..512] captures [165..256] -> [257..279] -> 280.
    tk = karatsuba_exact_steps(512)
    kara_adv = {n: tk[n] < 2 * n * n for n in range(1, 513)}
    kara_full_res = detect_threshold_recrossing_mirage(kara_adv, start_n=1, end_n=512)
    require_ok(kara_full_res["mirage_detected"] is True, "MIRAGE_KARA_FULL_FAIL", "expected full Karatsuba mirage")
    require_ok(
        (
            kara_full_res["first_win_n"],
            kara_full_res["false_plateau_end"],
            kara_full_res["recrossing_last_failure"],
            kara_full_res["horizon_local_crossover"],
        )
        == (58, 64, 279, 280),
        "MIRAGE_KARA_FULL_BOUNDS",
        f"got {kara_full_res}",
    )
    kara_res = detect_threshold_recrossing_mirage(kara_adv, start_n=164, end_n=512)
    require_ok(kara_res["mirage_detected"] is True, "MIRAGE_KARA_FAIL", "expected Karatsuba recrossing mirage")
    require_ok(
        (
            kara_res["first_win_n"],
            kara_res["false_plateau_end"],
            kara_res["recrossing_first_failure"],
            kara_res["recrossing_last_failure"],
            kara_res["horizon_local_crossover"],
        )
        == (165, 256, 257, 279, 280),
        "MIRAGE_KARA_BOUNDS",
        f"got {kara_res}",
    )

    # 4. Non-Mirage controls: k=1 Postnikov and universal 9^S < 10^S
    postnikov_k1 = survey_k1_22[0]
    require_ok(
        postnikov_k1["n_ge_2_mirage"] is False and postnikov_k1["n_ge_4_c"] == 2,
        "MIRAGE_POSTNIKOV_CTRL",
        f"got {postnikov_k1}",
    )
    alkashi_adv = {s: (9**s < 10**s) for s in range(1, 65)}
    alkashi_res = detect_threshold_recrossing_mirage(alkashi_adv, start_n=1, end_n=64)
    require_ok(
        alkashi_res["status"] == "MONOTONE_CROSSOVER_IN_HORIZON" and alkashi_res["mirage_detected"] is False,
        "MIRAGE_ALKASHI_CTRL",
        f"got {alkashi_res}",
    )

    # 5. Exact AG(4, q) spread rank-7 Z-polynomial log-concavity sweep (q=2..29)
    #    anchored by full enumerative AG(4, 2) 7-spread parallelism check across m=0..7.
    ag4_q2_anchor = verify_ag4_spread_q2_brute_force()
    ag4_adv = {q: ag4_spread_z2_log_concave(q) for q in range(2, 30)}
    ag4_sweep = detect_threshold_recrossing_mirage(ag4_adv, start_n=2, end_n=29)
    ag4_sweep["source_family"] = "ag4_spread_rank7_zpoly_exact"
    ag4_sweep["ag4_q2_brute_force_anchor"] = ag4_q2_anchor
    require_ok(
        ag4_sweep["false_plateau_end"] == 24 and ag4_sweep["recrossing_first_failure"] == 25,
        "MIRAGE_AG4_CTRL",
        f"got {ag4_sweep}",
    )

    return {
        "status": "PASS",
        "k2_full_2_40": k2_full,
        "k2_truncated_2_18_warning": k2_trunc_18,
        "k2_shifted_4_60": k2_from_4,
        "survey_k1_to_k22_n60": survey_k1_22,
        "karatsuba_full_1_to_512": kara_full_res,
        "karatsuba_recrossing": kara_res,
        "ag4_spread_z2_sweep": ag4_sweep,
        "negative_controls": {
            "postnikov_k1_c2_no_mirage": True,
            "alkashi_9_pow_s_lt_10_pow_s_no_mirage": True,
            "truncated_18_warning_triggered": True,
        },
    }


def _cli_mirage_detector() -> int:
    parser = argparse.ArgumentParser(description="Small-Index Mirage Detector.")
    parser.add_argument("--json", action="store_true", help="Emit deterministic canonical JSON")
    args = parser.parse_args()
    res = run_mirage_benchmark_suite()
    det = hashlib.sha256(json.dumps(res, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    res["deterministic_sha256"] = det
    if args.json:
        print(json.dumps(res, sort_keys=True))
    else:
        print(f"MIRAGE_DETECTOR PASS | k2_fail_n=19 | kara_local=280 | sha256={det[:16]}...")
    return 0


if __name__ == "__main__":
    sys.exit(_cli_mirage_detector())
