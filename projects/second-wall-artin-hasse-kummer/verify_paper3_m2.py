#!/usr/bin/env python3
"""exact-Z/Q verifier for the Paper #3 second wall M2 = p - 1.

Setting:
  L_m(q) = B_{2m}/(2m (2m)!) - 2/(2m)! * sum_{n>=1} sigma_{2m-1}(n) q^n,
  L(w) = sum_m L_m(q) w^m = log H(w),   H(w)^{-p} = exp(-p L(w)) = sum_m Psi_{p,m}(q) w^m.
Tests, for p in {5,7,11,13,17,19} to q^QMAX:
  (a) Psi_{p,p-1} == -p L_{p-1} + (p^2/2) L_{(p-1)/2}^2 (mod p), exact error valuation,
      order-k decomposition of the error, cusp-space content of L_{(p-1)/2}^2;
  (b) third wall: pole profile v_p(Psi_m), and candidate congruences at
      M3 = 3(p-1)/2 and M4 = 2(p-1) (linear / wall-sublattice / k<=2 / k<=3 truncations).
Also emits integer data for the Lean kernel certificates (--emit-lean).
Zero floats, zero bare asserts, stdlib only (int / fractions.Fraction).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional

QMAX = 20
PRIMES = [5, 7, 11, 13, 17, 19]
LEAN_PRIMES = [5, 7, 11, 13, 17]
LEAN_QMAX = 12

Series = List[Fraction]


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def vp_int(n: int, p: int) -> Optional[int]:
    if n == 0:
        return None
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(x: Fraction, p: int) -> Optional[int]:
    if x == 0:
        return None
    return int(vp_int(x.numerator, p)) - int(vp_int(x.denominator, p))


def vp_ser(s: Series, p: int) -> Optional[int]:
    vals = [int(vp_frac(c, p)) for c in s if c != 0]
    return min(vals) if vals else None


def bernoulli_table(n_max: int) -> List[Fraction]:
    B = [Fraction(0)] * (n_max + 1)
    B[0] = Fraction(1)
    B[1] = Fraction(-1, 2)
    for m in range(2, n_max + 1):
        if m % 2 == 1:
            continue
        s = Fraction(0)
        for k in range(m):
            if B[k] != 0:
                s += math.comb(m + 1, k) * B[k]
        B[m] = -s / (m + 1)
    return B


def sigma(n: int, k: int) -> int:
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def _ok(v: Optional[int]) -> bool:
    """error valuation >= 1 (None means the error is exactly zero)."""
    return v is None or v >= 1


def zero(n: int = QMAX) -> Series:
    return [Fraction(0)] * (n + 1)


def smul(c: Fraction, a: Series) -> Series:
    return [c * x for x in a]


def sadd(*xs: Series) -> Series:
    out = zero(len(xs[0]) - 1)
    for s in xs:
        for i, c in enumerate(s):
            out[i] += c
    return out


def smulq(a: Series, b: Series) -> Series:
    n = len(a) - 1
    out = zero(n)
    for i in range(n + 1):
        if a[i] == 0:
            continue
        ai = a[i]
        for j in range(n + 1 - i):
            if b[j] != 0:
                out[i + j] += ai * b[j]
    return out


def L_series(B: List[Fraction], m: int, Q: int = QMAX) -> Series:
    f = math.factorial(2 * m)
    return [B[2 * m] / (2 * m * f)] + [Fraction(-2 * sigma(n, 2 * m - 1), f) for n in range(1, Q + 1)]


def exp_neg(L: List[Optional[Series]], c: int, m_lim: int) -> List[Series]:
    """Method A (Miller recurrence): coefficients of exp(-c L(w)), n C_n = -c sum k L_k C_{n-k}."""
    C = [zero() for _ in range(m_lim + 1)]
    C[0][0] = Fraction(1)
    for n in range(1, m_lim + 1):
        acc = zero()
        for k in range(1, n + 1):
            if L[k] is None:
                continue
            pr = smulq(L[k], C[n - k])
            for j in range(QMAX + 1):
                acc[j] += k * pr[j]
        C[n] = smul(Fraction(-c, n), acc)
    return C


def wser_mul(A: List[Series], Bs: List[Series], m_lim: int) -> List[Series]:
    out = [zero() for _ in range(m_lim + 1)]
    for i in range(m_lim + 1):
        if all(x == 0 for x in A[i]):
            continue
        for j in range(m_lim + 1 - i):
            if all(x == 0 for x in Bs[j]):
                continue
            pr = smulq(A[i], Bs[j])
            out[i + j] = sadd(out[i + j], pr)
    return out


def cusp_dim(k: int) -> int:
    if k % 2 == 1 or k < 12:
        return 0
    d = k // 12 - (1 if k % 12 == 2 else 0)
    return d


def eis(B: List[Fraction], k: int) -> Series:
    c = Fraction(-2 * k) / B[k]
    return [Fraction(1)] + [c * sigma(n, k - 1) for n in range(1, QMAX + 1)]


def analyse_prime(B: List[Fraction], p: int) -> dict:
    M1, M2 = (p - 1) // 2, p - 1
    M3, M4 = 3 * M1, 2 * M2
    m_lim = M4
    L: List[Optional[Series]] = [None] + [L_series(B, m) for m in range(1, m_lim + 1)]
    Psi = exp_neg(L, p, m_lim)
    # Method B (independent path): exp(-L) then p-th power by repeated w-series multiplication.
    inv = exp_neg(L, 1, m_lim)
    powr = inv
    for _ in range(p - 1):
        powr = wser_mul(powr, inv, m_lim)
    _req(powr == Psi, f"Method A vs Method B mismatch at p={p}")

    pf = Fraction(p)
    # order-k pieces T_k[m] = (-p)^k/k! [w^m] L^k  for k <= 4 (degree <= M4)
    Lw = [zero()] + [L[m] for m in range(1, m_lim + 1)]
    Lpow = {1: Lw}
    for k in range(2, 5):
        Lpow[k] = wser_mul(Lpow[k - 1], Lw, m_lim)

    def T(k: int, m: int) -> Series:
        return smul(Fraction((-p) ** k, math.factorial(k)), Lpow[k][m])

    # --- profile ---
    profile = []
    for m in range(1, m_lim + 1):
        profile.append({
            "m": m,
            "v_L": vp_ser(L[m], p),
            "v_Psi": vp_ser(Psi[m], p),
            "v_Psi_q0": vp_frac(Psi[m][0], p),
            "v_Psi_qge1": vp_ser(Psi[m][1:], p),
        })
    shift = all(r["v_Psi"] == r["v_L"] + 1 for r in profile)
    first_pole = {}
    for r in profile:
        first_pole.setdefault(str(r["v_Psi"]), r["m"])

    # --- (a) second wall M2 ---
    lin = smul(-pf, L[M2])
    quad = smul(Fraction(p * p, 2), smulq(L[M1], L[M1]))
    err_lin = sadd(Psi[M2], smul(Fraction(-1), lin))
    err_quad = sadd(err_lin, smul(Fraction(-1), quad))
    cross = sadd(T(2, M2), smul(Fraction(-1), quad))  # p^2 sum_{i<j} L_i L_j
    k3 = T(3, M2)
    rest = sadd(err_quad, smul(Fraction(-1), cross), smul(Fraction(-1), k3))
    v_err_quad = vp_ser(err_quad, p)
    v_err_lin = vp_ser(err_lin, p)
    _req(vp_ser(Psi[M2], p) == -1 and vp_frac(Psi[M2][0], p) == -1 and vp_ser(Psi[M2][1:], p) == 0,
         f"M2 pole anatomy p={p}")
    _req(v_err_lin == 0 and v_err_quad is not None and v_err_quad >= 1, f"M2 congruence p={p}")
    # q>=1 part: where does the unit residue of err_lin live?
    e_cusp = sadd(smulq(eis(B, M2), eis(B, M2)), smul(Fraction(-1), eis(B, 2 * M2)))
    _req(e_cusp[0] == 0, "E_{p-1}^2 - E_{2p-2} must be cuspidal")
    m2 = {
        "v_L_M1": vp_ser(L[M1], p), "v_L_M2": vp_ser(L[M2], p),
        "v_Psi_M2": vp_ser(Psi[M2], p), "v_Psi_M2_q0": vp_frac(Psi[M2][0], p),
        "v_Psi_M2_qge1": vp_ser(Psi[M2][1:], p),
        "v_err_linear_only": v_err_lin,
        "v_err_linear_only_q0": vp_frac(err_lin[0], p),
        "v_err_linear_only_qge1": vp_ser(err_lin[1:], p),
        "v_err_linear_plus_half_p2_LM1_sq": v_err_quad,
        "v_err_quad_q0": vp_frac(err_quad[0], p),
        "v_err_quad_qge1": vp_ser(err_quad[1:], p),
        "v_cross_terms_p2_LiLj_i_ne_j": vp_ser(cross, p),
        "v_cubic_k3": vp_ser(k3, p),
        "v_k_ge_4_rest": vp_ser(rest, p),
        "dim_S_weight_p_minus_1": cusp_dim(p - 1),
        "dim_S_weight_2p_minus_2": cusp_dim(2 * p - 2),
        "E_pm1_sq_minus_E_2pm2_is_nonzero_cusp_form": any(c != 0 for c in e_cusp),
        "v_cusp_E_pm1_sq_minus_E_2pm2": vp_ser(e_cusp, p),
    }

    # --- (b) third-wall candidates ---
    wallL: List[Optional[Series]] = [L[m] if m % M1 == 0 else None for m in range(m_lim + 1)]
    wallexp = exp_neg(wallL, p, m_lim)

    def cand(m: int) -> dict:
        lin_m = smul(-pf, L[m])
        k2 = sadd(T(1, m), T(2, m))
        k3c = sadd(k2, T(3, m))
        k4c = sadd(k3c, T(4, m))
        wall = wallexp[m] if m % M1 == 0 else sadd(wallexp[m], lin_m)

        def ve(c: Series) -> Optional[int]:
            return vp_ser(sadd(Psi[m], smul(Fraction(-1), c)), p)
        return {
            "m": m,
            "v_Psi": vp_ser(Psi[m], p),
            "v_err_linear": ve(lin_m),
            "v_err_wall_sublattice_exp": ve(wall),
            "v_err_k_le_2": ve(k2),
            "v_err_k_le_3": ve(k3c),
            "v_err_k_le_4": ve(k4c),
        }
    cands = [cand(m) for m in range(1, m_lim + 1)]
    # explicit M3 cubic test: -p L_M3 + p^2 L_M1 L_M2 - (p^3/6) L_M1^3
    c3 = sadd(smul(-pf, L[M3]), smul(Fraction(p * p), smulq(L[M1], L[M2])),
              smul(Fraction(-p ** 3, 6), smulq(L[M1], smulq(L[M1], L[M1]))))
    v_c3 = vp_ser(sadd(Psi[M3], smul(Fraction(-1), c3)), p)
    _req(c3 == wallexp[M3], f"wall-sublattice exp at M3 must equal explicit cubic formula p={p}")
    keys = {1: "v_err_linear", 2: "v_err_k_le_2", 3: "v_err_k_le_3", 4: "v_err_k_le_4"}
    wall_law = {}
    for K in (1, 2, 3):
        fails = [r["m"] for r in cands if not _ok(r[keys[K]])]
        first_fail = fails[0] if fails else None
        _req(first_fail == (K + 1) * M1, f"order-{K} truncation must first fail at wall {(K + 1) * M1}, p={p}")
        row = cands[(K + 1) * M1 - 1]
        _req(row[keys[K]] == 0 or (K == 1 and row[keys[K]] <= 0), f"wall unit residue p={p} K={K}")
        _req(_ok(row[keys[K + 1]]), f"order-{K + 1} truncation must restore mod p at wall p={p}")
        wall_law[f"wall_{K + 1}_at_m_{(K + 1) * M1}"] = {
            "first_fail_order_le_K": first_fail, "v_err_order_le_K": row[keys[K]],
            "v_err_order_le_K_plus_1": row[keys[K + 1]]}
    m3 = {
        "M3": M3, "M4": M4, "wall_law_kth_wall_at_k_times_M1": wall_law,
        "v_Psi_M3": vp_ser(Psi[M3], p),
        "v_err_M3_cubic_wall_formula": v_c3,
        "M3_row": cands[M3 - 1], "M4_row": cands[M4 - 1],
        "first_m_with_v_Psi": first_pole,
        "wall_sublattice_law_holds_mod_p_at_m": [r["m"] for r in cands if _ok(r["v_err_wall_sublattice_exp"])],
        "k_le_2_holds_mod_p_at_m": [r["m"] for r in cands if _ok(r["v_err_k_le_2"])],
        "k_le_3_holds_mod_p_at_m": [r["m"] for r in cands if _ok(r["v_err_k_le_3"])],
        "k_le_4_holds_mod_p_at_m": [r["m"] for r in cands if _ok(r["v_err_k_le_4"])],
    }
    return {"p": p, "M1": M1, "M2": M2, "parallel_shift_all_m": shift,
            "second_wall": m2, "third_wall": m3, "profile": profile, "candidate_rows": cands,
            "_L": L, "_Psi": Psi}


def lean_data(B: List[Fraction], p: int) -> dict:
    """Integer inputs for the Lean kernel certificate (Lean recomputes everything else)."""
    M1, M2 = (p - 1) // 2, p - 1
    N = 2 * M2
    Dn = 1
    for j in range(N + 1):
        Dn = Dn * B[j].denominator // math.gcd(Dn, B[j].denominator)
    bnum = [int(B[j] * Dn) for j in range(N + 1)]
    S = 1
    for k in range(1, M2 + 1):
        d = (B[2 * k] / (2 * k * math.factorial(2 * k))).denominator
        d = d * math.factorial(2 * k) // math.gcd(d, math.factorial(2 * k))
        S = S * d // math.gcd(S, d)
    e = int(vp_int(2 * math.factorial(M2) * S ** M2, p))
    # independent integer replay of the Lean computation (Miller recurrence, scaled)
    Q = LEAN_QMAX
    ell = [None] + [[int(c * S) for c in L_series(B, k, Q)] for k in range(1, M2 + 1)]
    _req(all(Fraction(int(c * S)) == c * S for k in range(1, M2 + 1) for c in L_series(B, k, Q)), "S scaling")

    def conv(a: List[int], b: List[int]) -> List[int]:
        return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(Q + 1)]
    cs = [[1] + [0] * Q]
    for n in range(1, M2 + 1):
        acc = [0] * (Q + 1)
        for k in range(1, n + 1):
            f = k * math.factorial(n - 1) // math.factorial(n - k) * S ** (k - 1)
            t = conv(ell[k], cs[n - k])
            acc = [x + f * y for x, y in zip(acc, t)]
        cs.append([-p * x for x in acc])
    c = cs[M2]
    a2 = 2 * p * math.factorial(M2) * S ** (M2 - 1)
    a1 = p * p * math.factorial(M2) * S ** (M2 - 2)
    sq = conv(ell[M1], ell[M1])
    elin = [2 * x + a2 * y for x, y in zip(c, ell[M2])]
    err = [x - a1 * y for x, y in zip(elin, sq)]
    v_err = min(int(vp_int(x, p)) for x in err if x != 0) - e
    v_lin = min(int(vp_int(x, p)) for x in elin if x != 0) - e
    _req(v_err == 1 and v_lin == 0, f"Lean integer replay valuations p={p}: {v_err} {v_lin}")
    return {"p": p, "M1": M1, "M2": M2, "Q": Q, "Dn": Dn, "bnum": bnum, "S": S, "e": e,
            "v_err_replay": v_err, "v_lin_replay": v_lin}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(Path(__file__).resolve().parent / "PAPER3_M2_CERT.json"))
    ap.add_argument("--emit-lean", default="")
    a = ap.parse_args()
    B = bernoulli_table(4 * max(PRIMES))
    results = {}
    lean = {}
    for p in PRIMES:
        r = analyse_prime(B, p)
        if p in LEAN_PRIMES:
            lean[str(p)] = lean_data(B, p)
        r.pop("_L")
        r.pop("_Psi")
        results[str(p)] = r
    summary = {str(p): {
        "v_err_lin": results[str(p)]["second_wall"]["v_err_linear_only"],
        "v_err_quad": results[str(p)]["second_wall"]["v_err_linear_plus_half_p2_LM1_sq"],
        "v_err_M3_cubic": results[str(p)]["third_wall"]["v_err_M3_cubic_wall_formula"],
        "wall_law": results[str(p)]["third_wall"]["wall_law_kth_wall_at_k_times_M1"],
        "first_m_with_v_Psi": results[str(p)]["third_wall"]["first_m_with_v_Psi"],
    } for p in PRIMES}
    cert = {"schema": "PAPER3-M2_CERT_V1", "QMAX": QMAX, "primes": PRIMES,
            "summary": summary, "results": results,
            "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "all_checks_passed": True}
    payload = json.dumps(cert, indent=1, sort_keys=True) + "\n"
    Path(a.out).write_text(payload, encoding="utf-8")
    if a.emit_lean:
        Path(a.emit_lean).write_text(json.dumps(lean, sort_keys=True), encoding="utf-8")
    print(f"PAPER3_M2_CERT_PASS sha256={hashlib.sha256(payload.encode()).hexdigest()} bytes={len(payload)}")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
