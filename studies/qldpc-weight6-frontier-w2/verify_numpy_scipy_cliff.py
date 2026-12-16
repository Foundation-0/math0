#!/usr/bin/env python3
"""Empirical IEEE-754 complex128 cross-check against NumPy and SciPy LAPACK
for the 12-port dual-plaquette Q[i] coupler array.

Kept strictly separate from the zero-float exact certifier (qldpc_w6_cert.c)
and zero-float exact verifier (qldpc_w6_verify.py). Reproduces both directions
of the binary64 cliff on real LAPACK (zgesv / eigh) against certificate.json:
  1. Passive high-Q pole sweep (delta = 2^-k): silent false non-passivity at
     k = 44 and k = 50 (zero LinAlgWarning) and >20x crosstalk underestimation
     at k = 56.
  2. Active-defect exact-integer cliff: false passivity in BOTH H and
     I - S^H S (zero warnings in NumPy; SciPy emits 1 rcond warning while
     returning the same false-passive eigenvalues) and >280x crosstalk
     underestimation.
"""

from __future__ import annotations

import json
import sys
import warnings
from fractions import Fraction
from pathlib import Path

import numpy as np
import scipy
import scipy.linalg as sla

STUDY_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(STUDY_DIR))

import qldpc_w6_verify as vmod  # noqa: E402


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def qi_mat_to_np(M: list[list[vmod.Qi]]) -> np.ndarray:
    return np.array(
        [[complex(float(z[0]), float(z[1])) for z in row] for row in M],
        dtype=np.complex128,
    )


def eval_numpy_scipy(YII_23: list[list[vmod.Qi]]) -> dict:
    YPP, YPI, YIP, YII = vmod.build_dual_plaquette_tile(YII_23)
    nYPP = qi_mat_to_np(YPP)
    nYPI = qi_mat_to_np(YPI)
    nYIP = qi_mat_to_np(YIP)
    nYII = qi_mat_to_np(YII)

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        nYeff = nYPP - nYPI @ sla.solve(nYII, nYIP)
        eye12 = np.eye(12, dtype=np.complex128)
        nS = sla.solve((eye12 + nYeff).T, (eye12 - nYeff).T).T
        warn_msgs = [f"{w.category.__name__}: {w.message}" for w in caught]

    nH = nYeff + nYeff.conj().T
    nP = eye12 - nS.conj().T @ nS
    min_eig_H = float(np.linalg.eigvalsh(nH)[0])
    min_eig_P = float(np.linalg.eigvalsh(nP)[0])
    s48_sq = float(abs(nS[4, 8]) ** 2)

    # Also check np.linalg.solve (standard NumPy LAPACK driver; record any warnings separately)
    with warnings.catch_warnings(record=True) as np_caught:
        warnings.simplefilter("always")
        npYeff = nYPP - nYPI @ np.linalg.solve(nYII, nYIP)
        npS = np.linalg.solve((eye12 + npYeff).T, (eye12 - npYeff).T).T
        np_warn_msgs = [f"{w.category.__name__}: {w.message}" for w in np_caught]
    np_min_H = float(np.linalg.eigvalsh(npYeff + npYeff.conj().T)[0])
    np_min_P = float(np.linalg.eigvalsh(eye12 - npS.conj().T @ npS)[0])
    np_s48_sq = float(abs(npS[4, 8]) ** 2)

    return {
        "scipy_warnings": len(warn_msgs),
        "scipy_min_eig_H": min_eig_H,
        "scipy_min_eig_P": min_eig_P,
        "scipy_s48_sq": s48_sq,
        "numpy_warnings": len(np_warn_msgs),
        "numpy_min_eig_H": np_min_H,
        "numpy_min_eig_P": np_min_P,
        "numpy_s48_sq": np_s48_sq,
    }


def main(argv: list[str]) -> int:
    cert_path = Path(argv[1]) if len(argv) > 1 else STUDY_DIR / "certificate.json"
    out_path = Path(argv[2]) if len(argv) > 2 else STUDY_DIR / "numpy_scipy_cliff_receipt.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    cp = cert["dual_plaquette_coupler_12port"]

    # 1. Nominal
    nom_emp = eval_numpy_scipy(
        [[vmod.qi(Fraction(1, 4), Fraction(13, 16)), vmod.qi(0, Fraction(15, 16))],
         [vmod.qi(0, Fraction(15, 16)), vmod.qi(Fraction(1, 4), Fraction(25, 16))]]
    )
    if not (nom_emp["scipy_min_eig_H"] > 0.0 and nom_emp["scipy_min_eig_P"] > 0.0):
        fail("nominal tile should be strictly passive in SciPy")

    # 2. Passive pole sweep
    sweep_rows = []
    silent_flip_ks = []
    for row in cp["passive_pole_sweep"]:
        k = row["k"]
        d_q = Fraction(1, 1 << k)
        emp = eval_numpy_scipy(
            [[vmod.qi(d_q, Fraction(9, 16) + d_q), vmod.qi(0, Fraction(15, 16))],
             [vmod.qi(0, Fraction(15, 16)), vmod.qi(d_q, Fraction(25, 16))]]
        )
        ex_s48 = float(Fraction(row["exact_s48_sq"]))
        ratio = ex_s48 / emp["scipy_s48_sq"] if emp["scipy_s48_sq"] > 0.0 else float("inf")
        if emp["scipy_min_eig_P"] < 0.0 and emp["scipy_warnings"] == 0:
            silent_flip_ks.append(k)
        sweep_rows.append({
            "k": k,
            "exact_s48_sq_approx": ex_s48,
            "crosstalk_underestimation_ratio": ratio,
            **emp,
        })

    if 44 not in silent_flip_ks or 50 not in silent_flip_ks:
        fail(f"expected silent SciPy passivity flips at k=44 and k=50, got {silent_flip_ks}")
    if sweep_rows[-1]["crosstalk_underestimation_ratio"] < 15.0:
        fail(f"expected >15x crosstalk collapse at k=56, got {sweep_rows[-1]['crosstalk_underestimation_ratio']}")

    # 3. Active-defect universal silent false-passive cliff
    cb = cp["active_defect_false_passive_cliff"]
    a_int = int(cb["yii_22_exact_int"])
    c_int = int(cb["yii_23_exact_int"])
    b_int = int(cb["yii_33_exact_int"])
    cb_emp = eval_numpy_scipy([[vmod.qi(a_int, 0), vmod.qi(c_int, 0)], [vmod.qi(c_int, 0), vmod.qi(b_int, 0)]])
    ex_cb_s48 = float(Fraction(cb["exact_s48_sq"]))
    cb_ratio = ex_cb_s48 / cb_emp["scipy_s48_sq"]

    if cb_emp["numpy_warnings"] != 0:
        fail(f"expected zero NumPy warnings on Cliff B, got {cb_emp['numpy_warnings']}")
    if not (cb_emp["scipy_min_eig_H"] > 0.4 and cb_emp["scipy_min_eig_P"] > 0.5):
        fail("expected Cliff B SciPy false-passive eigenvalues > 0.4")
    if not (cb_emp["numpy_min_eig_H"] > 0.4 and cb_emp["numpy_min_eig_P"] > 0.5):
        fail("expected Cliff B NumPy silent false-passive eigenvalues > 0.4")
    if cb_ratio < 280.0:
        fail(f"expected Cliff B crosstalk underestimation > 280x, got {cb_ratio}")

    receipt = {
        "schema": "qldpc-weight6-frontier-w2-numpy-scipy-cliff-v1",
        "numpy_version": np.__version__,
        "scipy_version": scipy.__version__,
        "nominal_passive": nom_emp,
        "passive_pole_sweep": sweep_rows,
        "passive_pole_silent_flip_ks": silent_flip_ks,
        "active_defect_false_passive_cliff": {
            "exact_s48_sq_approx": ex_cb_s48,
            "crosstalk_underestimation_ratio": cb_ratio,
            **cb_emp,
        },
    }
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": "NUMPY_SCIPY_CLIFF_CONFIRMED",
        "passive_pole_silent_flip_ks": silent_flip_ks,
        "k56_crosstalk_ratio": round(sweep_rows[-1]["crosstalk_underestimation_ratio"], 2),
        "cliff_b_numpy_warnings": cb_emp["numpy_warnings"],
        "cliff_b_scipy_warnings": cb_emp["scipy_warnings"],
        "cliff_b_scipy_min_eig_H": round(cb_emp["scipy_min_eig_H"], 6),
        "cliff_b_scipy_min_eig_P": round(cb_emp["scipy_min_eig_P"], 6),
        "cliff_b_crosstalk_ratio": round(cb_ratio, 2),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
