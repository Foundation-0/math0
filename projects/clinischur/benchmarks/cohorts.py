"""Simulated multi-centre plasma cohort. All parameters are assumptions, not measured values.

    y = H s + L (centre + plate + patient factors) + noise

Each assay has unit nuisance variance at discovery sites. Six nuisance factors: reagent lot,
instrument drift, sample handling, systemic inflammation, fasting/circadian state and renal
clearance. Deployment sites multiply the variance of the first four.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

import numpy as np

FACTORS = ("reagent_lot", "instrument_drift", "sample_handling", "inflammation", "fasting", "renal")
#                      centre plate patient
SPLIT = np.array([[0.3, 0.7, 0.0], [0.1, 0.9, 0.0], [0.3, 0.2, 0.5],
                  [0.1, 0.0, 0.9], [0.1, 0.0, 0.9], [0.1, 0.0, 0.9]])
SHIFTED = np.array([True, True, True, True, False, False])


@dataclass(frozen=True)
class Config:
    p: int = 500
    n_signal: int = 40
    n_sentinel: int = 12
    effect_mean: float = 0.25
    effect_sd: float = 0.125
    burden_cv: float = 0.5
    cases_per_hospital: int = 60
    controls_per_hospital: int = 60
    calibration_per_hospital: int = 80
    discovery_hospitals: int = 6
    external_shift: tuple = (2.0, 3.0, 4.0, 5.0)
    external_controls: int = 1500
    external_cases: int = 500
    # Departures used only by the sensitivity analysis.
    batch_scale: float = 1.0             # multiplies batch-type factor variance everywhere
    case_inflammation: float = 0.0       # case/control inflammation imbalance, discovery only
    loading_drift: float = 0.0           # share of nuisance loadings that differ at external sites
    contaminated_share: float = 0.5      # share of signal assays with heavy shared nuisance
    sentinel_communality: float = 0.90
    correlated: bool = True              # False: no shared nuisance at all
    null_nuisance: bool = True           # False: only signal and sentinel assays share nuisance


def make_world(rng, cfg):
    p = cfg.p
    kind = np.zeros(p, dtype=int)                       # 0 null, 1 signal, 2 sentinel
    order = rng.permutation(p)
    signal, sentinel = order[:cfg.n_signal], order[cfg.n_signal:cfg.n_signal + cfg.n_sentinel]
    kind[signal], kind[sentinel] = 1, 2
    comm = rng.beta(2, 4, size=p)
    heavy = signal[:int(round(cfg.contaminated_share * cfg.n_signal))]
    comm[heavy] = rng.beta(8, 2, size=heavy.size)
    comm[sentinel] = cfg.sentinel_communality
    if not cfg.correlated:
        comm[:] = 0.0
    if not cfg.null_nuisance:
        comm[kind == 0] = 0.0

    def directions():
        w = rng.gamma(0.5, size=(p, len(FACTORS))) + 1e-9
        d = np.sqrt(w / w.sum(axis=1, keepdims=True)) * rng.choice([-1.0, 1.0], size=w.shape, p=[0.3, 0.7])
        d[sentinel] = 0.0
        d[sentinel, np.arange(sentinel.size) % len(FACTORS)] = 1.0
        return d

    D = directions()
    L = np.sqrt(comm)[:, None] * D
    H = np.zeros((p, 3))
    size = np.abs(rng.normal(cfg.effect_mean, cfg.effect_sd, size=cfg.n_signal))
    sign = rng.choice([-1.0, 1.0], size=cfg.n_signal, p=[0.15, 0.85])
    mult = np.full((cfg.n_signal, 3), 0.6)
    mult[np.arange(cfg.n_signal), rng.integers(0, 3, size=cfg.n_signal)] = 1.8
    H[signal] = (size * sign)[:, None] * mult
    cost = np.round(np.clip(rng.lognormal(np.log(25), 0.7, size=p), 5, 150), 2)
    L_ext = L
    if cfg.loading_drift > 0:
        a = cfg.loading_drift
        L_ext = np.sqrt(1 - a) * L + np.sqrt(a) * np.sqrt(comm)[:, None] * directions()
    return {"L": L, "L_ext": L_ext, "sigma2": 1 - comm, "H": H, "cost": cost, "kind": kind,
            "sigma_S": np.eye(3) * (1 + cfg.burden_cv ** 2) / 3}


def factor_variance(cfg, shift=1.0):
    v = np.ones(len(FACTORS))
    v[:3] *= cfg.batch_scale
    return np.where(SHIFTED, v * shift, v)


def true_nuisance(world, cfg, shift=1.0, external=False):
    L = world["L_ext"] if external else world["L"]
    return np.diag(world["sigma2"]) + (L * factor_variance(cfg, shift)) @ L.T


def sample(rng, world, cfg, subtype, plate_size, shift=1.0, external=False, imbalance=0.0):
    """One centre. Patients are randomised to plates."""
    n = subtype.size
    sd = np.sqrt(factor_variance(cfg, shift)[:, None] * SPLIT)
    plate = np.arange(n) // plate_size
    f = sd[:, 0] * rng.standard_normal(len(FACTORS))
    f = f + (sd[:, 1] * rng.standard_normal((plate.max() + 1, len(FACTORS))))[plate]
    f = f + sd[:, 2] * rng.standard_normal((n, len(FACTORS)))
    f[:, 3] += imbalance * (subtype > 0)
    shape = 1 / cfg.burden_cv ** 2
    burden = rng.gamma(shape, 1 / shape, size=n)
    S = np.zeros((n, 3))
    S[np.arange(n), np.maximum(subtype - 1, 0)] = burden * (subtype > 0)
    L = world["L_ext"] if external else world["L"]
    X = S @ world["H"].T + f @ L.T + rng.standard_normal((n, cfg.p)) * np.sqrt(world["sigma2"])
    return X, plate


def _labels(rng, controls, cases):
    y = np.concatenate([np.zeros(controls, dtype=int), rng.integers(1, 4, size=cases)])
    return rng.permutation(y)


def discovery(rng, world, cfg):
    """Case/control study plus healthy calibration plates at every discovery hospital."""
    X, sub, hosp, plate, calib = [], [], [], [], []
    offset = 0
    for h in range(cfg.discovery_hospitals):
        y = _labels(rng, cfg.controls_per_hospital, cfg.cases_per_hospital)
        # The calibration plates share the hospital effect, so draw both sets as one centre.
        full = np.concatenate([y, np.zeros(cfg.calibration_per_hospital, dtype=int)])
        x, pl = sample(rng, world, cfg, full, 12, imbalance=cfg.case_inflammation)
        X.append(x), sub.append(full), hosp.append(np.full(full.size, h)), plate.append(pl + offset)
        calib.append(np.arange(full.size) >= y.size)
        offset += pl.max() + 1
    return {"X": np.vstack(X), "subtype": np.concatenate(sub), "hospital": np.concatenate(hosp),
            "plate": np.concatenate(plate), "calibration": np.concatenate(calib)}


def external(rng, world, cfg):
    out = []
    for shift in cfg.external_shift:
        y = _labels(rng, cfg.external_controls, cfg.external_cases)
        x, _ = sample(rng, world, cfg, y, 20, shift=shift, external=True)
        out.append({"X": x, "subtype": y, "shift": shift})
    return out


def variant(**changes):
    return replace(Config(), **changes)
