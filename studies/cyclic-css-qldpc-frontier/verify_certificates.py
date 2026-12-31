"""Fast replay of every shipped certificate. Standard library only.

Rebuilds H_X and H_Z from each certificates/<name>.json matrix block and
re-checks, with exact GF(2) arithmetic:

  1. CSS orthogonality: every X row meets every Z row in an even overlap.
  2. Exact row weights against the stated maximum row weight w.
  3. Exact GF(2) ranks, giving k = n - rank(H_X) - rank(H_Z).
  4. Each minimum-weight logical witness in data/X/support and
     data/Z/support: exact weight d, zero syndrome against the opposite
     check matrix, and membership outside the same-type stabilizer rowspace.
  5. Consistency of the stated lower/upper distance bounds with d.

The headline parameter points are pinned below; the remaining control
codes are checked for internal consistency against their own metrics.
The exhaustive lower-bound searches that produced the stated bounds are
not re-run here; see verify_qldpc_codes.py for the full reproduction.

Usage: python3 -I -B verify_certificates.py
"""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates"

# name -> (n, k, d, w) for the headline results and the Gross control.
PINNED = {
    "P14": (168, 28, 9, 6),
    "P17": (204, 34, 10, 6),
    "P24": (288, 48, 11, 6),
    "Q20": (160, 44, 10, 8),
    "Gross": (144, 12, 12, 6),
}

# Remaining shipped controls, checked for internal consistency only.
CONTROLS = ["BB72", "BB90", "BB108", "BB288", "S6", "S9", "S10", "S11", "S12", "S18"]


class VerificationError(Exception):
    """Raised when an exact verification check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def to_mask(row):
    m = 0
    for j in row:
        m |= 1 << j
    return m


def echelon(rows):
    """GF(2) row echelon basis as {pivot_bit: row_mask}."""
    basis = {}
    for v in rows:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return basis


def in_rowspace(v, basis):
    while v:
        p = v.bit_length() - 1
        if p not in basis:
            return False
        v ^= basis[p]
    return True


def verify(name, pinned):
    path = CERT / f"{name}.json"
    require(path.exists(), f"{name}: certificate missing")
    cert = json.loads(path.read_text())
    mas = cert["matrix_and_schedule"]
    metrics = cert["metrics"]
    n = mas["n"]
    X, Z = mas["X"], mas["Z"]
    rows = X + Z

    require(all(len(set(r)) == len(r) for r in rows), f"{name}: duplicate index in row")
    require(all(0 <= q < n for r in rows for q in r), f"{name}: index out of range")

    w = metrics["w"]
    weights = {len(r) for r in rows}
    require(max(weights) == w and min(weights) >= 2,
            f"{name}: row weights {sorted(weights)} inconsistent with stated w={w}")
    if pinned is not None:
        # headline codes are exactly regular: every row has weight w
        require(weights == {w}, f"{name}: row weights {sorted(weights)} != {{{w}}}")

    Xm = [to_mask(r) for r in X]
    Zm = [to_mask(r) for r in Z]
    bad = sum(1 for a in Xm for b in Zm if (a & b).bit_count() % 2)
    require(bad == 0, f"{name}: CSS orthogonality violated in {bad} row pairs")

    rx, rz = len(echelon(Xm)), len(echelon(Zm))
    k = n - rx - rz
    require([rx, rz] == metrics["ranks"], f"{name}: rank mismatch vs metrics")
    require(k == metrics["k"], f"{name}: k={k} != metrics k={metrics['k']}")

    d = metrics["d"]
    if pinned is not None:
        n0, k0, d0, w0 = pinned
        require((n, k, d, w) == (n0, k0, d0, w0),
                f"{name}: [[{n},{k},{d}]] w={w} != pinned [[{n0},{k0},{d0}]] w={w0}")

    data = cert.get("data", {})
    bx, bz = echelon(Xm), echelon(Zm)
    for sector, opp, own_basis, opp_name, own_name in (
        ("X", Z, bx, "H_Z", "H_X"),
        ("Z", X, bz, "H_X", "H_Z"),
    ):
        sec = data.get(sector)
        require(sec is not None, f"{name}: data.{sector} missing")
        sup = sec.get("support")
        require(sup is not None, f"{name}: data.{sector}.support missing")
        require(len(set(sup)) == len(sup), f"{name}: {sector} witness duplicate index")
        require(all(0 <= q < n for q in sup), f"{name}: {sector} witness out of range")
        require(len(sup) == d, f"{name}: {sector} witness weight {len(sup)} != d={d}")
        v = to_mask(sup)
        require(all((to_mask(r) & v).bit_count() % 2 == 0 for r in opp),
                f"{name}: {sector} witness nonzero syndrome vs {opp_name}")
        require(not in_rowspace(v, own_basis),
                f"{name}: {sector} witness inside rowspace({own_name})")
        require(sec.get("lower") == d and sec.get("upper") == d,
                f"{name}: data.{sector} stated bounds != {d}")

    rot = CERT / f"{name}.rotation.json"
    require(rot.exists(), f"{name}: rotation certificate missing")
    return n, k, d, w, len(X), len(Z)


def main():
    failures = 0
    for name in list(PINNED) + CONTROLS:
        try:
            n, k, d, w, nx, nz = verify(name, PINNED.get(name))
            tag = "pinned" if name in PINNED else "control"
            print(f"{name}: [[{n},{k},{d}]] w={w} rows={nx}/{nz} ({tag}) OK")
        except VerificationError as e:
            failures += 1
            print(f"{name}: FAIL: {e}")
    if failures:
        print(f"RESULT: FAIL ({failures} certificates)")
        return 1
    print(f"RESULT: all {len(PINNED) + len(CONTROLS)} certificates replayed OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
