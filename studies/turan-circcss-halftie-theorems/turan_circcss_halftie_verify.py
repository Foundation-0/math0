"""Exact integer / GF(2) verifier and independent oracle for:
  1. Turan unitary power-sum trace ceiling & Hasse/Ramanujan checks
  2. F_2 block-circulant CSS commutation & BB144 (n=144, rank_x=66, rank_z=66, k=12)
  3. Exact odd-q integer half-tie boundary (q=3329, x=832)

Zero floats, zero bare asserts, zero `/` or `**` operators; safe under
`-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


class ExactMathFail(Exception):
    """Exact-arithmetic or verification refusal with a stable semantic code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(code + ": " + detail)
        self.code = code
        self.detail = detail


# ----------------------------------------------------------------------------- Primary exact core (Turan, Hasse/Paley, BB144, Half-Tie)

def ipow(base: int, k: int) -> int:
    out = 1
    for _ in range(k):
        out = out * base
    return out


def gi_mul(z: tuple, w: tuple) -> tuple:
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def turan_power_sums(pairs: list, r: int, kmax: int) -> dict:
    if r <= 0:
        raise ExactMathFail("BAD_RADIUS", str(r))
    for x, y in pairs:
        if x * x + y * y != r * r:
            raise ExactMathFail("NOT_ON_RADIUS", str((x, y)))
    sums = []
    ceiling_ok = True
    powers = [(1, 0) for _ in pairs]
    for k in range(kmax + 1):
        s_k = sum(2 * z[0] for z in powers)
        sums.append(s_k)
        bound = 2 * len(pairs) * ipow(r, k)
        ceiling_ok = ceiling_ok and s_k * s_k <= bound * bound
        powers = [gi_mul(z, w) for z, w in zip(pairs, powers)]
    return {"sums": sums, "ceiling_ok": ceiling_ok}


def require_ramanujan(p: int, ap: int) -> None:
    if ap * ap > 4 * p:
        raise ExactMathFail("RAMANUJAN_BOUND_VIOLATED", str((p, ap)))


def hasse_ap(p: int) -> int:
    """a_p = p + 1 - #E(F_p) for E: y^2 = x^3 + x + 1 by brute-force point count."""
    squares = [0] * p
    for y in range(p):
        squares[(y * y) % p] += 1
    affine = sum(squares[(x * x * x + x + 1) % p] for x in range(p))
    ap = p - affine
    require_ramanujan(p, ap)
    return ap


def _paley_eigen_cert(A: list, p: int) -> tuple:
    """Exact-integer eigenvalue certificate for a Paley adjacency matrix.

    Checks symmetry, k-regularity, and the entrywise identity
    (2A+I)^2 = p*I + (p-1)*J. Since J annihilates 1^perp, this certifies that
    every nontrivial eigenvalue theta of A satisfies theta^2 + theta - (p-1)/4 = 0
    (discriminant 1 + 4*mu = p), i.e. theta = (-1 +/- sqrt(p))/2.
    """
    n = len(A)
    k = (p - 1) // 2
    symmetric = all(A[i][j] == A[j][i] for i in range(n) for j in range(n))
    regular = all(sum(row) == k for row in A)
    B = [[2 * A[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n)]
    eigen_quadratic = True
    for i in range(n):
        for j in range(n):
            acc = 0
            for m in range(n):
                acc += B[i][m] * B[m][j]
            eigen_quadratic = eigen_quadratic and acc == (p if i == j else 0) + (p - 1)
    return symmetric and regular, eigen_quadratic


def paley_report(p: int) -> dict:
    if p < 5 or p % 4 != 1 or any(p % d == 0 for d in range(2, p)):
        raise ExactMathFail("NOT_PALEY_MODULUS", str(p))
    qr = {(x * x) % p for x in range(1, p)}
    A = [[1 if (j - i) % p in qr else 0 for j in range(p)] for i in range(p)]
    k = len(qr)
    mu = (p - 1) // 4
    A2 = [[sum(A[i][m] * A[m][j] for m in range(p)) for j in range(p)] for i in range(p)]
    srg = all(A2[i][j] + A[i][j] - (mu if i == j else 0) == mu for i in range(p) for j in range(p))
    symmetric_regular, eigen_quadratic = _paley_eigen_cert(A, p)
    # Ramanujan bound |theta| <= 2*sqrt(k-1) for theta = (-1 +/- sqrt(p))/2:
    # (1+sqrt(p))/2 <= 2*sqrt(k-1) <=> (1+sqrt(p))^2 <= 16*(k-1)
    # <=> 2*sqrt(p) <= gap <=> gap >= 0 and 4*p <= gap*gap (exact integers).
    gap = 16 * (k - 1) - p - 1
    return {
        "k": k,
        "srg_identity": srg,
        "symmetric_regular": symmetric_regular,
        "eigen_quadratic_identity": eigen_quadratic,
        "ramanujan": srg and symmetric_regular and eigen_quadratic and gap >= 0 and 4 * p <= gap * gap,
    }


def bb_matrices(l: int, m: int, a_terms: list, b_terms: list) -> tuple:
    """Bivariate-bicycle A, B as 0/1 matrices on Z_l x Z_m; terms are ('x', e) / ('y', e)."""
    n = l * m

    def mono(var: str, e: int) -> list:
        rows = []
        for idx in range(n):
            i, j = idx // m, idx % m
            tgt = ((i + e) % l) * m + j if var == "x" else i * m + (j + e) % m
            rows.append([1 if col == tgt else 0 for col in range(n)])
        return rows

    def poly(terms: list) -> list:
        acc = [[0] * n for _ in range(n)]
        for var, e in terms:
            M = mono(var, e)
            acc = [[(acc[i][j] + M[i][j]) % 2 for j in range(n)] for i in range(n)]
        return acc

    return poly(a_terms), poly(b_terms)


def css_pair(A: list, B: list) -> tuple:
    n = len(A)
    HX = [A[i] + B[i] for i in range(n)]
    HZ = [[B[k][j] for k in range(n)] + [A[k][j] for k in range(n)] for j in range(n)]
    return HX, HZ


def css_nonzero(HX: list, HZ: list) -> int:
    return sum(1 for rx in HX for rz in HZ if sum(x * z for x, z in zip(rx, rz)) % 2)


def require_css(HX: list, HZ: list) -> int:
    bad = css_nonzero(HX, HZ)
    if bad:
        raise ExactMathFail("CSS_COMMUTATION_FAIL", str(bad) + " nonzero entries")
    return len(HX) * len(HZ)


def gf2_rank(rows: list) -> int:
    work = [list(r) for r in rows]
    rank = 0
    ncol = len(work[0])
    for col in range(ncol):
        piv = next((i for i in range(rank, len(work)) if work[i][col]), None)
        if piv is None:
            continue
        work[rank], work[piv] = work[piv], work[rank]
        for i in range(len(work)):
            if i != rank and work[i][col]:
                work[i] = [(x + y) % 2 for x, y in zip(work[i], work[rank])]
        rank += 1
    return rank


def bb144_report() -> dict:
    A, B = bb_matrices(12, 6, [("x", 3), ("y", 1), ("y", 2)], [("y", 3), ("x", 1), ("x", 2)])
    HX, HZ = css_pair(A, B)
    entries = require_css(HX, HZ)
    nonzero = css_nonzero(HX, HZ)
    rx = gf2_rank(HX)
    rz = gf2_rank(HZ)
    return {
        "n": len(HX[0]),
        "rows": len(HX),
        "entries": entries,
        "nonzero": nonzero,
        "row_weights": sorted({sum(r) for r in HX + HZ}),
        "rank_x": rx,
        "rank_z": rz,
        "k": len(HX[0]) - rx - rz,
    }


def naive(q: int, x: int) -> int:
    return (2 * x + q // 2) // q


def plus(q: int, x: int) -> int:
    return (2 * x + (q + 1) // 2) // q


def rhu(q: int, x: int) -> int:
    return (4 * x + q) // (2 * q)


def half_tie_scan(q: int) -> dict:
    if q % 2 == 0:
        raise ExactMathFail("EVEN_MODULUS", str(q))
    if q < 3:
        raise ExactMathFail("BAD_MODULUS", str(q))
    witnesses = [x for x in range(q) if naive(q, x) != plus(q, x)]
    return {
        "witnesses": witnesses,
        "naive_eq_rhu_all": all(naive(q, x) == rhu(q, x) for x in range(q)),
        "plus_eq_rhu_all": all(plus(q, x) == rhu(q, x) for x in range(q)),
    }


def require_half_tie_witness(q: int, x: int) -> tuple:
    if naive(q, x) == plus(q, x):
        raise ExactMathFail("NOT_HALF_TIE_WITNESS", str((q, x)))
    return naive(q, x), plus(q, x)


# ----------------------------------------------------------------------------- Independent algorithmic oracle

def _turan_oracle(pairs: list, r: int, kmax: int) -> dict:
    if r <= 0:
        raise ExactMathFail("BAD_RADIUS", str(r))
    for x, y in pairs:
        if x * x + y * y != r * r:
            raise ExactMathFail("NOT_ON_RADIUS", str((x, y)))
    per = []
    for x, _y in pairs:
        seq = [2, 2 * x]
        while len(seq) <= kmax:
            seq.append(2 * x * seq[-1] - r * r * seq[-2])
        per.append(seq[: kmax + 1])
    sums = [sum(s[k] for s in per) for k in range(kmax + 1)]
    bounds = [2 * len(pairs)]
    while len(bounds) <= kmax:
        bounds.append(bounds[-1] * r)
    ok = all(abs(sums[k]) <= bounds[k] for k in range(kmax + 1))
    return {"sums": sums, "ceiling_ok": ok}


def _modpow(base: int, exp: int, mod: int) -> int:
    result, base = 1, base % mod
    while exp:
        if exp & 1:
            result = result * base % mod
        base = base * base % mod
        exp >>= 1
    return result


def _legendre(v: int, p: int) -> int:
    v %= p
    if v == 0:
        return 0
    return 1 if _modpow(v, (p - 1) >> 1, p) == 1 else -1


def _hasse_oracle(p: int) -> int:
    return -sum(_legendre(x * x * x + x + 1, p) for x in range(p))


def _paley_oracle(p: int) -> dict:
    if p < 5 or p % 4 != 1 or any(p % d == 0 for d in range(2, p)):
        raise ExactMathFail("NOT_PALEY_MODULUS", str(p))
    qr = sorted({x * x % p for x in range(1, p)})
    qrs = set(qr)
    k = (p - 1) >> 1
    lam, mu = (p - 5) >> 2, (p - 1) >> 2
    ok = k * (k - 1 - lam) == (p - 1 - k) * mu
    for d in range(1, p):
        common = sum(1 for s in qr if (s - d) % p in qrs)
        ok = ok and common == (lam if d in qrs else mu)
    A = [[1 if i != j and _legendre(j - i, p) == 1 else 0 for j in range(p)] for i in range(p)]
    symmetric = all(A[i][j] == A[j][i] for i in range(p) for j in range(p))
    regular = all(sum(row) == k for row in A)
    B = [[2 * A[i][j] + (1 if i == j else 0) for j in range(p)] for i in range(p)]
    BT = [[B[m][j] for m in range(p)] for j in range(p)]
    eig_ok = all(
        sum(x * y for x, y in zip(B[i], BT[j])) == (p if i == j else 0) + (p - 1)
        for i in range(p)
        for j in range(p)
    )
    rhs = 16 * (k - 1) - p - 1
    return {
        "k": len(qr),
        "srg_identity": ok and len(qr) == k,
        "symmetric_regular": symmetric and regular,
        "eigen_quadratic_identity": eig_ok,
        "ramanujan": ok and len(qr) == k and symmetric and regular and eig_ok and rhs >= 0 and 4 * p <= rhs * rhs,
    }


def _bb144_oracle() -> dict:
    l, m = 12, 6
    n = l * m

    def sh(var: str, e: int, idx: int) -> int:
        i, j = idx // m, idx % m
        return ((i + e) % l) * m + j if var == "x" else i * m + (j + e) % m

    a_terms = [("x", 3), ("y", 1), ("y", 2)]
    b_terms = [("y", 3), ("x", 1), ("x", 2)]

    def row(terms: list, idx: int) -> int:
        mask = 0
        for var, e in terms:
            mask ^= 1 << sh(var, e, idx)
        return mask

    def col(terms: list, jdx: int) -> int:
        mask = 0
        for k in range(n):
            for var, e in terms:
                if sh(var, e, k) == jdx:
                    mask ^= 1 << k
        return mask

    hx = [row(a_terms, i) | (row(b_terms, i) << n) for i in range(n)]
    hz = [col(b_terms, j) | (col(a_terms, j) << n) for j in range(n)]
    nonzero = sum(1 for x in hx for z in hz if (x & z).bit_count() & 1)

    def rank(rows: list) -> int:
        basis: dict = {}
        for r in rows:
            while r:
                top = r.bit_length() - 1
                if top not in basis:
                    basis[top] = r
                    break
                r ^= basis[top]
        return len(basis)

    rx, rz = rank(hx), rank(hz)
    return {
        "n": 2 * n,
        "rows": len(hx),
        "entries": len(hx) * len(hz),
        "nonzero": nonzero,
        "row_weights": sorted({r.bit_count() for r in hx + hz}),
        "rank_x": rx,
        "rank_z": rz,
        "k": 2 * n - rx - rz,
    }


def _half_tie_oracle(q: int) -> dict:
    if q % 2 == 0:
        raise ExactMathFail("EVEN_MODULUS", str(q))
    if q < 3:
        raise ExactMathFail("BAD_MODULUS", str(q))
    wit = sorted(x for x in {(q - 1) >> 2, (3 * q - 1) >> 2} if 4 * x + 1 in (q, 3 * q) and x < q)

    def rnd(x: int) -> int:
        t, r = (2 * x) // q, (2 * x) % q
        return t + (1 if 2 * r >= q else 0)

    return {
        "witnesses": wit,
        "naive_eq_rhu_all": all(rnd(x) == (2 * x + q // 2) // q for x in range(q)),
        "plus_eq_rhu_all": all(rnd(x) == (2 * x + (q + 1) // 2) // q for x in range(q)),
    }


TURAN_CASES = [([(3, 4), (4, 3), (0, 5), (-5, 0)], 5, 8), ([(5, 12), (12, -5)], 13, 6)]
HASSE_PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43]
PALEY_PRIMES = [13, 17, 29, 37]
HALF_TIE_Q = [3329, 3331, 7681, 12289]


def exact_summary() -> dict:
    return {
        "turan": [turan_power_sums(*t) for t in TURAN_CASES],
        "hasse": {str(p): hasse_ap(p) for p in HASSE_PRIMES},
        "paley": {str(p): paley_report(p) for p in PALEY_PRIMES},
        "bb144": bb144_report(),
        "half_tie": {str(q): half_tie_scan(q) for q in HALF_TIE_Q},
    }


def oracle_summary() -> dict:
    return {
        "turan": [_turan_oracle(*t) for t in TURAN_CASES],
        "hasse": {str(p): _hasse_oracle(p) for p in HASSE_PRIMES},
        "paley": {str(p): _paley_oracle(p) for p in PALEY_PRIMES},
        "bb144": _bb144_oracle(),
        "half_tie": {str(q): _half_tie_oracle(q) for q in HALF_TIE_Q},
    }


def strict_json_eq(a: object, b: object) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def _parse_axioms(stdout: str) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for line in stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("'") and s.endswith("' does not depend on any axioms"):
            name = s[1 : -len("' does not depend on any axioms")]
            out[name] = []
        elif s.startswith("'") and "' depends on axioms: [" in s and s.endswith("]"):
            idx = s.index("' depends on axioms: [")
            name = s[1:idx]
            raw = s[idx + len("' depends on axioms: [") : -1]
            out[name] = sorted(x.strip() for x in raw.split(",") if x.strip())
    return out


def verify_live_lean(study_dir: Path) -> dict:
    lean_bin = shutil.which("lean")
    lake_bin = shutil.which("lake")
    if lean_bin is None or lake_bin is None:
        raise ExactMathFail("LEAN_MISSING", "lean and lake must be on PATH for --live-lean")
    allowed = {"propext", "Quot.sound"}
    with tempfile.TemporaryDirectory() as td:
        proj = Path(td).joinpath("leanproj")
        shutil.copytree(study_dir, proj, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        b_res = subprocess.run([lake_bin, "build"], cwd=proj, capture_output=True, text=True, check=False)
        if b_res.returncode != 0:
            raise ExactMathFail("LAKE_BUILD_FAIL", (b_res.stdout + b_res.stderr)[:300])
        theorems: dict[str, list[str]] = {}
        for mod in ("TuranTrace", "CircCSS", "HalfTie"):
            lc_res = subprocess.run(
                [lake_bin, "env", "leanchecker", "--fresh", mod],
                cwd=proj,
                capture_output=True,
                text=True,
                check=False,
            )
            if lc_res.returncode != 0:
                raise ExactMathFail("LEANCHECKER_FAIL", mod + ": " + (lc_res.stdout + lc_res.stderr)[:200])
            l_res = subprocess.run([lean_bin, mod + ".lean"], cwd=proj, capture_output=True, text=True, check=False)
            if l_res.returncode != 0:
                raise ExactMathFail("LEAN_FILE_FAIL", mod + ": " + (l_res.stdout + l_res.stderr)[:200])
            theorems.update(_parse_axioms(l_res.stdout))
        axiom_union = sorted({ax for axs in theorems.values() for ax in axs})
        forbidden = sorted(set(axiom_union) - allowed)
        if forbidden:
            raise ExactMathFail("FORBIDDEN_AXIOM", ",".join(forbidden))
        if len(theorems) != 43:
            raise ExactMathFail("THEOREM_COUNT_MISMATCH", str(len(theorems)))
        return {
            "live_lean_checked": True,
            "lean_live_mode": "LIVE_LEAN_4_36_0_PASS",
            "theorems_verified": len(theorems),
            "axiom_union": axiom_union,
        }


def run_check(live_lean: bool = False) -> dict:
    core = exact_summary()
    oracle = oracle_summary()
    if not strict_json_eq(core, oracle):
        raise ExactMathFail("ORACLE_MISMATCH", "exact core and independent oracle diverged")
    bb = core["bb144"]
    ht = core["half_tie"]["3329"]
    checks = {
        "exact_vs_oracle_parity": True,
        "turan_ceilings_ok": all(row["ceiling_ok"] for row in core["turan"]),
        "paley_ramanujan_ok": all(row["ramanujan"] for row in core["paley"].values()),
        "bb144_css_exact": bb["n"] == 144 and bb["entries"] == 5184 and bb["nonzero"] == 0 and bb["rank_x"] == 66 and bb["rank_z"] == 66 and bb["k"] == 12,
        "halftie_3329_exact": ht["witnesses"] == [832] and ht["naive_eq_rhu_all"] is True and ht["plus_eq_rhu_all"] is False,
    }
    lean_bundle: dict = {"live_lean_checked": False, "lean_live_mode": "STATIC_ONLY"}
    if live_lean:
        lean_bundle = verify_live_lean(Path(__file__).resolve().parent)
        checks["live_lean_constructive_43"] = lean_bundle["live_lean_checked"]
    overall_pass = all(checks.values())
    if not overall_pass:
        raise ExactMathFail("CHECK_FAILED", json.dumps(checks, sort_keys=True))
    return {
        "schema": "turan_circcss_halftie.v1",
        "overall_pass": overall_pass,
        "checks": checks,
        "summary": core,
        "lean_bundle": lean_bundle,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Turan trace, CircCSS/BB144, and HalfTie theorems.")
    parser.add_argument("--check", action="store_true", help="Run exact verification checks")
    parser.add_argument("--live-lean", action="store_true", help="Also run Lean 4.36.0 lake build and leanchecker")
    args = parser.parse_args(argv)
    if not args.check:
        parser.print_help()
        return 2
    payload = run_check(live_lean=args.live_lean)
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
