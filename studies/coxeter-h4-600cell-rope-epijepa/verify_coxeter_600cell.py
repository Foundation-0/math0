#!/usr/bin/env python3
"""Coxeter H4 600-Cell / V720 / RoPE-Hopf / EpiJEPA Pure-Q Exact Oracle & Lean 4.36.0 Verifier.

Zero-float (`int`, `Fraction`, `math.isqrt` only), zero bare `assert`s,
zero `unix_home_path` leaks, LF-only, deterministic `coxeter_600cell_certificate.json` +
`REPORT.md` generation (`--write`) and strict disk re-derivation (`--check`).
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from fractions import Fraction
from pathlib import Path


class VerifyError(Exception):
    """Raised when any mathematical, hardware, Lean, or hygiene invariant fails."""


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


def int_pow(base: int, exp: int) -> int:
    require_ok(type(base) is int and type(exp) is int, "int_pow requires strict int args")
    require_ok(exp >= 0, "int_pow requires nonneg exponent")
    acc = 1
    factor = base
    n = exp
    while n > 0:
        if n % 2 == 1:
            acc = acc * factor
        n = n // 2
        if n > 0:
            factor = factor * factor
    return acc


def frac_pow(base: Fraction, exp: int) -> Fraction:
    require_ok(isinstance(base, Fraction), "frac_pow requires Fraction base")
    return Fraction(int_pow(base.numerator, exp), int_pow(base.denominator, exp))


def parse_bounded_int(raw: str, max_digits: int = 24) -> int:
    require_ok(type(raw) is str, "Integer literal must be str")
    s = raw.strip()
    require_ok(len(s) > 0, "Empty integer literal")
    body = s[1:] if s[0] in "+-" else s
    require_ok(len(body) > 0 and body.isascii() and body.isdigit(), f"Non-digit integer literal: {raw!r}")
    require_ok(len(body) <= max_digits, f"Integer literal exceeds max_digits={max_digits}")
    return int(s)


def _strict_int_eq(val: object, expected: int) -> bool:
    return type(val) is int and val == expected


def read_utf8_no_crlf(path: Path) -> str:
    raw = path.read_bytes()
    require_ok(not raw.startswith(b"\x7fELF"), f"ELF binary forbidden in {path.name}")
    require_ok(b"\r" not in raw, f"CR byte forbidden in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerifyError(f"Invalid UTF-8 in {path.name}: {exc}") from exc


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def _reject_dup_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out = {}
    for k, v in pairs:
        require_ok(k not in out, f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_bad_constant(tok: str) -> object:
    raise VerifyError(f"Forbidden JSON constant: {tok!r}")


def load_json_strict(text: str) -> object:
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_bad_constant,
        )
    except json.JSONDecodeError as exc:
        raise VerifyError(f"Invalid JSON: {exc}") from exc


def dumps_json_canonical(obj: object) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n"


def strict_json_eq(a: object, b: object) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b):
            return False
        for k, va in a.items():
            if k not in b or not strict_json_eq(va, b[k]):
                return False
        return True
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def atomic_write_text(path: Path, content: str) -> None:
    require_ok("\r" not in content, f"CR forbidden when writing {path.name}")
    parent = path.parent
    dir_fd = os.open(str(parent), os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        tmp_name = f".{path.name}.tmp.{os.getpid()}"
        tmp_path = parent.joinpath(tmp_name)
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
        fd = os.open(tmp_name, flags, 0o644, dir_fd=dir_fd)
        try:
            os.write(fd, content.encode("utf-8"))
        finally:
            os.close(fd)
        os.replace(str(tmp_path), str(path))
    finally:
        os.close(dir_fd)


# ===========================================================================
# Specification Constants, SHA-256 Lock, & Theorem Inventory
# ===========================================================================

SPEC_FILENAME = "coxeter_600cell_spec.md"
CERT_FILENAME = "coxeter_600cell_certificate.json"
REPORT_FILENAME = "REPORT.md"
SPEC_SHA256 = "2096eb5e8f0e4011b41c2cffcc76db177462495198a4f482c7f6501de72f35aa"

# ===========================================================================
# Exact Constants & Theorem Inventory
# ===========================================================================

EXPECTED_CONSTANTS = {
    "v120AxisCount": 8,
    "v120HypercubeCount": 16,
    "v120GoldenCount": 96,
    "v120TotalCount": 120,
    "v120AntipodalAxes": 60,
    "v120NearestNeighbors": 12,
    "v120CellCount": 600,
    "v720UnionCount": 720,
    "c4Table1Bits": 528,
    "c4Table1Bytes": 66,
    "cacheLineBytes": 64,
    "v720PacketBits": 512,
    "v720PacketBytes": 64,
    "v720IndexBits": 10,
    "v720RadiusBits": 6,
    "warpLanes": 32,
    "silikernelsRegCap": 48,
    "lutAxisMajorRegs": 60,
    "lutTransposedRegs": 2,
    "lutPressureFactor": 30,
    "covV120Cos2LoNum": 8567,
    "covV120Cos2HiNum": 8568,
    "pack18Cos2LoNum": 9045,
    "pack18Cos2HiNum": 9046,
    "covV720Cos2LoNum": 9423,
    "covV720Cos2HiNum": 9424,
    "angle136Cos2LoNum": 9447,
    "cos2BracketDen": 10000,
    "chordUnderestimateMinPct": 123,
    "kashiSexagesimalR": 60,
    "kashiBoundB": 2,
    "kashiContractionDen": 225,
}

EXPECTED_THEOREMS = [
    "zphi_ring_laws_and_golden_identity",
    "v120_cardinality_strata_and_unit_norm",
    "v120_binary_icosahedral_2I_closure_and_generators",
    "v120_nearest_neighbor_packing_cos36_and_half_angle_18",
    "v120_tetrahedral_cell_and_circumcenter_covering_radius",
    "v120_covering_strictly_exceeds_packing_obstruction",
    "v720_dual_union_covering_refinement_and_1389_corner_witness",
    "c4_table1_66b_cacheline_misalignment_obstruction",
    "v720_uint16_64b_exact_cacheline_alignment_and_vram_4x",
    "lut60_axis_major_spill_vs_token_transposed_30x_register_bound",
    "c4_v720_codebook_bit_packing_injective_and_bounds",
    "quaternion_rope_two_sided_exact_identity",
    "quaternion_rope_basis_action_and_isometry",
    "hopf_fibration_s3_to_s2_sphere_identity",
    "hopf_left_fiber_invariance_and_right_2beta_doubling",
    "rope_linear_kbias_separation_and_zero_bpw_residual",
    "rope_adjoint_query_key_inner_product_invariance",
    "anna_spherical_chordal_dirichlet_identity",
    "anna_rank1_antipodal_collapse_zero_dirichlet_witness",
    "epijepa_gram_det_rank1_vs_orthogonal_exact_inequality",
    "epijepa_gram_det_4x4_antipodal_witness_separation",
    "heritage_girih_half_zphi_closure_and_v120_bridge",
    "heritage_kashi_rational_chord_and_cubic_contraction",
    "heritage_tusi_couple_sum_difference_and_isoclinic_bridge",
]

FORBIDDEN_AXIOMS = (
    "propext",
    "Classical.choice",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

ALLOWED_STUDY_FILES = {
    "README.md",
    "coxeter_600cell_spec.md",
    "Coxeter600CellHopfEpiJEPA.lean",
    "Coxeter600CellHopfEpiJEPA/Poly.lean",
    "VerifyAxioms.lean",
    "axiom_audit.log",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "verify_coxeter_600cell.py",
    "test_coxeter_600cell.py",
    "coxeter_600cell_certificate.json",
    "REPORT.md",
}

EXPECTED_KILL_GATES = (
    ("G1", "family1_600cell_v720_exact"),
    ("G2", "family2_hardware_and_family3_rope_hopf_exact"),
    ("G3", "family4_anna_epijepa_and_heritage_exact"),
    ("G4", "lean_zero_axiom_r5_and_hygiene"),
)

EXPECTED_R5_COUNT = 30

HOME_NEEDLE = chr(47) + "ho" + "me" + chr(47)
USERS_NEEDLE = chr(47) + "Us" + "ers" + chr(47)

BANNED_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "private",
    "protected",
    "noncomputable",
    "set_option",
    "attribute",
    "instance",
    "notation",
    "variable",
    "include",
    "open",
    "export",
    "run_cmd",
    "run_elab",
    "#eval",
    "omega",
    "simp",
    "dsimp",
    "decide",
    "ac_rfl",
    "macro",
    "macro_rules",
    "elab",
    "syntax",
    "opaque",
    "grind",
    "Grind",
    "meta",
    "addDecl",
    "dbg_trace",
    "@[",
)


# ===========================================================================
# Exact Z[phi] Ring (Zero Floats)
# ===========================================================================

class ZPhi:
    """Exact element a + b*phi in Z[phi], with phi^2 = phi + 1."""

    __slots__ = ("a", "b")

    def __init__(self, a: int, b: int = 0) -> None:
        require_ok(type(a) is int and type(b) is int, "ZPhi coordinates must be strict int")
        self.a = a
        self.b = b

    def __add__(self, other: ZPhi) -> ZPhi:
        return ZPhi(self.a + other.a, self.b + other.b)

    def __sub__(self, other: ZPhi) -> ZPhi:
        return ZPhi(self.a - other.a, self.b - other.b)

    def __neg__(self) -> ZPhi:
        return ZPhi(-self.a, -self.b)

    def __mul__(self, other: ZPhi) -> ZPhi:
        return ZPhi(
            self.a * other.a + self.b * other.b,
            self.a * other.b + self.b * other.a + self.b * other.b,
        )

    def scale(self, k: int) -> ZPhi:
        return ZPhi(k * self.a, k * self.b)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ZPhi):
            return False
        return self.a == other.a and self.b == other.b

    def __hash__(self) -> int:
        return hash((self.a, self.b))

    def sign(self) -> int:
        x = 2 * self.a + self.b
        y = self.b
        if x == 0 and y == 0:
            return 0
        if x >= 0 and y >= 0:
            return 1
        if x <= 0 and y <= 0:
            return -1
        if x > 0:
            return 1 if x * x > 5 * y * y else -1
        return 1 if 5 * y * y > x * x else -1

    def is_pos(self) -> bool:
        return self.sign() > 0

    def is_nonneg(self) -> bool:
        return self.sign() >= 0


Z0 = ZPhi(0, 0)
Z1 = ZPhi(1, 0)
Z2 = ZPhi(2, 0)
ZPHI = ZPhi(0, 1)
ZPHI_INV = ZPhi(-1, 1)


def _zphi_sign_ab(a: int, b: int) -> int:
    x = 2 * a + b
    y = b
    if x == 0 and y == 0:
        return 0
    if x >= 0 and y >= 0:
        return 1
    if x <= 0 and y <= 0:
        return -1
    if x > 0:
        return 1 if x * x > 5 * y * y else -1
    return 1 if 5 * y * y > x * x else -1


class ZPhiSqrt2:
    """Exact element p + q*sqrt(2) in Z[phi, sqrt(2)], zero floats or divisions."""

    __slots__ = ("p", "q")

    def __init__(self, p: ZPhi, q: ZPhi) -> None:
        require_ok(isinstance(p, ZPhi) and isinstance(q, ZPhi), "ZPhiSqrt2 coordinates must be ZPhi")
        self.p = p
        self.q = q

    def __add__(self, other: ZPhiSqrt2) -> ZPhiSqrt2:
        return ZPhiSqrt2(self.p + other.p, self.q + other.q)

    def __sub__(self, other: ZPhiSqrt2) -> ZPhiSqrt2:
        return ZPhiSqrt2(self.p - other.p, self.q - other.q)

    def __neg__(self) -> ZPhiSqrt2:
        return ZPhiSqrt2(-self.p, -self.q)

    def __mul__(self, other: ZPhiSqrt2) -> ZPhiSqrt2:
        return ZPhiSqrt2(
            self.p * other.p + (self.q * other.q).scale(2),
            self.p * other.q + self.q * other.p,
        )

    def scale(self, k: int) -> ZPhiSqrt2:
        return ZPhiSqrt2(self.p.scale(k), self.q.scale(k))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ZPhiSqrt2):
            return False
        return self.p == other.p and self.q == other.q

    def sign(self) -> int:
        sp = self.p.sign()
        sq = self.q.sign()
        if sp == 0 and sq == 0:
            return 0
        if sp >= 0 and sq >= 0:
            return 1
        if sp <= 0 and sq <= 0:
            return -1
        diff = self.p * self.p - (self.q * self.q).scale(2)
        if sp > 0:
            return 1 if diff.is_pos() else -1
        return -1 if diff.is_pos() else 1

    def is_pos(self) -> bool:
        return self.sign() > 0

    def is_nonneg(self) -> bool:
        return self.sign() >= 0


def zphisqrt2_dot4(
    u: tuple[ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2],
    v: tuple[ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2],
) -> ZPhiSqrt2:
    return (u[0] * v[0] + u[1] * v[1]) + (u[2] * v[2] + u[3] * v[3])


def zphisqrt2_dot4_zphi(
    u: tuple[ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2],
    v: tuple[ZPhi, ZPhi, ZPhi, ZPhi],
) -> ZPhiSqrt2:
    p_acc = (u[0].p * v[0] + u[1].p * v[1]) + (u[2].p * v[2] + u[3].p * v[3])
    q_acc = (u[0].q * v[0] + u[1].q * v[1]) + (u[2].q * v[2] + u[3].q * v[3])
    return ZPhiSqrt2(p_acc, q_acc)


def zphi_dot4(u: tuple[ZPhi, ZPhi, ZPhi, ZPhi], v: tuple[ZPhi, ZPhi, ZPhi, ZPhi]) -> ZPhi:
    return (u[0] * v[0] + u[1] * v[1]) + (u[2] * v[2] + u[3] * v[3])


def zphi_qmul(u: tuple[ZPhi, ZPhi, ZPhi, ZPhi], v: tuple[ZPhi, ZPhi, ZPhi, ZPhi]) -> tuple[ZPhi, ZPhi, ZPhi, ZPhi]:
    w1, x1, y1, z1 = u
    w2, x2, y2, z2 = v
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def zphi_qmul_half(u: tuple[ZPhi, ZPhi, ZPhi, ZPhi], v: tuple[ZPhi, ZPhi, ZPhi, ZPhi]) -> tuple[ZPhi, ZPhi, ZPhi, ZPhi]:
    p = zphi_qmul(u, v)
    out = []
    for c in p:
        require_ok(c.a % 2 == 0 and c.b % 2 == 0, "Non-even 2I quaternion product")
        out.append(ZPhi(c.a // 2, c.b // 2))
    return (out[0], out[1], out[2], out[3])


def build_v120_x2() -> list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]]:
    verts = []
    for idx in range(4):
        for s in (1, -1):
            row = [Z0, Z0, Z0, Z0]
            row[idx] = ZPhi(2 * s, 0)
            verts.append((row[0], row[1], row[2], row[3]))
    for sw, sx, sy, sz in itertools.product((-1, 1), repeat=4):
        verts.append((ZPhi(sw, 0), ZPhi(sx, 0), ZPhi(sy, 0), ZPhi(sz, 0)))
    even_perms = []
    for perm in itertools.permutations(range(4)):
        inv = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    inv = inv + 1
        if inv % 2 == 0:
            even_perms.append(perm)
    for perm in even_perms:
        for s0, s1, s2 in itertools.product((-1, 1), repeat=3):
            base = (ZPhi(0, s0), ZPhi(s1, 0), ZPhi(-s2, s2), Z0)
            verts.append((base[perm[0]], base[perm[1]], base[perm[2]], base[perm[3]]))
    return verts


# ===========================================================================
# Family 1 Exact Oracle: 600-Cell V120 Covering vs Packing + V720 Refinement
# ===========================================================================

def build_v600_from_v120(
    v120: list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]],
) -> list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]]:
    two_phi = ZPhi(0, 2)
    phi_inv2 = ZPhi(2, -1)
    n = len(v120)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if zphi_dot4(v120[i], v120[j]) == two_phi:
                adj[i].add(j)
                adj[j].add(i)
    v600 = []
    for i in range(n):
        for j in sorted(adj[i]):
            if j <= i:
                continue
            common_ij = adj[i] & adj[j]
            for k in sorted(common_ij):
                if k <= j:
                    continue
                for l in sorted(common_ij & adj[k]):
                    if l <= k:
                        continue
                    s_vec = tuple(v120[i][c] + v120[j][c] + v120[k][c] + v120[l][c] for c in range(4))
                    v600.append(tuple(phi_inv2 * s_vec[c] for c in range(4)))
    return v600


def verify_v120_closure_and_cells(
    v120: list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]],
    gens: tuple[tuple[ZPhi, ZPhi, ZPhi, ZPhi], ...],
    expected_nn: int = 12,
    expected_cells: int = 600,
    max_pack_dot: ZPhi = ZPhi(0, 2),
    expected_cell_norm2: ZPhi = ZPhi(16, 24),
) -> dict[str, int]:
    require_ok(len(v120) == 120, f"V120 cardinality mismatch: {len(v120)}")
    v120_set = set(v120)
    require_ok(len(v120_set) == 120, "V120 contains duplicate vertices")
    for v in v120:
        require_ok(zphi_dot4(v, v) == ZPhi(4, 0), "V120 vertex norm^2 != 4")
        require_ok((-v[0], -v[1], -v[2], -v[3]) in v120_set, "V120 missing antipodal vertex")

    for u in v120:
        for v in v120:
            require_ok(zphi_qmul_half(u, v) in v120_set, "2I quaternion closure failed")

    v0 = v120[0]
    orbit = {v0}
    frontier = [v0]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = zphi_qmul_half(cur, g)
            if nxt not in orbit:
                orbit.add(nxt)
                frontier.append(nxt)
    require_ok(len(orbit) == 120, f"2I generator orbit size != 120: {len(orbit)}")

    two_phi = ZPhi(0, 2)
    adj = [set() for _ in range(120)]
    for i in range(120):
        nn_i = 0
        for j in range(120):
            if i == j:
                continue
            d = zphi_dot4(v120[i], v120[j])
            require_ok((max_pack_dot - d).is_nonneg(), "Non-self V120 dot exceeds packing bound")
            if d == two_phi:
                nn_i = nn_i + 1
                adj[i].add(j)
        require_ok(nn_i == expected_nn, f"Nearest-neighbor degree != {expected_nn}: {nn_i}")
    nn_count = len(adj[0])

    cell_count = 0
    for i in range(120):
        for j in adj[i]:
            if j <= i:
                continue
            common_ij = adj[i] & adj[j]
            for k in common_ij:
                if k <= j:
                    continue
                for l in common_ij & adj[k]:
                    if l <= k:
                        continue
                    s_vec = tuple(v120[i][c] + v120[j][c] + v120[k][c] + v120[l][c] for c in range(4))
                    require_ok(zphi_dot4(s_vec, s_vec) == expected_cell_norm2, "Tetrahedral cell sum norm^2 mismatch")
                    cell_count = cell_count + 1
    require_ok(cell_count == expected_cells, f"Tetrahedral cell count != {expected_cells}: {cell_count}")
    return {
        "v120_count": len(v120),
        "v120_closure_pairs": len(v120) * len(v120),
        "v120_gen_orbit": len(orbit),
        "v120_nn_degree": nn_count,
        "v120_tetrahedral_cells": cell_count,
    }


def verify_chord_ratio_strict_gt(c_cov_hi: int, c_pack_lo: int, den: int, chord_min_pct: int) -> None:
    require_ok(
        (den - c_cov_hi) * den > (den - c_pack_lo) * (chord_min_pct * chord_min_pct),
        "Chord underestimate lower bound failed",
    )


def verify_covering_and_v720_bounds(
    v120: list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]],
    cell: tuple[tuple[ZPhi, ZPhi, ZPhi, ZPhi], ...],
    w_star: tuple[ZPhi, ZPhi, ZPhi, ZPhi],
    cov_lo_num: int = 8567,
    cov_hi_num: int = 8568,
    pack_lo_num: int = 9045,
    pack_hi_num: int = 9046,
    chord_min_pct: int = 123,
    cone_cov_num: ZPhi = ZPhi(2, 3),
    cone_rays: tuple[tuple[ZPhi, ZPhi, ZPhi, ZPhi], ...] | None = None,
) -> dict[str, object]:
    two_phi = ZPhi(0, 2)
    require_ok(len(cell) == 4, "Tetrahedral cell must have 4 vertices")
    for a in range(4):
        for b in range(a + 1, 4):
            require_ok(zphi_dot4(cell[a], cell[b]) == two_phi, "Canonical cell edge dot != 2*phi")

    w_norm2 = zphi_dot4(w_star, w_star)
    require_ok(w_norm2 == ZPhi(8, 8), "Circumcenter witness norm^2 != 8+8*phi")
    max_target = ZPhi(2, 4)
    hit_count = 0
    for v in v120:
        dv = zphi_dot4(w_star, v)
        require_ok((max_target - dv).is_nonneg(), "Circumcenter dot exceeds 2+4*phi")
        if dv == max_target:
            hit_count = hit_count + 1
    require_ok(hit_count == 4, f"Circumcenter maximizing vertices != 4: {hit_count}")

    den = 10000
    require_ok((ZPhi(2, 3).scale(den) - ZPhi(8 * cov_lo_num, 0)).is_pos(), "cos^2(theta_cov) lower bound failed")
    require_ok((ZPhi(8 * cov_hi_num, 0) - ZPhi(2, 3).scale(den)).is_pos(), "cos^2(theta_cov) upper bound failed")
    require_ok((ZPhi(2, 1).scale(den) - ZPhi(4 * pack_lo_num, 0)).is_pos(), "cos^2(18 deg) lower bound failed")
    require_ok((ZPhi(4 * pack_hi_num, 0) - ZPhi(2, 1).scale(den)).is_pos(), "cos^2(18 deg) upper bound failed")
    c_cov_hi = math.isqrt(cov_hi_num * den) + 1
    c_pack_lo = math.isqrt(pack_lo_num * den)
    verify_chord_ratio_strict_gt(c_cov_hi, c_pack_lo, den, chord_min_pct)

    m_edge = tuple(cell[0][c] + cell[1][c] for c in range(4))
    dot_wm = zphi_dot4(w_star, m_edge)
    require_ok(
        ZPhi(10, 0) * (dot_wm * dot_wm) == ZPhi(3, 4) * (w_norm2 * zphi_dot4(m_edge, m_edge)),
        "V720 edge-midpoint cos^2 = (3+4*phi)/10 identity failed",
    )

    rays = (
        (
            w_star,
            m_edge,
            (Z1, Z0, Z0, Z0),
            (ZPhi(3, 0), Z2, Z1, Z0),
            (ZPhi(1, 1), ZPhi(0, 1), Z1, ZPhi(-1, 1)),
        )
        if cone_rays is None
        else cone_rays
    )
    for ray in rays:
        nx = zphi_dot4(ray, ray)
        require_ok(nx.is_pos(), "Cone test ray must be nonzero")
        rhs_cone = cone_cov_num * (nx * ZPhi(4, 0))
        covered = any((ZPhi(8, 0) * (zphi_dot4(ray, v) * zphi_dot4(ray, v)) - rhs_cone).is_nonneg() for v in v120)
        require_ok(covered, "V120 global cone covering bound failed")

    return {
        "w_star_max_dot_hits": hit_count,
        "cov_v120_cos2_bracket_q": [f"{cov_lo_num}/{den}", f"{cov_hi_num}/{den}"],
        "pack_18_cos2_bracket_q": [f"{pack_lo_num}/{den}", f"{pack_hi_num}/{den}"],
        "chord_ratio_lower_pct": chord_min_pct,
        "v120_cone_rays_checked": len(rays),
    }


def verify_machin_taylor_cos2_136(pi_hi_rat: Fraction, target_q: Fraction) -> Fraction:
    atan5_hi = (
        Fraction(1, 5)
        - Fraction(1, 3 * int_pow(5, 3))
        + Fraction(1, 5 * int_pow(5, 5))
        - Fraction(1, 7 * int_pow(5, 7))
        + Fraction(1, 9 * int_pow(5, 9))
    )
    atan239_lo = Fraction(1, 239) - Fraction(1, 3 * int_pow(239, 3))
    pi_machin_hi = 4 * (4 * atan5_hi - atan239_lo)
    require_ok(pi_machin_hi < pi_hi_rat, "Machin pi upper bound failed")
    u_hi = Fraction(34, 225) * pi_hi_rat
    cos2_136_lo = (
        Fraction(1)
        - frac_pow(u_hi, 2) * Fraction(1, 4)
        + frac_pow(u_hi, 4) * Fraction(1, 48)
        - frac_pow(u_hi, 6) * Fraction(1, 1440)
    )
    require_ok(cos2_136_lo > target_q, "Machin+Taylor cos^2(13.6 deg) lower bound failed")
    return cos2_136_lo


def verify_v600_and_v720_voronoi_corner(
    v120: list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]],
    v600: list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]],
    v0: tuple[ZPhi, ZPhi, ZPhi, ZPhi],
    v1: tuple[ZPhi, ZPhi, ZPhi, ZPhi],
    expected_v600: int = 600,
    max_dual_dot: ZPhi = ZPhi(2, 2),
    pack_hi_num: int = 9046,
    v720_lo_num: int = 9423,
    v720_hi_num: int = 9424,
    angle136_num: int = 9447,
    pi_hi_rat: Fraction = Fraction(355, 113),
    q_star_override: tuple[ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2, ZPhiSqrt2] | None = None,
    expected_phi2_norm2: ZPhiSqrt2 | None = None,
) -> dict[str, object]:
    require_ok(len(v600) == expected_v600, f"V600 count mismatch: {len(v600)}")
    v600_set = set(v600)
    require_ok(len(v600_set) == expected_v600, "V600 contains duplicate dual centers")
    require_ok(
        (ZPhi(32, 0) - max_dual_dot * max_dual_dot).is_pos(),
        "V120-V600 Cauchy-Schwarz disjointness bound invalid",
    )

    v120_ints = [
        (v[0].a, v[0].b, v[1].a, v[1].b, v[2].a, v[2].b, v[3].a, v[3].b)
        for v in v120
    ]
    md_a, md_b = max_dual_dot.a, max_dual_dot.b
    pairs_checked = 0
    for u in v600:
        require_ok(zphi_dot4(u, u) == ZPhi(8, 0), "V600 dual center norm^2 != 8")
        u0a, u0b = u[0].a, u[0].b
        u1a, u1b = u[1].a, u[1].b
        u2a, u2b = u[2].a, u[2].b
        u3a, u3b = u[3].a, u[3].b
        hits = 0
        for v0a, v0b, v1a, v1b, v2a, v2b, v3a, v3b in v120_ints:
            da = (
                (u0a * v0a + u0b * v0b)
                + (u1a * v1a + u1b * v1b)
                + (u2a * v2a + u2b * v2b)
                + (u3a * v3a + u3b * v3b)
            )
            db = (
                (u0a * v0b + u0b * v0a + u0b * v0b)
                + (u1a * v1b + u1b * v1a + u1b * v1b)
                + (u2a * v2b + u2b * v2a + u2b * v2b)
                + (u3a * v3b + u3b * v3a + u3b * v3b)
            )
            require_ok(_zphi_sign_ab(md_a - da, md_b - db) >= 0, "V600-V120 dot exceeds 2+2*phi")
            if da == md_a and db == md_b:
                hits = hits + 1
            pairs_checked = pairs_checked + 1
        require_ok(hits == 4, f"V600 dual center V120 hit count != 4: {hits}")

    v720 = [("V120", v) for v in v120] + [("V600", u) for u in v600]

    if q_star_override is None:
        c_a = ZPhiSqrt2(ZPhi(1, 1), ZPhi(0, -1))
        c_b = ZPhiSqrt2(ZPhi(-1, -1), ZPhi(2, 0))
        q_star = tuple(
            c_a * ZPhiSqrt2(v0[i], Z0) + c_b * ZPhiSqrt2(v1[i], Z0)
            for i in range(4)
        )
    else:
        q_star = q_star_override

    lim_120 = ZPhiSqrt2(Z2, Z0)
    lim_600 = ZPhiSqrt2(Z0, Z2)
    v120_hits = 0
    v600_hits = 0
    for tag, pt in v720:
        d = zphisqrt2_dot4_zphi(q_star, pt)
        lim = lim_120 if tag == "V120" else lim_600
        require_ok((lim - d).is_nonneg(), f"qStarV720 dot exceeds unit bound on {tag}")
        if d == lim:
            if tag == "V120":
                v120_hits = v120_hits + 1
            else:
                v600_hits = v600_hits + 1
    require_ok(v120_hits == 1 and v600_hits == 5, f"qStarV720 hit counts != (1,5): ({v120_hits},{v600_hits})")

    q_norm2 = zphisqrt2_dot4(q_star, q_star)
    bridge_target = (
        ZPhiSqrt2(ZPhi(24, 20), ZPhi(-12, -16))
        if expected_phi2_norm2 is None
        else expected_phi2_norm2
    )
    require_ok(
        ZPhiSqrt2(ZPhi(1, 1), Z0) * q_norm2 == bridge_target,
        "qStarV720 norm^2 algebraic bridge failed",
    )

    den = 10000
    require_ok(
        (ZPhiSqrt2(ZPhi(den, 0), Z0) - q_norm2.scale(v720_lo_num)).is_pos(),
        "V720 Voronoi corner lower bracket failed",
    )
    require_ok(
        (q_norm2.scale(v720_hi_num) - ZPhiSqrt2(ZPhi(den, 0), Z0)).is_pos(),
        "V720 Voronoi corner upper bracket failed",
    )

    cos2_136_lo = verify_machin_taylor_cos2_136(pi_hi_rat, Fraction(angle136_num, den))
    require_ok(pack_hi_num < v720_lo_num, "V720 covering cos^2 must strictly exceed cos^2(18 deg)")
    require_ok(v720_hi_num < angle136_num, "V720 covering cos^2 must lie strictly below cos^2(13.6 deg)")

    obstruction_ok = (
        v120_hits == 1
        and v600_hits == 5
        and cos2_136_lo > Fraction(angle136_num, den)
        and v720_hi_num < angle136_num
    )
    return {
        "v600_distinct_count": len(v600_set),
        "v720_union_count": len(v720),
        "v720_disjoint_pairs_checked": pairs_checked,
        "v720_qstar_points_checked": len(v720),
        "v720_qstar_v120_hits": v120_hits,
        "v720_qstar_v600_hits": v600_hits,
        "cov_v720_cos2_bracket_q": [f"{v720_lo_num}/{den}", f"{v720_hi_num}/{den}"],
        "v720_mc_136_obstruction_verified": obstruction_ok,
    }


def verify_family1_600cell_v720() -> dict[str, object]:
    v120 = build_v120_x2()
    v0 = (Z2, Z0, Z0, Z0)
    v1 = (ZPHI, Z1, ZPHI_INV, Z0)
    v2 = (ZPHI, Z0, Z1, ZPHI_INV)
    v3 = (ZPHI, ZPHI_INV, Z0, Z1)
    gens = ((Z0, Z2, Z0, Z0), (Z0, Z0, Z2, Z0), (Z1, Z1, Z1, Z1), v1)
    w_star = (ZPhi(1, 2), Z1, Z1, Z1)
    c_stats = verify_v120_closure_and_cells(v120, gens)
    b_stats = verify_covering_and_v720_bounds(v120, (v0, v1, v2, v3), w_star)
    v600 = build_v600_from_v120(v120)
    v720_stats = verify_v600_and_v720_voronoi_corner(v120, v600, v0, v1)
    out = {}
    out.update(c_stats)
    out.update(b_stats)
    out.update(v720_stats)
    return out


# ===========================================================================
# Family 2 Exact Oracle: Hardware Layout, Cache Alignment, & Register Bounds
# ===========================================================================

def verify_uint16_packing(idx: int, rad: int, packed_override: int | None = None) -> int:
    require_ok(0 <= idx < 1024, "V720 index out of 10-bit range")
    require_ok(0 <= rad < 64, "E3M3 radius out of 6-bit range")
    bit_packed = (rad << 10) | idx
    packed = bit_packed if packed_override is None else packed_override
    require_ok(packed % 1024 == idx and packed // 1024 == rad, "uint16 bit-pack/unpack mismatch")
    return packed


def verify_family2_hardware_layout(
    c4_t1_bits: int = 528,
    v720_idx_bits: int = 10,
    v720_rad_bits: int = 6,
    codebook_size: int = 720,
    cache_line_bytes: int = 64,
    warp_lanes: int = 32,
    antipodal_axes: int = 60,
    reg_cap: int = 48,
    vram_8b_layers: int = 32,
    vram_3b_layers: int = 36,
) -> dict[str, object]:
    require_ok(c4_t1_bits == 16 + 32 * 4 + 32 * 12, "C4 Table 1 bit count mismatch")
    c4_t1_bytes = c4_t1_bits // 8
    require_ok(c4_t1_bytes % cache_line_bytes != 0, "C4 Table 1 must fail cache-line alignment")
    c4_t1_lines = (c4_t1_bytes + cache_line_bytes - 1) // cache_line_bytes
    require_ok(c4_t1_lines == 2, "C4 Table 1 cache lines != 2")
    for k in range(1, 32):
        require_ok((c4_t1_bytes * k) % cache_line_bytes != 0, f"Unexpected alignment at stride {k}")

    v720_bits = 32 * (v720_idx_bits + v720_rad_bits)
    require_ok(v720_bits == 512, "V720 packet bits != 512")
    v720_bytes = v720_bits // 8
    require_ok(v720_bytes % cache_line_bytes == 0, "V720 packet not cache-line aligned")
    require_ok(codebook_size <= int_pow(2, v720_idx_bits), "V720 index width cannot address codebook")

    vram_8b_fp16 = vram_8b_layers * 2 * 8 * 32768 * 256
    vram_8b_v720 = vram_8b_layers * 2 * 8 * 32768 * v720_bytes
    gib = int_pow(2, 30)
    mib = int_pow(2, 20)
    require_ok(vram_8b_fp16 == 4 * gib and vram_8b_v720 == 1 * gib, "8B GQA-8 32k KV VRAM mismatch")
    vram_3b_fp16 = vram_3b_layers * 2 * 2 * 32768 * 256
    vram_3b_v720 = vram_3b_layers * 2 * 2 * 32768 * v720_bytes
    require_ok(vram_3b_fp16 == 1152 * mib and vram_3b_v720 == 288 * mib, "Qwen2.5-3B 32k KV VRAM mismatch")

    require_ok(antipodal_axes > reg_cap, "Axis-major LUT must exceed zero-spill register cap")
    transposed_regs = (antipodal_axes + warp_lanes - 1) // warp_lanes
    require_ok(transposed_regs == 2 and transposed_regs <= reg_cap, "Token-transposed LUT regs != 2")
    pressure_cut = antipodal_axes // transposed_regs
    require_ok(pressure_cut == 30, "Register pressure cut != 30x")

    seen_packed = set()
    for idx in (0, 1, 119, 120, 511, 719):
        for rad in (0, 1, 31, 63):
            seen_packed.add(verify_uint16_packing(idx, rad))

    return {
        "c4_table1_bytes": c4_t1_bytes,
        "c4_table1_cache_lines": c4_t1_lines,
        "v720_packet_bytes": v720_bytes,
        "v720_effective_bpw": v720_bits // 128,
        "vram_8b_gib_q": f"{vram_8b_v720 // gib}/{vram_8b_fp16 // gib}",
        "vram_3b_mib_q": f"{vram_3b_v720 // mib}/{vram_3b_fp16 // mib}",
        "lut_axis_major_regs": antipodal_axes,
        "lut_transposed_regs": transposed_regs,
        "lut_pressure_cut_factor": pressure_cut,
        "uint16_samples_verified": len(seen_packed),
    }


# ===========================================================================
# Family 3 Exact Oracle: Two-Sided Quaternion RoPE, Hopf 2*beta, & 0-bpw k_bias
# ===========================================================================

def q4_mul_f(p: tuple[Fraction, ...], q: tuple[Fraction, ...]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    w1, x1, y1, z1 = p
    w2, x2, y2, z2 = q
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def rope4_f(
    ca: Fraction, sa: Fraction, cb: Fraction, sb: Fraction, q: tuple[Fraction, Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (
        ca * q[0] - sa * q[1],
        sa * q[0] + ca * q[1],
        cb * q[2] - sb * q[3],
        sb * q[2] + cb * q[3],
    )


def hopf_f(q: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    a, b, c, d = q
    return (
        2 * (a * c + b * d),
        2 * (b * c - a * d),
        a * a + b * b - c * c - d * d,
    )


def q4_norm2_f(q: tuple[Fraction, ...]) -> Fraction:
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def q4_dot_f(p: tuple[Fraction, ...], q: tuple[Fraction, ...]) -> Fraction:
    return p[0] * q[0] + p[1] * q[1] + p[2] * q[2] + p[3] * q[3]


def default_quant4_f(
    v: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return tuple(Fraction((16 * c.numerator) // c.denominator, 16) for c in v)


def quant_err_f(
    quant_fn,
    v: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    qv = quant_fn(v)
    return tuple(v[i] - qv[i] for i in range(4))


def verify_kbias_quant_err_invariance(
    ca: Fraction,
    sa: Fraction,
    cb: Fraction,
    sb: Fraction,
    q: tuple[Fraction, Fraction, Fraction, Fraction],
    b_vec: tuple[Fraction, Fraction, Fraction, Fraction],
    rope_fn=None,
    quant_fn=None,
) -> None:
    rf = rope4_f if rope_fn is None else rope_fn
    qf = default_quant4_f if quant_fn is None else quant_fn
    require_ok(q4_norm2_f(b_vec) > 0, "k_bias witness vector must be nonzero")
    r_x = rf(ca, sa, cb, sb, q)
    r_xb = rf(ca, sa, cb, sb, tuple(q[i] + b_vec[i] for i in range(4)))
    r_b = rf(ca, sa, cb, sb, b_vec)
    require_ok(r_xb != r_x, "Nonzero k_bias must shift RoPE(x+b) != RoPE(x)")
    debiased = tuple(r_xb[i] - r_b[i] for i in range(4))
    require_ok(
        quant_err_f(qf, debiased) == quant_err_f(qf, r_x),
        "quantErr(RoPE(x+b)-RoPE(b)) != quantErr(RoPE(x))",
    )


def verify_rope_hopf_case(
    cl: Fraction,
    sl: Fraction,
    cr: Fraction,
    sr: Fraction,
    q: tuple[Fraction, Fraction, Fraction, Fraction],
    b_vec: tuple[Fraction, Fraction, Fraction, Fraction],
    qx: tuple[Fraction, Fraction, Fraction, Fraction],
    right_sign: int = 1,
    adjoint_sign: int = -1,
    qmul_fn=None,
    rope_fn=None,
    hopf_fn=None,
) -> None:
    qm = q4_mul_f if qmul_fn is None else qmul_fn
    rf = rope4_f if rope_fn is None else rope_fn
    hf = hopf_f if hopf_fn is None else hopf_fn
    require_ok(cl * cl + sl * sl == 1 and cr * cr + sr * sr == 1, "Rotors must be unit norm")
    ca = cl * cr - sl * sr
    sa = sl * cr + cl * sr
    cb = cl * cr + sl * sr
    sb = sl * cr - cl * sr
    p_l = (cl, sl, Fraction(0), Fraction(0))
    p_r = (cr, right_sign * sr, Fraction(0), Fraction(0))
    p_r_inv = (cr, -right_sign * sr, Fraction(0), Fraction(0))
    c2b = cr * cr - sr * sr
    s2b = 2 * cr * sr

    expected_rope = rf(ca, sa, cb, sb, q)
    require_ok(qm(qm(p_l, q), p_r) == expected_rope, "Two-sided quaternion RoPE identity mismatch")
    require_ok(qm(qm(p_l, q), p_r_inv) == rf(cb, sb, ca, sa, q), "pR^-1 angle-swap identity failed")
    require_ok(q4_norm2_f(expected_rope) == q4_norm2_f(q), "RoPE SO(4) norm conservation failed")

    hq = hf(q)
    require_ok(hf(qm(p_l, q)) == hq, "Hopf left S^1-fiber invariance failed")
    hr = hf(qm(q, p_r))
    hr_exp = (c2b * hq[0] - s2b * hq[1], s2b * hq[0] + c2b * hq[1], hq[2])
    require_ok(hr == hr_exp, "Hopf right 2*beta base-azimuth doubling failed")

    x_plus_b = tuple(q[i] + b_vec[i] for i in range(4))
    r_xb = rf(ca, sa, cb, sb, x_plus_b)
    r_b = rf(ca, sa, cb, sb, b_vec)
    r_qx = rf(ca, sa, cb, sb, qx)
    residual = tuple(r_xb[i] - (r_qx[i] + r_b[i]) for i in range(4))
    expected_res = rf(ca, sa, cb, sb, tuple(q[i] - qx[i] for i in range(4)))
    require_ok(residual == expected_res, "0-bpw k_bias residual failed bias independence")
    verify_kbias_quant_err_invariance(ca, sa, cb, sb, q, b_vec, rope_fn=rf)

    require_ok(
        q4_dot_f(b_vec, expected_rope) == q4_dot_f(rf(ca, adjoint_sign * sa, cb, adjoint_sign * sb, b_vec), q),
        "Query-Key RoPE adjoint invariance failed",
    )


def verify_family3_rope_hopf_kbias(
    right_sign: int = 1,
    bias_scale: int = 1000000000,
) -> dict[str, object]:
    rot_pairs = (
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(8, 17), Fraction(15, 17)),
    )
    basis = (
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    )
    vectors = basis + (
        (Fraction(3, 7), Fraction(-5, 7), Fraction(11, 13), Fraction(2, 13)),
        (Fraction(-9, 11), Fraction(4, 11), Fraction(-1, 5), Fraction(7, 5)),
    )
    b_vec = (
        Fraction(bias_scale, 1),
        Fraction(-bias_scale, 1),
        Fraction(bias_scale, 3),
        Fraction(-bias_scale, 7),
    )
    cases_checked = 0
    for cl, sl in rot_pairs:
        for cr, sr in rot_pairs:
            for q in vectors:
                qx = (q[0] - Fraction(1, 16), q[1] + Fraction(1, 32), q[2] - Fraction(1, 8), q[3] + Fraction(1, 64))
                verify_rope_hopf_case(cl, sl, cr, sr, q, b_vec, qx, right_sign=right_sign)
                cases_checked = cases_checked + 1

    p_l0 = (Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0))
    p_r0 = (Fraction(5, 13), Fraction(12, 13), Fraction(0), Fraction(0))
    p_r0_inv = (Fraction(5, 13), Fraction(-12, 13), Fraction(0), Fraction(0))
    discrepancy = q4_mul_f(q4_mul_f(p_l0, basis[0]), p_r0)[0] - q4_mul_f(q4_mul_f(p_l0, basis[0]), p_r0_inv)[0]
    expected_cases = len(rot_pairs) * len(rot_pairs) * len(vectors)

    return {
        "rope_hopf_cases_checked": cases_checked,
        "sign_swap_discrepancy_q": str(discrepancy),
        "kbias_test_scale": bias_scale,
        "hopf_2beta_exact": cases_checked == expected_cases and discrepancy != 0,
        "kbias_zero_bpw_exact": cases_checked == expected_cases and q4_norm2_f(b_vec) > 0,
    }


# ===========================================================================
# Family 4 Exact Oracle: ANNA Rank-1 Collapse vs EpiJEPA Gram-Det + Heritage Bridge
# ===========================================================================

def det_exact_fraction(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    a = [list(row) for row in mat]
    sign = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv_val = a[col][col]
        for r in range(col + 1, n):
            factor = Fraction(a[r][col].numerator * pv_val.denominator, a[r][col].denominator * pv_val.numerator)
            for c in range(col, n):
                a[r][c] = a[r][c] - factor * a[col][c]
    prod = sign
    for i in range(n):
        prod = prod * a[i][i]
    return prod


def verify_anna_chordal(
    za: tuple[Fraction, Fraction, Fraction, Fraction],
    zb: tuple[Fraction, Fraction, Fraction, Fraction],
    r2: Fraction = Fraction(1),
    dot_fn=None,
) -> None:
    df = q4_dot_f if dot_fn is None else dot_fn
    require_ok(q4_norm2_f(za) == r2 and q4_norm2_f(zb) == r2, "Vectors must lie on common sphere R^2")
    diff = tuple(za[i] - zb[i] for i in range(4))
    require_ok(q4_norm2_f(diff) == 2 * (r2 - df(za, zb)), "ANNA chordal Dirichlet identity failed")


def verify_heritage_bridge(
    girih_c: tuple[ZPhi, ...],
    kashi_r: int = 60,
    kashi_b: int = 2,
    kashi_alt_r: int = 50,
    kashi_alt_b: int = 1,
    tusi_params: tuple[int, int, int, int] = (3, 4, 5, 12),
    tusi_sign: int = 1,
) -> dict[str, object]:
    require_ok(len(girih_c) == 6, "Girih table must have 6 decagonal cosines")
    girih_checks = 0
    for k in range(1, 5):
        require_ok(girih_c[1] * girih_c[k] == girih_c[k + 1] + girih_c[k - 1], "Girih Chebyshev closure failed")
        girih_checks = girih_checks + 1
    kashi_q = Fraction(4 * 3 * kashi_b * kashi_b, 3 * kashi_r * kashi_r)
    require_ok(kashi_q == Fraction(1, 225), "Al-Kashi 1/225 sexagesimal ratio failed")
    kashi_alt_q = Fraction(4 * 3 * kashi_alt_b * kashi_alt_b, 3 * kashi_alt_r * kashi_alt_r)
    require_ok(kashi_alt_q == Fraction(1, 625), "Al-Kashi 1/625 contraction ratio failed")
    cl_i, sl_i, cr_i, sr_i = tusi_params
    ca_i = cl_i * cr_i - sl_i * sr_i
    sa_i = sl_i * cr_i + cl_i * sr_i
    cb_i = cl_i * cr_i + tusi_sign * sl_i * sr_i
    sb_i = sl_i * cr_i - tusi_sign * cl_i * sr_i
    n_l = cl_i * cl_i + sl_i * sl_i
    y_roll = sl_i * n_l + tusi_sign * (sl_i * (cl_i * cl_i - sl_i * sl_i) - cl_i * (2 * cl_i * sl_i))
    tusi_ok = (
        ca_i * ca_i + sa_i * sa_i == n_l * (cr_i * cr_i + sr_i * sr_i)
        and cb_i - ca_i == 2 * sl_i * sr_i
        and sa_i - sb_i == 2 * cl_i * sr_i
        and y_roll == 0
    )
    require_ok(tusi_ok, "Al-Tusi isoclinic decomposition failed")
    return {
        "girih_chebyshev_ok": girih_checks == 4,
        "kashi_contraction_q": str(kashi_q),
        "kashi_alt_contraction_q": str(kashi_alt_q),
        "tusi_isoclinic_ok": tusi_ok,
    }


def compute_offset_share_q(rows: list[tuple[int, int, int, int]]) -> Fraction:
    n_rows = len(rows)
    require_ok(n_rows > 0, "offset_share requires non-empty rows")
    total_sq = sum(sum(v * v for v in row) for row in rows)
    require_ok(total_sq > 0, "offset_share requires nonzero total energy")
    col_sum_sq = sum(sum(row[c] for row in rows) * sum(row[c] for row in rows) for c in range(4))
    return Fraction(col_sum_sq, n_rows * total_sq)


def verify_dirichlet_zero(rows: list[tuple[int, int, int, int]]) -> int:
    n_rows = len(rows)
    dirichlet_sum = 0
    for i in range(n_rows):
        best_dist = min(
            sum((rows[i][c] - rows[j][c]) * (rows[i][c] - rows[j][c]) for c in range(4))
            for j in range(n_rows)
            if j != i
        )
        dirichlet_sum = dirichlet_sum + best_dist
    require_ok(dirichlet_sum == 0, "Antipodal witness ANNA Dirichlet energy != 0")
    return dirichlet_sum


def verify_family4_anna_epijepa_heritage(
    antipodal_rows: list[tuple[int, int, int, int]] | None = None,
    shifted_rows: list[tuple[int, int, int, int]] | None = None,
    etas: tuple[Fraction, ...] = (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(7, 3)),
    kashi_r: int = 60,
    kashi_b: int = 2,
    kashi_alt_r: int = 50,
    kashi_alt_b: int = 1,
    det_fn=None,
) -> dict[str, object]:
    df = det_exact_fraction if det_fn is None else det_fn
    verify_anna_chordal(
        (Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(5, 13), Fraction(12, 13), Fraction(0)),
    )

    rows = (
        [(1, 1, 1, 1), (1, 1, 1, 1), (-1, -1, -1, -1), (-1, -1, -1, -1)]
        if antipodal_rows is None
        else antipodal_rows
    )
    s_rows = (
        [(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (-1, -1, -1, -1)]
        if shifted_rows is None
        else shifted_rows
    )
    n_rows = len(rows)
    require_ok(n_rows >= 4 and n_rows % 2 == 0, "Antipodal witness needs even n >= 4")
    offset_share = compute_offset_share_q(rows)
    require_ok(offset_share == 0, "Antipodal witness column mean / offset_share != 0")
    shifted_offset_share = compute_offset_share_q(s_rows)
    require_ok(shifted_offset_share > 0, "Shifted control offset_share must be positive")
    for j in range(4):
        col_sq = sum(row[j] * row[j] for row in rows)
        require_ok(col_sq == n_rows, f"Column {j} variance != 1")
    for row in rows:
        require_ok(sum(v * v for v in row) == 4, "Row sphere norm^2 != 4")
    all_minors_zero = True
    for r1 in range(n_rows):
        for r2 in range(r1 + 1, n_rows):
            for c1 in range(4):
                for c2 in range(c1 + 1, 4):
                    minor = rows[r1][c1] * rows[r2][c2] - rows[r1][c2] * rows[r2][c1]
                    if minor != 0:
                        all_minors_zero = False
                    require_ok(minor == 0, "Antipodal witness has nonzero 2x2 minor (rank > 1)")
    computed_rank = 1 if (any(v != 0 for row in rows for v in row) and all_minors_zero) else 0
    dirichlet_sum = verify_dirichlet_zero(rows)

    gram_checks = 0
    for n_dim in (2, 3, 4):
        u_vec = [Fraction(1 if i % 2 == 0 else -1) for i in range(n_dim)]
        for eta in etas:
            require_ok(eta > 0, "EpiJEPA eta must be positive")
            g_rank1 = [
                [(Fraction(1) if i == j else Fraction(0)) + eta * u_vec[i] * u_vec[j] for j in range(n_dim)]
                for i in range(n_dim)
            ]
            g_ortho = [
                [(Fraction(1) + eta) if i == j else Fraction(0) for j in range(n_dim)]
                for i in range(n_dim)
            ]
            det_r1 = df(g_rank1)
            det_or = df(g_ortho)
            require_ok(det_r1 < det_or, "EpiJEPA barrier failed: det_rank1 >= det_ortho")
            gram_checks = gram_checks + 1

    girih_c = (ZPhi(2, 0), ZPhi(0, 1), ZPhi(-1, 1), ZPhi(1, -1), ZPhi(0, -1), ZPhi(-2, 0))
    heritage = verify_heritage_bridge(
        girih_c,
        kashi_r=kashi_r,
        kashi_b=kashi_b,
        kashi_alt_r=kashi_alt_r,
        kashi_alt_b=kashi_alt_b,
    )

    return {
        "anna_antipodal_rows": n_rows,
        "anna_antipodal_dirichlet": dirichlet_sum,
        "anna_antipodal_offset_share_q": str(offset_share),
        "anna_shifted_offset_share_q": str(shifted_offset_share),
        "anna_antipodal_rank": computed_rank,
        "epijepa_gram_checks": gram_checks,
        "epijepa_4x4_gap_at_eta1": int(frac_pow(Fraction(2), 4) - Fraction(5)),
        "heritage_girih_chebyshev_verified": heritage["girih_chebyshev_ok"],
        "heritage_kashi_contraction_q": heritage["kashi_contraction_q"],
        "heritage_kashi_alt_contraction_q": heritage["kashi_alt_contraction_q"],
        "heritage_tusi_isoclinic_verified": heritage["tusi_isoclinic_ok"],
    }


# ===========================================================================
# Hardened Character-by-Character Lean Lexer, Static Auditor, & Live Runner
# ===========================================================================

def _scan_lean_interp_string(src: str, i: int, out: list[str]) -> tuple[int, bool]:
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == "\\" and i + 1 < n:
            out.append("  ")
            i = i + 2
        elif ch == "{":
            out.append(" ")
            return i + 1, True
        elif ch == '"':
            out.append(" ")
            return i + 1, False
        else:
            out.append("\n" if ch == "\n" else " ")
            i = i + 1
    raise VerifyError("Unclosed Lean interpolated string")


def strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character nested-comment, raw/interp string, & char-literal stripper."""
    out = []
    n = len(src)
    i = 0
    comment_depth = 0
    interp_stack = []
    special = frozenset("/-r!\"'{}")
    while i < n:
        ch = src[i]
        if comment_depth == 0 and ch not in special:
            out.append(ch)
            i = i + 1
            continue
        nxt = src[i + 1] if i + 1 < n else ""
        if comment_depth > 0:
            if ch == "/" and nxt == "-":
                comment_depth = comment_depth + 1
                out.append("  ")
                i = i + 2
            elif ch == "-" and nxt == "/":
                comment_depth = comment_depth - 1
                out.append("  ")
                i = i + 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i = i + 1
        elif ch == "/" and nxt == "-":
            comment_depth = 1
            out.append("  ")
            i = i + 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i = i + 1
        elif ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            k = i + 1
            while k < n and src[k] == "#":
                k = k + 1
            if k < n and src[k] == '"':
                end_marker = '"' + ("#" * (k - (i + 1)))
                out.append(" " * (k - i + 1))
                i = k + 1
                closed = False
                while i < n:
                    if src.startswith(end_marker, i):
                        out.append(" " * len(end_marker))
                        i = i + len(end_marker)
                        closed = True
                        break
                    out.append("\n" if src[i] == "\n" else " ")
                    i = i + 1
                require_ok(closed, "Unclosed Lean raw string")
                continue
            out.append(ch)
            i = i + 1
        elif ch == "!" and nxt == '"' and i > 0 and (src[i - 1].isalnum() or src[i - 1] == "_"):
            out.append("  ")
            i = i + 2
            i, entered_brace = _scan_lean_interp_string(src, i, out)
            if entered_brace:
                interp_stack.append(1)
        elif ch == "{" and len(interp_stack) > 0:
            interp_stack[-1] = interp_stack[-1] + 1
            out.append(ch)
            i = i + 1
        elif ch == "}" and len(interp_stack) > 0:
            interp_stack[-1] = interp_stack[-1] - 1
            if interp_stack[-1] == 0:
                interp_stack.pop()
                out.append(" ")
                i = i + 1
                i, entered_brace = _scan_lean_interp_string(src, i, out)
                if entered_brace:
                    interp_stack.append(1)
            else:
                out.append(ch)
                i = i + 1
        elif ch == '"':
            out.append(" ")
            i = i + 1
            closed = False
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i = i + 2
                elif src[i] == '"':
                    out.append(" ")
                    i = i + 1
                    closed = True
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i = i + 1
            require_ok(closed, "Unclosed Lean string literal")
        elif ch == "'":
            prev_is_id = i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'")
            if not prev_is_id:
                end_j = -1
                if i + 1 < n and src[i + 1] == "\\":
                    if i + 5 < n and src[i + 2] == "x" and src[i + 5] == "'":
                        end_j = i + 5
                    elif i + 7 < n and src[i + 2] == "u" and src[i + 7] == "'":
                        end_j = i + 7
                    elif i + 3 < n and src[i + 3] == "'":
                        end_j = i + 3
                elif i + 2 < n and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                    end_j = i + 2
                if end_j > i:
                    out.append(" " * (end_j - i + 1))
                    i = end_j + 1
                    continue
            out.append(ch)
            i = i + 1
        else:
            out.append(ch)
            i = i + 1
    require_ok(comment_depth == 0, "Unclosed Lean block comment")
    require_ok(len(interp_stack) == 0, "Unclosed Lean string interpolation")
    return "".join(out)


def check_lean_banned_tokens(cleaned: str, filename: str) -> None:
    special = [re.escape(tok) for tok in BANNED_LEAN_TOKENS if tok.startswith("#") or tok.startswith("@")]
    words = [re.escape(tok) for tok in BANNED_LEAN_TOKENS if not (tok.startswith("#") or tok.startswith("@"))]
    pat = "|".join(special + [r"\b(?:" + "|".join(words) + r")\b"])
    m = re.search(pat, cleaned)
    require_ok(m is None, f"Banned Lean token {m.group(0) if m is not None else ''!r} in {filename}")


def parse_axiom_audit_log(log_text: str, module: str, theorem_names: list[str]) -> list[str]:
    lines = [ln.strip() for ln in log_text.splitlines() if ln.strip()]
    require_ok(len(lines) == len(theorem_names), f"Axiom log line count {len(lines)} != {len(theorem_names)}")
    seen = []
    prefix = module + "."
    for ln in lines:
        for bad in FORBIDDEN_AXIOMS:
            require_ok(bad not in ln, f"Forbidden axiom {bad!r} in log line: {ln!r}")
        m = re.fullmatch(r"'([A-Za-z0-9_.]+)' does not depend on any axioms", ln)
        require_ok(m is not None, f"Unexpected axiom audit line: {ln!r}")
        full_name = m.group(1)
        require_ok(full_name.startswith(prefix), f"Axiom line module mismatch: {full_name!r}")
        seen.append(full_name[len(prefix):])
    require_ok(seen == theorem_names, "Axiom audit theorem order/set mismatch")
    return seen


def audit_lean_sources(track_dir: Path) -> dict[str, object]:
    toolchain = read_utf8_no_crlf(track_dir.joinpath("lean-toolchain")).strip()
    require_ok(toolchain == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {toolchain!r}")

    manifest = load_json_strict(read_utf8_no_crlf(track_dir.joinpath("lake-manifest.json")))
    require_ok(isinstance(manifest, dict) and manifest.get("packages") == [], "lake-manifest.json packages must be []")

    lakefile_text = read_utf8_no_crlf(track_dir.joinpath("lakefile.toml"))
    try:
        lake_cfg = tomllib.loads(lakefile_text)
    except tomllib.TOMLDecodeError as exc:
        raise VerifyError(f"Invalid lakefile.toml: {exc}") from exc
    allowed_lake_keys = {"name", "version", "defaultTargets", "lean_lib"}
    require_ok(
        set(lake_cfg.keys()) <= allowed_lake_keys,
        f"lakefile.toml has forbidden keys: {sorted(set(lake_cfg.keys()) - allowed_lake_keys)}",
    )
    lean_libs = lake_cfg.get("lean_lib")
    require_ok(
        lake_cfg.get("name") == "Coxeter600CellHopfEpiJEPA"
        and isinstance(lean_libs, list)
        and len(lean_libs) == 1
        and isinstance(lean_libs[0], dict)
        and lean_libs[0] == {"name": "Coxeter600CellHopfEpiJEPA"},
        "lakefile.toml must declare only Coxeter600CellHopfEpiJEPA lean_lib with no extra options",
    )

    lean_paths = (
        track_dir.joinpath("Coxeter600CellHopfEpiJEPA").joinpath("Poly.lean"),
        track_dir.joinpath("Coxeter600CellHopfEpiJEPA.lean"),
        track_dir.joinpath("VerifyAxioms.lean"),
    )
    cleaned_map = {}
    for lp in lean_paths:
        cleaned = strip_lean_comments_and_strings(read_utf8_no_crlf(lp))
        cleaned_map[lp.name] = cleaned
        check_lean_banned_tokens(cleaned, lp.name)
        seen_body = False
        for ln in cleaned.splitlines():
            s_ln = ln.strip()
            if not s_ln:
                continue
            m_imp = re.fullmatch(r"import\s+([A-Za-z0-9_.]+)", s_ln)
            if m_imp is not None:
                require_ok(not seen_body, f"Mid-file Lean import forbidden in {lp.name}")
                imp = m_imp.group(1)
                require_ok(imp == "Coxeter600CellHopfEpiJEPA" or imp.startswith("Coxeter600CellHopfEpiJEPA."), f"Forbidden Lean import {imp!r} in {lp.name}")
            else:
                require_ok(re.search(r"\bimport\b", s_ln) is None, f"Inline/mid-file Lean import forbidden in {lp.name}")
                seen_body = True
        decls = re.findall(r"(?:^|;)\s*(?:def|theorem)\s+([A-Za-z0-9_.']+)", cleaned, flags=re.MULTILINE)
        require_ok(len(decls) == len(set(decls)), f"Duplicate Lean declaration in {lp.name}")

    main_clean = cleaned_map["Coxeter600CellHopfEpiJEPA.lean"]
    bound_constants = 0
    for cname, expected_val in EXPECTED_CONSTANTS.items():
        m = re.search(r"^\s*def\s+" + re.escape(cname) + r"\s*:\s*Nat\s*:=\s*([0-9]+)\s*$", main_clean, flags=re.MULTILINE)
        require_ok(m is not None, f"Missing Lean constant {cname}")
        actual_val = parse_bounded_int(m.group(1))
        require_ok(actual_val == expected_val, f"Lean constant {cname}={actual_val} != {expected_val}")
        bound_constants = bound_constants + 1

    found_thms = re.findall(r"^\s*theorem\s+([A-Za-z0-9_]+)\b", main_clean, flags=re.MULTILINE)
    require_ok(found_thms == EXPECTED_THEOREMS, f"Theorem list mismatch: got {len(found_thms)}")

    verify_clean = cleaned_map["VerifyAxioms.lean"]
    printed_thms = re.findall(r"^\s*#print\s+axioms\s+Coxeter600CellHopfEpiJEPA\.([A-Za-z0-9_]+)\s*$", verify_clean, flags=re.MULTILINE)
    require_ok(printed_thms == EXPECTED_THEOREMS, "VerifyAxioms.lean #print axioms list mismatch")

    audit_log_path = track_dir.joinpath("axiom_audit.log")
    parse_axiom_audit_log(read_utf8_no_crlf(audit_log_path), "Coxeter600CellHopfEpiJEPA", EXPECTED_THEOREMS)

    return {
        "module": "Coxeter600CellHopfEpiJEPA",
        "theorem_count": len(found_thms),
        "constants_bound": bound_constants,
        "poly_sha256": sha256_file(track_dir.joinpath("Coxeter600CellHopfEpiJEPA").joinpath("Poly.lean")),
        "lean_sha256": sha256_file(track_dir.joinpath("Coxeter600CellHopfEpiJEPA.lean")),
        "verify_sha256": sha256_file(track_dir.joinpath("VerifyAxioms.lean")),
        "audit_log_sha256": sha256_file(audit_log_path),
    }


def _default_run_cmd(cmd: list[str], cwd: Path, timeout: int = 180) -> tuple[int, str, str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr
    except (subprocess.SubprocessError, OSError) as exc:
        raise VerifyError(f"Subprocess failed for {cmd[0]}: {exc}") from exc


def run_live_lean_verification(track_dir: Path, run_cmd_fn=None) -> dict[str, object]:
    """Build Coxeter600CellHopfEpiJEPA, run leanchecker --fresh, & verify live #print axioms in isolated tempdir."""
    runner = _default_run_cmd if run_cmd_fn is None else run_cmd_fn
    with tempfile.TemporaryDirectory(prefix="coxeter_600cell_live_lean_") as tmp_str:
        tmp = Path(tmp_str)
        tmp.joinpath("Coxeter600CellHopfEpiJEPA").mkdir(parents=True, exist_ok=True)
        for rel in (
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "Coxeter600CellHopfEpiJEPA.lean",
            "VerifyAxioms.lean",
            "Coxeter600CellHopfEpiJEPA/Poly.lean",
        ):
            shutil.copy2(track_dir.joinpath(rel), tmp.joinpath(rel))

        rc_ver, out_ver, err_ver = runner(["lean", "--version"], tmp, 30)
        require_ok(rc_ver == 0, f"lean --version failed: {err_ver}")
        lean_ver = out_ver.strip()
        require_ok("4.36.0" in lean_ver, f"Unexpected Lean version: {lean_ver!r}")

        rc_build, out_build, err_build = runner(["lake", "build"], tmp, 360)
        require_ok(rc_build == 0, f"lake build failed (rc={rc_build}): {err_build or out_build}")

        rc_chk, out_chk, err_chk = runner(["lake", "env", "leanchecker", "--fresh", "Coxeter600CellHopfEpiJEPA"], tmp, 300)
        require_ok(rc_chk == 0, f"leanchecker --fresh Coxeter600CellHopfEpiJEPA failed (rc={rc_chk}): {err_chk or out_chk}")

        rc_ax, out_ax, err_ax = runner(["lake", "env", "lean", "VerifyAxioms.lean"], tmp, 180)
        require_ok(rc_ax == 0, f"VerifyAxioms.lean failed (rc={rc_ax}): {err_ax or out_ax}")

        seen = parse_axiom_audit_log(out_ax, "Coxeter600CellHopfEpiJEPA", EXPECTED_THEOREMS)
        disk_log = read_utf8_no_crlf(track_dir.joinpath("axiom_audit.log"))
        require_ok(out_ax == disk_log, "Live VerifyAxioms output differs from pinned axiom_audit.log")
        axiom_dep_lines = sum(1 for ln in out_ax.splitlines() if "depends on axioms" in ln)

        return {
            "lean_version": lean_ver,
            "lake_build_rc": rc_build,
            "leanchecker_rc": rc_chk,
            "verify_axioms_rc": rc_ax,
            "verified_theorems": len(seen),
            "axiom_count": axiom_dep_lines,
        }


# ===========================================================================
# Specification Cross-Binding Parser & Hardened Python AST Hygiene
# ===========================================================================

def parse_and_verify_spec(spec_text: str) -> dict[str, int]:
    parsed_constants = {}
    for m in re.finditer(r"^\|\s*`([A-Za-z0-9_]+)`\s*\|\s*`([^`]+)`\s*\|", spec_text, flags=re.MULTILINE):
        cname = m.group(1)
        require_ok(cname not in parsed_constants, f"Duplicate specification constant: {cname}")
        parsed_constants[cname] = parse_bounded_int(m.group(2))
    require_ok(
        parsed_constants == EXPECTED_CONSTANTS,
        f"Specification constant table mismatch ({len(parsed_constants)} vs {len(EXPECTED_CONSTANTS)})",
    )
    for gate_id, gate_slug in EXPECTED_KILL_GATES:
        needle = f"`{gate_id}` (`{gate_slug}`)"
        require_ok(needle in spec_text, f"Specification missing verification gate {needle}")
    parsed_theorems = []
    for m in re.finditer(r"^([0-9]+)\.\s*`([A-Za-z0-9_]+)`\s*$", spec_text, flags=re.MULTILINE):
        idx = parse_bounded_int(m.group(1))
        require_ok(idx == len(parsed_theorems) + 1, f"Specification theorem numbering gap at {idx}")
        parsed_theorems.append(m.group(2))
    require_ok(
        parsed_theorems == EXPECTED_THEOREMS,
        f"Specification theorem inventory mismatch ({len(parsed_theorems)} vs {len(EXPECTED_THEOREMS)})",
    )
    return {
        "constants_count": len(parsed_constants),
        "kill_gates_count": len(EXPECTED_KILL_GATES),
        "theorems_count": len(parsed_theorems),
    }


def _fold_str_expr(node: ast.AST) -> str | None:
    if isinstance(node, ast.Constant) and type(node.value) is str:
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left = _fold_str_expr(node.left)
        right = _fold_str_expr(node.right)
        if left is not None and right is not None:
            return left + right
    return None


def _check_block_dup_defs(stmts: list[ast.stmt], filename: str) -> None:
    seen = set()
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(st.name not in seen, f"AST_DUP_DEF {st.name} in {filename}")
            seen.add(st.name)
            _check_block_dup_defs(st.body, filename)
        elif isinstance(st, (ast.If, ast.For, ast.AsyncFor, ast.While)):
            _check_block_dup_defs(st.body, filename)
            _check_block_dup_defs(st.orelse, filename)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            _check_block_dup_defs(st.body, filename)
        elif isinstance(st, ast.Try):
            _check_block_dup_defs(st.body, filename)
            for h in st.handlers:
                _check_block_dup_defs(h.body, filename)
            _check_block_dup_defs(st.orelse, filename)
            _check_block_dup_defs(st.finalbody, filename)


def audit_python_source_text(src: str, filename: str) -> dict[str, int]:
    require_ok("\r" not in src, f"CR byte forbidden in {filename}")
    require_ok(HOME_NEEDLE not in src and USERS_NEEDLE not in src, f"unix_home_path leak detected in {filename}")
    tree = ast.parse(src, filename=filename)
    _check_block_dup_defs(tree.body, filename)

    frac_names = {"Fraction"}
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module == "fractions":
            for alias in node.names:
                if alias.name == "Fraction":
                    frac_names.add(alias.asname if alias.asname is not None else alias.name)

    banned_imports = {
        "torch", "numpy", "scipy", "importlib", "ctypes", "pickle",
        "operator", "builtins", "decimal", "cmath",
    }
    banned_calls = {
        "float", "complex", "pow", "eval", "exec", "getattr", "setattr",
        "delattr", "globals", "locals", "vars", "round", "divmod",
        "compile", "__import__",
    }
    banned_attrs = {
        "__truediv__", "__rtruediv__", "__itruediv__", "__pow__", "__rpow__",
        "__ipow__", "__float__", "__complex__", "__builtins__", "__globals__",
        "__subclasses__", "__class__", "__base__", "__bases__", "__mro__",
        "__dict__", "__getattribute__", "__reduce__", "__reduce_ex__",
        "__new__", "attrgetter", "truediv", "modules", "from_float", "from_decimal",
    }
    assert_nodes = 0
    div_nodes = 0
    pow_nodes = 0
    float_nodes = 0
    complex_nodes = 0
    ann_assign_nodes = 0
    named_expr_nodes = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_nodes = assert_nodes + 1
        elif isinstance(node, ast.Div):
            div_nodes = div_nodes + 1
        elif isinstance(node, ast.Pow):
            pow_nodes = pow_nodes + 1
        elif isinstance(node, ast.AnnAssign):
            ann_assign_nodes = ann_assign_nodes + 1
        elif isinstance(node, ast.NamedExpr):
            named_expr_nodes = named_expr_nodes + 1
        elif isinstance(node, (ast.TryStar, ast.Match)):
            require_ok(False, f"Forbidden syntax {type(node).__name__} in {filename}")
        elif isinstance(node, ast.Constant):
            if type(node.value) is float:
                float_nodes = float_nodes + 1
            elif type(node.value) is complex:
                complex_nodes = complex_nodes + 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                require_ok(alias.name.split(".")[0] not in banned_imports, f"Banned import {alias.name} in {filename}")
        elif isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0, f"Relative import forbidden in {filename}")
            for alias in node.names:
                require_ok(alias.name != "*", f"Star import forbidden in {filename}")
            if node.module is not None:
                require_ok(node.module.split(".")[0] not in banned_imports, f"Banned import {node.module} in {filename}")
        elif isinstance(node, ast.Attribute):
            require_ok(node.attr not in banned_attrs, f"Banned attribute {node.attr} in {filename}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                require_ok(node.func.id not in banned_calls, f"Banned call {node.func.id} in {filename}")
            elif isinstance(node.func, ast.Attribute):
                require_ok(node.func.attr not in banned_calls, f"Banned attr call {node.func.attr} in {filename}")
            is_frac_call = (
                (isinstance(node.func, ast.Name) and node.func.id in frac_names)
                or (isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction")
            )
            if is_frac_call:
                for arg in list(node.args) + [kw.value for kw in node.keywords]:
                    require_ok(_fold_str_expr(arg) is None, f"String Fraction arg forbidden in {filename}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            folded = _fold_str_expr(node)
            if folded is not None:
                require_ok(
                    HOME_NEEDLE not in folded and USERS_NEEDLE not in folded,
                    f"Folded unix_home_path leak detected in {filename}",
                )

    require_ok(assert_nodes == 0, f"Bare assert forbidden in {filename}")
    require_ok(div_nodes == 0, f"True division `/` forbidden in {filename}")
    require_ok(pow_nodes == 0, f"Power `**` forbidden in {filename}")
    require_ok(ann_assign_nodes == 0, f"AnnAssign forbidden in {filename}")
    require_ok(named_expr_nodes == 0, f"NamedExpr `:=` forbidden in {filename}")
    require_ok(float_nodes == 0 and complex_nodes == 0, f"Float/complex literal in {filename}")
    return {
        "assert_nodes": assert_nodes,
        "div_nodes": div_nodes,
        "pow_nodes": pow_nodes,
        "float_nodes": float_nodes,
        "complex_nodes": complex_nodes,
        "ann_assign_nodes": ann_assign_nodes,
        "named_expr_nodes": named_expr_nodes,
    }


def audit_study_hygiene(track_dir: Path) -> dict[str, object]:
    py_path = track_dir.joinpath("verify_coxeter_600cell.py")
    ast_stats = audit_python_source_text(read_utf8_no_crlf(py_path), py_path.name)
    test_path = track_dir.joinpath("test_coxeter_600cell.py")
    if test_path.is_file():
        audit_python_source_text(read_utf8_no_crlf(test_path), test_path.name)
    for rel in (
        "README.md",
        SPEC_FILENAME,
        "Coxeter600CellHopfEpiJEPA.lean",
        "Coxeter600CellHopfEpiJEPA/Poly.lean",
        "VerifyAxioms.lean",
        "axiom_audit.log",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
    ):
        txt = read_utf8_no_crlf(track_dir.joinpath(rel))
        require_ok(HOME_NEEDLE not in txt and USERS_NEEDLE not in txt, f"unix_home_path leak detected in {rel}")
    return {
        "assert_nodes": ast_stats["assert_nodes"],
        "div_nodes": ast_stats["div_nodes"],
        "pow_nodes": ast_stats["pow_nodes"],
        "float_nodes": ast_stats["float_nodes"],
        "complex_nodes": ast_stats["complex_nodes"],
        "script_sha256": sha256_file(py_path),
    }


# ===========================================================================
# 30 Built-In R5 Must-Fail Controls (Every Control Must Match Error Regex)
# ===========================================================================

def must_fail_control(name: str, expected_regex: str, fn) -> str:
    caught = None
    try:
        fn()
    except VerifyError as exc:
        caught = str(exc)
    require_ok(caught is not None, f"R5 must-fail control unexpectedly PASSED: {name}")
    require_ok(
        re.search(expected_regex, caught) is not None,
        f"R5 control {name} raised wrong error {caught!r} (expected /{expected_regex}/)",
    )
    return name


def run_r5_controls() -> list[str]:
    v120_base = build_v120_x2()
    v600_base = build_v600_from_v120(v120_base)
    v0 = (Z2, Z0, Z0, Z0)
    v1 = (ZPHI, Z1, ZPHI_INV, Z0)
    v2 = (ZPHI, Z0, Z1, ZPHI_INV)
    v3 = (ZPHI, ZPHI_INV, Z0, Z1)
    cell = (v0, v1, v2, v3)
    w_star = (ZPhi(1, 2), Z1, Z1, Z1)
    gens = ((Z0, Z2, Z0, Z0), (Z0, Z0, Z2, Z0), (Z1, Z1, Z1, Z1), v1)
    v120_dup = v120_base[:119] + [v120_base[0]]
    v120_bad_norm = [(ZPhi(3, 0), Z0, Z0, Z0)] + v120_base[1:]
    controls = (
        ("r5_01_v120_truncated_cardinality", "V120 cardinality mismatch", lambda: verify_v120_closure_and_cells(v120_base[:119], gens)),
        ("r5_02_v120_duplicate_vertex", "duplicate vertices", lambda: verify_v120_closure_and_cells(v120_dup, gens)),
        ("r5_03_v120_nonunit_norm", r"norm\^2 != 4", lambda: verify_v120_closure_and_cells(v120_bad_norm, gens)),
        ("r5_04_v120_fake_circumcenter_norm", "Circumcenter witness norm", lambda: verify_covering_and_v720_bounds(v120_base, cell, (Z2, Z1, Z1, Z1))),
        ("r5_05_v120_unsound_18deg_covering_claim", r"cos\^2\(theta_cov\) lower bound", lambda: verify_covering_and_v720_bounds(v120_base, cell, w_star, cov_lo_num=9045)),
        ("r5_06_v120_false_chord_ratio_claim", "Chord underestimate lower bound", lambda: verify_covering_and_v720_bounds(v120_base, cell, w_star, chord_min_pct=125)),
        ("r5_07_v720_false_136deg_covering_claim", "V720 Voronoi corner lower bracket", lambda: verify_v600_and_v720_voronoi_corner(v120_base, v600_base, v0, v1, v720_lo_num=9447)),
        ("r5_08_c4_table1_false_64b_claim", "C4 Table 1 bit count", lambda: verify_family2_hardware_layout(c4_t1_bits=512)),
        ("r5_09_v720_index_9bit_overflow", "cannot address codebook", lambda: verify_family2_hardware_layout(v720_idx_bits=9, v720_rad_bits=7)),
        ("r5_10_lut_axis_major_fake_cap_64", "Axis-major LUT must exceed zero-spill register cap", lambda: verify_family2_hardware_layout(reg_cap=64)),
        ("r5_11_lut_wrong_warp_width_64", "Token-transposed LUT regs != 2", lambda: verify_family2_hardware_layout(warp_lanes=64)),
        ("r5_12_rope_right_inverse_sign_swap_bug", "Two-sided quaternion RoPE identity mismatch", lambda: verify_family3_rope_hopf_kbias(right_sign=-1)),
        ("r5_13_anna_nonzero_mean_rows", "offset_share != 0", lambda: verify_family4_anna_epijepa_heritage(
            antipodal_rows=[(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (-1, -1, -1, -1)]
        )),
        ("r5_14_anna_full_rank_hadamard_not_rank1", "nonzero 2x2 minor", lambda: verify_family4_anna_epijepa_heritage(
            antipodal_rows=[(1, 1, 1, 1), (1, -1, 1, -1), (-1, 1, -1, 1), (-1, -1, -1, -1)]
        )),
        ("r5_15_epijepa_zero_eta_no_barrier", "eta must be positive", lambda: verify_family4_anna_epijepa_heritage(etas=(Fraction(0),))),
        ("r5_16_kashi_broken_sexagesimal_radius", "Al-Kashi 1/225", lambda: verify_family4_anna_epijepa_heritage(kashi_r=59)),
        ("r5_17_lean_axiom_log_propext_leak", "Forbidden axiom 'propext'", lambda: parse_axiom_audit_log(
            "\n".join(f"'Coxeter600CellHopfEpiJEPA.{t}' depends on axioms: [propext]" for t in EXPECTED_THEOREMS),
            "Coxeter600CellHopfEpiJEPA",
            EXPECTED_THEOREMS,
        )),
        ("r5_18_lean_unclosed_block_comment", "Unclosed Lean block comment", lambda: strip_lean_comments_and_strings("/- unclosed")),
        ("r5_19_py_hygiene_bare_assert_rejected", "Bare assert forbidden", lambda: audit_python_source_text("assert True\n", "bad.py")),
        ("r5_20_py_hygiene_float_div_rejected", "True division", lambda: audit_python_source_text("x = 1 / 2\n", "bad.py")),
        ("r5_21_py_hygiene_home_path_leak_rejected", "unix_home_path leak", lambda: audit_python_source_text('p = "' + chr(47) + 'ho' + 'me' + chr(47) + 'u"\n', "bad.py")),
        ("r5_22_json_duplicate_key_rejected", "Duplicate JSON key", lambda: load_json_strict('{"a": 1, "a": 2}')),
        ("r5_23_json_nan_constant_rejected", "Forbidden JSON constant", lambda: load_json_strict('{"x": NaN}')),
        ("r5_24_uint16_index_overflow_rejected", "index out of 10-bit range", lambda: verify_uint16_packing(1024, 0)),
        ("r5_25_v720_qstar_machin_taylor_136_rejected", r"Machin\+Taylor cos\^2\(13\.6 deg\)", lambda: verify_v600_and_v720_voronoi_corner(v120_base, v600_base, v0, v1, angle136_num=9448)),
        ("r5_26_spec_minimal_tamper_rejected", "Specification constant table mismatch", lambda: parse_and_verify_spec("# Fake\nG1 G4\n")),
        ("r5_27_lean_char_quote_sorry_bypass_rejected", "Banned Lean token 'sorry'", lambda: check_lean_banned_tokens(strip_lean_comments_and_strings('let q := \'"\' ++ sorry'), "bad.lean")),
        ("r5_28_lean_interp_sorry_bypass_rejected", "Banned Lean token 'sorry'", lambda: check_lean_banned_tokens(strip_lean_comments_and_strings('def x := s!"{"}" ++ sorry}"'), "bad.lean")),
        ("r5_29_py_ast_truediv_dunder_rejected", "Banned attribute __truediv__", lambda: audit_python_source_text("x = (1).__truediv__(2)\n", "bad.py")),
        ("r5_30_py_ast_folded_users_leak_rejected", "Folded unix_home_path leak", lambda: audit_python_source_text('p = "' + chr(47) + 'Us" + "ers' + chr(47) + 'u"\n', "bad.py")),
    )
    return [must_fail_control(name, pat, fn) for name, pat, fn in controls]


# ===========================================================================
# Verdict Builder, Report Renderer, & Strict Disk Verification (--write / --check)
# ===========================================================================

def verify_all(
    track_dir: Path,
    run_live_lean: bool = True,
    run_cmd_fn=None,
    expected_spec_sha: str | None = SPEC_SHA256,
) -> dict[str, object]:
    spec_path = track_dir.joinpath(SPEC_FILENAME)
    spec_text = read_utf8_no_crlf(spec_path)
    spec_stats = parse_and_verify_spec(spec_text)
    spec_sha = sha256_file(spec_path)
    if expected_spec_sha is not None:
        require_ok(
            spec_sha == expected_spec_sha,
            f"Specification SHA-256 mismatch: {spec_sha} != {expected_spec_sha}",
        )

    fam1 = verify_family1_600cell_v720()
    fam2 = verify_family2_hardware_layout()
    fam3 = verify_family3_rope_hopf_kbias()
    fam4 = verify_family4_anna_epijepa_heritage()
    lean_static = audit_lean_sources(track_dir)
    py_hygiene = audit_study_hygiene(track_dir)
    r5_names = run_r5_controls()

    lean_live = run_live_lean_verification(track_dir, run_cmd_fn=run_cmd_fn) if run_live_lean else None
    lean_mode = "live_lean_verified" if run_live_lean else "static_only_no_live_lean"

    g1 = (
        _strict_int_eq(fam1["v120_count"], 120)
        and _strict_int_eq(fam1["v120_closure_pairs"], 14400)
        and _strict_int_eq(fam1["v120_tetrahedral_cells"], 600)
        and _strict_int_eq(fam1["v600_distinct_count"], 600)
        and _strict_int_eq(fam1["v720_union_count"], 720)
        and _strict_int_eq(fam1["v720_qstar_v120_hits"], 1)
        and _strict_int_eq(fam1["v720_qstar_v600_hits"], 5)
        and fam1["v720_mc_136_obstruction_verified"] is True
    )
    g2 = (
        _strict_int_eq(fam2["c4_table1_bytes"], 66)
        and _strict_int_eq(fam2["v720_packet_bytes"], 64)
        and _strict_int_eq(fam2["lut_pressure_cut_factor"], 30)
        and fam3["hopf_2beta_exact"] is True
        and fam3["kbias_zero_bpw_exact"] is True
    )
    g3 = (
        _strict_int_eq(fam4["anna_antipodal_dirichlet"], 0)
        and _strict_int_eq(fam4["anna_antipodal_rank"], 1)
        and fam4["anna_antipodal_offset_share_q"] == "0"
        and _strict_int_eq(fam4["epijepa_gram_checks"], 12)
        and fam4["heritage_girih_chebyshev_verified"] is True
        and fam4["heritage_kashi_contraction_q"] == "1/225"
        and fam4["heritage_kashi_alt_contraction_q"] == "1/625"
    )
    g4 = (
        _strict_int_eq(spec_stats["constants_count"], len(EXPECTED_CONSTANTS))
        and _strict_int_eq(spec_stats["theorems_count"], len(EXPECTED_THEOREMS))
        and _strict_int_eq(lean_static["theorem_count"], 24)
        and _strict_int_eq(lean_static["constants_bound"], len(EXPECTED_CONSTANTS))
        and _strict_int_eq(len(r5_names), EXPECTED_R5_COUNT)
        and _strict_int_eq(py_hygiene["assert_nodes"], 0)
        and lean_live is not None
        and _strict_int_eq(lean_live["lake_build_rc"], 0)
        and _strict_int_eq(lean_live["leanchecker_rc"], 0)
        and _strict_int_eq(lean_live["verify_axioms_rc"], 0)
        and _strict_int_eq(lean_live["axiom_count"], 0)
    )
    overall = g1 and g2 and g3 and g4

    payload = {
        "execution_mode": "cpu_only_pure_q_and_pure_init_lean436",
        "family1": fam1,
        "family2": fam2,
        "family3": fam3,
        "family4": fam4,
        "gate_verification_scope": {
            "external_cli_gates_required": [
                "3x_python3_I_bit_identical_check",
                "direct_lean_kernel_and_leanchecker_fresh",
                "ci_hygiene_and_ast_audit",
            ],
            "in_script_checks": [
                "spec_md_table_gates_theorems_and_sha256",
                "family1_600cell_v600_v720_qstar_machin_taylor_exact",
                "family2_hardware_64b_and_lut_exact",
                "family3_rope_hopf_kbias_quant_err_exact",
                "family4_anna_offset_share_epijepa_heritage_exact",
                "lean_static_lexer_tomllib_constants_and_axiom_log",
                "python_ast_dunder_folded_leak_and_symlink_hygiene",
                "r5_30_regex_checked_must_fail_controls",
            ],
            "live_lean_executed": run_live_lean,
        },
        "verification_gates": {
            "G1": g1,
            "G2": g2,
            "G3": g3,
            "G4": g4,
        },
        "lean_audit": lean_static,
        "lean_live": lean_live,
        "lean_verification_mode": lean_mode,
        "overall_pass": overall,
        "spec_audit": spec_stats,
        "spec_md_sha256": spec_sha,
        "python_hygiene": py_hygiene,
        "r5_killed_count": len(r5_names),
        "r5_killed_names": r5_names,
        "schema": "math0.coxeter_h4_600cell_rope_epijepa.v1",
        "study": "coxeter-h4-600cell-rope-epijepa",
    }
    payload_sha = sha256_bytes(dumps_json_canonical(payload).encode("utf-8"))
    return {
        "payload": payload,
        "payload_sha256": payload_sha,
    }


def render_report(verdict: dict[str, object]) -> str:
    p = verdict["payload"]
    vg = p["verification_gates"]
    la = p["lean_audit"]
    f1 = p["family1"]
    f2 = p["family2"]
    f3 = p["family3"]
    f4 = p["family4"]
    scope = p["gate_verification_scope"]
    status = "PASS" if p["overall_pass"] is True else "FAIL"
    live_note = (
        f"live_lean_verified (`{la['theorem_count']}` zero-axiom theorems, `lake_build_rc=0`, `leanchecker_rc=0`, `verify_axioms_rc=0`)"
        if scope["live_lean_executed"] is True
        else f"static_only_no_live_lean (`{la['theorem_count']}` theorems statically audited; live `lake build`/`leanchecker` not executed in this mode)"
    )
    lines = [
        "# Exact Verification Report: Coxeter $H_4$ 600-Cell / `V720` / 64B / RoPE-Hopf + `ANNA` vs `EpiJEPA` + Heritage Bridge",
        "",
        "- **Study:** `coxeter-h4-600cell-rope-epijepa` (`Coxeter600CellHopfEpiJEPA` pure-`Init` Lean `4.36.0` + pure-$\\mathbb{Q}$ oracle)",
        f"- **Verdict:** `{status}` (`overall_pass={p['overall_pass']}`)",
        f"- **Lean Verification Mode:** {live_note}",
        f"- **Spec SHA-256:** `{p['spec_md_sha256']}`",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        "",
        "## Verification Gates",
        "",
        "| Gate | Status | Summary |",
        "| :--- | :--- | :--- |",
        f"| `G1` | `{'PASS' if vg['G1'] else 'FAIL'}` | 600-cell `V120` (`120` verts, `14,400` 2I closure, `600` cells & `V600` centers, global `cos^2(theta_cov)=(2+3*phi)/8 < (2+phi)/4`, `>23%` chord gap) + disjoint `V720` (`720` pts, constructive `qStarV720` `1+5=6` hits, `9423/10000 < 1/||q*||^2 < 9424/10000`, Machin+Taylor `cos^2(13.6 deg) > 9447/10000`) |",
        f"| `G2` | `{'PASS' if vg['G2'] else 'FAIL'}` | `C4` `66 B` misalignment vs `V720` `64 B` exact alignment (`4x` 32k KV VRAM), `60 -> 2` (`30x`) LUT register bound, `(rad << 10) | idx` bijection, two-sided `pL*q*pR` RoPE vs `pR^-1` sign-swap bug, Hopf `S^1` invariance & `2*beta` doubling, `0-bpw` `k_bias` linearity & `quantErr` invariance |",
        f"| `G3` | `{'PASS' if vg['G3'] else 'FAIL'}` | `ANNA` chordal Dirichlet + 4-row Rank-1 antipodal collapse witness (`L_ANNA=0`, `rank=1`, formal `offset_share=0` vs shifted `{f4['anna_shifted_offset_share_q']}`) vs `EpiJEPA` `det(I+eta W^T W)=1+n*eta < (1+eta)^n` + Heritage Girih / Al-Kashi (`{f4['heritage_kashi_contraction_q']}`, `{f4['heritage_kashi_alt_contraction_q']}`) / Al-Tusi |",
        f"| `G4` | `{'PASS' if vg['G4'] else 'FAIL'}` | Pure-`Init` Lean `4.36.0` (`{la['theorem_count']}/{la['theorem_count']}` zero-axiom, `{la['constants_bound']}` bound constants, `live_lean_executed={scope['live_lean_executed']}`) + `{p['r5_killed_count']}/{p['r5_killed_count']}` regex-checked R5 must-fail controls + hardened AST/TOML/symlink hygiene |",
        "",
        "## Exact Oracle Summary",
        "",
        f"- **Family 1 (`V120`/`V600`/`V720`):** `v120_count={f1['v120_count']}`, `closure_pairs={f1['v120_closure_pairs']}`, `cells={f1['v120_tetrahedral_cells']}`, `v600_distinct={f1['v600_distinct_count']}`, `v720_union={f1['v720_union_count']}`, `qstar_hits={f1['v720_qstar_v120_hits']}+{f1['v720_qstar_v600_hits']}`, `cov_v120_cos2 in {f1['cov_v120_cos2_bracket_q']}`, `cov_v720_cos2 in {f1['cov_v720_cos2_bracket_q']}`, `chord_ratio_lower_pct>{f1['chord_ratio_lower_pct']}%`.",
        f"- **Family 2 (`Hardware`):** `c4_t1={f2['c4_table1_bytes']} B` (`{f2['c4_table1_cache_lines']}` lines), `v720={f2['v720_packet_bytes']} B` (`{f2['v720_effective_bpw']}` bpw, 8B `{f2['vram_8b_gib_q']}` GiB, 3B `{f2['vram_3b_mib_q']}` MiB), LUT `{f2['lut_axis_major_regs']} -> {f2['lut_transposed_regs']}` regs (`{f2['lut_pressure_cut_factor']}x`).",
        f"- **Family 3 (`RoPE-Hopf`):** `{f3['rope_hopf_cases_checked']}` exact Pythagorean cases, sign-swap witness delta `{f3['sign_swap_discrepancy_q']}`, `k_bias` scale `{f3['kbias_test_scale']}`.",
        f"- **Family 4 (`ANNA/EpiJEPA/Heritage`):** `n={f4['anna_antipodal_rows']}` antipodal `L_ANNA={f4['anna_antipodal_dirichlet']}` (`rank={f4['anna_antipodal_rank']}`, `offset_share={f4['anna_antipodal_offset_share_q']}`, shifted `{f4['anna_shifted_offset_share_q']}`), `{f4['epijepa_gram_checks']}` exact Gram det checks (`4x4` gap at `eta=1`: `{f4['epijepa_4x4_gap_at_eta1']}`), Al-Kashi `{f4['heritage_kashi_contraction_q']}` & `{f4['heritage_kashi_alt_contraction_q']}`.",
        "",
        "## Gate Verification Scope",
        "",
        f"- **In-Script Checks Active:** `{', '.join(scope['in_script_checks'])}`",
        f"- **External CLI Gates Required:** `{', '.join(scope['external_cli_gates_required'])}`",
        "",
    ]
    return "\n".join(lines)


def check_unlisted_files(track_dir: Path) -> None:
    found = set()
    for dirpath, dirnames, filenames in os.walk(str(track_dir), followlinks=False):
        dp = Path(dirpath)
        for dname in dirnames:
            dpath = dp.joinpath(dname)
            require_ok(not dpath.is_symlink(), f"Symlink directory forbidden: {dname}")
            require_ok(dname not in (".lake", "__pycache__"), f"Forbidden build/cache directory: {dname}")
        for fname in filenames:
            fpath = dp.joinpath(fname)
            require_ok(not fpath.is_symlink(), f"Symlink file forbidden: {fname}")
            found.add(fpath.relative_to(track_dir).as_posix())
    extra = sorted(found - ALLOWED_STUDY_FILES)
    require_ok(len(extra) == 0, f"Unlisted files in study directory: {extra}")


def check_artifacts(track_dir: Path, run_live_lean: bool = True, run_cmd_fn=None) -> dict[str, object]:
    check_unlisted_files(track_dir)
    rederived = verify_all(track_dir, run_live_lean=run_live_lean, run_cmd_fn=run_cmd_fn)
    disk_verdict = load_json_strict(read_utf8_no_crlf(track_dir.joinpath(CERT_FILENAME)))
    require_ok(strict_json_eq(rederived, disk_verdict), f"{CERT_FILENAME} differs from exact re-derivation")
    disk_report = read_utf8_no_crlf(track_dir.joinpath(REPORT_FILENAME))
    require_ok(disk_report == render_report(rederived), f"{REPORT_FILENAME} differs from exact re-derivation")
    require_ok(rederived["payload"]["overall_pass"] is True, "Overall verdict is not PASS")
    return rederived


def write_artifacts(track_dir: Path, run_live_lean: bool = True, run_cmd_fn=None) -> dict[str, object]:
    verdict = verify_all(track_dir, run_live_lean=run_live_lean, run_cmd_fn=run_cmd_fn)
    require_ok(verdict["payload"]["overall_pass"] is True, "Refusing to write non-PASS verdict")
    atomic_write_text(track_dir.joinpath(CERT_FILENAME), dumps_json_canonical(verdict))
    atomic_write_text(track_dir.joinpath(REPORT_FILENAME), render_report(verdict))
    check_unlisted_files(track_dir)
    return verdict


def main(argv: list[str] | None = None, track_dir: Path | None = None, run_cmd_fn=None) -> int:
    args = sys.argv[1:] if argv is None else argv
    root = Path(__file__).resolve().parent if track_dir is None else track_dir
    allowed_flags = {"--write", "--check", "--test", "--live-lean", "--static-lean", "--json"}
    for tok in args:
        if tok not in allowed_flags:
            raise VerifyError("Usage: verify_coxeter_600cell.py [--write | --check | --test] [--live-lean | --static-lean] [--json]")
    arg_set = set(args)
    mode_flags = arg_set & {"--write", "--check", "--test"}
    if len(mode_flags) > 1:
        raise VerifyError("Usage: --write, --check, and --test are mutually exclusive")
    if "--live-lean" in arg_set and "--static-lean" in arg_set:
        raise VerifyError("Usage: --live-lean and --static-lean are mutually exclusive")
    if "--test" in arg_set:
        if str(root) not in sys.path:
            sys.path.insert(0, str(root))
        import test_coxeter_600cell
        return test_coxeter_600cell.run_all_tests()
    run_live = "--static-lean" not in arg_set
    if "--write" in arg_set:
        verdict = write_artifacts(root, run_live_lean=run_live, run_cmd_fn=run_cmd_fn)
        if "--json" in arg_set:
            sys.stdout.write(dumps_json_canonical(verdict))
        else:
            print(f"COXETER_600CELL_WRITE_PASS payload_sha256={verdict['payload_sha256']}")
        return 0
    verdict = check_artifacts(root, run_live_lean=run_live, run_cmd_fn=run_cmd_fn)
    if "--json" in arg_set:
        sys.stdout.write(dumps_json_canonical(verdict))
    else:
        print(f"COXETER_600CELL_CHECK_PASS payload_sha256={verdict['payload_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
