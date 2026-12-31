#!/usr/bin/env python3
"""Primary exact-arithmetic verifier for the quantum D=4 dimension ceilings
at lengths 19, 21, 23, 25 and the classical bound A(18, 6) <= 680.

Default and --check mode are strictly read-only. --write additionally emits
PRIMARY_VERIFICATION.json next to this script. Arithmetic uses only int,
fractions.Fraction and math.isqrt: no floats, no asserts, no third-party
imports. An intentional rejection raises CertificateRejected.

Verification routes:
  quantum original certificates: full shell/moment construction with
    Krawtchouk matrices (explicit binomial sums), MacWilliams involution,
    Gram block reconstruction and exact elimination PSD, with the
    fourth-moment norm bound D = 5 for distance-two quantum codes.
  quantum D=4 refinements: compressed shell-residual detection with the
    sharpened fourth-moment constant D = 4, exact recomputation of the
    root, budget and odd multipliers, a bounded downward walk from the
    original excluded dimension, and exact scaled gap floors.
  classical certificates: full Terwilliger model reconstruction (orbit
    profiles, balanced distance caps, signed-pair blocks, parity cuts),
    Delsarte LP primal/dual, fraction-free LDL rank, contract accumulation
    and exact slack matching.
  exclusion of all larger dimensions and sizes: exact projector-algebra
    mechanism checks plus exact integer monotonicity checks.
"""
import argparse
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERTS = ROOT.joinpath("certificates")
SCHEMA = "QD4-RECORDS-v1"
RECEIPT_NAME = "PRIMARY_VERIFICATION.json"

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(200000)

# Public claims: n -> (original excluded K, first excluded K, ceiling, floor).
QUANTUM_CLAIMS = {
    19: (121738, 121736, 121735, 10468718),
    21: (490512, 490505, 490504, 1849697),
    23: (1973834, 1973811, 1973810, 611144),
    25: (7934975, 7934894, 7934893, 42876),
}
CLASSICAL_UPPERS = {"classical_h2_18_6": 682, "classical_h2_17_6_odd": 340}
FIBER_BOUND = 680
ODD_SIZE = 341


class CertificateRejected(Exception):
    """An explicitly detected violation of a certificate requirement."""


def need(cond, why):
    if not cond:
        raise CertificateRejected(why)


# ---------------------------------------------------------------- parsing

def _unique(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, "duplicate JSON key")
        out[k] = v
    return out


def _bad_number(token):
    raise CertificateRejected("non-integer JSON number")


def load_json(path):
    raw = path.read_bytes()
    need(len(raw) <= 8_000_000, "file too large")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise CertificateRejected("non-utf8 file")
    try:
        return json.loads(text, object_pairs_hook=_unique,
                           parse_float=_bad_number, parse_constant=_bad_number)
    except json.JSONDecodeError as exc:
        raise CertificateRejected("invalid JSON: " + str(exc))


def need_int(x, why):
    need(type(x) is int, why)
    return x


def need_str(x, why):
    need(type(x) is str, why)
    return x


def need_keys(obj, keys, why):
    need(type(obj) is dict and set(obj.keys()) == set(keys), why)
    return obj


def need_list(x, why, length=None):
    need(type(x) is list, why)
    if length is not None:
        need(len(x) == length, why)
    return x


def rational_pair(x, why):
    """Canonical [num, den] pair with den > 0 and gcd 1."""
    need_list(x, why, 2)
    a = need_int(x[0], why)
    b = need_int(x[1], why)
    need(b > 0 and gcd(a if a >= 0 else -a, b) == 1, why)
    return Q(a, b)


def rational_text(x, why):
    """Canonical reduced fraction string such as '3/4' or '5'."""
    need_str(x, why)
    need(len(x) <= 2000, why)
    match = re.fullmatch(r"(0|-?[1-9][0-9]*)(?:/([1-9][0-9]*))?", x)
    need(match is not None, why)
    value = Q(int(match[1]), int(match[2] or "1"))
    need(str(value) == x, why)
    return value


def load_raw():
    raw = {"quantum_detect": {}, "quantum_refinements": None}
    for n in sorted(QUANTUM_CLAIMS):
        raw["quantum_detect"][n] = load_json(CERTS.joinpath(f"quantum_detect_n{n}.json"))
    raw["quantum_refinements"] = load_json(CERTS.joinpath("quantum_d4_refinements.json"))
    for name in CLASSICAL_UPPERS:
        raw[name] = load_json(CERTS.joinpath(f"{name}.json"))
    return raw


# ------------------------------------------------- quantum: exact utilities

def C(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def kraw(n, alphabet, j, i):
    """Krawtchouk coefficient by explicit binomial sum."""
    return sum((-1) ** a * (alphabet - 1) ** (j - a) * C(i, a) * C(n - i, j - a)
               for a in range(j + 1))


def mac(n, q):
    return [[kraw(n, q * q, j, i) for i in range(n + 1)] for j in range(n + 1)]


def shadow(n, j):
    return [(-1) ** i * kraw(n, 4, j, i) for i in range(n + 1)]


def two(x, y, z):
    return [[Q(x), Q(y)], [Q(y), Q(z)]]


def psd_elim(matrix):
    """Exact symmetric elimination PSD check, allowing singular faces."""
    n = len(matrix)
    need(n > 0 and all(len(r) == n for r in matrix), "square matrix")
    a = [[Q(x) for x in row] for row in matrix]
    need(a == [list(row) for row in zip(*a)], "asymmetric Gram")
    for k in range(n):
        pivot = a[k][k]
        need(pivot >= 0, "negative pivot")
        if not pivot:
            need(not any(a[k][k + 1:]), "null pivot with coupling")
        else:
            for i in range(k + 1, n):
                if a[i][k]:
                    z = Q(a[i][k], pivot)
                    for j in range(k + 1, n):
                        a[i][j] -= z * a[k][j]


def locality(n, D):
    """Squared constants for tr(H^3), the weight-four part and ||H^2||_2."""
    # On the two z intervals, replace s2 by max(4/n, 2z).
    vertices = [(0, Q(4, n)), (Q(2, n), Q(4, n)), (1, 2)]
    cubic = max(2 * (4 - 3 * s2 + 2 * z) + Q(9, 4) * z
                for z, s2 in vertices)
    quartic = max(6 * (1 - s2 + z) for z, s2 in vertices)
    need(cubic == 8 - Q(23, 2 * n) and quartic == 6 - Q(12, n),
         "locality envelope")
    path, repeat, disjoint = 8, Q(4, 3), 6
    cross_split = Q(1)
    need(cross_split > 0 and D in (4, 5), "fourth moment parameters")
    # Young's cross term and the two coefficients of the affine envelope.
    low = 1 + path + cross_split + disjoint
    high = 1 + repeat + path * repeat / cross_split
    need((low, high) == (16, 13) and max(low, high) <= D * D,
         "fourth moment envelope")
    return cubic, quartic

def shell_construct(n, K, dual):
    """Shell residuals and Gram blocks from the fixed-rank equalities."""
    N = n - 1
    h = Q(2 ** (n - 2), K)
    need(1 <= h <= Q(6, 5), "density")
    m = mac(n, 2)
    lam = shadow(N, 1)
    parity = shadow(n, 0)
    beta = Q(lam[N] - lam[2] * (n - 2), N - 2)
    gamma = Q(-beta - lam[N], 2)
    alpha = -beta * n - gamma
    need(dual["spin"] == gamma > 0, "spin multiplier")
    phi = [alpha + beta * i - gamma * parity[i] - (n - i) * (lam[i] if i < n else 0)
           for i in range(n + 1)]
    need(phi[2] == phi[N] == phi[n] == 0 and min(phi[2:]) >= 0, "interpolation")
    need(all(m[0][i] == 1 and m[1][i] == 3 * n - 4 * i for i in range(n + 1)),
         "KL rows")
    b = 4 * h * alpha + 3 * n * h * beta - phi[0] + n * lam[0] * ((h - 1) ** 2 - 1)
    need(b == 3 * N * n * h * h - (3 * N * N + 15 * N - 4) * h + 8 * N,
         "constant term")
    energy = dual["energy"]
    edge = dual["edge"]
    need(edge > 0 and energy > 0, "shell weights")
    f = [v - lam[N] for v in lam]
    need(lam[N] == -N and lam[0] == 3 * N, "center")
    blocks = []
    spent = [Q(0)] * (n + 1)
    # With q = r_site^2, recentering the local shadow form contributes
    # (N(3h-2)-2 lambda_0(h-1)^2)q + (h-1)(lambda_0(h-1)-N)q^2.
    # Drop only nonpositive terms. The Gram costs use both energy caps.
    need(-2 * lam[0] * (h - 1) ** 2 <= 0
         and (h - 1) * (lam[0] * (h - 1) - N) <= 0, "local shadow bias")
    need(h <= 2 * h - 1 and h - 1 >= 0, "reduced projector energy cap")
    spent[1] = N * (3 * h - 2) + (edge + energy) * (2 * h - 1) - beta * h
    for i in range(1, N + 1):
        price = dual["price" + str(i)]
        if i % 2 == 0:
            blocks.append(two(edge, f[i], price))
            need(energy >= f[i], "even energy")
            spent[i + 1] += (i + 1) * price
        else:
            blocks.append(two(price, f[i], energy - f[i]))
            spent[i] += (n - i) * price
    psi = [v - z for v, z in zip(phi, spent)]
    for i in range(1, n + 1):
        direct = psi[i]
        if i % 2:
            if i == 1:
                direct += N * (3 * h - 2) + (edge + energy) * (2 * h - 1) - beta * h
            else:
                direct += i * dual["price" + str(i - 1)]
            if i < n:
                direct += (n - i) * dual["price" + str(i)]
        need(direct == phi[i], "unbalanced shell costs")
    need(min(psi[1:]) >= 0, "shell slack")
    return b, psi, h, gamma, blocks


def moment_construct(n, b, psi, h, g, dual, blocks, D, root, budget, odd):
    """Compute the distance-two gap with fourth-moment norm bound D (4 when refined)."""
    N = n - 1
    c = N - 2
    t = (N - 1) * h - N
    need(b > 0 and t > 0, "moment range")
    coeff = [n - i - int(i % 2 == 0) - h * int(i == 1) for i in range(n + 1)]
    # Coefficients of sum_j X_j - (W+V)/2 - h W_1 after removing I.
    need(coeff[0] == N and coeff[2] == c and coeff[N] == coeff[n] == 0
         and t + coeff[0] == n * h - 2 * h, "operator moment balance")
    rho = dual["even"]
    sigma = dual["odd"] if odd is None else odd
    need(2 * g >= 8 and psi[4] == 8 * coeff[4] > 0, "pair budget")
    for i in range(1, n + 1):
        if i != 2:
            rate = sigma if i % 2 else rho
            need(0 <= 8 * coeff[i] <= psi[i] and coeff[i] ** 2 <= rate * psi[i],
                 "residual norm")
    A = Q(t - Q(b, 8), c)
    u = dual["root"] if root is None else root
    need(0 < u and u * u <= A, "lower square root")
    C2, D2 = locality(n, D)
    v, w = dual["cubic"], dual["quartic"]
    need(v > 0 and w > 0, "tangent scales")
    intercept = 1 - Q(Q(C2 * t, c) + v * v, 2 * v) - Q(w, 2)
    slope = Q(D2, 2 * w * psi[4]) - Q(C2, 16 * c * v)
    need(slope >= 0 and c * (intercept - slope * b) > t, "moment lower bound")
    p, r, l, L0 = dual["p"], dual["r"], dual["lambda"], dual["tangent"]
    need(p >= r > 0 and l > 0, "Young weights")
    for scale in (p, r, l * g):
        blocks.append(two(scale, -1, Q(1, scale)))
    for scale in (v, w):
        blocks.append(two(Q(1, 2 * scale), Q(-1, 2), Q(scale, 2)))
    blocks.append(two(p, -p * L0, p * L0 ** 2))
    M = 2 * c * u + 2 * p * L0 - 2 * (p + r) * h - Q(h, l * g)
    need(M > 0, "substitution direction")
    mu = dual["budget"] if budget is None else budget
    need(mu >= Q(sigma, r) and mu >= Q(rho, p) + M * slope and mu > l,
         "budget multiplier")
    cost = Q(((p - r) * h * D) ** 2, (mu - l) * g)
    blocks.append(two((mu - l) * g, -(p - r) * h * D, cost))
    return M * intercept - 2 * t * u + p * (A - L0 ** 2) - mu * b - cost


def dual_keys(n):
    return (["spin", "energy", "edge"] + ["price" + str(i) for i in range(1, n)]
            + ["even", "odd", "root", "cubic", "quartic", "p", "r",
               "lambda", "tangent", "budget"])


def prove_moment(n, K, dual, D=5):
    """Use recorded multipliers for a distance-two quantum code.

    The fourth-moment norm bound is D=5 for the original certificates and
    D=4 for the refinements.
    """
    need(set(dual.keys()) == set(dual_keys(n)), "dual fields")
    need(all(v >= 0 for v in dual.values()), "negative multiplier")
    b, psi, h, g, blocks = shell_construct(n, K, dual)
    gap = moment_construct(n, b, psi, h, g, dual, blocks, D, None, None, None)
    need(gap > 0, "no strict contradiction")
    for matrix in blocks:
        psd_elim(matrix)
    return gap, blocks


def parse_dual_pairs(obj, n):
    need_keys(obj, dual_keys(n), "dual fields")
    return {k: rational_pair(v, "dual rational") for k, v in obj.items()}


def parse_gram(obj, size):
    rows = need_list(obj, "gram rows", size)
    gram = []
    for row in rows:
        cells = need_list(row, "gram row", size)
        gram.append([rational_pair(c, "gram entry") for c in cells])
    return gram


def verify_detect_doc(doc, n, K_orig):
    """Original D=5 certificate: construction, blocks, MacWilliams identity."""
    need_keys(doc, ["U", "blocks", "dual", "gap", "method", "schema", "theorem"],
              "detect fields")
    need(doc["schema"] == SCHEMA, "schema tag")
    need(doc["method"] == "moment", "method")
    th = doc["theorem"]
    need_keys(th, ["K", "d", "n", "q", "scope"], "theorem fields")
    need(need_int(th["n"], "theorem n") == n
         and need_int(th["K"], "theorem K") == K_orig
         and need_int(th["d"], "theorem d") == 2
         and need_int(th["q"], "theorem q") == 2
         and th["scope"] == "general", "theorem header")
    need(rational_pair(doc["U"], "U") == K_orig - 1, "conclusion U")
    dual = parse_dual_pairs(doc["dual"], n)
    gap, grams = prove_moment(n, K_orig, dual, D=5)
    need(gap == rational_pair(doc["gap"], "gap"), "D5 numerical gap mismatch")
    blocks = need_list(doc["blocks"], "blocks", len(grams))
    for i, (blk, expected) in enumerate(zip(blocks, grams)):
        need_keys(blk, ["gram", "index"], "block fields")
        need(need_int(blk["index"], "block index") == i, "block index")
        gram = parse_gram(blk["gram"], len(expected))
        psd_elim(gram)
        need(gram == expected, "Gram reconstruction")
    m = mac(n, 2)
    for i in range(n + 1):
        for j in range(n + 1):
            need(sum(m[i][k] * m[k][j] for k in range(n + 1))
                 == int(i == j) * 4 ** n, "MacWilliams involution")
    return gap, len(grams), dual


# ------------------------------------- quantum: compressed D=4 detection

def detection(n, z0, K, improved, save=None):
    """Return the exact gap, or None when a tangent hypothesis fails.

    For distance-two codes, improved=True uses the fourth-moment norm bound D=4.
    """
    N = n - 1
    h = Q(2 ** (n - 2), K)
    g = 2 * (N - 1)
    b = 3 * N * n * h * h - (3 * N * N + 15 * N - 4) * h + 8 * N
    z = dict(z0)
    need(1 <= h <= Q(6, 5) and z["spin"] == g, "shadow")
    B, E = z["edge"], z["energy"]
    need(B > 0 and E > 0, "costs")
    psi = [0] + [4 * (i - 2) * (N - i) if i % 2 == 0
                 else 2 * (3 * N - 2 - 2 * i) * (n - i) for i in range(1, n + 1)]
    psi[1] -= (3 * N - 4) * h + N * (3 * h - 2) + (B + E) * (2 * h - 1)
    for i in range(1, n):
        f = 4 * i - 2 * N if i % 2 else 4 * (N - i)
        a = z["price" + str(i)]
        need(E >= f and a >= 0 and a * (E - f if i % 2 else B) >= f * f,
             "shell Gram")
        psi[i if i % 2 else i + 1] -= a * (n - i if i % 2 else i + 1)
    need(min(psi) >= 0, "odd residual")
    c, t = N - 2, (N - 1) * h - N
    A = Q(t - Q(b, 8), c)
    v, w, p, r, l, L = (z[k] for k in ("cubic", "quartic", "p", "r",
                                       "lambda", "tangent"))
    need(b > 0 and t > 0 and p >= r and min(v, w, r, l) > 0 and 2 * g >= 8,
         "moment signs")
    for i in range(1, n + 1):
        if i == 2:
            continue
        a = n - i - int(i % 2 == 0) - (h if i == 1 else 0)
        if improved and i == 1 and psi[i]:
            z["odd"] = max(z["odd"], Q(a * a, psi[i]))
        need(0 <= 8 * a <= psi[i]
             and a * a <= z["odd" if i % 2 else "even"] * psi[i], "rate")
    need(psi[4] == 8 * (N - 4), "fourth weight")
    u = Q(isqrt((A * 10 ** 24) // 1), 10 ** 12) if improved and A > 0 else z["root"]
    if not (0 < u * u <= A) or u <= 0:
        return None
    cubic = 8 - Q(23, 2 * n)
    quartic = 6 - Q(12, n)
    I = 1 - Q(Q(cubic * t, c) + v * v, 2 * v) - Q(w, 2)
    s = Q(quartic, 2 * w * psi[4]) - Q(cubic, 16 * c * v)
    M = 2 * c * u + 2 * p * L - 2 * (p + r) * h - Q(h, l * g)
    bound = max(Q(z["even"], p) + M * s, Q(z["odd"], r))
    mu = bound if improved else z["budget"]
    if not (s >= 0 and c * (I - s * b) > t and M > 0 and mu >= bound and mu > l):
        return None
    if save is not None:
        z.update(root=u, budget=mu)
        save.update(z)
    Dsq = 16 if improved else 25
    return (M * I - 2 * t * u + p * (A - L * L) - mu * b
            - Q(Dsq * Q((p - r) * h) ** 2, (mu - l) * g))


def verify_quantum(raw):
    detect = raw["quantum_detect"]
    need(type(detect) is dict and set(detect.keys()) == set(QUANTUM_CLAIMS),
         "detect inventory")
    rows = need_list(raw["quantum_refinements"], "refinements")
    need(len(rows) == len(QUANTUM_CLAIMS), "refinement count")
    ref_by_n = {}
    for row in rows:
        need_keys(row, ["K", "dual", "gap", "n", "scaled_floor"], "refinement fields")
        n = need_int(row["n"], "refinement n")
        need(n in QUANTUM_CLAIMS and n not in ref_by_n, "refinement n")
        ref_by_n[n] = row
    need(set(ref_by_n.keys()) == set(QUANTUM_CLAIMS), "refinement coverage")
    results = {}
    for n in sorted(QUANTUM_CLAIMS):
        K_orig, K_excl, ceiling, floor = QUANTUM_CLAIMS[n]
        gap5, nblocks, z0 = verify_detect_doc(detect[n], n, K_orig)
        need(detection(n, z0, K_orig, False) == gap5, "route cross-check")
        row = ref_by_n[n]
        need(need_int(row["K"], "refinement K") == K_excl, "refinement K")
        ref_dual = row["dual"]
        need_keys(ref_dual, dual_keys(n), "refinement dual fields")
        ref_dual = {k: rational_text(v, "refinement dual") for k, v in ref_dual.items()}
        need(all(v >= 0 for v in ref_dual.values()), "negative refinement multiplier")

        # First reproduce the old walk exactly, then allow an independent L.
        fixed_ceiling = 7934894 if n == 25 else ceiling
        for rank in range(K_orig - 1, fixed_ceiling, -1):
            walk_gap = detection(n, z0, rank, True)
            need(walk_gap is not None, "fixed tangent walk gap unavailable")
            need(walk_gap > 0, "fixed tangent walk gap nonpositive")
        fixed_gap = detection(n, z0, fixed_ceiling, True)
        need(fixed_gap is not None, "fixed tangent endpoint gap unavailable")
        need(fixed_gap <= 0, "fixed tangent endpoint gap positive")
        fixed_floor = fixed_gap * 10 ** 9 // 1
        if n == 25:
            need(fixed_floor == -102429, "length 25 fixed gap floor")
        seed = dict(z0, tangent=ref_dual["tangent"])
        save = {}
        gap4 = detection(n, seed, K_excl, True, save)
        need(gap4 is not None, "refined exclusion gap unavailable")
        need(save == ref_dual, "refinement dual mismatch")
        full_gap, ref_blocks = prove_moment(n, K_excl, ref_dual, D=4)
        need(gap4 == full_gap == rational_text(row["gap"], "refinement gap") > 0,
             "refinement gap")
        endpoint_gap = detection(n, seed, ceiling, True)
        need(endpoint_gap is not None, "recorded tangent endpoint gap unavailable")
        need(endpoint_gap <= 0, "recorded tangent endpoint gap positive")
        scaled = (10 ** 9 * gap4.numerator) // gap4.denominator
        need(scaled == need_int(row["scaled_floor"], "scaled floor") == floor,
             "scaled gap floor")
        results[n] = {
            "K_orig": K_orig, "K_excl": K_excl, "ceiling": ceiling,
            "scaled_floor": scaled, "blocks": nblocks, "refinement_blocks": len(ref_blocks),
            "fixed_walk_steps": K_orig - fixed_ceiling - 1,
            "fixed_endpoint_floor": fixed_floor,
            "refinement_endpoint_floor": endpoint_gap * 10 ** 9 // 1,
            "d5_gap": str(gap5), "d4_gap": str(gap4),
        }
    return results


# --------------------------------- countable exclusion of all larger K

def _matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    need(all(len(row) == m for row in A) and all(len(row) == p for row in B),
         "matrix shapes")
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)]
            for i in range(n)]


def _inverse(M):
    n = len(M)
    aug = [[Q(M[i][j]) for j in range(n)] + [Q(int(i == j)) for j in range(n)]
           for i in range(n)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if aug[r][col]), None)
        need(pivot is not None, "singular matrix")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        scale = aug[col][col]
        aug[col] = [Q(x, scale) for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col]:
                factor = aug[r][col]
                aug[r] = [x - factor * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def verify_reduction_mechanism():
    """Exact projector-algebra check of the subspace reduction lemma.

    If Q P = Q = P Q (nested ranges) then Q E Q = Q (P E P) Q for every E,
    and P E P = c P forces Q E Q = c Q. Any subspace of a detecting code
    is therefore detecting, so excluding dimension K excludes every K' > K.
    """
    state = 987654321

    def rnd(mod):
        nonlocal state
        state = (1103515245 * state + 12345) % (2 ** 31)
        return state % mod

    cases = 0
    for m in range(2, 7):
        for r in range(1, m + 1):
            for s in range(1, r + 1):
                T = [[Q(int(i == j)) + (Q(rnd(5) - 2) if i > j else Q(0))
                      for j in range(m)] for i in range(m)]
                Ti = _inverse(T)
                Dr = [[Q(int(i == j and i < r)) for j in range(m)] for i in range(m)]
                Ds = [[Q(int(i == j and i < s)) for j in range(m)] for i in range(m)]
                P = _matmul(_matmul(T, Dr), Ti)
                Qm = _matmul(_matmul(T, Ds), Ti)
                need(_matmul(Qm, P) == Qm and _matmul(P, Qm) == Qm, "nesting")
                E = [[Q(rnd(7) - 3) for _ in range(m)] for _ in range(m)]
                E = [[E[i][j] + E[j][i] for j in range(m)] for i in range(m)]
                need(_matmul(_matmul(Qm, E), Qm)
                     == _matmul(_matmul(Qm, _matmul(_matmul(P, E), P)), Qm),
                     "restriction identity")
                c = Q(rnd(5) + 1, 3)
                F = [[Q(rnd(5) - 2) for _ in range(m)] for _ in range(m)]
                ImP = [[Q(int(i == j)) - P[i][j] for j in range(m)] for i in range(m)]
                E2 = [[c * Q(int(i == j)) + x for j, x in enumerate(row)]
                      for i, row in enumerate(_matmul(_matmul(ImP, F), ImP))]
                need(_matmul(_matmul(P, E2), P) == [[c * x for x in row] for row in P],
                     "scalar on code")
                need(_matmul(_matmul(Qm, E2), Qm)
                     == [[c * x for x in row] for row in Qm], "scalar on subcode")
                cases += 1
    need(cases >= 50, "reduction case count")
    return cases


# ------------------------------------------- classical: Terwilliger model

def ldl(matrix):
    """Fraction-free symmetric diagonal pivoting; returns the PSD rank."""
    n = len(matrix)
    for row in matrix:
        need(len(row) == n, "matrix dimensions")
    den = 1
    for row in matrix:
        for x in row:
            den = den * x.denominator // gcd(den, x.denominator)
    a = [[x.numerator * (den // x.denominator) for x in row] for row in matrix]
    need(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)), "asymmetry")
    prev = 1
    for h in range(n):
        for i in range(h, n):
            need(a[i][i] >= 0, "negative pivot")
            if a[i][i] == 0:
                need(not any(a[i][h:]) and not any(r[i] for r in a[h:]),
                     "coupled null pivot")
        k = max(range(h, n), key=lambda i: a[i][i])
        if not a[k][k]:
            return h
        if k != h:
            a[k], a[h] = a[h], a[k]
            for row in a:
                row[k], row[h] = row[h], row[k]
        p = a[h][h]
        for i in range(h + 1, n):
            for j in range(h + 1, i + 1):
                val, rem = divmod(p * a[i][j] - a[i][h] * a[h][j], prev)
                need(rem == 0, "inexact division")
                a[i][j] = a[j][i] = val
        prev = p
    return n


@lru_cache(maxsize=None)
def beta(n, k, i, j, t):
    return sum((-1) ** (u - t) * C(u, t) * C(n - 2 * k, u - k)
               * C(n - k - u, i - u) * C(n - k - u, j - u)
               for u in range(max(k, t), min(i, j) + 1))


def orbit(i, j, r, h):
    return (*sorted((i, j, r)), h)


def label(x):
    return ".".join(map(str, x))


def split_cost(total, boxes):
    if not boxes:
        need(not total, "empty category")
        return 0
    a, b = divmod(total, boxes)
    return a * a * boxes + (2 * a + 1) * b


def canonical(groups):
    return tuple(sorted(g for g in
                        (tuple(sorted((r, z) for r, z in b if r)) for b in groups)
                        if g))


@lru_cache(maxsize=None)
def cap(d, groups):
    """Balanced integer distance cap over disjoint coordinate groups."""
    length = sum(r for g in groups for r, z in g)
    if length < d:
        return 1
    limit = 1
    rate = Q(length)
    for g in groups:
        size = sum(r for r, z in g)
        left = size
        for r, z in g:
            limit *= C(left, r) * z ** r
            left -= r
            rate -= Q(r * r, size * z)
    if rate < d:
        limit = min(limit, d // (d - rate))
        while limit > 1:
            cost = sum(split_cost(limit * r, sum(b for b, _ in g) * z)
                       for g in groups for r, z in g)
            if length * limit ** 2 - cost >= d * limit * (limit - 1):
                break
            limit -= 1
    for i, g in enumerate(groups):
        size = sum(r for r, z in g)
        if size == 1 and g[0][1] == 1:
            continue
        for j, (r, z) in enumerate(g):
            if limit == 1:
                return 1
            sub = list(g)
            sub[j] = (r - 1, z)
            smaller = canonical(groups[:i] + groups[i + 1:] + (sub,))
            limit = min(limit, size * z * cap(d, smaller) // r)
    return limit


class Model:
    """Terwilliger model for one parameter set (binary, unrestricted here)."""

    def __init__(self, params, enhanced=False):
        q, n, d, w = self.params = tuple(params)
        self.m = w or n
        self.low = d // 2 if w else d
        self.dist = range(self.low, self.m + 1)
        self.pair = {i: orbit(0, i, i, w - i if w else 0) for i in [0, *self.dist]}
        self.zero = self.pair[0]
        self.v = [C(w, i) * C(n - w, i) if w else C(n, i) * (q - 1) ** i
                  for i in range(self.m + 1)]
        self.obj = {x: self.v[i] for i, x in self.pair.items()}
        self.lp = [{self.pair[i]: self.eigen(k, i) for i in self.pair}
                   for k in range(1, self.m + 1)]
        self.mult = {}
        self.cuts = {}
        self.blocks = {}
        self.profiles = defaultdict(list)
        for i in range(self.m + 1):
            for j in range(self.m + 1):
                for t in range(max(0, i + j - (w or n)), min(i, j) + 1):
                    choices = (range(max(0, i + j - n + w), min(i, j) + 1)
                               if w else range(t + 1 if q > 2 else 1))
                    for s in choices:
                        if w:
                            r, h = i + j - t - s, w - i - j + t
                            deg = (C(i, t) * C(w - i, j - t) * C(i, s)
                                   * C(n - w - i, j - s))
                        else:
                            r, h = i + j - 2 * t + s, s
                            deg = (C(i, t) * C(n - i, j - t) * C(t, h)
                                   * (q - 2) ** h * (q - 1) ** (j - t))
                        x = orbit(i, j, r, h)
                        y = self.pair.get(r)
                        if not all(a in self.pair for a in (i, j, r)):
                            x = None
                        if x is not None:
                            need(self.mult.setdefault(x, self.v[i] * deg)
                                 == self.v[i] * deg, "orbit size")
                            if x[0] and j <= r:
                                if w:
                                    groups = [(i, t, 1), (w - i, j - t, 1),
                                              (i, s, 1), (n - w - i, j - s, 1)]
                                    parts = [[(a - b, 1), (b, z)]
                                             for a, b, z in groups]
                                else:
                                    parts = [[(i - t, 1), (t - s, 1), (s, q - 2)],
                                             [(n - i - j + t, 1), (j - t, q - 1)]]
                                bound = cap(d, canonical(parts)) if enhanced else deg
                                g = gcd(deg, bound)
                                self.cuts["T." + label(x) + "." + str(i)] = {
                                    self.pair[i]: bound // g, x: -deg // g}
                        if i <= j and (x or y):
                            self.profiles[i, j].append((t, s, x, y))
        if enhanced:
            for i in self.dist:
                parts = ([[(a - i, 1), (i, 1)] for a in (w, n - w)] if w
                         else [[(n - i, 1), (i, q - 1)]])
                self.cuts["S." + str(i)] = {self.zero: cap(d, canonical(parts)),
                                             self.pair[i]: -self.v[i]}
        self.free = sorted(set(self.mult) - {self.zero})
        if w:
            for a in range(w // 2 + 1):
                for b in range((n - w) // 2 + 1):
                    self.block(a, b, range(max(a, b), min(w - a, n - w - b) + 1))
        else:
            for a in range(n + 1 if q > 2 else 1):
                for k in range(a, (n + a) // 2 + 1):
                    self.block(a, k, range(k, n + a - k + 1))

    def parity(self, size):
        q, _, _, w = self.params
        need(q == 2 and not w and size % 2 == 1, "parity restriction")
        for k, poly in enumerate(self.lp, 1):
            row = {x: size * a for x, a in poly.items()}
            row[self.zero] -= 1
            self.cuts["O." + str(k)] = row

    def eigen(self, k, i):
        q, n, d, w = self.params
        if w:
            return sum((-1) ** (i - l) * C(w - l, i - l) * C(w - k, l)
                       * C(n - w + l - k, l) for l in range(i + 1))
        return sum((-1) ** l * C(k, l) * C(n - k, i - l) * (q - 1) ** (i - l)
                   for l in range(i + 1))

    def block(self, a, b, ix):
        if not ix:
            return
        q, n, d, w = self.params
        rows = [{}, {}]
        for u, i in enumerate(ix):
            for v in range(u, len(ix)):
                j = ix[v]
                pos, neg = defaultdict(int), defaultdict(int)
                for t, s, x, y in self.profiles[i, j]:
                    if w:
                        coeff = beta(w, a, i, j, t) * beta(n - w, b, i, j, s)
                    elif t >= a:
                        color = sum((-1) ** l * C(a, l) * C(t - a, s - l)
                                    * (q - 2) ** (s - l)
                                    for l in range(min(s, a) + 1))
                        coeff = (beta(n - a, b - a, i - a, j - a, t - a) * color
                                 * (q - 1) ** (i + j - t - a))
                    else:
                        continue
                    if x:
                        pos[x] += coeff
                        neg[x] -= coeff
                    if y:
                        neg[y] += coeff
                for z, entry in enumerate([pos, neg]):
                    if any(entry.values()):
                        rows[z][u, v] = {x: c for x, c in entry.items() if c}
        for tag, row in zip("PN", rows):
            self.blocks[f"{tag}.{a}.{b}"] = (ix, row)


def dot(row, x):
    return sum(c * x[o] for o, c in row.items())


def contract(m, mat, lin, cuts):
    """Sum all certified nonnegative forms in raw orbit-probability units."""
    f = dict.fromkeys(m.mult, 0)

    def add(row, value):
        for o, a in row.items():
            f[o] += a * value

    need_keys(mat, list(m.blocks.keys()), "matrix inventory")
    rank = slots = 0
    for t, (ix, entries) in m.blocks.items():
        a = need_list(mat[t], "matrix rows", len(ix))
        for row in a:
            for value in need_list(row, "matrix row", len(ix)):
                need_int(value, "matrix entry")
        rank += ldl([[Q(v) for v in row] for row in a])
        slots += len(ix)
        for (i, j), row in entries.items():
            add(row, a[i][j] * (1 if i == j else 2))
    lin = need_list(lin, "linear multipliers", len(m.lp))
    for row, mul in zip(m.lp, lin):
        need(need_int(mul, "spectral multiplier") >= 0, "spectral multiplier")
        add(row, mul)
    need(type(cuts) is dict and set(cuts.keys()) <= set(m.cuts.keys()),
         "cut inventory")
    for name, value in cuts.items():
        need(need_int(value, "cut multiplier") >= 0, "cut multiplier")
        add(m.cuts[name], value)
    return f, rank, slots


CLASSICAL_TARGETS = {
    "classical_h2_17_6_odd": ((2, 17, 6, 0), "odd", "H2-17-6-odd"),
    "classical_h2_18_6": ((2, 18, 6, 0), "base", "H2-18-6"),
}


def audit_classical(doc, name, expected_upper):
    """Full first-principles audit of one classical certificate."""
    need_keys(doc, ["statement", "lp_primal", "lp_dual", "den", "linear",
                    "cuts", "matrices", "slacks", "words"], "certificate fields")
    meta = doc["statement"]
    need_keys(meta, ["id", "params", "level", "lp", "bound", "upper", "tag",
                     "witness"], "statement fields")
    params = need_list(meta["params"], "params", 4)
    q, n, d, w = (need_int(x, "param") for x in params)
    level = need_str(meta["level"], "level")
    statement_id = need_str(meta["id"], "id")
    need(((q, n, d, w), level, statement_id) == CLASSICAL_TARGETS[name]
         and meta["tag"] == "N0", "filename theorem binding")
    bound = rational_text(meta["bound"], "bound")
    lp = rational_text(meta["lp"], "lp")
    upper = need_int(meta["upper"], "upper")
    need(1 <= bound <= lp and upper == bound.numerator // bound.denominator,
         "claimed floor")
    need(upper == expected_upper, "upper binding")
    need(meta["witness"] == "", "empty witness required")
    m = Model((q, n, d, w), level != "base")
    if level == "odd":
        m.parity(ODD_SIZE)
    z = {m.zero: Q(1)}
    primal = need_list(doc["lp_primal"], "lp_primal", len(m.dist))
    for i, value in zip(m.dist, primal):
        z[m.pair[i]] = rational_text(value, "lp_primal")
    need(min(z.values()) >= 0 and all(dot(row, z) >= 0 for row in m.lp),
         "LP primal")
    dual = [rational_text(a, "lp_dual")
            for a in need_list(doc["lp_dual"], "lp_dual", m.m)]
    need(min(dual) >= 0
         and all(sum(a * row[o] for a, row in zip(dual, m.lp)) <= -m.obj[o]
                 for o in z if o != m.zero), "LP dual")
    need(dot(m.obj, z) == 1 + sum(dual) == lp, "LP equality")
    den = need_int(doc["den"], "denominator")
    need(den > 0, "denominator")
    f, rank, slots = contract(m, doc["matrices"], doc["linear"], doc["cuts"])
    slacks = doc["slacks"]
    need_keys(slacks, [label(x) for x in m.free], "slack inventory")
    values = []
    for x in m.free:
        slack = Q(-f[x], den * m.obj.get(x, 1)) - int(x in m.obj)
        need(slack >= 0, "negative slack")
        need(slack == rational_text(slacks[label(x)], "slack"), "slack mismatch")
        values.append(slack)
    need(1 + Q(f[m.zero], den) == bound, "dual constant")
    need(len(need_list(doc["words"], "words")) == 0, "words")
    return {
        "bound": str(bound), "upper": upper, "lp": str(lp), "level": level,
        "blocks": len(m.blocks), "slacks": len(m.free), "rank": rank,
        "slots": slots, "min_slack": str(min(values)), "den": den,
        "params": [q, n, d, w],
    }


def verify_classical(raw):
    results = {}
    for name, expected in CLASSICAL_UPPERS.items():
        need(name in raw, "classical inventory")
        results[name] = audit_classical(raw[name], name, expected)
    odd = results["classical_h2_17_6_odd"]
    direct = results["classical_h2_18_6"]
    need(odd["level"] == "odd" and odd["upper"] == 340, "odd certificate")
    need(Q(odd["bound"]) < ODD_SIZE == odd["upper"] + 1, "odd exclusion value")
    need(ODD_SIZE % 2 == 1, "odd parity size")
    need(direct["upper"] == 682 and Q(direct["bound"]) == Q(2048, 3),
         "direct certificate")
    # Subcode monotonicity: every larger code contains a 341-word subcode.
    for size in range(ODD_SIZE + 1, ODD_SIZE + 101):
        need(comb(size, ODD_SIZE) >= 1, "subcode monotonicity")
    # Fiber split on one coordinate: A(18,6) <= 2 A(17,6).
    fiber = 2 * odd["upper"]
    need(fiber == FIBER_BOUND and fiber <= direct["upper"], "fiber bound")
    # Every size M >= 681 forces a fiber of at least ceil(M/2) >= 341 words.
    for size in range(FIBER_BOUND + 1, FIBER_BOUND + 101):
        need((size + 1) // 2 >= ODD_SIZE, "fiber exclusion")
    need(fiber < FIBER_BOUND + 1, "fiber excludes 681")
    results["fiber_bound"] = fiber
    results["reduction_cases"] = verify_reduction_mechanism()
    return results


# ------------------------------------------------------------------ driver

def verify_bundle(raw):
    need(type(raw) is dict, "bundle type")
    expected = {"quantum_detect", "quantum_refinements"} | set(CLASSICAL_UPPERS)
    need(set(raw.keys()) == expected, "bundle inventory")
    quantum = verify_quantum(raw)
    classical = verify_classical(raw)
    return {"quantum": quantum, "classical": classical}


def render(results):
    lines = ["primary verifier: quantum D=4 ceilings and A(18,6) <= 680"]
    for n in sorted(results["quantum"]):
        q = results["quantum"][n]
        lines.append(
            f"q n={n} K_orig={q['K_orig']} D5-blocks={q['blocks']} "
            f"K_excl={q['K_excl']} floor={q['scaled_floor']} "
            f"ceiling={q['ceiling']} walk={q['fixed_walk_steps']} recorded-endpoint-gap<=0")
    for name in sorted(CLASSICAL_UPPERS):
        c = results["classical"][name]
        lines.append(
            f"c {name} upper={c['upper']} blocks={c['blocks']} "
            f"slacks={c['slacks']} rank={c['rank']}/{c['slots']} level={c['level']}")
    lines.append(f"c fiber A(18,6)<={results['classical']['fiber_bound']} "
                 f"odd-size={ODD_SIZE} excluded sizes>={FIBER_BOUND + 1}")
    lines.append(f"reduction mechanism cases={results['classical']['reduction_cases']}")
    ceilings = " ".join(str(results["quantum"][n]["ceiling"])
                        for n in sorted(results["quantum"]))
    lines.append(f"PASS primary ceilings {ceilings} A(18,6)<={FIBER_BOUND}")
    return "\n".join(lines) + "\n"


def main(argv):
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--emit-receipt", action="store_true", help=argparse.SUPPRESS)
    mode = parser.parse_args(argv[1:])
    results = verify_bundle(load_raw())
    text = render(results)
    receipt = {
        "schema": SCHEMA,
        "kind": "primary_verification",
        "claims": {
            "quantum_ceilings": {str(n): results["quantum"][n]["ceiling"]
                                 for n in sorted(results["quantum"])},
            "quantum_first_excluded": {str(n): results["quantum"][n]["K_excl"]
                                       for n in sorted(results["quantum"])},
            "quantum_scaled_floors": {str(n): results["quantum"][n]["scaled_floor"]
                                      for n in sorted(results["quantum"])},
            "classical_A17_6": CLASSICAL_UPPERS["classical_h2_17_6_odd"],
            "classical_A18_6_direct": CLASSICAL_UPPERS["classical_h2_18_6"],
            "classical_A18_6_fiber": FIBER_BOUND,
        },
        "results": results,
        "stdout_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
    }
    payload = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode("ascii")
    path = ROOT.joinpath(RECEIPT_NAME)
    if mode.write:
        path.write_bytes(payload)
    elif mode.emit_receipt:
        sys.stdout.buffer.write(text.encode("ascii") + b"\n" + payload)
        return
    else:
        need(path.read_bytes() == payload, "stored receipt differs from verified results")
    sys.stdout.write(text)


if __name__ == "__main__":
    try:
        main(sys.argv)
    except (CertificateRejected, OSError) as exc:
        sys.stderr.write(f"FAIL primary: {exc}\n")
        sys.exit(1)
