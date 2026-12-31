"""Read-only verifier for track M1: unimodular Walsh row sets and regular matroids on finite abelian 2-groups.

Every number is recomputed here from raw definitions. The files under data/ are treated as claims and witnesses.

Scope of what is computed. Theorem 1: all row sets for k <= 5 and the types O_3..O_6; larger k rests on the written
proof. Theorem 2: every abelian 2-group of order at most 16. Theorem 3: the two hubs. Theorem 4: orders at most 16.

Modes. The default run checks the whole bundle and prints one JSON report. --fault-test makes the same checks and then
runs the planted faults. --emit-verdict recomputes the verdict from the witnesses and prints it; it does not read
data/m1_verdict.json or SHA256SUMS, so it can be used to write the first of these. Every mode reads the Lean receipt.

Exit status 0: everything passed. Exit status 1: a check refused the bundle. Exit status 2: a required input file is
missing, empty or only whitespace, or the command line is wrong. Statuses 1 and 2 print one line on stderr from here and
nothing on stdout."""

import argparse
import ast
import copy
import hashlib
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

SELF_PATH = Path(__file__).resolve()
STUDY_DIR = SELF_PATH.parent.parent
DATA_DIR = STUDY_DIR.joinpath("data")
VENDOR_DIR = STUDY_DIR.joinpath("vendor")
GEN_PATH = STUDY_DIR.joinpath("src", "generate_m1_witnesses.py")
EXPECTED_GEN_SHA256 = "14b0f844d05f2c51cc523e65875b7c5899fb381342f965b1854d495b3a96d4fb"
EXPECTED_FRAMES = 738
ALLOWED_ATTRS_VERIFIER = """
ArgumentParser Assert AsyncFunctionDef Attribute AugAssign BinOp Call ClassDef Compare Constant Delete Dict DictComp
Div ExceptHandler For FormattedValue FunctionDef GeneratorExp Global Import ImportFrom Is IsNot Lambda ListComp Load
Mod Name NamedExpr Nonlocal Pow Raise SetComp Starred Subscript __name__ add add_argument
add_mutually_exclusive_group alias append arg args as_posix asname attr bases bit_count bit_length body combinations
comprehension count ctx decode decorator_list deepcopy denominator dont_write_bytecode dumps emit_verdict encode
endswith exc exists extend fault_test find format_spec fromkeys func generators get grade_verdict hexdigest id index
insert is_dir is_file is_symlink isalnum items iter iter_child_nodes join joinpath keys keywords kwarg kwonlyargs
level lineno loads lower module name names numerator op ops parent parse parse_args parse_strict_json parts path
permutations pop posonlyargs read_bytes read_text relative_to remove replace require_lean resolve rglob rstrip
setdefault sha256 sort split splitlines startswith stderr stdout strip target unparse update value values vararg
walk write
"""
ALLOWED_ATTRS_GENERATOR = """
add append argv bit_count bit_length combinations discard dumps exists get items join joinpath parent
permutations resolve setdefault update values write_text
"""

_LIVE_EVAL_COUNTERS: Dict[str, int] = {"decide": 0, "certificates": 0, "refutations": 0}


class VerificationError(Exception):
    pass


def check(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerificationError(code, message)


def is_plain_int(x: Any) -> bool:
    return type(x) is int


def exact_typed_eq(a: Any, b: Any) -> bool:
    """Equality that also compares types at every level, so False never stands in for 0."""
    if type(a) is not type(b):
        return False
    if isinstance(b, dict):
        return a.keys() == b.keys() and all(exact_typed_eq(a[k], b[k]) for k in b)
    if isinstance(b, (list, tuple)):
        return len(a) == len(b) and all(exact_typed_eq(x, y) for x, y in zip(a, b))
    return a == b


def igcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a - (a // b) * b
    return a


def icomb(n: int, r: int) -> int:
    out = 1
    for i in range(r):
        out = out * (n - i) // (i + 1)
    return out
# =============================================================================
# EXACT LINEAR ALGEBRA (integers and GF(2) bitmasks only)
# =============================================================================


def parity(v: int) -> int:
    return v.bit_count() & 1


def bits_of(mask: int) -> List[int]:
    out: List[int] = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def mask_of(points: Sequence[int]) -> int:
    out = 0
    for x in points:
        out |= 1 << x
    return out


def gf2_basis(vectors: Sequence[int]) -> Tuple[int, ...]:
    """Reduced row echelon basis over GF(2), leading bits descending."""
    basis: List[int] = []
    for v in vectors:
        for b in basis:
            if v ^ b < v:
                v ^= b
        if v:
            basis = [b ^ v if (b ^ v) < b and b >> (v.bit_length() - 1) & 1 else b for b in basis]
            basis.append(v)
            basis.sort(reverse=True)
    return tuple(basis)


def gf2_rank(vectors: Sequence[int]) -> int:
    lead: Dict[int, int] = {}
    for v in vectors:
        while v:
            top = v.bit_length()
            if top in lead:
                v ^= lead[top]
            else:
                lead[top] = v
                break
    return len(lead)


def transpose_masks(vectors: Sequence[int], width: int) -> List[int]:
    return [mask_of([i for i, v in enumerate(vectors) if v >> j & 1]) for j in range(width)]


def walsh_rows(k: int, points: Sequence[int]) -> List[List[int]]:
    return [[1 - 2 * parity(s & x) for x in range(1 << k)] for s in points]


def pivot_form(rows: Sequence[Sequence[int]], order: Sequence[int]) -> Tuple[List[int], int, List[List[int]]]:
    """Fraction-free Gauss-Jordan. Returns basis columns, d = +-det of that basis, and d times the reduced matrix."""
    mat = [list(r) for r in rows]
    basis: List[int] = []
    d = 1
    r = 0
    for c in order:
        if r == len(mat):
            break
        p = next((i for i in range(r, len(mat)) if mat[i][c]), None)
        if p is None:
            continue
        mat[r], mat[p] = mat[p], mat[r]
        piv = mat[r][c]
        lead = mat[r]
        for i in range(len(mat)):
            if i != r:
                f = mat[i][c]
                mat[i] = [(piv * a - f * b) // d for a, b in zip(mat[i], lead)]
        d = piv
        basis.append(c)
        r += 1
    return basis, d, mat


def det_fraction(rows: Sequence[Sequence[int]]) -> int:
    """Determinant by rational elimination. Shares no step with pivot_form."""
    a = [[Fraction(v) for v in r] for r in rows]
    n = len(a)
    out = Fraction(1)
    for i in range(n - 1, -1, -1):
        j = next((j for j in range(i, -1, -1) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            out = -out
        out *= a[i][i]
        inv = Fraction(a[i][i].denominator, a[i][i].numerator)
        for r in range(i):
            f = a[r][i] * inv
            if f:
                a[r] = [u - f * v for u, v in zip(a[r], a[i])]
    check(out.denominator == 1, "DET_NOT_INTEGER", "integer matrix with non-integer determinant")
    return out.numerator


def det_bareiss(rows: Sequence[Sequence[int]]) -> int:
    a = [list(r) for r in rows]
    n = len(a)
    if n == 0:
        return 1
    prev = 1
    sign = 1
    for i in range(n - 1):
        p = next((r for r in range(i, n) if a[r][i]), None)
        if p is None:
            return 0
        if p != i:
            a[i], a[p] = a[p], a[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                a[r][c] = (a[r][c] * a[i][i] - a[r][i] * a[i][c]) // prev
        prev = a[i][i]
    return sign * a[n - 1][n - 1]


def count_bases(columns: Sequence[int], rank: int) -> int:
    """Number of rank-element independent subsets of the GF(2) columns."""
    lead: List[int] = [0] * (max((c.bit_length() for c in columns), default=0) + 1)

    def walk(i: int, need: int) -> int:
        if need == 0:
            return 1
        if len(columns) - i < need:
            return 0
        total = walk(i + 1, need)
        v = columns[i]
        while v:
            top = v.bit_length()
            if not lead[top]:
                lead[top] = v
                total += walk(i + 1, need - 1)
                lead[top] = 0
                break
            v ^= lead[top]
        return total

    return walk(0, rank)


def unit_maximal_minors(rows: Sequence[Sequence[int]]) -> bool:
    """True when every maximal minor of a full-row-rank integer matrix is in {0,1,-1}.

    Cauchy-Binet: det(A A^T) is the sum of the squares of all maximal minors. Each minor that is nonzero mod 2 adds at
    least 1, so equality with the number of GF(2) bases forces every odd minor to be +-1 and every even minor to be 0."""
    if not rows:
        return True
    n = len(rows[0])
    cols = [mask_of([i for i, r in enumerate(rows) if r[j] & 1]) for j in range(n)]
    gram = [[sum(x * y for x, y in zip(a, b)) for b in rows] for a in rows]
    return det_bareiss(gram) == count_bases(cols, len(rows))


def camion_signing(basis_rows: Sequence[int], n: int) -> List[List[int]]:
    """Sign a GF(2) matrix: a spanning forest gets +1, then each edge, taken by shortest current path, closes a cycle
    whose entries sum to 0 mod 4. A binary matroid is regular exactly when this signing is totally unimodular."""
    d = len(basis_rows)
    signed = [[0] * n for _ in range(d)]
    adj: List[List[Tuple[int, int]]] = [[] for _ in range(d + n)]
    comp = list(range(d + n))

    def find(a: int) -> int:
        while comp[a] != a:
            comp[a] = comp[comp[a]]
            a = comp[a]
        return a

    def put(a: int, b: int, s: int) -> None:
        signed[a][b - d] = s
        adj[a].append((b, s))
        adj[b].append((a, s))

    pending: List[Tuple[int, int]] = []
    for i, row in enumerate(basis_rows):
        for x in bits_of(row):
            a, b = find(i), find(d + x)
            if a != b:
                comp[a] = b
                put(i, d + x, 1)
            else:
                pending.append((i, d + x))
    while pending:
        best: Optional[Tuple[int, int, int]] = None
        for src in sorted({a for a, _ in pending}):
            dist = {src: 0}
            total = {src: 0}
            queue = [src]
            for v in queue:
                for w, s in adj[v]:
                    if w not in dist:
                        dist[w] = dist[v] + 1
                        total[w] = total[v] + s
                        queue.append(w)
            for i, (a, b) in enumerate(pending):
                if a == src and (best is None or dist[b] < best[0]):
                    best = (dist[b], i, total[b])
        _, i, path_sum = best
        a, b = pending.pop(i)
        put(a, b, 1 if (path_sum + 1) & 3 == 0 else -1)
    return signed


def binary_regular(basis: Sequence[int], n: int) -> bool:
    """Exact regularity of the binary matroid whose row space has this reduced basis."""
    return unit_maximal_minors(camion_signing(basis, n))


# =============================================================================
# THEOREM 1: WALSH UNIMODULARITY ON F_2^k
# =============================================================================


def family_certificate(k: int, S: int) -> Optional[Tuple[List[List[int]], List[int]]]:
    """Build (R, D) with rowspace(H_S) = rowspace(R) diag(D), R totally unimodular by construction.

    Every step is a TU-preserving operation: direct sum (cone), repeated columns (ghost), orthogonal complement
    (complement) and the incidence matrix of a complete bipartite graph (wedge). None means no rule applies."""
    N = 1 << k
    full = (1 << N) - 1
    ones = [1] * N
    if S == 0:
        return [], ones
    if S == full:
        return [[1 if i == j else 0 for j in range(N)] for i in range(N)], ones
    pts = bits_of(S)
    for t in range(1, N):
        if all(S >> (s ^ t) & 1 for s in pts):
            h = t.bit_length() - 1
            sub = mask_of([drop_bit(s, h) for s in pts if not s >> h & 1])
            got = family_certificate(k - 1, sub)
            if got is None:
                return None
            rows, signs = got
            out = [
                [r[drop_bit(x, h)] if parity(t & x) == c else 0 for x in range(N)]
                for r in rows for c in (0, 1)
            ]
            return out, [signs[drop_bit(x, h)] for x in range(N)]
    for colour, dual in ((S, False), (full ^ S, True)):
        cpts = bits_of(colour)
        for u in range(1, N):
            if len({parity(u & s) for s in cpts}) == 1:
                h = u.bit_length() - 1
                s0 = cpts[0]
                got = family_certificate(k - 1, mask_of([drop_bit(s ^ s0, h) for s in cpts]))
                if got is None:
                    return None
                rows, signs = got
                base = [drop_bit(x ^ u if x >> h & 1 else x, h) for x in range(N)]
                out = [[r[y] for y in base] for r in rows]
                diag = [signs[base[x]] * (1 - 2 * parity(s0 & x)) for x in range(N)]
                return (tu_dual(out, N), diag) if dual else (out, diag)
    for colour, dual in ((S, False), (full ^ S, True)):
        split = wedge_split(k, colour)
        if split is None:
            continue
        s0, A, B = split
        uside = [tuple(parity(a & x) for a in A) for x in range(N)]
        vside = [tuple(parity(b & x) for b in B) for x in range(N)]
        uvals = sorted(set(uside))
        vvals = sorted(set(vside))[1:]
        out = [[1 if uside[x] == u else 0 for x in range(N)] for u in uvals]
        out += [[1 if vside[x] == v else 0 for x in range(N)] for v in vvals]
        diag = [1 - 2 * parity(s0 & x) for x in range(N)]
        return (tu_dual(out, N), diag) if dual else (out, diag)
    return None


def drop_bit(v: int, h: int) -> int:
    return (v & ((1 << h) - 1)) | ((v >> (h + 1)) << h)


def wedge_split(k: int, S: int) -> Optional[Tuple[int, List[int], List[int]]]:
    """Find s0 and bases of complementary subspaces A, B with S = s0 + (A union B)."""
    pts = bits_of(S)
    sizes = {(1 << a) + (1 << (k - a)) - 1 for a in range(1, k)}
    if len(pts) not in sizes:
        return None
    for s0 in pts:
        V = {s ^ s0 for s in pts}
        x = min(V - {0})
        A = {v for v in V if v ^ x in V}
        B = (V - A) | {0}
        closed = all(a ^ b in part for part in (A, B) for a in part for b in part)
        if closed and len(A) > 1 and len(B) > 1 and len(A) * len(B) == 1 << k:
            ga = span_generators(A)
            gb = span_generators(B)
            if gf2_rank(ga + gb) == k:
                return s0, ga, gb
    return None


def span_generators(space: set) -> List[int]:
    gens: List[int] = []
    for v in sorted(space):
        if gf2_rank(gens + [v]) > len(gens):
            gens.append(v)
    return gens


def tu_dual(rows: Sequence[Sequence[int]], n: int) -> List[List[int]]:
    basis, d, mat = pivot_form(rows, range(n))
    check(len(basis) == len(rows) and d in (1, -1), "CERT_NOT_UNIMODULAR", "certificate rows are not a unimodular basis")
    out: List[List[int]] = []
    for j in range(n):
        if j in basis:
            continue
        row = [0] * n
        row[j] = 1
        for i, b in enumerate(basis):
            row[b] = -mat[i][j] * d
        out.append(row)
    return out


def walsh_transform(vec: Sequence[int]) -> List[int]:
    out = list(vec)
    h = 1
    while h < len(out):
        for i in range(len(out)):
            if not i & h:
                a, b = out[i], out[i | h]
                out[i], out[i | h] = a + b, a - b
        h <<= 1
    return out


def validate_certificate(k: int, S: int, cert: Any) -> None:
    """rowspace(R D) = rowspace(H_S): each row of R D has Walsh spectrum inside S, and there are |S| independent rows."""
    rows, signs = cert
    N = 1 << k
    check(len(signs) == N and all(v in (1, -1) for v in signs), "CERT_SHAPE", "column signs must be +-1")
    check(all(len(r) == N and all(v in (0, 1, -1) for v in r) for r in rows), "CERT_SHAPE", "entries must be 0, 1 or -1")
    check(len(rows) == S.bit_count(), "CERT_RANK", "wrong number of certificate rows")
    masks = [mask_of([x for x in range(N) if r[x]]) for r in rows]
    check(gf2_rank(masks) == len(rows), "CERT_RANK", "certificate rows are dependent")
    for r in rows:
        spectrum = walsh_transform([v * s for v, s in zip(r, signs)])
        check(all(not spectrum[s] or S >> s & 1 for s in range(N)), "CERT_ROWSPACE", "certificate row leaves rowspace(H_S)")


def witness_from_pair(rows: Sequence[Sequence[int]], cols_a: Sequence[int], cols_b: Sequence[int]) -> Dict[str, Any]:
    """Two bases one exchange apart: both determinants and the primitive elementary vector of the exchange."""
    basis, d, mat = pivot_form(rows, sorted(cols_a))
    gone = set(cols_a) - set(cols_b)
    came = set(cols_b) - set(cols_a)
    check(len(basis) == len(rows) and len(gone) == 1 and len(came) == 1, "T1_WITNESS_INVALID", "bases are not one exchange apart")
    line = mat[basis.index(min(gone))]
    g = 0
    for v in line:
        g = igcd(g, v)
    sign = 1 if d > 0 else -1
    return {
        "cols_a": sorted(cols_a), "cols_b": sorted(cols_b), "det_a": abs(d), "det_b": abs(line[min(came)]),
        "circuit": [sign * v // g for v in line],
    }


def lift_witness(k: int, S: int, c: int, flipped: bool, w: Dict[str, Any]) -> Dict[str, Any]:
    """Carry a witness for the projection minor pi_c(S) (or pi_c(S complement)) up to S.

    Columns y of the minor are the columns x of H with c.x = 0, so two minor bases extend by one common set F.
    For the complement colour, Jacobi's identity moves a basis B of H_{S complement} to the basis E - B of H_S."""
    N = 1 << k
    colour = ((1 << N) - 1) ^ S if flipped else S
    h = (c & -c).bit_length() - 1

    def embed(y: int) -> int:
        x = ((y >> h) << (h + 1)) | (y & ((1 << h) - 1))
        return x | (parity(x & c) << h)

    base_a = [embed(y) for y in w["cols_a"]]
    base_b = [embed(y) for y in w["cols_b"]]
    rows = walsh_rows(k, bits_of(colour))
    extended = pivot_form(rows, base_a + [x for x in range(N) if x not in base_a])[0]
    extra = [x for x in extended if x not in base_a]
    cols_a, cols_b = base_a + extra, base_b + extra
    if flipped:
        cols_a = [x for x in range(N) if x not in cols_a]
        cols_b = [x for x in range(N) if x not in cols_b]
    return witness_from_pair(walsh_rows(k, bits_of(S)), cols_a, cols_b)


def affine_map(C: Sequence[int], D: Sequence[int]) -> Optional[List[int]]:
    """An affine bijection phi with D[phi(x)] = C[x], as the list of images."""
    n = len(C)
    freq = Counter(C)
    order = sorted(range(n), key=lambda x: freq[C[x]])
    first = order[0]
    src = [first]
    steps: List[List[int]] = []
    for b in order:
        if b in src:
            continue
        add = [x ^ first ^ b for x in src]
        steps.append([C[x] for x in add])
        src += add
    target: Dict[int, List[int]] = {}
    for x, col in enumerate(D):
        target.setdefault(col, []).append(x)

    def extend(i: int, dst: List[int], used: set) -> Optional[List[int]]:
        if i == len(steps):
            return dst
        want = steps[i]
        for y in target.get(want[0], []):
            if y in used:
                continue
            t = y ^ dst[0]
            add = [x ^ t for x in dst]
            if all(D[x] == w for x, w in zip(add, want)):
                got = extend(i + 1, dst + add, used | set(add))
                if got is not None:
                    return got
        return None

    for x in target.get(C[first], []):
        got = extend(0, [x], {x})
        if got is not None:
            phi = [0] * n
            for a, b in zip(src, got):
                phi[a] = b
            return phi
    return None


def transport_witness(k: int, phi: Sequence[int], w: Dict[str, Any]) -> Dict[str, Any]:
    """Carry a witness for S to phi(S): column x of H_phi(S) is, up to sign, column M^T x of H_S."""
    N = 1 << k
    t = phi[0]
    images = [phi[1 << i] ^ t for i in range(k)]
    pull = [mask_of([i for i in range(k) if parity(images[i] & x)]) for x in range(N)]
    push = {y: x for x, y in enumerate(pull)}
    return {
        "cols_a": sorted(push[c] for c in w["cols_a"]), "cols_b": sorted(push[c] for c in w["cols_b"]),
        "det_a": w["det_a"], "det_b": w["det_b"],
        "circuit": [w["circuit"][pull[x]] * (1 - 2 * parity(t & x)) for x in range(N)],
    }


def validate_obstruction(k: int, S: int, w: Dict[str, Any]) -> None:
    """Check a non-unimodularity witness from the definitions: two determinants and one primitive circuit."""
    N = 1 << k
    pts = bits_of(S)
    r = len(pts)
    rows = walsh_rows(k, pts)
    dets = []
    for key, dkey in (("cols_a", "det_a"), ("cols_b", "det_b")):
        cols = w[key]
        check(len(cols) == r and len(set(cols)) == r and all(is_plain_int(c) and 0 <= c < N for c in cols), "T1_WITNESS_COLUMNS", "bad column set")
        got = abs(det_fraction([[row[c] for c in cols] for row in rows]))
        check(is_plain_int(w[dkey]) and got == w[dkey] and got != 0, "T1_WITNESS_DET", "stated determinant does not match")
        dets.append(got)
    check(dets[0] != dets[1], "T1_WITNESS_EQUAL", "the two minors have equal absolute value")
    g = w["circuit"]
    check(len(g) == N and all(is_plain_int(v) for v in g), "T1_WITNESS_CIRCUIT", "circuit must be N integers")
    div = 0
    for v in g:
        div = igcd(div, v)
    check(div == 1, "T1_WITNESS_PRIMITIVE", "circuit is not primitive")
    spectrum = walsh_transform(g)
    check(all(not spectrum[s] or S >> s & 1 for s in range(N)), "T1_WITNESS_ROWSPACE", "circuit is not in the row space")
    check(rank_rational(rows, [x for x in range(N) if not g[x]]) == r - 1, "T1_WITNESS_SUPPORT", "support is not minimal")
    check(len({abs(v) for v in g if v}) > 1, "T1_WITNESS_ONE_VALUE", "circuit has a single absolute value")


def rank_rational(rows: Sequence[Sequence[int]], cols: Sequence[int]) -> int:
    """Rank over Q of the chosen columns, by fraction-free elimination."""
    sub = [[row[c] for c in cols] for row in rows]
    basis, _, _ = pivot_form(sub, range(len(cols)))
    return len(basis)


def type_witness(k: int, S: int, known: Sequence[Tuple[int, int, Dict[str, Any]]]) -> Optional[Dict[str, Any]]:
    """A witness carried by an affine map from a listed type with the same k and size."""
    for kk, T, w in known:
        if kk == k and T.bit_count() == S.bit_count():
            hyps = hyperplane_masks(k)
            phi = affine_map(point_colours(k, T, hyps), point_colours(k, S, hyps))
            if phi is not None:
                return transport_witness(k, phi, w)
    return None


def decide_unimodular(k: int, S: int, known: Sequence[Tuple[int, int, Dict[str, Any]]], memo: Dict[Tuple[int, int], Any]) -> Tuple[bool, Any]:
    """Decide from definitions, with a checked proof either way. Every evaluation that is not memoized is counted.

    Safe: a validated certificate. Unsafe: two unequal minors, taken from a listed type or lifted from an unsafe
    projection minor, and validated against H_S itself. known holds (k, mask, witness) for the listed types."""
    if (k, S) in memo:
        return memo[(k, S)]
    _LIVE_EVAL_COUNTERS["decide"] += 1
    cert = family_certificate(k, S)
    if cert is not None:
        validate_certificate(k, S, cert)
        _LIVE_EVAL_COUNTERS["certificates"] += 1
        memo[(k, S)] = (True, cert)
        return memo[(k, S)]
    wit = type_witness(k, S, known)
    if wit is None:
        full = (1 << (1 << k)) - 1
        for c in range(1, 1 << k):
            for flipped in (False, True):
                sub = projection(k, full ^ S if flipped else S, c)
                got = decide_unimodular(k - 1, sub, known, memo)
                if not got[0]:
                    wit = lift_witness(k, S, c, flipped, got[1])
                    break
            if wit is not None:
                break
    check(wit is not None, "T1_UNDECIDED", f"no certificate, no listed type and no unsafe minor for k={k} mask={S}")
    validate_obstruction(k, S, wit)
    _LIVE_EVAL_COUNTERS["refutations"] += 1
    memo[(k, S)] = (False, wit)
    return memo[(k, S)]


def direct_tu_check(k: int, S: int) -> bool:
    """Unimodularity straight from the definition of all maximal minors, with no rule of the family."""
    if S == 0:
        return True
    basis, d, mat = pivot_form(walsh_rows(k, bits_of(S)), range(1 << k))
    if any(v and abs(v) != abs(d) for r in mat for v in r):
        return False
    return unit_maximal_minors([[v // d for v in r] for r in mat])


def point_images(perm: Sequence[int]) -> List[List[int]]:
    """Byte tables that map a mask of points through a permutation."""
    out: List[List[int]] = []
    for base in range(0, len(perm), 8):
        table = [0]
        for x in range(base, min(base + 8, len(perm))):
            table += [t | (1 << perm[x]) for t in table]
        out.append(table)
    return out


def apply_tables(tables: Sequence[Sequence[int]], mask: int) -> int:
    out = 0
    for table in tables:
        out |= table[mask & 255]
        mask >>= 8
    return out


def affine_generators(k: int) -> List[List[int]]:
    N = 1 << k
    gens = [[x ^ (1 << i) for x in range(N)] for i in range(k)]
    for i in range(k):
        for j in range(k):
            if i != j:
                gens.append([x ^ ((x >> i & 1) << j) for x in range(N)])
    return gens


def orbit_table(k: int, gens: Sequence[Sequence[int]]) -> Tuple[List[int], List[int], List[int]]:
    """Every subset of 2^k points, by closure under the generators: orbit id per mask, representatives, sizes."""
    N = 1 << k
    tables = [point_images(g) for g in gens]
    ident = [-1] * (1 << N)
    reps: List[int] = []
    sizes: List[int] = []
    for start in range(1 << N):
        if ident[start] >= 0:
            continue
        oid = len(reps)
        ident[start] = oid
        queue = [start]
        for m in queue:
            for t in tables:
                y = apply_tables(t, m)
                if ident[y] < 0:
                    ident[y] = oid
                    queue.append(y)
        reps.append(start)
        sizes.append(len(queue))
    return ident, reps, sizes


def point_colours(k: int, S: int, hyperplanes: Sequence[int]) -> List[int]:
    """Affine invariant of each point: its membership and the section sizes of the hyperplanes through it."""
    N = 1 << k
    r = S.bit_count()
    v = [0] * N
    for h in hyperplanes:
        a = (S & h).bit_count()
        inside = 1 << (k * a)
        outside = 1 << (k * (r - a))
        for x in range(N):
            v[x] += inside if h >> x & 1 else outside
    return [2 * w + (S >> x & 1) for x, w in enumerate(v)]


def affinely_equivalent(C: Sequence[int], D: Sequence[int]) -> bool:
    return affine_map(C, D) is not None


def hyperplane_masks(k: int) -> List[int]:
    return [mask_of([x for x in range(1 << k) if not parity(x & t)]) for t in range(1, 1 << k)]


def augment_orbits(k: int) -> List[Tuple[int, int, List[int]]]:
    """Affine orbits of all subsets of F_2^k: (representative, orbit size, point colours). Orbits up to half size are
    grown one point at a time, then complemented. The orbit sizes are checked against the binomial coefficients."""
    N = 1 << k
    full = (1 << N) - 1
    hyps = hyperplane_masks(k)
    current: List[Tuple[int, int, List[int]]] = [(0, 1, point_colours(k, 0, hyps))]
    levels = [current]
    for r in range(1, N // 2 + 1):
        groups: Dict[Tuple[int, ...], List[List[Any]]] = {}
        for S, weight, _ in current:
            for x in bits_of(full ^ S):
                child = S | (1 << x)
                colours = point_colours(k, child, hyps)
                rows = groups.setdefault(tuple(sorted(colours)), [])
                for row in rows:
                    if affinely_equivalent(colours, row[1]):
                        row[2] += weight
                        break
                else:
                    rows.append([child, colours, weight])
        current = []
        for rows in groups.values():
            for child, colours, total in rows:
                size = total // r
                check(size * r == total, "T1_ORBIT_MASS", "orbit weight not divisible by size")
                current.append((child, size, colours))
        check(sum(w for _, w, _ in current) == icomb(N, r), "T1_ORBIT_MASS", f"orbit sizes miss C({N},{r})")
        levels.append(current)
    out = [row for level in levels for row in level]
    for level in levels[:-1]:
        out += [(full ^ S, w, point_colours(k, full ^ S, hyps)) for S, w, _ in level]
    check(sum(w for _, w, _ in out) == 1 << N, "T1_ORBIT_MASS", "orbit sizes do not add to 2^N")
    return out


def projection(k: int, S: int, c: int) -> int:
    """Image of S in F_2^k / <c>."""
    h = (c & -c).bit_length() - 1
    return mask_of([drop_bit(x ^ c if x >> h & 1 else x, h) for x in bits_of(S)])


def proper_minors(k: int, S: int) -> List[int]:
    full = (1 << (1 << k)) - 1
    return sorted({projection(k, X, c) for c in range(1, 1 << k) for X in (S, full ^ S)})


def type_O(j: int) -> int:
    h = 1 << (j - 1)
    return mask_of(list(range(1, h)) + [h])


SPORADIC_TYPES = [
    ("six_point", 4, (1, 2, 4, 6, 8, 9)),
    ("ten_point", 4, (0, 3, 5, 7, 10, 11, 12, 13, 14, 15)),
    ("eight_point", 4, (0, 1, 2, 3, 4, 6, 8, 9)),
    ("fifteen_point", 5, (0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18)),
    ("seventeen_point", 5, (3, 7, 11, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31)),
]


# =============================================================================
# FINITE ABELIAN 2-GROUPS, INVARIANT BINARY SPACES, AND THE STRUCTURAL FAMILY
# =============================================================================


ALL_GROUPS = ("1", "2", "11", "3", "21", "111", "4", "31", "22", "211", "1111")


def group_table(part: str) -> Tuple[Tuple[int, ...], ...]:
    """Addition table. Digit b is a cyclic factor of order 2^b, low factor first in mixed radix."""
    fields: List[Tuple[int, int]] = []
    off = 0
    for ch_digit in part:
        width = int(ch_digit)
        fields.append((off, (1 << width) - 1))
        off += width
    n = 1 << off
    return tuple(
        tuple(sum((((x >> o) + (y >> o)) & m) << o for o, m in fields) for y in range(n))
        for x in range(n)
    )


def subgroups(G: Sequence[Sequence[int]]) -> List[frozenset]:
    found = {frozenset([0])}
    for x in range(1, len(G)):
        cyc = {0}
        y = x
        while y:
            cyc.add(y)
            y = G[x][y]
        found |= {frozenset(G[a][b] for a in A for b in cyc) for A in found}
    return sorted(found, key=lambda A: (len(A), sorted(A)))


def cosets(G: Sequence[Sequence[int]], A: frozenset) -> List[Tuple[int, ...]]:
    return sorted({tuple(sorted(G[a][x] for a in A)) for x in range(len(G))})


def restrict_table(G: Sequence[Sequence[int]], members: Sequence[int]) -> Tuple[Tuple[int, ...], ...]:
    index = {x: i for i, x in enumerate(members)}
    return tuple(tuple(index[G[x][y]] for y in members) for x in members)


def quotient_table(G: Sequence[Sequence[int]], classes: Sequence[Tuple[int, ...]]) -> Tuple[Tuple[int, ...], ...]:
    index = {x: i for i, U in enumerate(classes) for x in U}
    return tuple(tuple(index[G[X[0]][Y[0]]] for Y in classes) for X in classes)


def spread(value: int, images: Sequence[int]) -> int:
    out = 0
    for j, image in enumerate(images):
        if value >> j & 1:
            out |= image
    return out


def dual_space(n: int, basis: Sequence[int]) -> Tuple[int, ...]:
    pivots = {b.bit_length() - 1 for b in basis}
    return gf2_basis([
        (1 << i) | mask_of([b.bit_length() - 1 for b in basis if b >> i & 1])
        for i in range(n) if i not in pivots
    ])


def family_spaces(G: Tuple[Tuple[int, ...], ...], memo: Dict[Any, set]) -> set:
    """Binary row spaces of the generalized family, built by group operations only (no regularity test)."""
    n = len(G)
    if n == 1:
        return {(), (1,)}
    if G in memo:
        return memo[G]
    out: set = set()
    for A in subgroups(G)[1:-1]:
        classes = cosets(G, A)
        fibres = [mask_of(U) for U in classes]
        for b in family_spaces(quotient_table(G, classes), memo):
            out.add(gf2_basis([spread(r, fibres) for r in b]))
        members = sorted(A)
        images = [[1 << G[U[0]][x] for x in members] for U in classes]
        for b in family_spaces(restrict_table(G, members), memo):
            out.add(gf2_basis([spread(r, I) for r in b for I in images]))
    out |= {(), ((1 << n) - 1,)}
    subs = subgroups(G)
    for i, A in enumerate(subs):
        for B in subs[i + 1:]:
            if min(len(A), len(B)) >= 4 and len(A) * len(B) == n and len(A & B) == 1:
                out.add(gf2_basis([mask_of(U) for U in cosets(G, A) + cosets(G, B)]))
    out |= {dual_space(n, b) for b in out}
    memo[G] = out
    return out


def family_sets(G: Tuple[Tuple[int, ...], ...], memo: Dict[Any, frozenset]) -> frozenset:
    """The same family as subsets of the group (read as a set of characters), as masks."""
    n = len(G)
    full = (1 << n) - 1
    if n == 1:
        return frozenset({0, 1})
    if G in memo:
        return memo[G]
    out: set = set()
    subs = subgroups(G)
    for A in subs:
        if len(A) * 2 == n:
            members = sorted(A)
            for b in family_sets(restrict_table(G, members), memo):
                for C in cosets(G, A):
                    out.add(mask_of([G[C[0]][x] for i, x in enumerate(members) if b >> i & 1]))
        if len(A) == 2:
            classes = cosets(G, A)
            fibres = [mask_of(U) for U in classes]
            for b in family_sets(quotient_table(G, classes), memo):
                out.add(spread(b, fibres))
    for i, A in enumerate(subs):
        for B in subs[i + 1:]:
            if min(len(A), len(B)) >= 4 and len(A) * len(B) == n and len(A & B) == 1:
                for t in range(n):
                    out.add(mask_of([G[t][x] for x in A | B]))
    out |= {full ^ s for s in out}
    memo[G] = frozenset(out)
    return memo[G]


def automorphism_generators(G: Sequence[Sequence[int]], part: str) -> List[List[int]]:
    """Some automorphisms, found by trying images for the cyclic generators one or two at a time."""
    n = len(G)
    widths = [int(c) for c in part]
    basis = [1 << sum(widths[:i]) for i in range(len(widths))]
    trials: List[List[int]] = []
    for i in range(len(basis)):
        for x in range(1, n):
            images = list(basis)
            images[i] = x
            trials.append(images)
        for j in range(i + 1, len(basis)):
            images = list(basis)
            images[i], images[j] = images[j], images[i]
            trials.append(images)
    out: List[List[int]] = []
    seen: set = set()
    for images in trials:
        perm = extend_hom(G, widths, images)
        if perm is not None and tuple(perm) not in seen:
            seen.add(tuple(perm))
            out.append(perm)
    return prune_generators(out, n)


def extend_hom(G: Sequence[Sequence[int]], widths: Sequence[int], images: Sequence[int]) -> Optional[List[int]]:
    """The additive map that sends the i-th cyclic generator to images[i], if it is a bijection."""
    n = len(G)
    perm = [0]
    for width, image in zip(widths, images):
        step = [0]
        for _ in range((1 << width) - 1):
            step.append(G[step[-1]][image])
        if G[step[-1]][image] != 0:
            return None
        perm = [G[v][s] for s in step for v in perm]
    if len(set(perm)) != n:
        return None
    check(all(perm[G[x][y]] == G[perm[x]][perm[y]] for x in range(n) for y in range(n)), "AUTOMORPHISM_INVALID", "map is not additive")
    return perm


def prune_generators(perms: Sequence[List[int]], n: int) -> List[List[int]]:
    """Keep only the maps that enlarge the generated group."""
    kept: List[List[int]] = []
    closure = {tuple(range(n))}
    for p in perms:
        if tuple(p) in closure:
            continue
        kept.append(p)
        queue = list(closure)
        for q in queue:
            for g in kept:
                r = tuple(g[v] for v in q)
                if r not in closure:
                    closure.add(r)
                    queue.append(r)
    return kept


def covering_spaces(n: int, basis: Tuple[int, ...], shifts: Sequence[Sequence[Sequence[int]]]) -> List[Tuple[int, ...]]:
    """All invariant spaces one dimension above an invariant space: add v with (1+t)v in the space for every t."""
    pivots = 0
    for b in basis:
        pivots |= 1 << (b.bit_length() - 1)

    def reduce(v: int) -> int:
        for b in basis:
            if v ^ b < v:
                v ^= b
        return v

    lead: Dict[int, Tuple[int, int]] = {}
    kernel: List[int] = []
    for x in range(n):
        if pivots >> x & 1:
            continue
        v = 1 << x
        image = 0
        for i, tables in enumerate(shifts):
            image |= reduce(v ^ apply_tables(tables, v)) << (i * n)
        while image:
            top = image.bit_length()
            if top not in lead:
                lead[top] = (image, v)
                break
            image ^= lead[top][0]
            v ^= lead[top][1]
        if not image:
            kernel.append(v)
    span = [0]
    for v in kernel:
        span += [s ^ v for s in span]
    return [gf2_basis(list(basis) + [v]) for v in span[1:]]


def invariant_orbits(
    G: Sequence[Sequence[int]], part: str, marker: int, top_dim: int
) -> List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]]:
    """Every translation-invariant binary space up to top_dim, grouped by the automorphisms of the group.

    A space of dimension d+1 contains an invariant space of dimension d (the group is a 2-group), so covering the
    orbit representatives and closing under automorphisms reaches all of them. The marker coordinate stays fixed."""
    size = len(G)
    n = size + marker
    widths = [int(c) for c in part]
    basis_points = [1 << sum(widths[:i]) for i in range(len(widths))]
    fix = list(range(size, n))
    shifts = [point_images([G[t][x] for x in range(size)] + fix) for t in basis_points]
    autos = [point_images(p + fix) for p in automorphism_generators(G, part)]
    orbits: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]] = [((), [()])]
    level = [()]
    for d in range(1, top_dim + 1):
        seen: set = set()
        reps: List[Tuple[int, ...]] = []
        for parent in level:
            for child in covering_spaces(n, parent, shifts):
                if child in seen:
                    continue
                seen.add(child)
                queue = [child]
                for space in queue:
                    for tables in autos:
                        image = gf2_basis([apply_tables(tables, v) for v in space])
                        if image not in seen:
                            seen.add(image)
                            queue.append(image)
                orbits.append((child, queue))
                reps.append(child)
        level = reps
    return orbits


def verify_group_theorem2(part: str, fam_memo: Dict[Any, set], set_memo: Dict[Any, frozenset], claimed: Optional[Dict[str, Any]] = None,
                          family_override: Optional[set] = None) -> Dict[str, int]:
    """All ranks: the regular invariant spaces must be exactly the spaces of the family."""
    G = group_table(part)
    n = len(G)
    regular: set = set()
    total = 0
    for rep, members in invariant_orbits(G, part, 0, n):
        total += len(members)
        if binary_regular(rep, n):
            regular.update(members)
    family = family_spaces(G, fam_memo) if family_override is None else family_override
    check(regular == family, "T2_FAMILY_MISMATCH",
          f"group {part}: {len(regular - family)} regular spaces outside the family, {len(family - regular)} family spaces not regular")
    sets = family_sets(G, set_memo)
    classes = {min(mask_of([G[t][x] for x in bits_of(S)]) for t in range(n)) for S in sets}
    check(len(classes) == len(regular), "T2_BIJECTION_COUNT", f"group {part}: {len(classes)} translation classes, {len(regular)} spaces")
    out = {"invariant": total, "regular": len(regular)}
    if claimed is not None:
        check(exact_typed_eq(claimed, out), "T2_COUNT_MISMATCH", f"group {part}: stored {claimed}, live {out}")
    return out


def verify_pointed(m: int, claimed: Optional[Dict[str, Any]] = None, pair_limit: Optional[int] = None) -> Dict[str, int]:
    """Invariant matroids on F_2^m plus one fixed marker, ranks up to half. Lemma 2: if the marker of a regular one is
    neither a loop nor a coloop, then two group elements are parallel or in series."""
    part = "1" * m
    G = group_table(part)
    size = 1 << m
    n = size + 1
    mark = 1 << size
    total = regular = essential = counter = 0
    for rep, members in invariant_orbits(G, part, 1, n // 2):
        total += len(members)
        if not binary_regular(rep, n):
            continue
        regular += len(members)
        loop = not any(b & mark for b in rep)
        coloop = in_span(rep, mark)
        if loop or coloop:
            continue
        essential += len(members)
        other = dual_space(n, rep)
        pair = any(parallel_pair(space, a) for space in (rep, other) for a in range(1, pair_limit or size))
        if not pair:
            counter += len(members)
    out = {"invariant": total, "regular": regular, "essential_regular": essential, "counterexamples": counter}
    check(counter == 0, "T2_LEMMA2_COUNTEREXAMPLE", f"m={m}: {counter} essential markers without a parallel or series pair")
    if claimed is not None:
        check(exact_typed_eq(claimed, out), "T2_COUNT_MISMATCH", f"pointed m={m}: stored {claimed}, live {out}")
    return out


def in_span(basis: Sequence[int], v: int) -> bool:
    for b in basis:
        if v ^ b < v:
            v ^= b
    return v == 0


def parallel_pair(rows: Sequence[int], a: int) -> bool:
    """Columns 0 and a are equal and nonzero. Translation invariance makes element 0 enough."""
    return any(b & 1 for b in rows) and all((b & 1) == (b >> a & 1) for b in rows)


# =============================================================================
# THEOREM 4: CYCLIC GROUPS AND PROJECTION-MINIMAL EXCLUDED SETS
# =============================================================================


def excluded_sets(part: str, set_memo: Dict[Any, frozenset]) -> Tuple[frozenset, List[int]]:
    """Family and the excluded sets: not in the family, both colours of every order-2 projection in the family."""
    G = group_table(part)
    n = len(G)
    full = (1 << n) - 1
    family = family_sets(G, set_memo)
    tests = []
    for A in subgroups(G):
        if len(A) == 2:
            classes = cosets(G, A)
            images = [0] * n
            for i, U in enumerate(classes):
                for x in U:
                    images[x] = i
            tables = point_images(images)
            tests.append((tables, family_sets(quotient_table(G, classes), set_memo)))
    out: List[int] = []
    for S in range(full + 1):
        if S in family:
            continue
        for tables, small in tests:
            if apply_tables(tables, S) not in small or apply_tables(tables, full ^ S) not in small:
                break
        else:
            out.append(S)
    return family, out


def affine_group_orbits(part: str, masks: Sequence[int]) -> List[Tuple[int, int]]:
    """Orbits of a set of masks under translations and group automorphisms."""
    G = group_table(part)
    n = len(G)
    perms = [[G[t][x] for x in range(n)] for t in range(1, n)] + automorphism_generators(G, part)
    tables = [point_images(p) for p in perms]
    left = set(masks)
    out: List[Tuple[int, int]] = []
    for start in sorted(masks):
        if start not in left:
            continue
        left.remove(start)
        queue = [start]
        for m in queue:
            for t in tables:
                y = apply_tables(t, m)
                if y in left:
                    left.remove(y)
                    queue.append(y)
        out.append((start, len(queue)))
    return out


def lemma_recursion_count(part: str, set_memo: Dict[Any, frozenset]) -> int:
    """Count from the parity recursion for the cyclic group of order 2^j."""
    j = int(part)
    prev = family_sets(group_table(str(j - 1)), set_memo)
    total = sum(1 << (P ^ B).bit_count() for P in prev for B in prev if B & P == B)
    return total - len(family_sets(group_table(part), set_memo))


def gaussian_u24(points: Sequence[int]) -> bool:
    """Columns (chi_s(x))_{s in points} over Z[i] for C_4: rank 2, four elements, every pair independent."""
    power = [(1, 0), (0, 1), (-1, 0), (0, -1)]

    def mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]

    if len(points) != 2:
        return False
    cols = [[power[(s * x) & 3] for s in points] for x in range(4)]
    for i in range(4):
        for j in range(i + 1, 4):
            u, v = mul(cols[i][0], cols[j][1]), mul(cols[i][1], cols[j][0])
            if u == v:
                return False
    return True


def transversal_masks(j: int) -> List[int]:
    """All transversals of the order-2 subgroup of C_{2^j}."""
    half = 1 << (j - 1)
    out = [0]
    for x in range(half):
        out = [m | (1 << y) for m in out for y in (x, x + half)]
    return out


def verify_transversals(j: int, masks: Sequence[int], set_memo: Dict[Any, frozenset]) -> int:
    part = str(j)
    family, excluded = excluded_sets(part, set_memo)
    bad = set(excluded)
    check(len(masks) == 1 << (1 << (j - 1)) and len(set(masks)) == len(masks), "T4_TRANSVERSAL_SET", "incomplete transversal list")
    check(all(m in bad for m in masks), "T4_TRANSVERSAL_NOT_EXCLUDED", f"a transversal of C_{1 << j} is not excluded")
    return len(masks)


# =============================================================================
# THEOREM 3: STEINER HUBS (M(K_n) with a copy of M*(K_{3,3}) 3-summed on each triangle of a triple system)
# =============================================================================


FANO_LINES = ((0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2))
AFFINE_LINES = (
    (0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8),
    (0, 4, 8), (1, 5, 6), (2, 3, 7), (0, 5, 7), (1, 3, 8), (2, 4, 6),
)
HUBS = (("K7_fano", 7, FANO_LINES, 42, 20, 168), ("K9_affine", 9, AFFINE_LINES, 72, 32, 432))
BLOCK_PRIVATE = ((1, 0), (0, 1), (-1, -1))
WANT_MSTAR_K33 = (1, 2, 3, 4, 8, 12, 5, 10, 15)


def line_edges(line: Sequence[int]) -> Tuple[Tuple[int, int], ...]:
    a, b, c = line
    return ((a, b), (b, c), (c, a))


def hub_columns(n: int, lines: Sequence[Sequence[int]]) -> List[List[int]]:
    """Signed columns. Element 6l+2j is x = (0, u_j) and element 6l+2j+1 is y = (e_a - e_b, u_j), for edge j of line l."""
    width = n + 2 * len(lines)
    out: List[List[int]] = []
    for l, line in enumerate(lines):
        for j, (a, b) in enumerate(line_edges(line)):
            x = [0] * width
            x[n + 2 * l], x[n + 2 * l + 1] = BLOCK_PRIVATE[j]
            y = list(x)
            y[a] = 1
            y[b] = -1
            out += [x, y]
    return out


def binary_columns(cols: Sequence[Sequence[int]]) -> List[int]:
    return [mask_of([i for i, v in enumerate(col) if v & 1]) for col in cols]


def check_triple_system(n: int, lines: Sequence[Sequence[int]]) -> None:
    pairs = [frozenset(p) for line in lines for p in line_edges(line)]
    check(len(pairs) == len(set(pairs)) and len(pairs) * 2 == n * (n - 1), "T3_TRIPLE_SYSTEM", "lines do not partition the edges")
    check(all(0 <= v < n for line in lines for v in line), "T3_TRIPLE_SYSTEM", "vertex out of range")


def certify_hub_unimodular(n: int, lines: Sequence[Sequence[int]], cols: Sequence[Sequence[int]], claimed_rank: int) -> int:
    """Certificate that every maximal minor (row 0 removed) is in {0,1,-1}.

    The private rows of block l meet only the six columns of block l. In a basis, two of those columns p, q pivot the
    private rows with det +-1, and every other chosen column of the block minus its integer combination of p and q is 0
    or a signed edge of K_n. So the determinant is, up to sign, that of a signed incidence matrix, which is in
    {0,1,-1} (Poincare; Heller and Hoffman). Here every block, pivot pair and other column is checked."""
    m = len(lines)
    width = n + 2 * m
    check_triple_system(n, lines)
    check(len(cols) == 6 * m and all(len(c) == width and all(is_plain_int(v) for v in c) for c in cols),
          "T3_MATRIX_SHAPE", "wrong matrix shape")
    checked = 0
    for l, line in enumerate(lines):
        block = cols[6 * l:6 * l + 6]
        own = (n + 2 * l, n + 2 * l + 1)
        edges = []
        for a, b in line_edges(line):
            vec = [0] * n
            vec[a], vec[b] = 1, -1
            edges.append(vec)
        allowed = [[0] * n] + edges + [[-v for v in e] for e in edges]
        for col in block:
            check(all(col[i] == 0 for i in range(n, width) if i not in own), "T3_PRIVATE_LEAK", "private support leaves the block")
            check(col[:n] in allowed, "T3_GRAPH_PART", "graph part is not 0 or a signed edge of the triangle")
        priv = [(col[own[0]], col[own[1]]) for col in block]
        pairs = 0
        for p in range(6):
            for q in range(p + 1, 6):
                det = priv[p][0] * priv[q][1] - priv[p][1] * priv[q][0]
                if det == 0:
                    continue
                check(det in (1, -1), "T3_PIVOT_NOT_UNIT", "private pivot pair is not unimodular")
                pairs += 1
                for c in range(6):
                    alpha = (priv[c][0] * priv[q][1] - priv[c][1] * priv[q][0]) * det
                    beta = (priv[p][0] * priv[c][1] - priv[p][1] * priv[c][0]) * det
                    residual = [block[c][i] - alpha * block[p][i] - beta * block[q][i] for i in range(width)]
                    check(all(v == 0 for v in residual[n:]) and residual[:n] in allowed,
                          "T3_RESIDUAL_NOT_EDGE", f"block {l}: residual of column {c} is not a signed edge")
                    checked += 1
        check(pairs > 0, "T3_PIVOT_NOT_UNIT", "block has no private pivot pair")
    rows = [[col[i] for col in cols] for i in range(1, width)]
    basis, d, _ = pivot_form(rows, range(len(cols)))
    check(len(basis) == claimed_rank == n - 1 + 2 * m and d in (1, -1), "T3_RANK", "rank or basis determinant wrong")
    return checked


def block_types(n: int, line: Sequence[int], block: Sequence[int]) -> List[Tuple[int, Tuple[int, ...]]]:
    """For each subset of the six elements of a block: rank of its private part and the edges its kernel spans."""
    edges = [(1 << a) | (1 << b) for a, b in line_edges(line)]
    low = (1 << n) - 1
    out: List[Tuple[int, Tuple[int, ...]]] = []
    for pattern in range(64):
        lead: Dict[int, int] = {}
        kernel: List[int] = []
        for i in range(6):
            if not pattern >> i & 1:
                continue
            v = block[i]
            while v >> n:
                top = (v >> n).bit_length()
                if top not in lead:
                    lead[top] = v
                    break
                v ^= lead[top]
            if not v >> n:
                kernel.append(v & low)
        span = [j for j, e in enumerate(edges) if gf2_rank(kernel + [e]) == gf2_rank(kernel)]
        check(gf2_rank(kernel) == gf2_rank([edges[j] for j in span]), "T3_RANK_FORMULA", "kernel is not spanned by edges")
        out.append((len(lead), tuple(span)))
    return out


def join(part: Tuple[int, ...], pairs: Sequence[Tuple[int, int]]) -> Tuple[int, ...]:
    for a, b in pairs:
        old, new = part[b], part[a]
        if old != new:
            part = tuple(new if c == old else c for c in part)
    return part


def forest_rank(part: Tuple[int, ...]) -> int:
    return len(part) - len(set(part))


def hub_separations(n: int, lines: Sequence[Sequence[int]], binary: Sequence[int], keep: Optional[Sequence[int]] = None) -> Dict[str, int]:
    """Exhaustive search for 1- and 2-separations (X, Y) of the restriction to the kept elements.

    r(Z) = sum over blocks of the private rank of Z + rank in K_n of the edges spanned by the block kernels. The
    connectivity of a restriction never exceeds that of the whole, so a partial assignment with value 2 is cut off.
    Blocks are assigned in order; equal states are visited once. keep holds one 6-bit element mask per block."""
    m = len(lines)
    keep = [63] * m if keep is None else list(keep)
    types = [block_types(n, line, binary[6 * l:6 * l + 6]) for l, line in enumerate(lines)]
    options: List[List[Tuple[int, Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...], int, int]]] = []
    ground: List[int] = []
    whole = tuple(range(n))
    total_private = 0
    for l, line in enumerate(lines):
        full = keep[l]
        edges = line_edges(line)
        found = {}
        for X in range(64):
            if X & full != X:
                continue
            Y = full ^ X
            delta = types[l][X][0] + types[l][Y][0] - types[l][full][0]
            key = (delta, tuple(edges[j] for j in types[l][X][1]), tuple(edges[j] for j in types[l][Y][1]),
                   min(2, X.bit_count()), min(2, Y.bit_count()))
            found[key] = True
        options.append(sorted(found))
        whole = join(whole, [edges[j] for j in types[l][full][1]])
        total_private += types[l][full][0]
        ground.append(forest_rank(whole))
    states = {(tuple(range(n)), tuple(range(n)), 0, 0, 0): True}
    visited = 0
    for l in range(m):
        nxt: Dict[Tuple[Any, ...], bool] = {}
        for px, py, delta, sx, sy in states:
            for d, ex, ey, cx, cy in options[l]:
                qx, qy = join(px, ex), join(py, ey)
                total = delta + d
                if total + forest_rank(qx) + forest_rank(qy) - ground[l] > 1:
                    continue
                nxt[(qx, qy, total, min(2, sx + cx), min(2, sy + cy))] = True
        states = nxt
        visited += len(states)
    one = two = 0
    for px, py, delta, sx, sy in states:
        lam = delta + forest_rank(px) + forest_rank(py) - ground[m - 1]
        if sx >= 1 and sy >= 1 and lam == 0:
            one += 1
        if sx >= 2 and sy >= 2 and lam == 1:
            two += 1
    return {"states": visited, "one_separations": one, "two_separations": two,
            "rank": total_private + ground[m - 1]}


def rank_trials(n: int, lines: Sequence[Sequence[int]]) -> List[Tuple[int, ...]]:
    """Element sets on which the rank formula is tested, one 6-bit pattern per block, listed by construction.

    Every pattern in all blocks at once, in alternation with its complement, alone in one block, and in one block next to
    full ones. Every pair of elements, every prefix and suffix of the element order, and the complement of every element.
    Two and three whole lines, or only their x or y elements. For every set V of points, the edges inside V and the edges
    that leave V, as y elements alone and together with the x elements."""
    m = len(lines)
    size = 6 * m
    x_all, y_all = mask_of([0, 2, 4]), mask_of([1, 3, 5])

    def spread_out(mask: int) -> Tuple[int, ...]:
        return tuple(mask >> 6 * l & 63 for l in range(m))

    out: List[Tuple[int, ...]] = []
    for p in range(64):
        out.append(tuple(p for _ in range(m)))
        out.append(tuple(63 ^ p if l & 1 else p for l in range(m)))
        for l in range(m):
            out.append(tuple(p if i == l else 0 for i in range(m)))
            out.append(tuple(p if i == l else 63 for i in range(m)))
    whole = (1 << size) - 1
    for a in range(size):
        out += [spread_out((1 << a) - 1), spread_out(whole ^ ((1 << a) - 1)), spread_out(whole ^ (1 << a))]
        out += [spread_out(1 << a | 1 << b) for b in range(a)]
    for count in (2, 3):
        for chosen in itertools.combinations(range(m), count):
            out += [tuple(fill if l in chosen else 0 for l in range(m)) for fill in (63, x_all, y_all)]
    for V in range(1 << n):
        for ends in (2, 1):
            edges = [mask_of([j for j, (a, b) in enumerate(line_edges(line)) if (V >> a & 1) + (V >> b & 1) == ends])
                     for line in lines]
            ys = tuple(mask_of([2 * j + 1 for j in bits_of(e)]) for e in edges)
            out += [ys, tuple(y | y >> 1 for y in ys)]
    return list(dict.fromkeys(out))


def check_rank_formula(n: int, lines: Sequence[Sequence[int]], binary: Sequence[int]) -> int:
    """Test the block rank formula against direct GF(2) rank on the listed element sets."""
    types = [block_types(n, line, binary[6 * l:6 * l + 6]) for l, line in enumerate(lines)]
    trials = rank_trials(n, lines)
    for patterns in trials:
        direct = gf2_rank([binary[6 * l + i] for l, p in enumerate(patterns) for i in range(6) if p >> i & 1])
        part = tuple(range(n))
        private = 0
        for l, p in enumerate(patterns):
            part = join(part, [line_edges(lines[l])[j] for j in types[l][p][1]])
            private += types[l][p][0]
        check(direct == private + forest_rank(part), "T3_RANK_FORMULA", "block rank formula disagrees with direct rank")
    return len(trials)


def certify_three_connected(n: int, lines: Sequence[Sequence[int]], binary: Sequence[int], keep: Optional[Sequence[int]] = None) -> Dict[str, int]:
    out = hub_separations(n, lines, binary, keep)
    check(out["one_separations"] == 0 and out["two_separations"] == 0, "T3_NOT_THREE_CONNECTED",
          f"found {out['one_separations']} 1-separation states and {out['two_separations']} 2-separation states")
    return out


def design_automorphisms(n: int, lines: Sequence[Sequence[int]]) -> List[List[int]]:
    """All point permutations that keep the set of lines, by backtracking."""
    sets = {frozenset(line) for line in lines}
    out: List[List[int]] = []

    def extend(image: List[int]) -> None:
        if len(image) == n:
            out.append(list(image))
            return
        for v in range(n):
            if v in image:
                continue
            trial = image + [v]
            if all(frozenset(trial[i] for i in line) in sets for line in lines if max(line) == len(image)):
                extend(trial)

    extend([])
    return out


def point_to_element_perm(lines: Sequence[Sequence[int]], sigma: Sequence[int]) -> List[int]:
    where = {frozenset(p): 6 * l + 2 * j for l, line in enumerate(lines) for j, p in enumerate(line_edges(line))}
    out: List[int] = []
    for line in lines:
        for a, b in line_edges(line):
            base = where[frozenset((sigma[a], sigma[b]))]
            out += [base, base + 1]
    return out


def swap_perm(m: int, l: int) -> List[int]:
    """Exchange x and y on the three edges of line l."""
    return [e ^ 1 if 6 * l <= e < 6 * l + 6 else e for e in range(6 * m)]


def row_space(columns: Sequence[int]) -> Tuple[int, ...]:
    width = max((c.bit_length() for c in columns), default=0)
    return gf2_basis(transpose_masks(columns, width))


def certify_automorphisms(binary: Sequence[int], perms: Sequence[Sequence[int]]) -> int:
    """Each permutation keeps the row space. Returns the size of the orbit of element 0."""
    size = len(binary)
    base = row_space(binary)
    for p in perms:
        check(sorted(p) == list(range(size)), "T3_NOT_AUTOMORPHISM", "not a permutation of the elements")
        check(row_space([binary[p[e]] for e in range(size)]) == base, "T3_NOT_AUTOMORPHISM", "row space is not preserved")
    orbit = {0}
    queue = [0]
    for e in queue:
        for p in perms:
            if p[e] not in orbit:
                orbit.add(p[e])
                queue.append(p[e])
    return len(orbit)


def certify_transitive(binary: Sequence[int], perms: Sequence[Sequence[int]]) -> int:
    got = certify_automorphisms(binary, perms)
    check(got == len(binary), "T3_ORBIT_NOT_SINGLE", f"orbit of element 0 has {got} of {len(binary)} elements")
    return got


def minor_columns(binary: Sequence[int], contract: Sequence[int], keep: Sequence[int]) -> List[int]:
    check(not set(contract) & set(keep) and len(set(keep)) == len(keep), "T3_MINOR_INVALID", "contract and keep must be disjoint")
    check(all(is_plain_int(e) and 0 <= e < len(binary) for e in list(contract) + list(keep)), "T3_MINOR_INVALID", "bad element")
    basis = gf2_basis([binary[e] for e in contract])
    out = []
    for e in keep:
        v = binary[e]
        for b in basis:
            if v ^ b < v:
                v ^= b
        out.append(v)
    return out


def certify_minor(binary: Sequence[int], contract: Sequence[int], keep: Sequence[int], target: Sequence[int]) -> None:
    got = minor_columns(binary, contract, keep)
    check(len(got) == len(target) and row_space(got) == row_space(target), "T3_MINOR_INVALID", "minor is not the target matroid")


def complete_graph_columns(n: int, lines: Sequence[Sequence[int]]) -> List[int]:
    return [(1 << a) | (1 << b) for line in lines for a, b in line_edges(line)]


def certify_is_mstar_k33(columns: Sequence[int]) -> None:
    """The dual of this binary matroid must be M(K_{3,3}): six vertex stars of size 3 in the orthogonal complement."""
    size = len(columns)
    space = row_space(columns)
    dual = dual_space(size, space)
    stars = [v for v in range(1 << size) if v.bit_count() == 3 and all(not parity(v & b) for b in space)]
    check(size == 9 and len(dual) == 5 and len(stars) == 6 and gf2_rank(stars) == 5, "T3_TARGET_NOT_K33", "wrong dual")
    side = [s for s in stars if not s & stars[0]] + [stars[0]]
    other = [s for s in stars if s not in side]
    check(len(side) == 3 and len(other) == 3 and all((a & b).bit_count() == 1 for a in side for b in other)
          and all(not a & b for part in (side, other) for a in part for b in part if a != b),
          "T3_TARGET_NOT_K33", "stars are not those of K_{3,3}")


def clique_minor(n: int, lines: Sequence[Sequence[int]]) -> Tuple[List[int], List[int]]:
    size = 6 * len(lines)
    return [e for e in range(size) if not e & 1], [e for e in range(size) if e & 1]


def find_k33_minor(n: int, lines: Sequence[Sequence[int]], binary: Sequence[int]) -> Tuple[List[int], List[int]]:
    where = {frozenset(p): 6 * l + 2 * j for l, line in enumerate(lines) for j, p in enumerate(line_edges(line))}
    a, b, c = lines[0]
    own = {frozenset(p) for p in line_edges(lines[0])}
    rest = [v for v in range(n) if v not in lines[0]]
    target = row_space(WANT_MSTAR_K33)
    for d, e, f in itertools.permutations(rest, 3):
        P = [frozenset((a, d)), frozenset((b, e)), frozenset((c, f))]
        Q = [frozenset((d, e)), frozenset((e, f)), frozenset((f, d))]
        contract = [i for pair, i in where.items() if pair not in own] + [where[p] + 1 for p in P]
        keep = [where[p] + 1 for p in Q] + [where[frozenset(p)] for p in line_edges(lines[0])]
        keep += [where[frozenset(p)] + 1 for p in line_edges(lines[0])]
        if not set(contract) & set(keep) and row_space(minor_columns(binary, contract, keep)) == target:
            return sorted(contract), keep
    raise VerificationError("T3_MINOR_INVALID", "no M*(K_{3,3}) minor of the expected shape")


# =============================================================================
# STRICT JSON
# =============================================================================


def _reject_json_float(tok: str) -> Any:
    raise VerificationError("JSON_FLOAT_FORBIDDEN", f"binary float token forbidden: {tok}")


def _reject_json_const(tok: str) -> Any:
    raise VerificationError("JSON_CONST_FORBIDDEN", f"non-standard JSON constant forbidden: {tok}")


def parse_json_no_dupes(raw_text: str) -> Any:
    def reject_dupes(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            check(k not in out, "DUPLICATE_JSON_KEY", f"duplicate JSON key: {k}")
            out[k] = v
        return out

    try:
        return json.loads(
            raw_text, object_pairs_hook=reject_dupes, parse_float=_reject_json_float, parse_constant=_reject_json_const,
        )
    except (ValueError, RecursionError) as exc:
        raise VerificationError("JSON_SYNTAX_INVALID", f"malformed JSON: {str(exc)[:200]}")


def decode_utf8(raw: bytes, label: str) -> str:
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        raise VerificationError("UTF8_INVALID", f"{label} is not UTF-8")


def load_json_strict(path: Path) -> Any:
    check(path.is_file() and not path.is_symlink(), "INPUT_MISSING", f"missing required input file: {path.name}")
    raw = decode_utf8(path.read_bytes(), path.name)
    check(len(raw.strip()) > 0, "INPUT_MISSING", f"empty input file: {path.name}")
    return parse_json_no_dupes(raw)


def check_keys(obj: Any, expected: Sequence[str], code: str, label: str) -> None:
    check(isinstance(obj, dict), code, f"{label} must be an object")
    got = set(obj)
    exp = set(expected)
    check(got == exp, code, f"{label} keys mismatch: extra={sorted(got - exp)}, missing={sorted(exp - got)}")


WITNESS_KEYS = ("cols_a", "cols_b", "det_a", "det_b", "circuit")


def check_witness_keys(w: Any, code: str) -> None:
    check_keys(w, WITNESS_KEYS, code, "witness")
    check(all(isinstance(w[key], list) for key in ("cols_a", "cols_b", "circuit")), code, "witness lists")


# =============================================================================
# THEOREM 1 AGAINST THE STORED WITNESSES
# =============================================================================


EXPECTED_SAFE_SETS = {1: 4, 2: 16, 3: 200, 4: 16184, 5: 2598424}
EXPECTED_IDEALS = {1: (2, 2), 2: (5, 5), 3: (31, 23), 4: (3307, 607)}
SPORADIC_DETS = {
    "six_point": (64, 128), "ten_point": (16384, 32768), "eight_point": (1024, 2048),
    "fifteen_point": (33554432, 67108864), "seventeen_point": (1073741824, 2147483648),
}
T1_KEYS = ("schema", "ok_types", "sporadic_types", "ideals", "orbits", "k5_orbit_reps")


def check_ok_type(entry: Any, k: int) -> Tuple[int, int, Dict[str, Any]]:
    check_keys(entry, ("k", "points", "witness"), "T1_SCHEMA", "O_k entry")
    S = type_O(k)
    check(entry["k"] == k and exact_typed_eq(entry["points"], bits_of(S)), "T1_TYPE_MISMATCH", f"O_{k} points differ")
    w = entry["witness"]
    check_witness_keys(w, "T1_SCHEMA")
    validate_obstruction(k, S, w)
    h = 1 << (k - 1)
    low, high = sorted((w["det_a"], w["det_b"]))
    check(high * (h - 2) == low * h, "T1_RATIO_MISMATCH", f"O_{k} determinant ratio is not {h}:{h - 2}")
    return k, S, w


def check_sporadic_type(entry: Any, name: str, k: int, points: Sequence[int]) -> Tuple[int, int, Dict[str, Any]]:
    check_keys(entry, ("name", "k", "points", "witness"), "T1_SCHEMA", "sporadic entry")
    S = mask_of(points)
    check(entry["name"] == name and entry["k"] == k and exact_typed_eq(entry["points"], list(points)),
          "T1_TYPE_MISMATCH", f"sporadic type {name} differs")
    w = entry["witness"]
    check_witness_keys(w, "T1_SCHEMA")
    validate_obstruction(k, S, w)
    check(tuple(sorted((w["det_a"], w["det_b"]))) == SPORADIC_DETS[name], "T1_RATIO_MISMATCH", f"{name} determinant pair differs")
    return k, S, w


def check_type_minimal(k: int, S: int, known: Sequence[Tuple[int, int, Dict[str, Any]]], memo: Dict[Any, Any]) -> int:
    """S is unsafe and every proper projection minor is safe."""
    check(not decide_unimodular(k, S, known, memo)[0], "T1_NOT_MINIMAL", "listed type is safe")
    minors = proper_minors(k, S)
    check(all(decide_unimodular(k - 1, m, known, memo)[0] for m in minors), "T1_NOT_MINIMAL", f"k={k} mask={S} has an unsafe minor")
    return len(minors)


def orbit_data(max_table: int = 4, max_k: int = 5) -> Dict[int, Dict[str, Any]]:
    out: Dict[int, Dict[str, Any]] = {}
    for k in range(1, max_table + 1):
        ident, reps, sizes = orbit_table(k, affine_generators(k))
        out[k] = {"ident": ident, "reps": reps, "sizes": sizes}
    if max_k == 5:
        rows = augment_orbits(5)
        out[5] = {"reps": [r[0] for r in rows], "sizes": [r[1] for r in rows], "colours": [r[2] for r in rows]}
    return out


def check_obstruction_theorem(orbits: Dict[int, Dict[str, Any]], types: Sequence[Tuple[int, int]],
                              safety: Dict[int, List[bool]]) -> int:
    """For each affine orbit: unsafe exactly when some iterated projection minor (or S itself) is a listed type."""
    bad_ids: Dict[int, set] = {k: {orbits[k]["ident"][S] for kk, S in types if kk == k} for k in orbits if "ident" in orbits[k]}
    has: Dict[int, List[bool]] = {}
    checked = 0
    hyps = hyperplane_masks(5)
    five = [point_colours(5, S, hyps) for kk, S in types if kk == 5]
    for k in sorted(orbits):
        data = orbits[k]
        has[k] = []
        for oid, S in enumerate(data["reps"]):
            if "ident" in data:
                hit = oid in bad_ids[k]
            else:
                hit = any(affinely_equivalent(c, data["colours"][oid]) for c in five)
            if not hit and k > 1:
                hit = any(has[k - 1][orbits[k - 1]["ident"][m]] for m in proper_minors(k, S))
            has[k].append(hit)
            check(hit != safety[k][oid], "T1_OBSTRUCTION_THEOREM",
                  f"k={k} mask={S}: safe={safety[k][oid]} but listed obstruction={hit}")
            checked += 1
    return checked


def check_k5_reps(stored: Any, orbits5: Dict[str, Any], safety: Sequence[bool]) -> None:
    """The stored representatives are one per live orbit, with the live size and safety."""
    check(isinstance(stored, list) and len(stored) == len(orbits5["reps"]), "T1_ORBIT_REPS", "wrong number of k=5 orbits")
    hyps = hyperplane_masks(5)
    index: Dict[Tuple[int, ...], List[int]] = {}
    for i, col in enumerate(orbits5["colours"]):
        index.setdefault(tuple(sorted(col)), []).append(i)
    used: set = set()
    for row in stored:
        check(isinstance(row, list) and len(row) == 3 and all(is_plain_int(v) for v in row), "T1_ORBIT_REPS", "bad row")
        S, size, safe = row
        col = point_colours(5, S, hyps)
        match = next((i for i in index.get(tuple(sorted(col)), []) if affinely_equivalent(col, orbits5["colours"][i])), None)
        check(match is not None and match not in used, "T1_ORBIT_REPS", f"representative {S} repeats or has no orbit")
        used.add(match)
        check(size == orbits5["sizes"][match] and safe == (1 if safety[match] else 0), "T1_ORBIT_REPS",
              f"orbit of {S}: stored size or safety differs")


def check_walsh_bijection(k: int, orbits: Dict[str, Any], safety: Sequence[bool], regular: set) -> int:
    """Translation classes of safe sets map one to one onto the regular invariant binary matroids of F_2^k."""
    N = 1 << k
    images: Dict[Tuple[int, ...], int] = {}
    shifts = [point_images([x ^ t for x in range(N)]) for t in range(1, N)]
    done: set = set()
    for S in range(1 << N):
        if S in done or not safety[orbits["ident"][S]]:
            continue
        done.add(S)
        done.update(apply_tables(t, S) for t in shifts)
        cert = family_certificate(k, S)
        check(cert is not None, "T1_BIJECTION", "safe set without certificate")
        validate_certificate(k, S, cert)
        space = gf2_basis([mask_of([x for x in range(N) if r[x]]) for r in cert[0]])
        check(space not in images, "T1_BIJECTION", "two translation classes give one matroid")
        images[space] = S
    check(set(images) == regular, "T1_BIJECTION", "safe translation classes and regular matroids differ")
    return len(images)


def check_ideals(k: int, claimed: Any) -> Tuple[Dict[str, int], set]:
    part = "1" * k
    N = 1 << k
    total = 0
    half: set = set()
    for rep, members in invariant_orbits(group_table(part), part, 0, N // 2):
        total += len(members)
        if binary_regular(rep, N):
            half.update(members)
    check((total, len(half)) == EXPECTED_IDEALS[k], "T1_IDEAL_COUNT", f"k={k}: got {(total, len(half))}")
    live = {"k": k, "invariant_half": total, "regular_half": len(half)}
    check(exact_typed_eq(claimed, live), "T1_IDEAL_COUNT", f"k={k}: stored ideal counts differ")
    return live, half | {dual_space(N, b) for b in half}


def check_orbit_row(claimed: Any, k: int, sizes: Sequence[int], safety: Sequence[bool]) -> Dict[str, int]:
    live = {"k": k, "orbits": len(sizes), "safe_orbits": sum(1 for v in safety if v),
            "safe_sets": sum(w for w, v in zip(sizes, safety) if v)}
    check(live["safe_sets"] == EXPECTED_SAFE_SETS[k], "T1_ORBIT_COUNT", f"k={k}: {live['safe_sets']} safe sets")
    check(exact_typed_eq(claimed, live), "T1_ORBIT_COUNT", f"k={k}: stored orbit row differs")
    return live


def verify_theorem1(doc: Any) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    check_keys(doc, T1_KEYS, "T1_SCHEMA", "excluded minors file")
    check(doc["schema"] == "m1.excluded_minors.v1", "T1_SCHEMA", "bad schema")
    check(len(doc["ok_types"]) == 4 and len(doc["sporadic_types"]) == 5 and len(doc["ideals"]) == 4 and len(doc["orbits"]) == 5,
          "T1_SCHEMA", "wrong table lengths")
    known = [check_ok_type(e, k) for e, k in zip(doc["ok_types"], (3, 4, 5, 6))]
    known += [check_sporadic_type(e, name, k, pts) for e, (name, k, pts) in zip(doc["sporadic_types"], SPORADIC_TYPES)]
    memo: Dict[Any, Any] = {}
    minimal_minors = sum(check_type_minimal(k, S, known, memo) for k, S, _ in known)
    orbits = orbit_data()
    safety: Dict[int, List[bool]] = {}
    rows = []
    for k in range(1, 6):
        safety[k] = [decide_unimodular(k, S, known, memo)[0] for S in orbits[k]["reps"]]
        rows.append(check_orbit_row(doc["orbits"][k - 1], k, orbits[k]["sizes"], safety[k]))
    direct = 0
    for k in range(1, 5):
        for S, safe in zip(orbits[k]["reps"], safety[k]):
            check(direct_tu_check(k, S) == safe, "T1_DIRECT_TU", f"k={k} mask={S}: all-minor test disagrees")
            direct += 1
    types = [(k, S) for k, S, _ in known if k <= 5]
    theorem_checked = check_obstruction_theorem(orbits, types, safety)
    check_k5_reps(doc["k5_orbit_reps"], orbits[5], safety[5])
    ideals = []
    bijection = []
    for k in range(1, 5):
        live, regular = check_ideals(k, doc["ideals"][k - 1])
        ideals.append(live)
        bijection.append(check_walsh_bijection(k, orbits[k], safety[k], regular))
    summary = {
        "orbit_rows": rows, "direct_all_minor_checks_k_le_4": direct, "obstruction_equivalence_orbits": theorem_checked,
        "minimality_minors_checked": minimal_minors, "ideals": ideals, "regular_matroids_from_safe_translation_classes": bijection,
        "O_k_determinants": [sorted((w["det_a"], w["det_b"])) for _, _, w in known[:4]],
        "sporadic_determinants": [sorted((w["det_a"], w["det_b"])) for _, _, w in known[4:]],
    }
    state = {"known": known, "orbits": orbits, "safety": safety}
    return summary, state


# =============================================================================
# THEOREMS 2 AND 4 AGAINST THE STORED COUNTS
# =============================================================================


EXPECTED_TOTAL_REGULAR = 1671
EXPECTED_POINTED = {2: (11, 4), 3: (97, 36), 4: (20861, 696)}
EXPECTED_REPS = 187
EXPECTED_CYCLIC = {4: (4, 1), 8: (144, 10), 16: (10880, 119)}
T2_KEYS = ("schema", "groups", "total_regular", "pointed", "cyclic", "excluded_orbit_reps")


def check_total_regular(stored: Any, live: int) -> None:
    check(live == EXPECTED_TOTAL_REGULAR and exact_typed_eq(stored, live), "T2_COUNT_MISMATCH", f"total regular {live}")


def check_cyclic_row(claimed: Any, order: int, family: int, excluded: int, orbits: int) -> None:
    check(EXPECTED_CYCLIC.get(order, (0, 0)) == (excluded, orbits) or order == 2, "T4_CYCLIC_MISMATCH",
          f"C_{order}: {excluded} excluded in {orbits} orbits")
    live = {"order": order, "family": family, "good": family + excluded, "excluded": excluded, "excluded_orbits": orbits}
    check(exact_typed_eq(claimed, live), "T4_CYCLIC_MISMATCH", f"C_{order}: stored row differs")


def check_excluded_reps(stored: Sequence[Any], live: Dict[str, Tuple[List[int], List[Tuple[int, int]]]]) -> None:
    """Stored representatives: exactly one in each live orbit, with its size."""
    index: Dict[Tuple[str, int], Tuple[int, int]] = {}
    for part, (excluded, orbits) in live.items():
        G = group_table(part)
        n = len(G)
        perms = [[G[t][x] for x in range(n)] for t in range(1, n)] + automorphism_generators(G, part)
        tables = [point_images(p) for p in perms]
        for oid, (start, size) in enumerate(orbits):
            queue = [start]
            index[(part, start)] = (oid, size)
            for m in queue:
                for t in tables:
                    y = apply_tables(t, m)
                    if (part, y) not in index:
                        index[(part, y)] = (oid, size)
                        queue.append(y)
    total = sum(len(orbits) for _, orbits in live.values())
    check(total == EXPECTED_REPS and len(stored) == total, "T4_REPS_MISMATCH", f"{len(stored)} stored, {total} live")
    used: set = set()
    for row in stored:
        check(isinstance(row, list) and len(row) == 3, "T4_REPS_MISMATCH", "bad row")
        part, mask, size = row
        hit = index.get((part, mask))
        check(hit is not None and hit[1] == size and (part, hit[0]) not in used, "T4_REPS_MISMATCH", f"bad representative {row}")
        used.add((part, hit[0]))


def check_u24(points: Sequence[int], set_memo: Dict[Any, frozenset]) -> None:
    family, excluded = excluded_sets("2", set_memo)
    mask = mask_of(points)
    check(gaussian_u24(points) and mask in excluded and mask not in family, "T4_U24", f"{list(points)} does not give U(2,4)")


def verify_theorems2and4(doc: Any) -> Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any]]:
    check_keys(doc, T2_KEYS, "T2_SCHEMA", "abelian groups file")
    check(doc["schema"] == "m1.abelian_2groups.v1", "T2_SCHEMA", "bad schema")
    check(len(doc["groups"]) == len(ALL_GROUPS) and len(doc["pointed"]) == 3 and len(doc["cyclic"]) == 4, "T2_SCHEMA", "table lengths")
    fam_memo: Dict[Any, set] = {}
    set_memo: Dict[Any, frozenset] = {}
    total = 0
    live_orbits: Dict[str, Tuple[List[int], List[Tuple[int, int]]]] = {}
    group_rows = []
    cyclic_rows = dict(zip(("1", "2", "3", "4"), doc["cyclic"]))
    for part, row in zip(ALL_GROUPS, doc["groups"]):
        check_keys(row, ("partition", "invariant", "regular", "family_sets", "excluded", "excluded_orbits"), "T2_SCHEMA", "group row")
        check(row["partition"] == part, "T2_SCHEMA", "group order")
        got = verify_group_theorem2(part, fam_memo, set_memo, {"invariant": row["invariant"], "regular": row["regular"]})
        total += got["regular"]
        family, excluded = excluded_sets(part, set_memo)
        orbits = affine_group_orbits(part, excluded)
        live_orbits[part] = (excluded, orbits)
        live = [len(family), len(excluded), len(orbits)]
        check(exact_typed_eq([row["family_sets"], row["excluded"], row["excluded_orbits"]], live), "T4_GROUP_MISMATCH",
              f"group {part}: live {live}")
        group_rows.append([part, got["invariant"], got["regular"]] + live)
        if part in cyclic_rows:
            check_cyclic_row(cyclic_rows[part], 1 << int(part), len(family), len(excluded), len(orbits))
    check_total_regular(doc["total_regular"], total)
    pointed = []
    for m, row in zip((2, 3, 4), doc["pointed"]):
        check_keys(row, ("m", "invariant", "regular", "essential_regular", "counterexamples"), "T2_SCHEMA", "pointed row")
        check(row["m"] == m, "T2_SCHEMA", "pointed order")
        got = verify_pointed(m, {key: row[key] for key in ("invariant", "regular", "essential_regular", "counterexamples")})
        check((got["invariant"], got["essential_regular"]) == EXPECTED_POINTED[m], "T2_COUNT_MISMATCH", f"pointed m={m}: {got}")
        pointed.append([m, got["invariant"], got["regular"], got["essential_regular"], got["counterexamples"]])
    check_excluded_reps(doc["excluded_orbit_reps"], live_orbits)
    recursion = []
    for part in ("2", "3", "4"):
        count = lemma_recursion_count(part, set_memo)
        check(count == len(live_orbits[part][0]), "T4_RECURSION", f"C_{1 << int(part)}: recursion gives {count}")
        recursion.append(count)
    transversals = [verify_transversals(j, transversal_masks(j), set_memo) for j in (2, 3, 4)]
    check_u24([0, 1], set_memo)
    k4 = family_sets(group_table("1111"), set_memo)
    check(len(k4) == EXPECTED_SAFE_SETS[4], "T2_FAMILY_MISMATCH", "elementary family at order 16 differs from U_4")
    t2 = {"groups_partition_invariant_regular_family_excluded_orbits": group_rows, "total_regular": total,
          "pointed_m_invariant_regular_essential_counterexamples": pointed}
    t4 = {"excluded_orbit_representatives": EXPECTED_REPS, "cyclic_recursion_counts_C4_C8_C16": recursion,
          "transversals_excluded_C4_C8_C16": transversals, "C4_01_gives_U24": True}
    return t2, t4, {"set_memo": set_memo, "fam_memo": fam_memo}


# =============================================================================
# THEOREM 3 AGAINST THE STORED HUBS
# =============================================================================


HUB_KEYS = (
    "name", "n", "lines", "elements", "rank", "columns", "regularity_certificate", "point_automorphisms", "swap_lines",
    "orbit_size", "three_connectivity", "clique_minor", "mstar_k33_minor",
)


# What the two certificate fields of a hub may say. Each is compared only after the check it names has run here.
REGULARITY_METHOD = (
    "block pivot: private rows are block local, pivot pairs are unimodular, residuals are signed edges"
)
CONNECTIVITY_METHOD = "exhaustive two-sided assignment with restriction bound"


def check_hub(hub: Any, name: str, n: int, lines: Sequence[Sequence[int]], size: int, rank: int, aut_count: int) -> Dict[str, Any]:
    check_keys(hub, HUB_KEYS, "T3_SCHEMA", "hub")
    check(exact_typed_eq([hub["name"], hub["n"], hub["lines"]], [name, n, [list(l) for l in lines]]), "T3_DATA_MISMATCH",
          "hub header differs from the definition")
    check(exact_typed_eq(hub["columns"], hub_columns(n, lines)), "T3_DATA_MISMATCH", "stored matrix differs from the definition")
    cols = hub["columns"]
    check(len(cols) == size and exact_typed_eq([hub["elements"], hub["rank"]], [size, rank]), "T3_DATA_MISMATCH",
          "size or rank header")
    residuals = certify_hub_unimodular(n, lines, cols, rank)
    check(exact_typed_eq(hub["regularity_certificate"], REGULARITY_METHOD), "T3_CERTIFICATE_FIELD",
          "stored regularity certificate differs from the check that ran")
    binary = binary_columns(cols)
    check(gf2_rank(binary) == rank, "T3_RANK", "binary rank differs from the rank over Q")
    trials = check_rank_formula(n, lines, binary)
    conn = certify_three_connected(n, lines, binary)
    found = {"method": CONNECTIVITY_METHOD, "separations": conn["one_separations"] + conn["two_separations"]}
    check(exact_typed_eq(hub["three_connectivity"], found), "T3_CERTIFICATE_FIELD",
          "stored connectivity record differs from the search that ran")
    check(conn["rank"] == rank, "T3_RANK", "rank formula differs")
    live = design_automorphisms(n, lines)
    stored = hub["point_automorphisms"]
    check(len(live) == aut_count and sorted(stored) == sorted(live), "T3_NOT_AUTOMORPHISM", "stored design automorphisms differ")
    perms = [point_to_element_perm(lines, s) for s in stored]
    plain_orbit = certify_automorphisms(binary, perms)
    check(exact_typed_eq(hub["swap_lines"], list(range(len(lines)))), "T3_SCHEMA", "swap list")
    swaps = [swap_perm(len(lines), l) for l in range(len(lines))]
    orbit = certify_transitive(binary, perms + swaps)
    check(exact_typed_eq(hub["orbit_size"], orbit), "T3_ORBIT_NOT_SINGLE", "stored orbit size differs")
    minor = hub["clique_minor"]
    check_keys(minor, ("contract", "keep"), "T3_SCHEMA", "clique minor")
    certify_minor(binary, minor["contract"], minor["keep"], complete_graph_columns(n, lines))
    contract, keep = clique_minor(n, lines)
    check(exact_typed_eq(minor, {"contract": contract, "keep": keep}), "T3_MINOR_LIST", "clique minor lists differ from the construction")
    minor = hub["mstar_k33_minor"]
    check_keys(minor, ("contract", "keep"), "T3_SCHEMA", "K33 minor")
    certify_minor(binary, minor["contract"], minor["keep"], list(WANT_MSTAR_K33))
    contract, keep = find_k33_minor(n, lines, binary)
    check(exact_typed_eq(minor, {"contract": contract, "keep": keep}), "T3_MINOR_LIST", "K33 minor lists differ from the construction")
    certify_is_mstar_k33(list(WANT_MSTAR_K33))
    return {
        "name": name, "elements": size, "rank": rank, "residual_checks": residuals, "rank_formula_trials": trials,
        "separation_search_states": conn["states"], "design_automorphisms": len(live),
        "orbit_without_swaps": plain_orbit, "orbit_with_swaps": orbit,
    }


def verify_theorem3(doc: Any) -> List[Dict[str, Any]]:
    check_keys(doc, ("schema", "hubs"), "T3_SCHEMA", "hub file")
    check(doc["schema"] == "m1.steiner_hubs.v1" and len(doc["hubs"]) == len(HUBS), "T3_SCHEMA", "bad schema")
    return [check_hub(h, name, n, lines, size, rank, aut) for h, (name, n, lines, size, rank, aut) in zip(doc["hubs"], HUBS)]


# =============================================================================
# MATCHED DECOYS, EQUIVARIANCE, POSITIVE CONTROLS, HARNESS
# =============================================================================


def matched_pairs(orbits: Dict[int, Dict[str, Any]], safety: Dict[int, List[bool]]) -> List[Dict[str, Any]]:
    """For each k and row count r with both kinds of orbit: the first safe and the first unsafe representative."""
    out: List[Dict[str, Any]] = []
    for k in (3, 4, 5):
        first: Dict[Tuple[int, bool], int] = {}
        for S, safe in zip(orbits[k]["reps"], safety[k]):
            first.setdefault((S.bit_count(), safe), S)
        for r in range((1 << k) + 1):
            if (r, True) in first and (r, False) in first:
                out.append({"id": f"k{k}_r{r}", "k": k, "r": r, "safe": first[(r, True)], "decoy": first[(r, False)]})
    return out


def fresh_evaluator(known: Sequence[Tuple[int, int, Dict[str, Any]]]) -> Any:
    def evaluate(k: int, S: int) -> Tuple[bool, Any]:
        return decide_unimodular(k, S, known, {})

    return evaluate


def verify_decoys(pairs: Sequence[Dict[str, Any]], evaluate: Any) -> Tuple[Fraction, Fraction, List[str]]:
    """Real score: safe sets accepted. Decoy score: matched unsafe sets accepted. Every answer must be live work."""
    check(len(pairs) >= 12, "DECOY_TOO_FEW", f"only {len(pairs)} matched pairs")
    check(len({p["id"] for p in pairs}) == len(pairs), "DECOY_DUP_ID", "duplicate pair id")
    check(len({(p["k"], p["decoy"]) for p in pairs}) == len(pairs), "DECOY_DUP_PAYLOAD", "duplicate decoy")
    real = fooled = 0
    frames: List[str] = []
    for p in pairs:
        k = p["k"]
        check(p["safe"].bit_count() == p["decoy"].bit_count() == p["r"], "DECOY_UNMATCHED", f"{p['id']}: row counts differ")
        for kind, S in (("safe", p["safe"]), ("decoy", p["decoy"])):
            before = _LIVE_EVAL_COUNTERS["decide"]
            accepted, proof = evaluate(k, S)
            check(_LIVE_EVAL_COUNTERS["decide"] > before, "DECOY_CACHE_BYPASS", f"{p['id']}: no live evaluation happened")
            if accepted:
                validate_certificate(k, S, proof)
            else:
                validate_obstruction(k, S, proof)
            if kind == "safe":
                check(accepted, "DECOY_REAL_FAIL", f"{p['id']}: safe set rejected")
                real += 1
            else:
                check(not accepted, "DECOY_COLLAPSE_UNEXPECTED", f"{p['id']}: decoy accepted")
                fooled += 1 if accepted else 0
            frames.append(f"decoy/{p['id']}/{kind}")
    return Fraction(real, len(pairs)), Fraction(fooled, len(pairs)), frames


def linear_image(rows: Sequence[int], x: int) -> int:
    return mask_of([i for i, row in enumerate(rows) if parity(row & x)])


def same_verdicts(k: int, pairs: Sequence[Tuple[int, int]], evaluate: Any) -> bool:
    return all(evaluate(k, a)[0] == evaluate(k, b)[0] for a, b in pairs)


HUB_ROTATION = (1, 2, 3, 4, 5, 6, 0)
EQUIVARIANCE_ARMS = ("affine_translation_xor", "gl_linear_automorphism", "complement_duality", "abelian_group_automorphism")


def equivariance_arms(pairs: Sequence[Dict[str, Any]], evaluate: Any, shift: int = 5, matrix: Sequence[int] = (3, 2, 4, 9),
                      dual: Any = None, group_perm: Optional[Sequence[int]] = None,
                      hub_sigma: Sequence[int] = HUB_ROTATION) -> Dict[str, Tuple[bool, bool]]:
    """Four live symmetries. For each: did it move its inputs, and did every verdict stay the same."""
    four = [p for p in pairs if p["k"] == 4]
    sets = [p[key] for p in four for key in ("safe", "decoy")]
    check(len(sets) >= 4, "EQUIV_NOOP_TRACE", "not enough sets")
    N = 16
    full = (1 << N) - 1
    check(len({linear_image(matrix, x) for x in range(N)}) == N, "EQUIV_MAP_INVALID", "matrix is singular")
    shifted = [(S, mask_of([x ^ shift for x in bits_of(S)])) for S in sets]
    mapped = [(S, mask_of([linear_image(matrix, x) for x in bits_of(S)])) for S in sets]
    duals = [(S, full ^ S if dual is None else dual(S)) for S in sets]
    out: Dict[str, Tuple[bool, bool]] = {}
    for name, images, least in ((EQUIVARIANCE_ARMS[0], shifted, 4), (EQUIVARIANCE_ARMS[1], mapped, 4),
                                (EQUIVARIANCE_ARMS[2], duals, len(sets))):
        moving = [(S, T) for S, T in images if S != T]
        out[name] = (len(moving) >= least, same_verdicts(4, moving, evaluate))
    part = "21"
    G = group_table(part)
    n = len(G)
    spaces = [b for rep, members in invariant_orbits(G, part, 0, n) for b in members]

    def moved(p: Sequence[int]) -> bool:
        tables = point_images(p)
        return any(gf2_basis([apply_tables(tables, v) for v in b]) != b for b in spaces)

    if group_perm is None:
        perm = next((p for p in automorphism_generators(G, part) if moved(p)), list(range(n)))
    else:
        perm = list(group_perm)
    check(sorted(perm) == list(range(n)) and all(perm[G[x][y]] == G[perm[x]][perm[y]] for x in range(n) for y in range(n)),
          "EQUIV_MAP_INVALID", "not a group automorphism")
    tables = point_images(perm)
    images2 = [gf2_basis([apply_tables(tables, v) for v in b]) for b in spaces]
    held = set(images2) == set(spaces) and all(binary_regular(a, n) == binary_regular(b, n) for a, b in zip(spaces, images2))
    binary = binary_columns(hub_columns(7, FANO_LINES))
    hub_perm = point_to_element_perm(FANO_LINES, hub_sigma)
    held = held and row_space([binary[hub_perm[e]] for e in range(42)]) == row_space(binary)
    out[EQUIVARIANCE_ARMS[3]] = (any(a != b for a, b in zip(spaces, images2)) and hub_perm != list(range(42)), held)
    return out


def arm_score(arm: Tuple[bool, bool]) -> Fraction:
    """An arm that moved nothing earns nothing, even though its verdicts trivially agree."""
    return Fraction(1 if arm[0] and arm[1] else 0)


def equivariance_scores(pairs: Sequence[Dict[str, Any]], evaluate: Any, shift: int = 5, matrix: Sequence[int] = (3, 2, 4, 9),
                        dual: Any = None, group_perm: Optional[Sequence[int]] = None,
                        hub_sigma: Sequence[int] = HUB_ROTATION) -> Dict[str, Fraction]:
    """The live scores. A symmetry that moved nothing is refused here, before anything is graded."""
    arms = equivariance_arms(pairs, evaluate, shift, matrix, dual, group_perm, hub_sigma)
    for name, arm in arms.items():
        check(arm[0], "EQUIV_NOOP_TRACE", f"{name} moved too few inputs")
    return {name: arm_score(arm) for name, arm in arms.items()}


def identity_scores(pairs: Sequence[Dict[str, Any]], evaluate: Any) -> Dict[str, Fraction]:
    """The score of each arm when the identity map takes the place of its symmetry. The same code computes it."""
    arms = equivariance_arms(pairs, evaluate, 0, (1, 2, 4, 8), lambda S: S, list(range(8)), list(range(7)))
    return {name: arm_score(arm) for name, arm in arms.items()}


def positive_controls(t1: Dict[str, Any], t2: Dict[str, Any], t3: Sequence[Dict[str, Any]], t4: Dict[str, Any]) -> List[bool]:
    return [
        t1["orbit_rows"][2]["safe_sets"] == 200,
        t1["orbit_rows"][3]["safe_sets"] == 16184,
        t1["orbit_rows"][4]["safe_sets"] == 2598424,
        t2["total_regular"] == 1671,
        t4["excluded_orbit_representatives"] == 187,
        [h["orbit_with_swaps"] for h in t3] == [42, 72],
    ]


EXPECTED_VENDOR_DIGESTS: Dict[str, str] = {
    "COUNTERFACTUAL_HARNESS_LICENSE": "08170992e0525ef66b8f9135cc81427ca0b667ef0ebb0f5ed34f40c31a36baf8",
    "counterfactual_harness/LICENSE": "08170992e0525ef66b8f9135cc81427ca0b667ef0ebb0f5ed34f40c31a36baf8",
    "counterfactual_harness/__init__.py": "2595cdbd941fa1d191ee408e3d1a85e3c1916f6dc08dd6f894b22b9a0621dbb1",
    "counterfactual_harness/__main__.py": "02b98e10eb345412a62def3e9b692e7f9a5f7079005effec5a3db986ec359e80",
    "counterfactual_harness/atif.py": "1ed7386066b97f5e9137e5a5c0bb073a75501dd6a8e3e35ef787303735bf64b0",
    "counterfactual_harness/cli.py": "7facbedfaaf050adfc26129c6268b046e8e275eca8d79ec8a1de047b70eaed5d",
    "counterfactual_harness/core.py": "4180e2d0267758d22a83051a373b785301ee77bf2fc3257d3facc8a05e45cb8a",
    "counterfactual_harness/gates.py": "d80f751180467fa43bb89ee1080bf32c1f3198518365894905f0d67e28bf011d",
    "counterfactual_harness/perturb.py": "ea345c7cc5b16719ea3a7470338837628a5e7f47f495127bb8523c63ec1d3604",
    "counterfactual_harness/prereq_dag.py": "af7e21443e2cc61d67271412d86a58e415d3f4695e84e37a929a6b27444b5bcd",
    "counterfactual_harness/py.typed": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "counterfactual_harness/sandbox.py": "20872ac1261791eaa412466b9e80b46da4608bf46b1d1c4f946d568a43f1fbfb",
    "counterfactual_harness/selftest.py": "b8ed24f13f413e733971c776adba28dffe84902250488cf65973af8bf7f5b18a",
}


def load_harness(vendor_overrides: Optional[Dict[str, bytes]] = None) -> Any:
    check(VENDOR_DIR.is_dir() and not VENDOR_DIR.is_symlink(), "VENDOR_TAMPERED", "missing vendored directory")
    found: List[str] = []
    for p in sorted(VENDOR_DIR.rglob("*")):
        check(not p.is_symlink(), "VENDOR_TAMPERED", "symlink inside vendor")
        if p.is_dir():
            check(p.name != "__pycache__", "VENDOR_TAMPERED", "__pycache__ inside vendor")
            continue
        found.append(p.relative_to(VENDOR_DIR).as_posix())
    check(sorted(found) == sorted(EXPECTED_VENDOR_DIGESTS), "VENDOR_TAMPERED", f"vendor inventory drift: {found}")
    for rel, expected in EXPECTED_VENDOR_DIGESTS.items():
        raw = VENDOR_DIR.joinpath(rel).read_bytes()
        if vendor_overrides is not None and rel in vendor_overrides:
            raw = vendor_overrides[rel]
        check(hashlib.sha256(raw).hexdigest() == expected, "VENDOR_TAMPERED", f"digest mismatch on {rel}")
    if str(VENDOR_DIR) not in sys.path:
        sys.path.insert(0, str(VENDOR_DIR))
    import counterfactual_harness

    return counterfactual_harness


def exact_slice(name: str, value: int, ceiling: int) -> Dict[str, str]:
    return {"id": name, "raw": str(value), "nop_floor": "0", "physical_ceiling": str(ceiling)}


def verdict_payload(t1: Dict[str, Any], t2: Dict[str, Any], t3: Sequence[Dict[str, Any]], t4: Dict[str, Any], real: Fraction,
                    decoy: Fraction, perturbed: Dict[str, Fraction], controls: Sequence[bool], frames: Sequence[str]) -> Dict[str, Any]:
    control = Fraction(sum(1 for c in controls if c), len(controls))

    def ratio(v: Fraction) -> str:
        return f"{v.numerator}/{v.denominator}"

    return {
        "schema": "counterfactual_harness.verdict.v1",
        "eps": "1/20",
        "slices": [
            exact_slice("m1_t1_affine_orbits_decided_k_le_5", sum(r["orbits"] for r in t1["orbit_rows"]), 432),
            exact_slice("m1_t2_regular_invariant_matroids", t2["total_regular"], 1671),
            exact_slice("m1_t3_hub_elements", sum(h["elements"] for h in t3), 114),
            exact_slice("m1_t4_excluded_orbit_reps", t4["excluded_orbit_representatives"], 187),
        ],
        "gates": {
            "decoy_collapse": {"real_score": ratio(real), "decoy_score": ratio(decoy), "max_decoy_ratio": "1/10", "chance": "0"},
            "equivariance": {
                "base_score": "1", "perturbed_scores": {k: ratio(v) for k, v in perturbed.items()}, "max_drop": "0",
                "required": list(EQUIVARIANCE_ARMS),
            },
            "positive_control": {"control_score": ratio(control), "min_control": "9/10"},
            "frame_parity": {"expected_count": EXPECTED_FRAMES, "actual_count": len(frames)},
        },
    }


def check_hard_zero(grade: Dict[str, Any]) -> None:
    check(grade.get("all_gates_passed") is False and grade.get("final_score") == "0.000000000000", "HARNESS_HARD_ZERO_FAIL",
          "failed gate did not hard-zero the score")


def grade_payload(payload: Dict[str, Any], disk_text: Optional[str], hard_zero_override: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    ch = load_harness()
    canonical = json.dumps(payload, indent=2) + "\n"
    if disk_text is not None:
        parse_json_no_dupes(disk_text)
        check(disk_text == canonical, "VERDICT_DRIFT", "stored data/m1_verdict.json differs from the live verdict")
    grade = ch.grade_verdict(ch.parse_strict_json(canonical.encode("utf-8"), exact=True))
    check(grade.get("all_gates_passed") is True, "HARNESS_GATE_FAIL", "harness gates failed")
    for name, info in grade.get("gates", {}).items():
        check(isinstance(info, dict) and info.get("passed") is True, "HARNESS_GATE_FAIL", f"gate {name} not passed")
    check(grade.get("final_score") == "1.000000000000", "HARNESS_SCORE_FAIL", "final score is not 1")
    bad = parse_json_no_dupes(canonical)
    bad["gates"]["equivariance"]["perturbed_scores"]["affine_translation_xor"] = "0/1"
    bad_grade = ch.grade_verdict(ch.parse_strict_json(json.dumps(bad).encode("utf-8"), exact=True))
    check_hard_zero(bad_grade if hard_zero_override is None else hard_zero_override)
    return grade


def identity_grades(payload: Dict[str, Any], scores: Dict[str, Fraction]) -> Dict[str, Dict[str, str]]:
    """Put the identity score of one arm at a time into the live verdict and grade it upstream. Each must give zero."""
    ch = load_harness()
    check(sorted(scores) == sorted(EQUIVARIANCE_ARMS), "EQUIV_IDENTITY_NOT_ZERO", "an arm has no identity run")
    out: Dict[str, Dict[str, str]] = {}
    for name in EQUIVARIANCE_ARMS:
        bad = copy.deepcopy(payload)
        text = f"{scores[name].numerator}/{scores[name].denominator}"
        bad["gates"]["equivariance"]["perturbed_scores"][name] = text
        grade = ch.grade_verdict(ch.parse_strict_json(json.dumps(bad).encode("utf-8"), exact=True))
        failed = [gate for gate, info in grade["gates"].items() if info["passed"] is not True]
        check(failed == ["equivariance"], "EQUIV_IDENTITY_NOT_ZERO", f"{name}: the identity passes the equivariance gate")
        check_hard_zero(grade)
        out[name] = {"arm_score": text, "final_score": grade["final_score"]}
    return out


# =============================================================================
# PROVENANCE RECORDS
# =============================================================================


_ANT_OPERATOR = {"id": str, "kill_test": str, "label": str, "matched": [str], "move": str}
_ANT_RESEARCH = {
    "discovery_plan": [_ANT_OPERATOR], "domain": str, "operator_ids": [str], "operators": [_ANT_OPERATOR],
    "proof_signals": [str], "research_intent": bool, "slice_guidance": [{"route": str, "rule": str, "seam": str}],
    "task_modified": bool,
}
ANT_ROUTER_SHAPE: Dict[str, Any] = {
    "advisory": {
        "abstracted_approach": {"message": None, "recommended": bool, "user_confirmation": None},
        "destination": str, "recommendation": str,
    },
    "evidence": {
        "domain": str, "domain_label_tier": str, "domain_reason": str, "domain_tier": str,
        "frame": {"applied_object": bool, "inversion": bool, "operational": bool, "research_framed": bool},
        "intent": str,
        "matched_terms": {
            "applied_restricted": [str], "boundary": [str], "math_restricted": [str], "operational_objective": [str],
            "research": [str], "restricted_domain": [str],
        },
        "research": _ANT_RESEARCH, "text_tier": str,
    },
    "plan": {"discovery_plan": str, "on_rc4_or_refusal": str, "peers": [str], "run": str},
    "research": _ANT_RESEARCH,
    "route": str, "task_modified": bool, "task_sha256": str,
}
TANDEM_SHAPE: Dict[str, Any] = {
    "problem_sha256": str, "rounds": int, "dry_run": bool, "models": {"opus": str, "astra": str},
    "cli_versions": {"claude": str, "codex": str}, "speed": str,
    "steps": [{"round": int, "half": str, "model": str, "exit_code": int, "task_sha256": str, "fail_closed_handoff": bool}],
    "tandem_participants": [str], "clean_room_verifier_required": str,
}
EXPECTED_ANT_TASK_SHA256 = "963f86c7e590f548b0f9f28ea8eace7e227fbda15e5fd31999f7b04dcbdb4865"
EXPECTED_ANT_CONTENT_SHA256 = "f0d7ba000201acad97241832b50789054051e194e147d11af3f21236120622c8"
EXPECTED_TANDEM_CONTENT_SHA256 = "97434cbc20c6db4b306a2faa66d35bc97ee80409e23e5f63387b9b87a045d4be"


def check_shape(obj: Any, shape: Any, code: str, where: str) -> None:
    """Exact keys and exact types. A one-element list stands for a list of that element."""
    if isinstance(shape, dict):
        check_keys(obj, list(shape), code, where)
        for key, sub in shape.items():
            check_shape(obj[key], sub, code, f"{where}.{key}")
    elif isinstance(shape, list):
        check(type(obj) is list, code, f"{where} must be a list")
        for item in obj:
            check_shape(item, shape[0], code, where)
    elif shape is None:
        check(obj is None, code, f"{where} must be null")
    else:
        check(type(obj) is shape, code, f"{where} must be {shape.__name__}")


def content_sha256(obj: Any) -> str:
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def verify_ant_router_log(path: Path, payload_override: Any = None) -> str:
    rec = load_json_strict(path) if payload_override is None else payload_override
    check_shape(rec, ANT_ROUTER_SHAPE, "ANT_ROUTER_SCHEMA", "ant_router_log")
    check(rec["route"] == "ROUTE_RESEARCH", "ANT_ROUTER_ROUTE", f"bad route {rec['route']}")
    check(rec["task_modified"] is False, "ANT_ROUTER_MODIFIED", "task_modified must be False")
    check(rec["task_sha256"] == EXPECTED_ANT_TASK_SHA256, "ANT_ROUTER_TASK", "task_sha256 mismatch")
    check(rec["advisory"]["destination"] == "opus-5-6", "ANT_ROUTER_DESTINATION", "bad advisory destination")
    check(content_sha256(rec) == EXPECTED_ANT_CONTENT_SHA256, "ANT_ROUTER_CONTENT", "router record content changed")
    return rec["task_sha256"]


def verify_tandem_provenance(path: Path, payload_override: Any = None) -> str:
    rec = load_json_strict(path) if payload_override is None else payload_override
    check_shape(rec, TANDEM_SHAPE, "TANDEM_SCHEMA", "tandem provenance")
    check(rec["dry_run"] is False, "TANDEM_DRY_RUN", "record is from a dry run")
    halves = [(s["round"], s["half"]) for s in rec["steps"]]
    check(halves == [(r, h) for r in range(1, rec["rounds"] + 1) for h in ("opus", "astra")], "TANDEM_STEPS", "steps incomplete")
    check(all(s["exit_code"] == 0 and s["fail_closed_handoff"] is False for s in rec["steps"]), "TANDEM_STEP_FAILED", "a step failed")
    check(all(s["model"] == rec["models"][s["half"]] for s in rec["steps"]), "TANDEM_MODEL", "step model differs")
    check(content_sha256(rec) == EXPECTED_TANDEM_CONTENT_SHA256, "TANDEM_CONTENT", "provenance content changed")
    return rec["problem_sha256"]


# =============================================================================
# DOCUMENTS
# =============================================================================


# Digests of the two sealed documents.
README_SHA256: Optional[str] = "17bb833011979d29f262bd91663536e1f6011bcbef8783cbcca57625ffb67d60"
THEOREM_DOC_SHA256: Optional[str] = "c72f66fabf2a0cd599a837a96582a3423684950dc5263b074ca1f33f0a3ea620"
README_REQUIRED = (
    "1671", "2,598,424", "20861", "187", "1.000000000000", "Delandtsheer", "1502.06131", "1704.09018", "1810.08674",
    "Whitney", "Seymour", "./r4.sh",
)
THEOREM_REQUIRED = (
    "Theorem 1", "Theorem 2", "Theorem 3", "Theorem 4", "1671", "2,598,424", "187", "Delandtsheer", "1502.06131",
    "1704.09018", "1810.08674", "1410.0954", "Whitney", "Seymour", "Brylawski", "Truemper", "Oxley", "Berman",
)
DOCUMENTS = (("README.md", "README"), ("THEOREM_AND_PROOFS.md", "THEOREM_DOC"))


def verify_document(path: Path, label: str, required: Sequence[str], pinned: Optional[str], text_override: Optional[str] = None) -> int:
    if text_override is None:
        check(path.is_file() and not path.is_symlink(), f"{label}_MISSING", f"missing {path.name}")
        text = decode_utf8(path.read_bytes(), path.name)
    else:
        text = text_override
    check("\r" not in text and "\u2028" not in text and "\u2029" not in text, f"{label}_LINE_SEPARATOR", "forbidden line separator")
    check(text.endswith("\n"), f"{label}_NEWLINE", "missing trailing newline")
    hosts = ("/" + "Users/", "C:\\" + "Users\\", "/" + "home/")
    check(all(h not in text for h in hosts), f"{label}_HOST_PATH", "host path in document")
    for phrase in required:
        check(phrase in text, f"{label}_PHRASE", f"missing required phrase: {phrase}")
    check(pinned is not None, f"{label}_UNPINNED", "no digest is pinned for this document")
    check(hashlib.sha256(text.encode("utf-8")).hexdigest() == pinned, f"{label}_DIGEST", "document digest mismatch")
    return len(required)


# =============================================================================
# LEAN RECEIPT AND TREE
# =============================================================================


# Values from the Lean replay. LEAN_FILE_DIGESTS maps every file under lean/ (outside .lake) to its sha256, so its keys
# are the expected file list. r4.sh runs the replay itself; this section compares the receipt with the pins and tree.
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_AUTHOR_MODEL: Optional[str] = "claude-opus-5-6"
LEAN_FILE_DIGESTS: Optional[Dict[str, str]] = {
    "AbelianWalsh/Blocks.lean": "fe3db21d86f61c1d5a2d6fe6f8eab4b2642980a5ebf00f4ff0dcbbf3aac97a68",
    "AbelianWalsh/Check.lean": "fb676db4f78ea84ddaba22c4751d8ce9fc844aa680af75735e24b6fc460d8421",
    "AbelianWalsh/CheckSignatures.lean": "bd017e50841f9cd6258ea04574b7ccf94d51bd5a4bf6fc91286956e06beed1b6",
    "AbelianWalsh/Cross.lean": "8c0db5a34c91e9550b0a90b10029d367f358705a1ca94918f88ede9851c06b09",
    "AbelianWalsh/Cyclic.lean": "eb7e8d2ba7598a526db59f7655b3a6597a1c2f4e755312baa4ac370e97743a44",
    "AbelianWalsh/Data1.lean": "db4a912806ad706c0aca452c71d5f2314c14fca4dcb4e34bf1eb36dff37952fa",
    "AbelianWalsh/Data2.lean": "a8ffbce89b05ef5dd4bb5a942ccf836851134c040f070292d99d2a55becc928b",
    "AbelianWalsh/Data3.lean": "cb31f203ba6eb1eb588d26681bbe458d5a08e4f669bdf75f4d55d4786cb198ed",
    "AbelianWalsh/Data4.lean": "c602822f9212db89a571b76efe2110b84946f18a9ce992455cdd7802b227109f",
    "AbelianWalsh/Data5.lean": "e3675c1b8e76c8bb9682fbac09d84ff50a6889ab9cd2f90dda40c2dbcf3d0089",
    "AbelianWalsh/Defs.lean": "f15ff8c0651955cf50a22b6ba39ae1e1c45e2947dff2d61dca59cbd6e0bc5de8",
    "AbelianWalsh/Det.lean": "53484aa14691b7b11516d58c80612d2018074605452a8f50f3a9461cfa3a5641",
    "AbelianWalsh/DetRatio.lean": "b1f097d99d56f389c6d48ef68c83ff557395c36938156e0baba6dff2ac90206b",
    "AbelianWalsh/Flat.lean": "b17e7f9a634e4fa8078d383b4cb1e823d2d3ce8b0a9410d76b5ede2147ec5751",
    "AbelianWalsh/Flats.lean": "047ed63480d117a34ae09084d38815907b192293c355e013ca4cdf29fcb92b98",
    "AbelianWalsh/Guts.lean": "a9af224d7642b9b02d0c1e0a560c1be5fc8d15d26abe2261d98b0e1df32dd2ea",
    "AbelianWalsh/InVSet.lean": "f50bb82f8a62cf1d73b78488df8627a047d700561ebf3c495e9d941715fd8c1e",
    "AbelianWalsh/Index.lean": "e5f67ea8f364e8351fb9dc60b141037e91f98bc4026c3c09d753167ea840483c",
    "AbelianWalsh/Large.lean": "0861547b72da07d946eb9f4e108386acbd1d0c561a13112d6b331601cd4af0ed",
    "AbelianWalsh/Linear.lean": "4b0d95e97062956a345000ebf62ce0aa3867d54e8f6c05d98d1630ff7f78c44b",
    "AbelianWalsh/Main.lean": "c7e9e06c7e39947f7cc6f4d526ba6d2444136983a51ad413676e243755272a28",
    "AbelianWalsh/Marker.lean": "081c5777afb278444776c67d7472d232a2df63bbe462b89b7da4eb39be959cb4",
    "AbelianWalsh/Missing.lean": "343c8a1147dce51a092aceb411dface7e01b1fb267e6fb99e5ed27ccdc5357b7",
    "AbelianWalsh/Orbit.lean": "1a14494a9a91b2311755944800cfa37c20782c2f5ff6b1471ad20298520979b8",
    "AbelianWalsh/Pairs.lean": "5e7439898f85ba97b56f18ff4920802edec2303f1d613d641233453334d83e39",
    "AbelianWalsh/Quad.lean": "3c94109ded523d92b8a440ce1ce49dffe4bd7458d346ad10af6086bbd781aac1",
    "AbelianWalsh/Quarter.lean": "59dbeb64a95ebf21e81998ac432365e93e2b3df60fc08adbc37286f13e88bd4f",
    "AbelianWalsh/SafeRules.lean": "96bbede7be350819e0dca0eae60c42f39379bfdf03e4ae35f4674f081ef13cb8",
    "AbelianWalsh/Shape.lean": "7aa7561fe1837238cba3831a72735a6f3c3eccaef2d2431a9ae484d39388e4d7",
    "AbelianWalsh/Skew.lean": "c1ec2b5ef21ca2f55cc5dc69a27439e615a919ddc9489410bb95566879531a4e",
    "AbelianWalsh/Small.lean": "dc858aa16585a6913081f3f195a293a9bcc5719631725b3147ec238daba18486",
    "AbelianWalsh/Transfer.lean": "cdb22d449eb5ea5db59a94337554add81742940b1859777459899408975f3818",
    "AbelianWalsh/Transport.lean": "a3f07b044ed8f61276a4f05556b8bab5d9085021d38be45b6cb9c775cf6ca356",
    "AbelianWalsh/Trio.lean": "4793ae490b78cf2e0c5a2ecf3d80b4b22aba62e879cb8dd10def0bc912811dde",
    "AbelianWalsh/Unsafe.lean": "54ee72fec48da58886464719df8d61bb023627e163c07feab6be642fa3bcb06e",
    "AbelianWalsh/Vec.lean": "1f8b022f1c484e73a3fd0d1ac712b25d55ce8214d0d8021bbbd7b91d4e91c3c0",
    "AbelianWalsh/Walsh.lean": "89aedbc2d9c6664ac166c9841719b93daa0098bcb9b980949dd5dae0ef13919b",
    "AbelianWalsh/Wedge.lean": "2bad781306718e4fdfffc56fc1ad1b61ce91e0d3aefbff5dc96b231bb998c0a2",
    "AbelianWalsh.lean": "1ab4a715d51aaea14f9a45adc6ce185efdc52f83e6087c9234a20ec88a317f60",
    "lake-manifest.json": "339cfe30ac01bab47366432d3cd11446c78807086a9f9ffb39ce9a66eaf1886c",
    "lakefile.toml": "f0e03fd462731765c0b6fec4bf36fa72f1d24934ba10e3468821eaedcade32a5",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
}
LEAN_HEADLINE_AXIOMS: Optional[Dict[str, List[str]]] = {
    "AbelianWalsh.safe_iff_U": ["propext", "Quot.sound"],
    "AbelianWalsh.excluded_minor_iff_U": ["propext", "Quot.sound"],
    "AbelianWalsh.safe_iff_noForbiddenMinor": ["propext", "Quot.sound"],
    "AbelianWalsh.lemmaA_projection_closure": ["propext", "Quot.sound"],
    "AbelianWalsh.u_implies_safe": ["propext", "Quot.sound"],
    "AbelianWalsh.u_safe_both": ["propext", "Quot.sound"],
    "AbelianWalsh.not_safe_Ok_and_det_ratio": ["propext", "Quot.sound"],
    "AbelianWalsh.det_ratio_six": ["propext", "Quot.sound"],
    "AbelianWalsh.not_safe_sporadics": ["propext", "Quot.sound"],
    "AbelianWalsh.Forbidden.not_safe": ["propext", "Quot.sound"],
    "AbelianWalsh.Forbidden.compl": ["propext", "Quot.sound"],
    "AbelianWalsh.large_dim": ["propext", "Quot.sound"],
    "AbelianWalsh.missing_point_U": ["propext", "Quot.sound"],
    "AbelianWalsh.quad_det": [],
    "AbelianWalsh.quad_obstruction": [],
    "AbelianWalsh.quad_obstruction_span": [],
    "AbelianWalsh.int_oddDomain": ["propext"],
    "AbelianWalsh.quad_needs_domain": ["propext"],
    "AbelianWalsh.cyc4": ["propext", "Quot.sound"],
    "AbelianWalsh.FinAb.two_sep": ["propext", "Quot.sound"],
    "AbelianWalsh.FinAb.three_sep": ["propext", "Quot.sound"],
    "AbelianWalsh.FinAb.three_sep_two": ["propext", "Quot.sound"],
    "AbelianWalsh.FinAb.subgroup_size_pow": ["propext", "Quot.sound"],
    "AbelianWalsh.twoGroup_V": ["propext", "Quot.sound"],
    "AbelianWalsh.marker_orthogonal": ["propext", "Quot.sound"],
    "AbelianWalsh.marker_pair": ["propext", "Quot.sound"],
    "AbelianWalsh.normalize": ["propext"],
    "AbelianWalsh.realize": ["propext", "Quot.sound"],
    "AbelianWalsh.projection": ["propext", "Quot.sound"],
    "AbelianWalsh.col_independent": [],
    "AbelianWalsh.det_norms": ["propext"],
    "AbelianWalsh.no_four_in_plane": ["propext"],
    "AbelianWalsh.no_binary_U24": [],
    "AbelianWalsh.transversal_excluded": ["propext", "Quot.sound"],
    "AbelianWalsh.lift_decomp": ["propext", "Quot.sound"],
    "AbelianWalsh.proj_lift": ["propext", "Quot.sound"],
    "AbelianWalsh.lift_choice_unique": ["propext", "Quot.sound"],
    "AbelianWalsh.excluded_iff": ["Quot.sound"],
    "AbelianWalsh.excluded_lift": ["propext", "Quot.sound"],
    "AbelianWalsh.counts": ["propext"],
}
LEAN_COUNTS: Optional[Dict[str, int]] = {
    "lean_module_count": 39,
    "lean_total_loc": 15047,
    "proof_library_constants_audited": 2717,
    "definition_locks_count": 99,
    "inductive_locks_count": 33,
}
LEAN_STDOUT_DIGESTS: Optional[Dict[str, str]] = {
    "check_axioms_stdout_sha256": "09ad58169f6cb6036e05668f002534f4c4306f5423ff458ce1ec9225d08a9a8a",
    "check_signatures_stdout_sha256": "917fa9a6ac309afdf30ef843c0f9a210f4e3b5ef85c3d089073e140790f5b8c9",
    "nanoda_stdout_sha256": "6be05fff8d4d3e140724adb1076187f33a29f7cb9bf82cf0deaa3b795a9a0196",
}
LEAN_ALLOWED_AXIOMS = ("propext", "Quot.sound")
LEAN_NAMESPACE = "AbelianWalsh."
LEAN_ROOT = "AbelianWalsh.lean"
LEAN_CHECK_FILE = "AbelianWalsh/Check.lean"
LEAN_SIGNATURES_FILE = "AbelianWalsh/CheckSignatures.lean"
LEAN_COUNT_KEYS = (
    "lean_module_count", "lean_total_loc", "proof_library_constants_audited", "definition_locks_count",
    "inductive_locks_count",
)
LEAN_DIGEST_KEYS = ("check_axioms_stdout_sha256", "check_signatures_stdout_sha256", "nanoda_stdout_sha256")
LEAN_EXIT_KEYS = ("lake_build_exit", "leanchecker_fresh_exit", "check_signatures_exit", "nanoda_exit")
LEAN_ZERO_KEYS = ("sorry_count", "native_decide_count", "float_count", "classical_choice_proof_lib_count")
LEAN_RECEIPT_KEYS = (
    ("schema", "lean_toolchain", "author_model") + LEAN_EXIT_KEYS + LEAN_COUNT_KEYS
    + ("audited_theorem_count", "headline_axiom_lists_pinned") + LEAN_DIGEST_KEYS + LEAN_ZERO_KEYS + ("theorem_axioms",)
)
LEAN_FORBIDDEN_WORDS = (
    "sorry", "sorryAx", "admit", "axiom", "native_decide", "Float", "unsafe", "partial", "opaque", "set_option",
)


def current_lean_pins() -> Dict[str, Any]:
    return {
        "author": LEAN_AUTHOR_MODEL, "files": LEAN_FILE_DIGESTS, "axioms": LEAN_HEADLINE_AXIOMS,
        "counts": LEAN_COUNTS, "stdout": LEAN_STDOUT_DIGESTS,
    }


def lean_code_only(text: str, label: str) -> str:
    """Drop comments and the text of string literals. Interpolation holes of s!, m! and f! strings stay as code."""
    check("\u00ab" not in text and 'r#"' not in text, "LEAN_UNSCANNABLE", f"{label}: quoted names or raw strings")
    out: List[str] = []
    stack: List[List[Any]] = [["code", 0]]
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        mode = stack[-1][0]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if mode == "code":
            if two == "/-":
                depth = 1
                out.append(" ")
                i += 2
                continue
            if two == "--":
                while i < n and text[i] != "\n":
                    i += 1
                continue
            if c == '"':
                holes = i > 0 and text[i - 1] == "!"
                stack.append(["string", holes])
            elif c == "'" and not (i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'?!")):
                end = text.find("'", i + 2)
                check(0 < end <= i + 12, "LEAN_UNSCANNABLE", f"{label}: unreadable character literal")
                i = end + 1
                out.append(" ")
                continue
            elif c == "{":
                stack[-1][1] += 1
            elif c == "}":
                if stack[-1][1] == 0 and len(stack) > 1:
                    stack.pop()
                    i += 1
                    out.append(" ")
                    continue
                stack[-1][1] -= 1
            out.append(c)
            i += 1
            continue
        if c == "\\":
            i += 2
            continue
        if c == '"':
            stack.pop()
            out.append('"')
        elif c == "{" and stack[-1][1]:
            stack.append(["code", 0])
            out.append(" ")
        i += 1
    check(depth == 0 and len(stack) == 1, "LEAN_UNSCANNABLE", f"{label}: unterminated comment or string")
    return "".join(out)


def lean_tokens(code: str) -> List[str]:
    out: List[str] = []
    word = ""
    for c in code + " ":
        if c.isalnum() or c in "_'?!" or (c == "#" and not word):
            word += c
        else:
            if word:
                out.append(word)
            word = ""
    return out


def scan_lean_file(rel: str, text: str) -> None:
    code = lean_code_only(text, rel)
    for word in lean_tokens(code):
        bare = word.rstrip("!?")
        check(bare not in LEAN_FORBIDDEN_WORDS and bare != "#eval", "LEAN_FORBIDDEN_CONSTRUCT", f"{rel}: forbidden token {word}")
    for line in code.splitlines():
        words = line.split()
        if "import" in words[:3]:
            target = words[words.index("import") + 1:]
            top = target[0].split(".")[0] if target else ""
            check(top not in ("Lean", "Std") or rel == LEAN_SIGNATURES_FILE, "LEAN_FORBIDDEN_IMPORT", f"{rel}: imports {top}")


def read_lean_tree(lean_dir: Path) -> Dict[str, bytes]:
    check(lean_dir.is_dir() and not lean_dir.is_symlink(), "LEAN_TREE_TAMPERED", "missing lean directory")
    out: Dict[str, bytes] = {}
    for p in sorted(lean_dir.rglob("*")):
        parts = p.relative_to(lean_dir).parts
        if ".lake" in parts:
            check(parts != (".lake",) or not p.is_symlink(), "LEAN_TREE_TAMPERED", "lean/.lake is a symlink")
            continue
        check(not p.is_symlink(), "LEAN_TREE_TAMPERED", "symlink inside lean/")
        if p.is_file():
            out[p.relative_to(lean_dir).as_posix()] = p.read_bytes()
    return out


def verify_lean_receipt(
    receipt_path: Path,
    require_present: bool = True,
    receipt_override: Optional[Dict[str, Any]] = None,
    tree_override: Optional[Dict[str, bytes]] = None,
    pins_override: Optional[Dict[str, Any]] = None,
) -> Optional[Dict[str, Any]]:
    """None means that Lean is not required and there is no receipt file, or only the exact placeholder object.
    Any other content, such as null, has to pass as a receipt."""
    absent = receipt_override is None and not receipt_path.is_file()
    rec = load_json_strict(receipt_path) if receipt_override is None and not absent else receipt_override
    if absent or exact_typed_eq(rec, {"status": "PLACEHOLDER"}):
        check(not require_present, "LEAN_RECEIPT_MISSING", "no Lean receipt")
        return None
    check_keys(rec, LEAN_RECEIPT_KEYS, "LEAN_RECEIPT_SCHEMA", "lean receipt")
    check(rec["schema"] == "m1.lean_receipt.v1", "LEAN_RECEIPT_SCHEMA", "bad schema")
    pins = current_lean_pins() if pins_override is None else pins_override
    check(all(pins[key] is not None for key in ("author", "files", "axioms", "counts", "stdout")), "LEAN_UNPINNED",
          "the verifier has no pins for this receipt")
    check(rec["lean_toolchain"] == LEAN_TOOLCHAIN, "LEAN_TOOLCHAIN_MISMATCH", f"must be {LEAN_TOOLCHAIN}")
    for key in LEAN_EXIT_KEYS:
        check(is_plain_int(rec[key]) and rec[key] == 0, "LEAN_BUILD_FAIL", f"{key} is not 0")
    for key in LEAN_ZERO_KEYS:
        check(is_plain_int(rec[key]) and rec[key] == 0, "LEAN_FORBIDDEN_CONSTRUCT", f"{key} is not 0")
    check(rec["author_model"] == pins["author"], "LEAN_RECEIPT_TAMPERED", "bad author_model")
    for key in LEAN_COUNT_KEYS:
        check(is_plain_int(rec[key]) and rec[key] == pins["counts"][key], "LEAN_RECEIPT_TAMPERED", f"{key} differs")
    for key in LEAN_DIGEST_KEYS:
        check(rec[key] == pins["stdout"][key], "LEAN_RECEIPT_TAMPERED", f"{key} differs")
    theorems = rec["theorem_axioms"]
    check(isinstance(theorems, dict) and all(isinstance(a, list) and all(isinstance(x, str) for x in a) for a in theorems.values()),
          "LEAN_RECEIPT_SCHEMA", "theorem_axioms must map names to lists of axioms")
    expected = pins["axioms"]
    check(
        set(theorems) == set(expected) and is_plain_int(rec["audited_theorem_count"])
        and is_plain_int(rec["headline_axiom_lists_pinned"])
        and rec["audited_theorem_count"] == len(expected) == rec["headline_axiom_lists_pinned"],
        "LEAN_THEOREM_COUNT", "theorem list differs",
    )
    for name, axioms in theorems.items():
        check(all(a in LEAN_ALLOWED_AXIOMS for a in axioms), "LEAN_AXIOM_VIOLATION", f"{name} uses a forbidden axiom")
        check(axioms == expected[name], "LEAN_RECEIPT_TAMPERED", f"{name} axiom list differs")
    tree_files = read_lean_tree(STUDY_DIR.joinpath("lean")) if tree_override is None else tree_override
    check(sorted(tree_files) == sorted(pins["files"]), "LEAN_TREE_TAMPERED", f"lean file list drift: {sorted(tree_files)}")
    modules = sorted(rel for rel in tree_files if rel.endswith(".lean") and rel != "lakefile.lean")
    check(LEAN_ROOT in modules and all(rel == LEAN_ROOT or rel.startswith("AbelianWalsh/") for rel in modules),
          "LEAN_TREE_TAMPERED", "unexpected module layout")
    check(rec["lean_module_count"] == len(modules), "LEAN_MODULE_COUNT", f"{len(modules)} modules in the tree")
    loc = sum(tree_files[rel].count(b"\n") for rel in modules)
    check(rec["lean_total_loc"] == loc, "LEAN_LINE_COUNT", f"{loc} lines in the tree")
    for rel in modules:
        scan_lean_file(rel, decode_utf8(tree_files[rel], rel))
    for rel, digest in pins["files"].items():
        check(hashlib.sha256(tree_files[rel]).hexdigest() == digest, "LEAN_TREE_TAMPERED", f"lean/{rel} digest mismatch")
    code = lean_code_only(decode_utf8(tree_files.get(LEAN_CHECK_FILE, b""), LEAN_CHECK_FILE), LEAN_CHECK_FILE)
    commands = [line.split() for line in code.splitlines() if line.strip()]
    printed = [words for words in commands if words[0] != "import"]
    wanted = [["#print", "axioms", name] for name in expected]
    check(exact_typed_eq(printed, wanted), "LEAN_CHECK_MISMATCH", "Check.lean does not print the pinned theorems in the pinned order")
    return rec


# =============================================================================
# CLOSED-WORLD AST HYGIENE FOR BOTH SOURCE FILES
# =============================================================================


PROFILES: Dict[bool, Dict[str, Any]] = {
    False: {
        "imports": ("argparse", "ast", "copy", "hashlib", "itertools", "json", "sys"),
        "from_imports": (
            ("collections", "Counter"), ("fractions", "Fraction"), ("pathlib", "Path"), ("typing", "Any"),
            ("typing", "Dict"), ("typing", "List"), ("typing", "Optional"), ("typing", "Sequence"), ("typing", "Tuple"),
        ),
        "local_imports": ("counterfactual_harness",),
        "classes": ("VerificationError",),
        "builtins": set((
            "ArithmeticError AttributeError Exception LookupError OSError RecursionError SystemExit TypeError "
            "UnicodeDecodeError ValueError __file__ __name__ abs all any bool bytes dict enumerate frozenset id int "
            "isinstance len list max min next range set sorted str sum tuple type zip"
        ).split()),
        "attributes": set(ALLOWED_ATTRS_VERIFIER.split()),
    },
    True: {
        "imports": ("itertools", "json", "sys"),
        "from_imports": (("pathlib", "Path"),),
        "local_imports": (),
        "classes": (),
        "builtins": set((
            "RuntimeError __file__ __name__ abs all any dict enumerate frozenset int isinstance len list max "
            "min next print range set sorted str sum tuple zip"
        ).split()),
        "attributes": set(ALLOWED_ATTRS_GENERATOR.split()),
    },
}
MODULE_ATTRS: Dict[str, Tuple[str, ...]] = {
    "argparse": ("ArgumentParser",),
    "ast": (
        "AnnAssign", "Assert", "AsyncFunctionDef", "Attribute", "AugAssign", "BinOp", "Call", "ClassDef", "Compare",
        "Constant", "Delete", "Dict", "DictComp", "Div", "ExceptHandler", "For", "FormattedValue", "FunctionDef",
        "GeneratorExp", "Global", "Import", "ImportFrom", "Is", "IsNot", "Lambda", "ListComp", "Load", "Mod", "Name",
        "NamedExpr", "Nonlocal", "Pow", "Raise", "SetComp", "Starred", "Subscript", "alias", "comprehension",
        "iter_child_nodes", "parse", "unparse", "walk",
    ),
    "copy": ("deepcopy",),
    "hashlib": ("sha256",),
    "itertools": ("combinations", "permutations", "product"),
    "json": ("dumps", "loads"),
    "sys": ("argv", "dont_write_bytecode", "path", "stderr", "stdout"),
}
BUILTIN_NAMES = set((
    "ArithmeticError AssertionError AttributeError BaseException BaseExceptionGroup BlockingIOError BrokenPipeError "
    "BufferError BytesWarning ChildProcessError ConnectionAbortedError ConnectionError ConnectionRefusedError "
    "ConnectionResetError DeprecationWarning EOFError Ellipsis EncodingWarning EnvironmentError Exception "
    "ExceptionGroup False FileExistsError FileNotFoundError FloatingPointError FutureWarning GeneratorExit IOError "
    "ImportError ImportWarning IndentationError IndexError InterruptedError IsADirectoryError KeyError "
    "KeyboardInterrupt LookupError MemoryError ModuleNotFoundError NameError None NotADirectoryError NotImplemented "
    "NotImplementedError OSError OverflowError PendingDeprecationWarning PermissionError ProcessLookupError "
    "PythonFinalizationError RecursionError ReferenceError ResourceWarning RuntimeError RuntimeWarning "
    "StopAsyncIteration StopIteration SyntaxError SyntaxWarning SystemError SystemExit TabError TimeoutError True "
    "TypeError UnboundLocalError UnicodeDecodeError UnicodeEncodeError UnicodeError UnicodeTranslateError "
    "UnicodeWarning UserWarning ValueError Warning ZeroDivisionError _IncompleteInputError __build_class__ __debug__ "
    "__doc__ __import__ __loader__ __name__ __package__ __spec__ __file__ abs aiter all anext any ascii bin bool "
    "breakpoint bytearray bytes callable chr classmethod compile complex copyright credits delattr dict dir divmod "
    "enumerate eval exec exit filter float format frozenset getattr globals hasattr hash help hex id input int "
    "isinstance issubclass iter len license list locals map max memoryview min next object oct open ord pow print "
    "property quit range repr reversed round set setattr slice sorted staticmethod str sum super tuple type vars zip"
).split())
HYGIENE_SIGNATURE = "py_path: Path, source_override: Optional[str]=None, allow_writes: bool=False"
HYGIENE_PROLOGUE = (
    "src = py_path.read_text(encoding='utf-8') if source_override is None else source_override",
    "tree = ast.parse(src, filename=str(py_path))",
    "nodes = list(ast.walk(tree))",
)
LIVE_SCANS = ("verify_ast_hygiene(SELF_PATH, None, False)", "verify_ast_hygiene(GEN_PATH, None, True)")
JSON_HANDLERS = {"parse_float": "_reject_json_float", "parse_constant": "_reject_json_const"}
WRITE_NAMES = ("write_bytes", "write_text", "open", "touch", "unlink", "mkdir", "rmdir", "rename", "chmod", "symlink_to",
               "hardlink_to")


def scope_bindings(stmts: Sequence[Any]) -> set:
    """Names bound directly in one scope: it does not enter functions, classes, lambdas or comprehensions."""
    found: set = set()
    queue = list(stmts)
    for n in queue:
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)):
            found.add(n.name)
            continue
        if isinstance(n, (ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            continue
        if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load):
            found.add(n.id)
        if isinstance(n, ast.alias):
            found.add(n.name.split(".")[0])
        if isinstance(n, ast.ExceptHandler) and n.name is not None:
            found.add(n.name)
        queue.extend(ast.iter_child_nodes(n))
    return found


def parameters(n: Any) -> List[Any]:
    a = n.args
    return a.posonlyargs + a.args + a.kwonlyargs + [x for x in (a.vararg, a.kwarg) if x is not None]


def unresolved_names(n: Any, visible: set, builtins_ok: set, bad: List[int]) -> None:
    """Recursive lexical resolution. A class body's names are not visible to the functions inside it."""
    if isinstance(n, ast.Name):
        if isinstance(n.ctx, ast.Load) and n.id not in visible and n.id not in builtins_ok:
            bad.append(n.lineno)
        return
    if isinstance(n, (ast.FunctionDef, ast.Lambda)):
        inner = visible | {a.arg for a in parameters(n)}
        children = list(ast.iter_child_nodes(n))
        if isinstance(n, ast.FunctionDef):
            body = [stmt for stmt in n.body]
            inner |= scope_bindings(body)
        else:
            body = children[-1:]
        inside = {id(s) for s in body}
        for child in children:
            unresolved_names(child, inner if id(child) in inside else visible, builtins_ok, bad)
        return
    if isinstance(n, ast.ClassDef):
        body = [stmt for stmt in n.body]
        own = scope_bindings(body)
        for child in ast.iter_child_nodes(n):
            seen = visible | own if not isinstance(child, ast.FunctionDef) else visible
            unresolved_names(child, seen, builtins_ok, bad)
        return
    if isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
        inner = visible | scope_bindings([gen.target for gen in n.generators])
        for child in ast.iter_child_nodes(n):
            unresolved_names(child, inner, builtins_ok, bad)
        return
    for child in ast.iter_child_nodes(n):
        unresolved_names(child, visible, builtins_ok, bad)


def verify_ast_hygiene(py_path: Path, source_override: Optional[str] = None, allow_writes: bool = False) -> int:
    src = py_path.read_text(encoding="utf-8") if source_override is None else source_override
    tree = ast.parse(src, filename=str(py_path))
    nodes = list(ast.walk(tree))
    profile = PROFILES[allow_writes]
    parent = {id(kid): n for n in nodes for kid in ast.iter_child_nodes(n)}
    top_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]

    def refuse(bad: Sequence[Any], code: str, what: str) -> None:
        check(not bad, code, f"{what} at {sorted(set(bad))[:8]}")

    refuse([n.lineno for n in nodes if isinstance(n, ast.Assert)], "AST_BARE_ASSERT", "bare assert")
    refuse([n.lineno for n in nodes if isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex")],
           "AST_FLOAT_LITERAL", "float or complex literal")
    ops = [n for n in nodes if isinstance(n, (ast.BinOp, ast.AugAssign))]
    refuse([n.lineno for n in ops if isinstance(n.op, ast.Div)], "AST_TRUE_DIV", "true division")
    refuse([n.lineno for n in ops if isinstance(n.op, ast.Pow)], "AST_POW", "power operator")
    refuse([n.lineno for n in nodes if isinstance(n, ast.Name) and n.id == "pow"], "AST_POW", "pow")
    refuse([n.lineno for n in ops if isinstance(n.op, ast.Mod)], "AST_FORMAT", "modulo or percent formatting")
    refuse([n.lineno for n in nodes if isinstance(n, ast.FormattedValue) and n.format_spec is not None], "AST_FORMAT", "format spec")
    refuse([n.lineno for n in nodes if type(n).__name__ in ("TemplateStr", "Interpolation")], "AST_FORMAT", "template string")

    bad: List[int] = []
    local_ok = {id(al) for d in top_defs if d.name == "load_harness" for n in ast.walk(d) if isinstance(n, ast.Import)
                for al in n.names if al.asname is None and al.name in profile["local_imports"]}
    for n in nodes:
        if isinstance(n, ast.Import):
            bad += [n.lineno for al in n.names
                    if id(al) not in local_ok and (al.asname is not None or al.name not in profile["imports"])]
        elif isinstance(n, ast.ImportFrom):
            bad += [n.lineno for al in n.names
                    if n.level != 0 or al.asname is not None or (n.module, al.name) not in profile["from_imports"]]
    refuse(bad, "AST_IMPORT", "import outside the allow list")

    attrs = [n for n in nodes if isinstance(n, ast.Attribute)]
    if not allow_writes:
        refuse([n.lineno for n in attrs if n.attr in WRITE_NAMES] + [n.lineno for n in nodes if isinstance(n, ast.Name) and n.id == "open"],
               "AST_WRITE", "file write")
    refuse([n.lineno for n in attrs if n.attr not in profile["attributes"]], "AST_ATTRIBUTE", "attribute outside the finite set")
    base_ok = {id(n.value) for n in attrs if isinstance(n.value, ast.Name)
               and (isinstance(n.ctx, ast.Load) or n.attr == "dont_write_bytecode")
               and n.value.id in MODULE_ATTRS and n.attr in MODULE_ATTRS[n.value.id]}
    modules = set(profile["imports"])
    refuse([n.lineno for n in nodes if isinstance(n, ast.Name) and n.id in modules and id(n) not in base_ok],
           "AST_MODULE_ALIAS", "module used other than for a permitted attribute")
    refuse([n.lineno for n in attrs if isinstance(n.value, ast.Name) and n.value.id in modules
            and n.attr not in MODULE_ATTRS[n.value.id]], "AST_ATTRIBUTE", "module attribute outside the finite set")
    calls = [n for n in nodes if isinstance(n, ast.Call)]
    refuse([n.lineno for n in calls if any(kw.arg is None for kw in n.keywords)], "AST_KWARGS", "** in a call")
    refuse([n.lineno for n in nodes if isinstance(n, ast.Dict) and any(key is None for key in n.keys)], "AST_KWARGS", "** in a dict")
    refuse([n.lineno for n in nodes if isinstance(n, ast.Starred)], "AST_STARARGS", "star expression")
    refuse([n.lineno for n in nodes if isinstance(n, (ast.FunctionDef, ast.Lambda))
            and (n.args.vararg is not None or n.args.kwarg is not None)], "AST_STARARGS", "star parameter")

    classes = [n for n in nodes if isinstance(n, ast.ClassDef)]
    top = {id(n) for n in tree.body if isinstance(n, ast.ClassDef)}
    refuse([n.lineno for n in classes
            if id(n) not in top or n.name not in profile["classes"] or n.keywords or n.decorator_list
            or [ast.unparse(b) for b in n.bases] != ["Exception"]], "AST_CLASS", "class outside the lock")
    refuse([0] if len(classes) > len(profile["classes"]) else [], "AST_CLASS", "class defined twice")
    refuse([n.lineno for n in nodes if isinstance(n, ast.FunctionDef) and n.decorator_list], "AST_CONSTRUCT", "decorator")
    refuse([n.lineno for n in nodes if isinstance(n, (ast.AsyncFunctionDef, ast.Global, ast.Nonlocal, ast.NamedExpr, ast.Delete))
            or type(n).__name__ in ("Match", "TypeAlias", "Await", "Yield", "YieldFrom", "With", "AsyncWith")],
           "AST_CONSTRUCT", "construct not in use")

    module_names = scope_bindings([stmt for stmt in tree.body])
    bound = {n.id for n in nodes if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load)}
    bound |= {n.name for n in nodes if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    bound |= {n.arg for n in nodes if type(n).__name__ == "arg"}
    bound |= {n.name for n in nodes if isinstance(n, ast.ExceptHandler) and n.name is not None}
    bound |= {al.name for n in nodes if isinstance(n, (ast.Import, ast.ImportFrom)) for al in n.names}
    refuse(sorted(bound & BUILTIN_NAMES), "AST_NAME_SHADOW", "a builtin name is bound")
    refuse([n.lineno for n in nodes if isinstance(n, ast.ExceptHandler) and n.name is not None and n.name in module_names],
           "AST_NAME_SHADOW", "exception name shadows a module name")
    bad = []
    for stmt in tree.body:
        unresolved_names(stmt, module_names, profile["builtins"], bad)
    refuse(bad, "AST_NAME", "name with no binding in scope and not an allowed builtin")

    bad = []
    for n in nodes:
        if isinstance(n, ast.Name) and n.id == "type":
            call = parent.get(id(n))
            user = parent.get(id(call))
            ok = isinstance(call, ast.Call) and call.func is n and len(call.args) == 1 and not call.keywords
            ok = ok and (
                (isinstance(user, ast.Compare) and all(isinstance(op, (ast.Is, ast.IsNot)) for op in user.ops))
                or (isinstance(user, ast.Attribute) and user.attr == "__name__")
            )
            if not ok:
                bad.append(n.lineno)
    refuse(bad, "AST_TYPE_USE", "type() outside an identity test or __name__")

    owners = [d for d in top_defs if d.name == "verify_ast_hygiene"]
    pinned: set = set()
    bad = [d.lineno for d in owners[1:]]
    for d in owners[:1]:
        if ast.unparse(d.args) == HYGIENE_SIGNATURE and tuple(ast.unparse(s) for s in d.body[:3]) == HYGIENE_PROLOGUE:
            pinned = {id(x) for s in d.body[:3] for x in ast.walk(s)}
        else:
            bad.append(d.lineno)
    inside = {id(x) for d in owners for x in ast.walk(d)}
    bad += [n.lineno for n in attrs if n.attr == "parse" and (id(n) not in pinned or allow_writes)]
    iterated = {id(n.iter) for n in nodes if isinstance(n, (ast.For, ast.comprehension))}
    body_of_tree = {id(n.value) for n in attrs if n.attr == "body" and id(n) in iterated}
    walked = {id(c.args[0]) for c in calls if ast.unparse(c.func) == "ast.walk" and len(c.args) == 1}
    for n in nodes:
        if owners and isinstance(n, ast.Name) and n.id in ("tree", "src") and id(n) not in pinned:
            if n.id == "src" and id(n) not in inside:
                continue
            if n.id == "src" or id(n) not in body_of_tree | walked:
                bad.append(n.lineno)
    counted = {id(c.args[0]) for c in calls if isinstance(c.func, ast.Name) and c.func.id == "len" and c.args}
    bad += [n.lineno for n in nodes if isinstance(n, ast.Name) and n.id == "nodes" and id(n) in inside and id(n) not in pinned
            and id(n) not in iterated | counted]
    subscripted = {id(n.value) for n in nodes if isinstance(n, ast.Subscript) and isinstance(n.ctx, ast.Load)}
    measured = {id(c.args[0]) for c in calls if isinstance(c.func, ast.Name) and c.func.id == "len" and c.args}
    bad += [n.lineno for n in attrs if n.attr == "body"
            and (not isinstance(n.ctx, ast.Load) or id(n) not in iterated | subscripted | measured)]
    refuse(bad, "AST_TREE_LOCK", "source text or syntax tree used outside the locked forms")

    value_ok = {id(c.args[0]) for c in calls if isinstance(c.func, ast.Name) and c.func.id in ("id", "isinstance") and c.args}
    value_ok |= {id(n.value) for n in attrs if n.attr in ("id", "func", "args", "attr")}
    named = {id(n.value) for n in attrs if n.attr == "__name__"}
    value_ok |= {id(c.args[0]) for c in calls if isinstance(c.func, ast.Name) and c.func.id == "type" and id(c) in named and c.args}
    refuse([n.lineno for n in attrs if owners and n.attr == "value" and id(n) not in value_ok], "AST_TREE_LOCK",
           "constant value read out of the tree")

    used: set = set()
    bad = []
    guarded: set = set()
    for c in calls:
        if isinstance(c.func, ast.Attribute) and c.func.attr == "loads":
            hooks = {kw.arg: kw for kw in c.keywords}
            if len(c.args) == 1 and set(JSON_HANDLERS) <= set(hooks) and all(
                    isinstance(hooks[h].value, ast.Name) and hooks[h].value.id == want for h, want in JSON_HANDLERS.items()):
                guarded.add(id(c.func))
                used |= {id(hooks[h].value) for h in JSON_HANDLERS}
    bad += [n.lineno for n in attrs if n.attr == "loads" and id(n) not in guarded]
    for name in JSON_HANDLERS.values():
        mentions = [n for n in nodes if (isinstance(n, ast.Name) and n.id == name)
                    or (isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name == name)
                    or (type(n).__name__ == "arg" and n.arg == name)]
        if not mentions:
            continue
        defs = [d for d in top_defs if d.name == name]
        ok = len(defs) == 1 and [n for n in mentions if id(n) not in used] == defs and len(defs[0].body) == 1
        if ok:
            last = defs[0].body[0]
            ok = (
                [a.arg for a in parameters(defs[0])] == ["tok"] and isinstance(last, ast.Raise) and isinstance(last.exc, ast.Call)
                and isinstance(last.exc.func, ast.Name) and last.exc.func.id == "VerificationError"
            )
        if not ok:
            bad.append(mentions[0].lineno)
    refuse(bad, "AST_JSON", "json reader without the two locked handlers")
    refuse([c.lineno for c in calls if isinstance(c.func, ast.Attribute) and c.func.attr == "parse_strict_json"
            and not any(ast.unparse(kw) == "exact=True" for kw in c.keywords)], "AST_JSON", "harness parser without exact=True")

    suite = {id(x) for d in top_defs if d.name == "run_fault_suite" and not allow_writes for x in ast.walk(d)}
    named_scans = [n for n in nodes if isinstance(n, ast.Name) and n.id == "verify_ast_hygiene" and id(n) not in suite]
    scans = [c for c in calls if isinstance(c.func, ast.Name) and c.func.id == "verify_ast_hygiene" and id(c) not in suite]
    runner = {id(x) for d in top_defs if d.name == "run_verification" for x in ast.walk(d)}
    bad = [c.lineno for c in scans if ast.unparse(c) not in LIVE_SCANS or id(c) not in runner]
    bad += [n.lineno for n in named_scans if id(n) not in {id(c.func) for c in scans}]
    if not allow_writes and source_override is None and sorted(ast.unparse(c) for c in scans) != sorted(LIVE_SCANS):
        bad.append(0)
    refuse(bad, "AST_SCANNER_CALL", "scanner called other than by the two locked calls")

    if source_override is None:
        unused = profile["attributes"] - {n.attr for n in attrs}
        check(not unused, "AST_ATTRIBUTE_SET", f"listed attributes not in use: {sorted(unused)}")
        check(len(classes) == len(profile["classes"]), "AST_CLASS", "class set differs")
    return len(nodes)


# =============================================================================
# THE BUNDLE ON DISK: closed file set, SHA256SUMS, and what the generator may not write
# =============================================================================


MANIFEST_NAME = "SHA256SUMS"
VERDICT_NAME = "data/m1_verdict.json"
WITNESS_NAMES = ("data/m1_excluded_minors.json", "data/m1_abelian_2groups.json", "data/m1_steiner_hubs.json")
RECORD_NAMES = ("data/m1_ant_router_log.json", "data/m1_tandem_provenance.json", "data/m1_lean_receipt.json")
TOP_NAMES = (".gitignore", "README.md", "THEOREM_AND_PROOFS.md", "r4.sh")
SOURCE_NAMES = ("src/generate_m1_witnesses.py", "src/verify_m1_abelian_walsh.py")
PATH_CHARACTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-/"
GRADING_WORDS = ("verdict", "score", "real_score", "decoy_score", "base_score", "perturbed_scores", "control_score",
                 "frame_parity", "m1_verdict")


def expected_files() -> List[str]:
    """Every file of the bundle except SHA256SUMS, in the byte order of the paths."""
    lean = [] if LEAN_FILE_DIGESTS is None else ["lean/" + rel for rel in LEAN_FILE_DIGESTS]
    vendor = ["vendor/" + rel for rel in EXPECTED_VENDOR_DIGESTS]
    return sorted(list(TOP_NAMES + SOURCE_NAMES + WITNESS_NAMES + RECORD_NAMES) + [VERDICT_NAME] + lean + vendor)


def parent_folders(names: Sequence[str]) -> List[str]:
    out: set = set()
    for name in names:
        parts = name.split("/")
        out |= {"/".join(parts[:i]) for i in range(1, len(parts))}
    return sorted(out)


def bundle_nodes(root: Path) -> Dict[str, str]:
    """Kind of everything below the root. Nothing is opened, so a FIFO cannot block the scan."""
    lake = root.joinpath("lean", ".lake")
    check(not lake.is_symlink() and not lake.exists(), "BUNDLE_BUILD_DIR", "remove lean/.lake first")
    out: Dict[str, str] = {}
    for p in root.rglob("*"):
        kind = "link" if p.is_symlink() else "folder" if p.is_dir() else "file" if p.is_file() else "special"
        out[p.relative_to(root).as_posix()] = kind
    return out


def validate_nodes(nodes: Dict[str, str], unread: Sequence[str]) -> List[str]:
    """Exactly the expected files and folders. unread lists files that this run does not use and that may be absent."""
    for name, kind in sorted(nodes.items()):
        check(kind != "link", "BUNDLE_SYMLINK", f"symlink: {name}")
        check(kind != "special", "BUNDLE_SPECIAL_FILE", f"neither a regular file nor a directory: {name}")
    files = sorted(name for name, kind in nodes.items() if kind == "file")
    wanted = expected_files() + [MANIFEST_NAME]
    missing = [name for name in wanted if name not in files and name not in unread]
    check(not missing, "INPUT_MISSING", f"missing from the bundle: {missing[:4]}")
    extra = [name for name in files if name not in wanted]
    check(not extra, "BUNDLE_FILE_SET", f"unexpected file: {extra[:4]}")
    folders = sorted(name for name, kind in nodes.items() if kind == "folder")
    check(folders == parent_folders(wanted), "BUNDLE_FOLDER_SET", f"unexpected folders: {folders}")
    return [name for name in files if name not in unread]


def validate_filled(name: str, raw: bytes) -> None:
    check(len(raw.strip()) > 0 or name.startswith("vendor/"), "INPUT_MISSING", f"empty input file: {name}")


def validate_manifest(raw: bytes, digests: Dict[str, str]) -> int:
    """SHA256SUMS holds one line per file, in byte order of the paths, with the digest of the bytes on disk."""
    validate_filled(MANIFEST_NAME, raw)
    text = decode_utf8(raw, MANIFEST_NAME)
    check(text.endswith("\n"), "MANIFEST_FORMAT", "SHA256SUMS has no final newline")
    listed: List[Tuple[str, str]] = []
    for line in text[:-1].split("\n"):
        digest, gap, name = line[:64], line[64:66], line[66:]
        check(len(digest) == 64 and all(c in "0123456789abcdef" for c in digest) and gap == "  "
              and all(c in PATH_CHARACTERS for c in name) and not {"", ".", ".."} & set(name.split("/")),
              "MANIFEST_FORMAT", f"malformed line in SHA256SUMS: {line[:120]}")
        listed.append((name, digest))
    names = [name for name, _ in listed]
    check(all(a < b for a, b in zip(names, names[1:])), "MANIFEST_ORDER", "paths are not strictly increasing")
    check(names == sorted(digests), "MANIFEST_FILE_SET", "SHA256SUMS and the disk list different files")
    for name, digest in listed:
        check(digest == digests[name], "MANIFEST_DIGEST", f"digest mismatch on {name}")
    return len(listed)


def verify_bundle(emit: bool) -> int:
    """Closed-world check of the directory. With emit set, the old verdict and SHA256SUMS are not looked at."""
    unread = (MANIFEST_NAME, VERDICT_NAME) if emit else ()
    blobs = {name: STUDY_DIR.joinpath(name).read_bytes() for name in validate_nodes(bundle_nodes(STUDY_DIR), unread)}
    for name, raw in blobs.items():
        validate_filled(name, raw)
    if emit:
        return len(blobs)
    manifest = blobs.pop(MANIFEST_NAME)
    return validate_manifest(manifest, {name: hashlib.sha256(raw).hexdigest() for name, raw in blobs.items()})


def check_generator_scope(text: str) -> int:
    """The generator writes raw witnesses. It may not name the verdict or any field that is graded."""
    for word in GRADING_WORDS:
        check(word not in text, "GEN_WRITES_SCORES", f"the generator source contains {word}")
    return len(GRADING_WORDS)


# =============================================================================
# MASTER PIPELINE
# =============================================================================


def run_verification(require_lean: bool, emit: bool = False) -> Dict[str, Any]:
    listed = verify_bundle(emit)
    verify_ast_hygiene(SELF_PATH, None, False)
    verify_ast_hygiene(GEN_PATH, None, True)
    check_generator_scope(decode_utf8(GEN_PATH.read_bytes(), GEN_PATH.name))
    check(hashlib.sha256(GEN_PATH.read_bytes()).hexdigest() == EXPECTED_GEN_SHA256, "GEN_TAMPERED", "generator digest mismatch")

    ant = verify_ant_router_log(DATA_DIR.joinpath("m1_ant_router_log.json"))
    tandem = verify_tandem_provenance(DATA_DIR.joinpath("m1_tandem_provenance.json"))
    record = verify_lean_receipt(DATA_DIR.joinpath("m1_lean_receipt.json"), require_present=require_lean)
    lean_state = "absent" if record is None else "receipt and tree verified"
    t1, state = verify_theorem1(load_json_strict(DATA_DIR.joinpath("m1_excluded_minors.json")))
    t2, t4, _ = verify_theorems2and4(load_json_strict(DATA_DIR.joinpath("m1_abelian_2groups.json")))
    t3 = verify_theorem3(load_json_strict(DATA_DIR.joinpath("m1_steiner_hubs.json")))

    pairs = matched_pairs(state["orbits"], state["safety"])
    evaluate = fresh_evaluator(state["known"])
    real, decoy, decoy_frames = verify_decoys(pairs, evaluate)
    perturbed = equivariance_scores(pairs, evaluate)
    controls = positive_controls(t1, t2, t3, t4)
    frames = frame_ids(t1, t3, t4, decoy_frames, perturbed, controls)
    payload = verdict_payload(t1, t2, t3, t4, real, decoy, perturbed, controls, frames)
    if emit:
        grade_payload(payload, None)
        return payload
    grade = grade_payload(payload, decode_utf8(DATA_DIR.joinpath("m1_verdict.json").read_bytes(), "m1_verdict.json"))
    identity = identity_grades(payload, identity_scores(pairs, evaluate))

    verify_document(STUDY_DIR.joinpath("README.md"), "README", README_REQUIRED, README_SHA256)
    verify_document(STUDY_DIR.joinpath("THEOREM_AND_PROOFS.md"), "THEOREM_DOC", THEOREM_REQUIRED, THEOREM_DOC_SHA256)
    doc_state = "digests and phrases verified"

    return {
        "schema": "m1.verification_summary.v1",
        "status": "PASS",
        "scope": {
            "theorem1": "all row sets for k <= 5 and types O_3..O_6; k >= 6 is not recomputed here",
            "theorem2": "every abelian 2-group of order at most 16",
            "theorem3": "the K7 and K9 hubs",
            "theorem4": "cyclic and abelian 2-groups of order at most 16",
        },
        "theorem1": t1,
        "theorem2": t2,
        "theorem3": t3,
        "theorem4": t4,
        "matched_safe_vs_decoy_pairs": len(pairs),
        "bundle_files_matched": listed,
        "equivariance": {k: f"{v.numerator}/{v.denominator}" for k, v in perturbed.items()},
        "identity_substitution": identity,
        "counterfactual_harness": {
            "final_score": grade["final_score"], "frames": len(frames), "vendored_files_verified": len(EXPECTED_VENDOR_DIGESTS),
        },
        "provenance": {"ant_router_task_sha256": ant, "tandem_problem_sha256": tandem},
        "lean": lean_state,
        "documents": doc_state,
    }


def frame_ids(t1: Dict[str, Any], t3: Sequence[Dict[str, Any]], t4: Dict[str, Any], decoy_frames: Sequence[str],
              perturbed: Dict[str, Fraction], controls: Sequence[bool]) -> List[str]:
    """One identifier per checked object. The harness compares the count with the pinned number."""
    out = [f"t1/k{row['k']}/orbit{i}" for row in t1["orbit_rows"] for i in range(row["orbits"])]
    out += [f"t1/type{i}" for i in range(len(t1["O_k_determinants"]) + len(t1["sporadic_determinants"]))]
    out += list(decoy_frames)
    out += [f"t2/group/{part}" for part in ALL_GROUPS]
    out += [f"t2/pointed/{m}" for m in (2, 3, 4)]
    out += [f"t3/{h['name']}/{key}" for h in t3 for key in sorted(h) if key != "name"]
    out += [f"t4/rep{i}" for i in range(t4["excluded_orbit_representatives"])]
    out += [f"equiv/{key}" for key in perturbed]
    out += [f"control/{i}" for i in range(len(controls))]
    check(len(set(out)) == len(out), "DUPLICATE_FRAME_ID", "duplicate frame id")
    return out


# =============================================================================
# FAULT SUITE: every fault goes through a production validator, next to a clean twin on the same entry point
# =============================================================================


def put(obj: Any, key: Any, value: Any) -> Any:
    out = copy.deepcopy(obj)
    out[key] = value
    return out


def without_last(items: Sequence[Any]) -> List[Any]:
    return list(items)[:-1]


def run_fault_suite(require_lean: bool) -> Dict[str, Any]:
    # The bundle has to pass every check of the default run first: file set, both source scans, verdict, receipt, documents.
    run_verification(require_lean)
    ex_doc = load_json_strict(DATA_DIR.joinpath("m1_excluded_minors.json"))
    ab_doc = load_json_strict(DATA_DIR.joinpath("m1_abelian_2groups.json"))
    hub_doc = load_json_strict(DATA_DIR.joinpath("m1_steiner_hubs.json"))
    ant_doc = load_json_strict(DATA_DIR.joinpath("m1_ant_router_log.json"))
    tan_doc = load_json_strict(DATA_DIR.joinpath("m1_tandem_provenance.json"))
    t1, state = verify_theorem1(ex_doc)
    t2, t4, groups_state = verify_theorems2and4(ab_doc)
    t3 = verify_theorem3(hub_doc)
    known, orbits, safety = state["known"], state["orbits"], state["safety"]
    set_memo = groups_state["set_memo"]
    pairs = matched_pairs(orbits, safety)
    evaluate = fresh_evaluator(known)
    real, decoy, decoy_frames = verify_decoys(pairs, evaluate)
    perturbed = equivariance_scores(pairs, evaluate)
    controls = positive_controls(t1, t2, t3, t4)
    frames = frame_ids(t1, t3, t4, decoy_frames, perturbed, controls)

    faults: List[Tuple[str, str, Any, Any]] = []

    def add(fid: str, code: str, bad: Any, clean: Any) -> None:
        faults.append((fid, code, bad, clean))

    def pair(fid: str, code: str, entry: Any, bad_value: Any, good_value: Any) -> None:
        add(fid, code, lambda: entry(bad_value), lambda: entry(good_value))

    # A. Strict input
    pair("json_dup_key", "DUPLICATE_JSON_KEY", parse_json_no_dupes, '{"a": 1, "a": 2}', '{"a": 1, "b": 2}')
    pair("json_float", "JSON_FLOAT_FORBIDDEN", parse_json_no_dupes, '{"x": 1' + '.5}', '{"x": 15}')
    pair("json_nan", "JSON_CONST_FORBIDDEN", parse_json_no_dupes, '{"x": NaN}', '{"x": null}')
    pair("json_infinity", "JSON_CONST_FORBIDDEN", parse_json_no_dupes, '{"x": -Infinity}', '{"x": -1}')
    pair("json_leading_zero", "JSON_SYNTAX_INVALID", parse_json_no_dupes, '{"x": 01}', '{"x": 1}')
    pair("json_truncated", "JSON_SYNTAX_INVALID", parse_json_no_dupes, '{"x": [1,', '{"x": [1]}')
    add("bytes_not_utf8", "UTF8_INVALID", lambda: decode_utf8(b"\xff\xfe{}", "probe"), lambda: decode_utf8(b"{}", "probe"))
    add("input_missing", "INPUT_MISSING", lambda: load_json_strict(DATA_DIR.joinpath("absent.json")),
        lambda: load_json_strict(DATA_DIR.joinpath("m1_verdict.json")))

    # B. Theorem 1
    wedge = mask_of([0, 1, 2, 3, 4, 8, 12])
    rows, signs = family_certificate(4, wedge)

    def cert_entry(cert: Any) -> None:
        validate_certificate(4, wedge, cert)

    good_cert = (rows, signs)
    pair("t1_cert_column_sign", "CERT_ROWSPACE", cert_entry, (rows, [-signs[0]] + signs[1:]), good_cert)
    pair("t1_cert_entry_two", "CERT_SHAPE", cert_entry, ([[2] + rows[0][1:]] + rows[1:], signs), good_cert)
    pair("t1_cert_missing_row", "CERT_RANK", cert_entry, (rows[1:], signs), good_cert)
    pair("t1_cert_repeated_row", "CERT_RANK", cert_entry, ([rows[1]] + rows[1:], signs), good_cert)
    pair("t1_cert_other_set", "CERT_ROWSPACE", lambda S: validate_certificate(4, S, good_cert),
         mask_of([0, 1, 2, 3, 4, 8, 13]), wedge)
    pair("t1_cert_not_unimodular_dual", "CERT_NOT_UNIMODULAR", lambda m: tu_dual(m, 3), [[1, 1, 0], [-1, 1, 0]], [[1, 1, 0], [0, 1, 1]])

    six = known[4][2]

    def wit_entry(w: Any) -> None:
        validate_obstruction(4, known[4][1], w)

    free = next(x for x, v in enumerate(six["circuit"]) if v)
    negated = list(six["circuit"])
    negated[free] = -negated[free]
    pair("t1_det_tamper", "T1_WITNESS_DET", wit_entry, put(six, "det_a", six["det_a"] + 1), six)
    pair("t1_same_basis_twice", "T1_WITNESS_EQUAL", wit_entry, put(put(six, "cols_b", six["cols_a"]), "det_b", six["det_a"]), six)
    pair("t1_repeated_column", "T1_WITNESS_COLUMNS", wit_entry,
         put(six, "cols_a", [six["cols_a"][0]] + six["cols_a"][:-1]), six)
    pair("t1_circuit_negated_entry", "T1_WITNESS_ROWSPACE", wit_entry, put(six, "circuit", negated), six)
    pair("t1_circuit_not_primitive", "T1_WITNESS_PRIMITIVE", wit_entry, put(six, "circuit", [2 * v for v in six["circuit"]]), six)
    pair("t1_circuit_not_minimal", "T1_WITNESS_SUPPORT", wit_entry,
         put(six, "circuit", [1 - 2 * parity(1 & x) for x in range(16)]), six)
    pair("t1_witness_on_safe_set", "T1_WITNESS_DET", lambda S: validate_obstruction(4, S, six), mask_of([0, 1, 2, 3, 4, 8]),
         known[4][1])

    ok4 = ex_doc["ok_types"][1]
    pair("t1_type_points", "T1_TYPE_MISMATCH", lambda e: check_ok_type(e, 4), put(ok4, "points", ok4["points"][1:] + [9]), ok4)
    pair("t1_type_schema", "T1_SCHEMA", lambda e: check_ok_type(e, 4), put(ok4, "extra", 1), ok4)
    spor = ex_doc["sporadic_types"][0]
    pair("t1_sporadic_name", "T1_TYPE_MISMATCH", lambda e: check_sporadic_type(e, "six_point", 4, SPORADIC_TYPES[0][2]),
         put(spor, "name", "eight_point"), spor)
    add("t1_no_type_no_minor", "T1_UNDECIDED", lambda: decide_unimodular(4, known[4][1], [], {}),
        lambda: decide_unimodular(4, known[4][1], known, {}))
    unsafe4 = [S for S, safe in zip(orbits[4]["reps"], safety[4]) if not safe]
    types4 = [S for kk, S, _ in known if kk == 4]
    not_minimal = next(S for S in unsafe4 if any(not decide_unimodular(3, m, known, {})[0] for m in proper_minors(4, S)))
    pair("t1_type_not_minimal", "T1_NOT_MINIMAL", lambda S: check_type_minimal(4, S, known, {}), not_minimal, types4[0])
    pair("t1_type_is_safe", "T1_NOT_MINIMAL", lambda S: check_type_minimal(4, S, known, {}), wedge, types4[1])
    small = {k: orbits[k] for k in (1, 2, 3, 4)}
    all_types = [(kk, S) for kk, S, _ in known if kk <= 4]
    pair("t1_obstruction_type_dropped", "T1_OBSTRUCTION_THEOREM", lambda types: check_obstruction_theorem(small, types, safety),
         [t for t in all_types if t != (4, known[4][1])], all_types)
    flipped = dict(safety)
    flipped[3] = [not safety[3][0]] + safety[3][1:]
    pair("t1_live_safety_flipped", "T1_OBSTRUCTION_THEOREM", lambda s: check_obstruction_theorem(small, all_types, s), flipped, safety)
    live3, regular3 = check_ideals(3, ex_doc["ideals"][2])
    pair("t1_ideal_count", "T1_IDEAL_COUNT", lambda row: check_ideals(3, row), put(live3, "regular_half", 22), live3)
    pair("t1_bijection_missing_matroid", "T1_BIJECTION", lambda reg: check_walsh_bijection(3, orbits[3], safety[3], reg),
         set(sorted(regular3)[1:]), regular3)
    row3 = ex_doc["orbits"][2]
    pair("t1_orbit_row_stored", "T1_ORBIT_COUNT", lambda r: check_orbit_row(r, 3, orbits[3]["sizes"], safety[3]),
         put(row3, "safe_sets", 201), row3)
    pair("t1_orbit_row_live", "T1_ORBIT_COUNT", lambda s: check_orbit_row(row3, 3, orbits[3]["sizes"], s), flipped[3], safety[3])
    reps = ex_doc["k5_orbit_reps"]
    pair("t1_k5_rep_safety", "T1_ORBIT_REPS", lambda r: check_k5_reps(r, orbits[5], safety[5]),
         [[reps[0][0], reps[0][1], 1 - reps[0][2]]] + reps[1:], reps)
    pair("t1_k5_rep_repeated", "T1_ORBIT_REPS", lambda r: check_k5_reps(r, orbits[5], safety[5]), [reps[1]] + reps[1:], reps)

    # C. Theorems 2 and 4
    fam_memo = groups_state["fam_memo"]
    family3 = family_spaces(group_table("111"), fam_memo)
    outside = next(rep for rep, _ in invariant_orbits(group_table("111"), "111", 0, 8) if not binary_regular(rep, 8))

    def group_entry(override: Any) -> None:
        verify_group_theorem2("111", fam_memo, set_memo, None, override)

    pair("t2_family_lacks_space", "T2_FAMILY_MISMATCH", group_entry, set(sorted(family3)[1:]), family3)
    pair("t2_family_extra_space", "T2_FAMILY_MISMATCH", group_entry, family3 | {outside}, family3)
    pair("t2_group_count", "T2_COUNT_MISMATCH", lambda c: verify_group_theorem2("21", fam_memo, set_memo, c),
         {"invariant": 23, "regular": 20}, {"invariant": 23, "regular": 19})
    pair("t2_total", "T2_COUNT_MISMATCH", lambda v: check_total_regular(v, t2["total_regular"]), 1672, 1671)
    pointed3 = put(ab_doc["pointed"][1], "m", 3)
    pointed3.pop("m")
    pair("t2_pointed_count", "T2_COUNT_MISMATCH", lambda c: verify_pointed(3, c), put(pointed3, "essential_regular", 35), pointed3)
    pair("t2_lemma2_no_pairs", "T2_LEMMA2_COUNTEREXAMPLE", lambda lim: verify_pointed(3, None, lim), 1, None)
    row8 = ab_doc["cyclic"][2]

    def cyclic_entry(r: Any) -> None:
        check_cyclic_row(r, 8, 44, 144, 10)

    pair("t4_cyclic_row", "T4_CYCLIC_MISMATCH", cyclic_entry, put(row8, "excluded", 145), row8)
    pair("t4_cyclic_live", "T4_CYCLIC_MISMATCH", lambda n: check_cyclic_row(row8, 8, 44, n, 10), 143, 144)
    live_orbits = {}
    for part in ALL_GROUPS:
        excluded = excluded_sets(part, set_memo)[1]
        live_orbits[part] = (excluded, affine_group_orbits(part, excluded))
    stored_reps = ab_doc["excluded_orbit_reps"]

    def reps_entry(r: Any) -> None:
        check_excluded_reps(r, live_orbits)

    pair("t4_rep_missing", "T4_REPS_MISMATCH", reps_entry, without_last(stored_reps), stored_reps)
    pair("t4_rep_repeated", "T4_REPS_MISMATCH", reps_entry, [stored_reps[1]] + stored_reps[1:], stored_reps)
    pair("t4_rep_orbit_size", "T4_REPS_MISMATCH", reps_entry,
         [[stored_reps[0][0], stored_reps[0][1], stored_reps[0][2] + 1]] + stored_reps[1:], stored_reps)
    pair("t4_u24_wrong_set", "T4_U24", lambda p: check_u24(p, set_memo), [0, 2], [0, 1])
    pair("t4_transversal_missing", "T4_TRANSVERSAL_SET", lambda m: verify_transversals(3, m, set_memo),
         without_last(transversal_masks(3)), transversal_masks(3))
    pair("t4_transversal_in_family", "T4_TRANSVERSAL_NOT_EXCLUDED", lambda m: verify_transversals(3, m, set_memo),
         [mask_of([0, 2, 4, 6])] + transversal_masks(3)[1:], transversal_masks(3))

    # D. Theorem 3
    hub = hub_doc["hubs"][0]

    def hub_entry(h: Any) -> None:
        check_hub(h, "K7_fano", 7, FANO_LINES, 42, 20, 168)

    columns = hub["columns"]

    def recolumn(cols: List[List[int]], index: int, position: int, value: int) -> List[List[int]]:
        out = copy.deepcopy(cols)
        out[index][position] = value
        return out

    pair("t3_stored_matrix", "T3_DATA_MISMATCH", hub_entry, put(hub, "columns", recolumn(columns, 1, 0, -1)), hub)
    pair("t3_stored_header", "T3_DATA_MISMATCH", hub_entry, put(hub, "name", "K9_affine"), hub)
    pair("t3_schema", "T3_SCHEMA", hub_entry, put(hub, "extra", 0), hub)
    pair("t3_orbit_size", "T3_ORBIT_NOT_SINGLE", hub_entry, put(hub, "orbit_size", 21), hub)
    stored = hub["three_connectivity"]
    pair("t3_stored_separations", "T3_CERTIFICATE_FIELD", hub_entry,
         put(hub, "three_connectivity", put(stored, "separations", 100)), hub)
    pair("t3_stored_separations_bool", "T3_CERTIFICATE_FIELD", hub_entry,
         put(hub, "three_connectivity", put(stored, "separations", False)), hub)
    pair("t3_stored_connectivity_method", "T3_CERTIFICATE_FIELD", hub_entry,
         put(hub, "three_connectivity", put(stored, "method", "sampled")), hub)
    pair("t3_stored_regularity_method", "T3_CERTIFICATE_FIELD", hub_entry, put(hub, "regularity_certificate", "assumed"), hub)
    pair("t3_automorphism_list", "T3_NOT_AUTOMORPHISM", hub_entry,
         put(hub, "point_automorphisms", hub["point_automorphisms"][1:]), hub)
    clique = hub["clique_minor"]
    pair("t3_clique_minor", "T3_MINOR_INVALID", hub_entry,
         put(hub, "clique_minor", put(clique, "keep", clique["keep"][1:] + [clique["contract"][0]])), hub)
    k33 = hub["mstar_k33_minor"]
    pair("t3_k33_minor", "T3_MINOR_INVALID", hub_entry, put(hub, "mstar_k33_minor", put(k33, "contract", k33["contract"][:-4])), hub)

    pair("t3_k33_minor_other_choice", "T3_MINOR_LIST", hub_entry,
         put(hub, "mstar_k33_minor", put(k33, "contract", k33["contract"][:-1] + [k33["contract"][-1] + 1])), hub)

    def tu_entry(cols: Any) -> None:
        certify_hub_unimodular(7, FANO_LINES, cols, 20)

    pair("t3_private_leak", "T3_PRIVATE_LEAK", tu_entry, recolumn(columns, 0, 9, 1), columns)
    pair("t3_graph_part_not_edge", "T3_GRAPH_PART", tu_entry, recolumn(columns, 1, 5, 1), columns)
    pair("t3_pivot_not_unit", "T3_PIVOT_NOT_UNIT", tu_entry,
         recolumn(recolumn(recolumn(recolumn(columns, 0, 8, 1), 1, 8, 1), 2, 7, -1), 3, 7, -1), columns)
    twisted = copy.deepcopy(columns)
    twisted[2][0:7] = twisted[1][0:7]
    twisted[0][0:7] = twisted[1][0:7]
    pair("t3_residual_not_edge", "T3_RESIDUAL_NOT_EDGE", tu_entry, twisted, columns)
    pair("t3_matrix_shape", "T3_MATRIX_SHAPE", tu_entry, without_last(columns), columns)
    pair("t3_rank_claim", "T3_RANK", lambda r: certify_hub_unimodular(7, FANO_LINES, columns, r), 21, 20)
    pair("t3_triple_system", "T3_TRIPLE_SYSTEM", lambda lines: check_triple_system(7, lines),
         FANO_LINES[:-1] + (FANO_LINES[0],), FANO_LINES)
    binary = binary_columns(columns)

    def conn_entry(keep: Any) -> None:
        certify_three_connected(7, FANO_LINES, binary, keep)

    pair("t3_series_pair", "T3_NOT_THREE_CONNECTED", conn_entry, [3] + [63] * 6, [63] * 7)
    pair("t3_single_element_block", "T3_NOT_THREE_CONNECTED", conn_entry, [1] + [63] * 6, None)
    pair("t3_rank_formula", "T3_RANK_FORMULA", lambda b: check_rank_formula(7, FANO_LINES, b),
         [binary[0] ^ (1 << 5)] + binary[1:], binary)
    plain = [point_to_element_perm(FANO_LINES, s) for s in design_automorphisms(7, FANO_LINES)]
    swaps = [swap_perm(7, l) for l in range(7)]
    pair("t3_without_swaps", "T3_ORBIT_NOT_SINGLE", lambda p: certify_transitive(binary, p), plain, plain + swaps)
    transposed = [1, 0] + list(range(2, 42))
    pair("t3_not_automorphism", "T3_NOT_AUTOMORPHISM", lambda p: certify_automorphisms(binary, p), [transposed], [swaps[0]])
    pair("t3_not_permutation", "T3_NOT_AUTOMORPHISM", lambda p: certify_automorphisms(binary, p), [[0] * 42], [list(range(42))])
    pair("t3_minor_overlap", "T3_MINOR_INVALID",
         lambda c: certify_minor(binary, c, clique["keep"], complete_graph_columns(7, FANO_LINES)),
         clique["contract"] + [clique["keep"][0]], clique["contract"])
    pair("t3_target_not_k33", "T3_TARGET_NOT_K33", certify_is_mstar_k33, [1, 2, 3, 4, 8, 12, 5, 10, 14], list(WANT_MSTAR_K33))

    # E. Decoys, equivariance, positive controls, harness, vendor
    def stale(k: int, S: int) -> Tuple[bool, Any]:
        return True, state_cache[(k, S)]

    state_cache = {(p["k"], p["safe"]): decide_unimodular(p["k"], p["safe"], known, {})[1] for p in pairs}

    def decoy_entry(value: Any) -> None:
        verify_decoys(value[0], value[1])

    good = (pairs, evaluate)
    cached = {(p["k"], p[key]): evaluate(p["k"], p[key]) for p in pairs for key in ("safe", "decoy")}
    pair("decoy_static_cache", "DECOY_CACHE_BYPASS", decoy_entry, (pairs, lambda k, S: cached[(k, S)]), good)
    pair("decoy_always_safe_cache", "DECOY_CACHE_BYPASS", decoy_entry, (pairs, stale), good)
    pair("decoy_too_few", "DECOY_TOO_FEW", decoy_entry, (pairs[:11], evaluate), good)
    pair("decoy_duplicate_id", "DECOY_DUP_ID", decoy_entry, ([put(pairs[0], "id", pairs[1]["id"])] + pairs[1:], evaluate), good)
    pair("decoy_duplicate_set", "DECOY_DUP_PAYLOAD", decoy_entry, ([put(pairs[1], "id", "other")] + pairs[1:], evaluate), good)
    pair("decoy_unmatched_size", "DECOY_UNMATCHED", decoy_entry, ([put(pairs[0], "decoy", 1)] + pairs[1:], evaluate), good)
    pair("decoy_is_safe", "DECOY_COLLAPSE_UNEXPECTED", decoy_entry,
         ([put(pairs[0], "decoy", pairs[0]["safe"])] + pairs[1:], evaluate), good)
    pair("decoy_safe_is_unsafe", "DECOY_REAL_FAIL", decoy_entry,
         ([put(pairs[0], "safe", pairs[0]["decoy"])] + pairs[1:], evaluate), good)

    def equiv_entry(options: Any) -> None:
        equivariance_scores(pairs, evaluate, options[0], options[1], options[2], options[3], options[4])

    base = (5, (3, 2, 4, 9), None, None, HUB_ROTATION)
    pair("equiv_zero_shift", "EQUIV_NOOP_TRACE", equiv_entry, (0, base[1], None, None, base[4]), base)
    pair("equiv_singular_matrix", "EQUIV_MAP_INVALID", equiv_entry, (5, (1, 2, 4, 7), None, None, base[4]), base)
    pair("equiv_identity_matrix", "EQUIV_NOOP_TRACE", equiv_entry, (5, (1, 2, 4, 8), None, None, base[4]), base)
    pair("equiv_dual_noop", "EQUIV_NOOP_TRACE", equiv_entry, (5, base[1], lambda S: S, None, base[4]), base)
    pair("equiv_not_automorphism", "EQUIV_MAP_INVALID", equiv_entry, (5, base[1], None, [0, 2, 1, 3, 4, 5, 6, 7], base[4]), base)
    pair("equiv_identity_automorphism", "EQUIV_NOOP_TRACE", equiv_entry, (5, base[1], None, list(range(8)), base[4]), base)
    pair("equiv_identity_on_hub", "EQUIV_NOOP_TRACE", equiv_entry, (5, base[1], None, None, list(range(7))), base)

    def graded(p: Any) -> None:
        grade_payload(verdict_payload(t1, t2, t3, t4, p[0], p[1], p[2], p[3], p[4]), None)

    fine = (real, decoy, perturbed, controls, frames)
    safe4_reps = [p["safe"] for p in pairs if p["k"] == 4]
    unsafe4_reps = [p["decoy"] for p in pairs if p["k"] == 4]
    broken = equivariance_scores(pairs, evaluate, 5, base[1], lambda S: unsafe4_reps[0] if S in safe4_reps else safe4_reps[0], None)
    pair("harness_broken_symmetry", "HARNESS_GATE_FAIL", graded, (real, decoy, broken, controls, frames), fine)
    pair("harness_decoy_score", "HARNESS_GATE_FAIL", graded, (real, Fraction(1, 2), perturbed, controls, frames), fine)
    pair("harness_control_t1", "HARNESS_GATE_FAIL", graded,
         (real, decoy, perturbed, positive_controls(put(t1, "orbit_rows", t1["orbit_rows"][:4] + [put(t1["orbit_rows"][4], "safe_sets", 0)]), t2, t3, t4), frames), fine)
    pair("harness_control_t2", "HARNESS_GATE_FAIL", graded,
         (real, decoy, perturbed, positive_controls(t1, put(t2, "total_regular", 1670), t3, t4), frames), fine)
    pair("harness_frame_parity", "HARNESS_GATE_FAIL", graded, (real, decoy, perturbed, controls, frames[:-1]), fine)
    canonical = json.dumps(verdict_payload(t1, t2, t3, t4, real, decoy, perturbed, controls, frames), indent=2) + "\n"
    payload = parse_json_no_dupes(canonical)
    still = identity_scores(pairs, evaluate)
    for name in EQUIVARIANCE_ARMS:
        # The identity score of one arm fails the upstream gate, and an arm whose identity run scores one is reported.
        pair(f"identity_{name}_graded", "HARNESS_GATE_FAIL", graded, (real, decoy, put(perturbed, name, still[name]), controls, frames), fine)
        pair(f"identity_{name}_not_zero", "EQUIV_IDENTITY_NOT_ZERO", lambda s: identity_grades(payload, s),
             put(still, name, perturbed[name]), still)
    pair("harness_verdict_drift", "VERDICT_DRIFT", lambda text: grade_payload(payload, text),
         canonical.replace('"1/20"', '"1/10"'), canonical)
    pair("harness_hard_zero", "HARNESS_HARD_ZERO_FAIL", lambda o: grade_payload(payload, None, o),
         {"all_gates_passed": False, "final_score": "0.500000000000"}, None)
    add("frame_duplicate", "DUPLICATE_FRAME_ID",
        lambda: frame_ids(t1, t3, t4, list(decoy_frames) + [decoy_frames[0]], perturbed, controls),
        lambda: frame_ids(t1, t3, t4, decoy_frames, perturbed, controls))
    pair("vendor_tampered", "VENDOR_TAMPERED", load_harness, {"counterfactual_harness/gates.py": b"tampered"}, None)

    # The bundle on disk. The scan result and the manifest bytes are altered in memory.
    nodes = bundle_nodes(STUDY_DIR)
    sums = STUDY_DIR.joinpath(MANIFEST_NAME).read_bytes()
    disk = {name: hashlib.sha256(STUDY_DIR.joinpath(name).read_bytes()).hexdigest() for name in expected_files()}
    rows_of = sums.split(b"\n")

    def nodes_entry(value: Any) -> None:
        validate_nodes(value, ())

    def sums_entry(value: bytes) -> None:
        validate_manifest(value, disk)

    def without(name: str) -> Dict[str, str]:
        return {key: kind for key, kind in nodes.items() if key != name}

    pair("bundle_symlink", "BUNDLE_SYMLINK", nodes_entry, put(nodes, "README.md", "link"), nodes)
    pair("bundle_fifo", "BUNDLE_SPECIAL_FILE", nodes_entry, put(nodes, "README.md", "special"), nodes)
    pair("bundle_extra_file", "BUNDLE_FILE_SET", nodes_entry, put(nodes, "data/m1_extra.json", "file"), nodes)
    pair("bundle_extra_folder", "BUNDLE_FOLDER_SET", nodes_entry, put(nodes, "data/empty", "folder"), nodes)
    pair("bundle_no_manifest", "INPUT_MISSING", nodes_entry, without(MANIFEST_NAME), nodes)
    pair("bundle_no_runner", "INPUT_MISSING", nodes_entry, without("r4.sh"), nodes)
    pair("bundle_no_lean_receipt", "INPUT_MISSING", nodes_entry, without("data/m1_lean_receipt.json"), nodes)
    pair("bundle_whitespace_input", "INPUT_MISSING", lambda raw: validate_filled(VERDICT_NAME, raw), b" \n\t\n", b"{}\n")
    pair("manifest_empty", "INPUT_MISSING", sums_entry, b"\n", sums)
    pair("manifest_not_utf8", "UTF8_INVALID", sums_entry, b"\xff" + sums[1:], sums)
    pair("manifest_no_final_newline", "MANIFEST_FORMAT", sums_entry, sums[:-1], sums)
    pair("manifest_blank_line", "MANIFEST_FORMAT", sums_entry, sums + b"\n", sums)
    pair("manifest_carriage_return", "MANIFEST_FORMAT", sums_entry, sums.replace(b"\n", b"\r\n"), sums)
    pair("manifest_one_space", "MANIFEST_FORMAT", sums_entry, sums.replace(b"  ", b" ", 1), sums)
    pair("manifest_upper_case", "MANIFEST_FORMAT", sums_entry, b"A" + sums[1:], sums)
    pair("manifest_parent_path", "MANIFEST_FORMAT", sums_entry, sums.replace(b"  r4.sh", b"  ../r4.sh"), sums)
    pair("manifest_order", "MANIFEST_ORDER", sums_entry, b"\n".join([rows_of[1], rows_of[0]] + rows_of[2:]), sums)
    pair("manifest_repeated_line", "MANIFEST_ORDER", sums_entry, rows_of[0] + b"\n" + sums, sums)
    pair("manifest_missing_line", "MANIFEST_FILE_SET", sums_entry, b"\n".join(rows_of[1:]), sums)
    pair("manifest_digest", "MANIFEST_DIGEST", sums_entry, b"0" * 64 + sums[64:], sums)
    gen_text = decode_utf8(GEN_PATH.read_bytes(), GEN_PATH.name)
    for word in GRADING_WORDS:
        pair(f"generator_names_{word}", "GEN_WRITES_SCORES", check_generator_scope, gen_text + f"\nNAME = '{word}'\n", gen_text)

    # F. AST hygiene. Each probe is a whole small source file; its clean twin is the nearest permitted form.
    plain_source = "def f(x):\n    return x + 1\n"

    def scan(source: str) -> None:
        verify_ast_hygiene(SELF_PATH, source, False)

    def probe(fid: str, code: str, source: str, twin: str = plain_source) -> None:
        pair("ast_" + fid, code, scan, source, twin)

    loader = "def f(tok):\n    return json.loads(tok, parse_float=_reject_json_float, parse_constant=_reject_json_const)\n"
    handlers = (
        "import json\n\n\ndef _reject_json_float(tok):\n    raise VerificationError(tok)\n\n\n"
        "def _reject_json_const(tok):\n    raise VerificationError(tok)\n\n\n"
        "class VerificationError(Exception):\n    pass\n\n\n" + loader
    )
    probe("assert", "AST_BARE_ASSERT", "assert True\n")
    probe("float_literal", "AST_FLOAT_LITERAL", "x = 0" + ".5\n", "x = 5\n")
    probe("complex_literal", "AST_FLOAT_LITERAL", "x = 1j\n", "x = 1\n")
    probe("true_division", "AST_TRUE_DIV", "x = 1 / 2\n", "x = 1 // 2\n")
    probe("power_operator", "AST_POW", "x = 2 ** -1\n", "x = 1 << 1\n")
    probe("pow_builtin", "AST_POW", "x = pow(2, -1, None)\n", "x = max(2, 1)\n")
    probe("format_spec", "AST_FORMAT", 'x = f"{1:.0f}"\n', 'x = f"{1}"\n')
    probe("percent_format", "AST_FORMAT", 'from fractions import Fraction\nx = "' + "%" + '.17g" ' + "%" + " Fraction(1, 10)\n",
          "from fractions import Fraction\nx = str(Fraction(1, 10))\n")
    probe("csv_kwargs", "AST_IMPORT", "import csv\ny = csv.reader(**{})\n", "import json\ny = json.dumps(1)\n")
    probe("kwargs_call", "AST_KWARGS", "def f(a):\n    return a\n\n\nx = f(**{})\n", "def f(a):\n    return a\n\n\nx = f(a=1)\n")
    probe("dict_unpack", "AST_KWARGS", "a = {}\nx = {**a}\n", "a = {}\nx = dict(a)\n")
    probe("star_argument", "AST_STARARGS", "def f(a):\n    return a\n\n\nx = f(*[1])\n", "def f(a):\n    return a\n\n\nx = f([1])\n")
    probe("star_parameter", "AST_STARARGS", "def f(*a):\n    return a\n")
    probe("fractions_math", "AST_IMPORT", "from fractions import math\n", "from fractions import Fraction\n")
    probe("import_alias", "AST_IMPORT", "import json as j\n", "import json\n")
    probe("relative_import", "AST_IMPORT", "from .pathlib import Path\n", "from pathlib import Path\n")
    probe("path_flavour", "AST_ATTRIBUTE", "from pathlib import Path\nx = Path('.')._flavour\n",
          "from pathlib import Path\nx = Path('.').parts\n")
    probe("dunder_class", "AST_ATTRIBUTE", "x = (1).__class__\n", "x = (1).bit_length()\n")
    probe("module_attribute", "AST_ATTRIBUTE", "import sys\nx = sys.modules\n", "import sys\nx = sys.path\n")
    probe("module_alias", "AST_MODULE_ALIAS", "import json\nj = json\n", "import json\nj = json.dumps(1)\n")
    probe("handler_metaclass", "AST_CLASS", "class _reject_json_float(metaclass=type):\n    pass\n",
          "class VerificationError(Exception):\n    pass\n")
    probe("class_other_base", "AST_CLASS", "class VerificationError(dict):\n    pass\n",
          "class VerificationError(Exception):\n    pass\n")
    probe("decorator", "AST_CONSTRUCT", "def g(f):\n    return f\n\n\n@g\ndef h():\n    return 1\n")
    probe("walrus", "AST_CONSTRUCT", "x = [y for y in [1] if (z := y)]\n", "x = [y for y in [1] if y]\n")
    probe("global", "AST_CONSTRUCT", "def f():\n    global x\n    x = 1\n")
    probe("delete", "AST_CONSTRUCT", "x = [1]\ndel x[0]\n")
    probe("param_shadows_builtin", "AST_NAME_SHADOW", "def f(ascii):\n    return 1\n")
    probe("handler_shadows", "AST_NAME_SHADOW", "def f():\n    try:\n        return 1\n    except ValueError as f:\n        return f\n",
          "def f():\n    try:\n        return 1\n    except ValueError as exc:\n        return exc\n")
    probe("ascii_call", "AST_NAME", "x = ascii(1)\n", "x = str(1)\n")
    probe("local_leak", "AST_NAME", "def f():\n    y = 1\n    return y\n\n\ndef g():\n    return y\n")
    probe("class_scope", "AST_NAME", "class VerificationError(Exception):\n    code = 1\n\n    def f(self):\n        return code\n",
          "class VerificationError(Exception):\n    code = 1\n\n    def f(self):\n        return 1\n")
    probe("eval", "AST_NAME", "x = eval('1')\n", "x = int('1')\n")
    probe("type_three_args", "AST_TYPE_USE", 'x = type(type(1))("C", (), {})\n', "x = type(1).__name__\n")
    probe("reparse", "AST_TREE_LOCK", "import ast\n\n\ndef f(src):\n    return ast.parse(src + '\\n0" + ".5\\n')\n",
          "import ast\n\n\ndef f(src):\n    return ast.walk(src)\n")
    probe("body_pop", "AST_TREE_LOCK", "def f(node):\n    node.body.pop()\n", "def f(node):\n    return len(node.body)\n")
    probe("json_unguarded", "AST_JSON", "import json\nx = json.loads('1')\n", "import json\nx = json.dumps(1)\n")
    probe("json_handler_rebound", "AST_JSON", handlers + "\n\n_reject_json_float = str\n", handlers)
    probe("file_write", "AST_WRITE", "from pathlib import Path\nPath('x').write_text('y')\n",
          "from pathlib import Path\nx = Path('x').read_text()\n")
    probe("scanner_call", "AST_SCANNER_CALL", "verify_ast_hygiene = len\nx = verify_ast_hygiene('')\n", "verify = len\nx = verify('')\n")
    probe("scanner_alias", "AST_SCANNER_CALL", "def g(verify_ast_hygiene):\n    return verify_ast_hygiene\n", "def g(scan):\n    return scan\n")

    probe("tree_body_pop", "AST_TREE_LOCK", "def f(tree):\n    tree.body.pop()\n", "def f(tree):\n    return tree.body[0]\n")
    own = decode_utf8(SELF_PATH.read_bytes(), "verifier source")
    locked = HYGIENE_PROLOGUE[1].replace("parse(src,", "parse(src + '0',")
    emptied = HYGIENE_PROLOGUE[2] + "\n    nodes = []"
    probe("live_float_appended", "AST_FLOAT_LITERAL", own + "x = 0" + ".5\n", own)
    probe("live_source_edited_before_parse", "AST_TREE_LOCK", own.replace("    " + HYGIENE_PROLOGUE[1], "    " + locked, 1), own)
    probe("live_nodes_emptied", "AST_TREE_LOCK", own.replace("    " + HYGIENE_PROLOGUE[2], "    " + emptied, 1), own)

    # G. Lean receipt and tree, on a synthetic tree held in memory
    tree_files = {
        "AbelianWalsh.lean": b"import AbelianWalsh.Basic\n",
        "AbelianWalsh/Basic.lean": b"/- sorry /- nested axiom -/ -/\ntheorem t : True := trivial -- admit\ndef s := \"unsafe\"\n",
        "AbelianWalsh/Check.lean": b"import AbelianWalsh.Basic\n#print axioms AbelianWalsh.t\n",
        "AbelianWalsh/CheckSignatures.lean": b"import Lean\nimport AbelianWalsh\n",
        "lakefile.toml": b"name = \"AbelianWalsh\"\n",
        "lean-toolchain": b"leanprover/lean4:v4.36.0\n",
    }
    loc = sum(v.count(b"\n") for k, v in tree_files.items() if k.endswith(".lean"))
    pins = {
        "author": "synthetic", "files": {k: hashlib.sha256(v).hexdigest() for k, v in tree_files.items()},
        "axioms": {"AbelianWalsh.t": ["propext"]},
        "counts": {"lean_module_count": 4, "lean_total_loc": loc, "proof_library_constants_audited": 1,
                   "definition_locks_count": 1, "inductive_locks_count": 0},
        "stdout": {key: "0" * 64 for key in LEAN_DIGEST_KEYS},
    }
    record = {"schema": "m1.lean_receipt.v1", "lean_toolchain": LEAN_TOOLCHAIN, "author_model": "synthetic",
              "audited_theorem_count": 1, "headline_axiom_lists_pinned": 1, "theorem_axioms": {"AbelianWalsh.t": ["propext"]}}
    for key in LEAN_EXIT_KEYS + LEAN_ZERO_KEYS:
        record[key] = 0
    for key in LEAN_DIGEST_KEYS:
        record[key] = "0" * 64
    for key, value in pins["counts"].items():
        record[key] = value
    receipt_path = DATA_DIR.joinpath("absent_receipt.json")

    def lean_entry(case: Any) -> None:
        verify_lean_receipt(receipt_path, True, case[0], case[1], case[2])

    clean_case = (record, tree_files, pins)

    def rec_fault(fid: str, code: str, key: str, value: Any) -> None:
        pair("lean_" + fid, code, lean_entry, (put(record, key, value), tree_files, pins), clean_case)

    def tree_fault(fid: str, code: str, rel: str, extra: bytes) -> None:
        """Append to one file and restate the line counts, so that only the scan or the digest can object."""
        changed = put(tree_files, rel, tree_files.get(rel, b"") + extra)
        total = sum(v.count(b"\n") for k, v in changed.items() if k.endswith(".lean"))
        counts = put(pins["counts"], "lean_total_loc", total)
        pair("lean_" + fid, code, lean_entry, (put(record, "lean_total_loc", total), changed, put(pins, "counts", counts)), clean_case)

    add("lean_missing", "LEAN_RECEIPT_MISSING", lambda: verify_lean_receipt(receipt_path, True),
        lambda: verify_lean_receipt(receipt_path, False))
    pair("lean_unpinned", "LEAN_UNPINNED", lean_entry, (record, tree_files, put(pins, "files", None)), clean_case)
    rec_fault("schema", "LEAN_RECEIPT_SCHEMA", "schema", "i1.lean_receipt.v1")
    rec_fault("extra_key", "LEAN_RECEIPT_SCHEMA", "extra", 0)
    rec_fault("toolchain", "LEAN_TOOLCHAIN_MISMATCH", "lean_toolchain", "leanprover/lean4:v4.0.0")
    rec_fault("build_exit", "LEAN_BUILD_FAIL", "lake_build_exit", 1)
    rec_fault("build_exit_bool", "LEAN_BUILD_FAIL", "leanchecker_fresh_exit", False)
    rec_fault("sorry_count", "LEAN_FORBIDDEN_CONSTRUCT", "sorry_count", 1)
    rec_fault("loc_claim", "LEAN_RECEIPT_TAMPERED", "lean_total_loc", loc + 1)
    rec_fault("stdout_digest", "LEAN_RECEIPT_TAMPERED", "check_axioms_stdout_sha256", "1" * 64)
    rec_fault("theorem_count", "LEAN_THEOREM_COUNT", "audited_theorem_count", 2)
    rec_fault("axiom_violation", "LEAN_AXIOM_VIOLATION", "theorem_axioms", {"AbelianWalsh.t": ["sorryAx"]})
    for fid, text in (("sorry", b"example : True := sorry\n"), ("axiom", b"axiom bad : False\n"),
                      ("native_decide", b"example : True := by native_decide\n"), ("float", b"def q : Float := 0\n"),
                      ("set_option", b"set_option maxHeartbeats 0\n"), ("eval", b"#eval 1\n"),
                      ("interpolated_sorry", b"def m := s!\"{(sorry : Nat)}\"\n"), ("char_quote", b"def c := '\"' def d := sorry\n"),
                      ("opaque", b"opaque z : Nat\n"), ("partial", b"partial def w := 1\n")):
        tree_fault("token_" + fid, "LEAN_FORBIDDEN_CONSTRUCT", "AbelianWalsh/Basic.lean", text)
    tree_fault("import_std", "LEAN_FORBIDDEN_IMPORT", "AbelianWalsh/Basic.lean", b"import Std.Data\n")
    tree_fault("unterminated_comment", "LEAN_UNSCANNABLE", "AbelianWalsh/Basic.lean", b"/- open\n")
    tree_fault("digest", "LEAN_TREE_TAMPERED", "AbelianWalsh/Basic.lean", b"-- edited\n")
    tree_fault("extra_module", "LEAN_TREE_TAMPERED", "AbelianWalsh/Extra.lean", b"-- new\n")
    pair("lean_line_count", "LEAN_LINE_COUNT", lean_entry,
         (record, put(tree_files, "AbelianWalsh.lean", tree_files["AbelianWalsh.lean"] + b"\n"), pins), clean_case)
    silent = put(tree_files, "AbelianWalsh/Check.lean", b"import AbelianWalsh.Basic\n-- nothing printed\n")
    pair("lean_check_list", "LEAN_CHECK_MISMATCH", lean_entry,
         (record, silent, put(pins, "files", {k: hashlib.sha256(v).hexdigest() for k, v in silent.items()})), clean_case)

    def two_theorems(lines: bytes) -> Tuple[Any, Any, Any]:
        """The clean case with two headline theorems t and u, and these commands in Check.lean."""
        files = put(put(tree_files, "AbelianWalsh/Basic.lean", tree_files["AbelianWalsh/Basic.lean"] + b"theorem u : True := trivial\n"),
                    "AbelianWalsh/Check.lean", b"import AbelianWalsh.Basic\n" + lines)
        total = sum(v.count(b"\n") for k, v in files.items() if k.endswith(".lean"))
        axioms = {"AbelianWalsh.t": ["propext"], "AbelianWalsh.u": ["propext"]}
        rec = put(put(put(record, "lean_total_loc", total), "theorem_axioms", axioms), "audited_theorem_count", 2)
        want = put(put(pins, "axioms", axioms), "counts", put(pins["counts"], "lean_total_loc", total))
        want["files"] = {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
        return put(rec, "headline_axiom_lists_pinned", 2), files, want

    line_t, line_u = b"#print axioms AbelianWalsh.t\n", b"#print axioms AbelianWalsh.u\n"
    for fid, lines in (("swapped", line_u + line_t), ("removed", line_t), ("repeated", line_t + line_u + line_u),
                       ("commented", line_t + b"/- " + line_u + b"-/\n"), ("other", line_t + line_u + b"#check True\n")):
        pair("lean_check_" + fid, "LEAN_CHECK_MISMATCH", lean_entry, two_theorems(lines), two_theorems(line_t + line_u))

    # H. Provenance records
    def ant_entry(doc: Any) -> None:
        verify_ant_router_log(DATA_DIR.joinpath("m1_ant_router_log.json"), doc)

    def tandem_entry(doc: Any) -> None:
        verify_tandem_provenance(DATA_DIR.joinpath("m1_tandem_provenance.json"), doc)

    pair("ant_extra_key", "ANT_ROUTER_SCHEMA", ant_entry, put(ant_doc, "extra", 1), ant_doc)
    pair("ant_type", "ANT_ROUTER_SCHEMA", ant_entry, put(ant_doc, "task_modified", 0), ant_doc)
    pair("ant_route", "ANT_ROUTER_ROUTE", ant_entry, put(ant_doc, "route", "ROUTE_OTHER"), ant_doc)
    pair("ant_modified", "ANT_ROUTER_MODIFIED", ant_entry, put(ant_doc, "task_modified", True), ant_doc)
    pair("ant_task", "ANT_ROUTER_TASK", ant_entry, put(ant_doc, "task_sha256", "0" * 64), ant_doc)
    pair("ant_destination", "ANT_ROUTER_DESTINATION", ant_entry,
         put(ant_doc, "advisory", put(ant_doc["advisory"], "destination", "other")), ant_doc)
    pair("ant_content", "ANT_ROUTER_CONTENT", ant_entry,
         put(ant_doc, "plan", put(ant_doc["plan"], "run", "something else")), ant_doc)
    steps = tan_doc["steps"]
    pair("tandem_extra_key", "TANDEM_SCHEMA", tandem_entry, put(tan_doc, "extra", 1), tan_doc)
    pair("tandem_dry_run", "TANDEM_DRY_RUN", tandem_entry, put(tan_doc, "dry_run", True), tan_doc)
    pair("tandem_missing_step", "TANDEM_STEPS", tandem_entry, put(tan_doc, "steps", steps[:-1]), tan_doc)
    pair("tandem_failed_step", "TANDEM_STEP_FAILED", tandem_entry, put(tan_doc, "steps", [put(steps[0], "exit_code", 1)] + steps[1:]),
         tan_doc)
    pair("tandem_model", "TANDEM_MODEL", tandem_entry, put(tan_doc, "steps", [put(steps[0], "model", "other")] + steps[1:]), tan_doc)
    pair("tandem_content", "TANDEM_CONTENT", tandem_entry, put(tan_doc, "speed", "fast"), tan_doc)

    # I. Documents. The base text is the real file when present, else a synthetic one.
    for filename, label, required, pinned in (("README.md", "README", README_REQUIRED, README_SHA256),
                                              ("THEOREM_AND_PROOFS.md", "THEOREM_DOC", THEOREM_REQUIRED, THEOREM_DOC_SHA256)):
        path = STUDY_DIR.joinpath(filename)
        real_file = path.is_file() and pinned is not None
        text = decode_utf8(path.read_bytes(), filename) if real_file else "synthetic\n" + " ".join(required) + "\n"
        digest = pinned if real_file else hashlib.sha256(text.encode("utf-8")).hexdigest()
        add_document_faults(pair, path, label, required, digest, text)

    passed = 0
    codes: set = set()
    seen: set = set()
    for fid, code, bad, clean in faults:
        check(fid not in seen, "FAULT_DUP_ID", fid)
        seen.add(fid)
        try:
            clean()
        except VerificationError as exc:
            raise VerificationError("FAULT_CLEAN_TWIN_FAILED", f"{fid}: {exc.args}")
        try:
            bad()
        except VerificationError as exc:
            check(exc.args[0] == code, "FAULT_CODE_MISMATCH", f"{fid}: got {exc.args}, expected {code}")
        else:
            raise VerificationError("FAULT_SURVIVED", f"{fid} did not fail (expected {code})")
        passed += 1
        codes.add(code)
    check(passed >= 80, "FAULT_TOO_FEW", f"only {passed} faults")
    return {"fault_test": "PASS", "passed": passed, "total": len(faults), "distinct_codes": len(codes)}


def add_document_faults(pair: Any, path: Path, label: str, required: Sequence[str], digest: str, text: str) -> None:
    def entry(value: Any) -> None:
        verify_document(path, label, required, value[1], value[0])

    good = (text, digest)
    low = label.lower()
    pair(f"{low}_digest", f"{label}_DIGEST", entry, (text + "extra\n", digest), good)
    pair(f"{low}_carriage_return", f"{label}_LINE_SEPARATOR", entry, (text + "a\r\n", digest), good)
    pair(f"{low}_u2028", f"{label}_LINE_SEPARATOR", entry, (text + "a\u2028b\n", digest), good)
    pair(f"{low}_newline", f"{label}_NEWLINE", entry, (text[:-1], digest), good)
    pair(f"{low}_host_path", f"{label}_HOST_PATH", entry, (text + "/" + "Users/someone\n", digest), good)
    pair(f"{low}_phrase", f"{label}_PHRASE", entry, (text.replace(required[0], "gone"), digest), good)
    pair(f"{low}_unpinned", f"{label}_UNPINNED", entry, (text, None), good)


# =============================================================================
# COMMAND LINE
# =============================================================================


MISSING_INPUT_CODES = ("INPUT_MISSING", "LEAN_RECEIPT_MISSING")


def main() -> int:
    sys.dont_write_bytecode = True
    parser = argparse.ArgumentParser(description="Read-only verifier for track M1.")
    parser.add_argument("--require-lean", action="store_true", help="the Lean receipt and tree are mandatory")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--fault-test", action="store_true", help="run the fault suite")
    modes.add_argument("--emit-verdict", action="store_true", help="recompute the verdict and print only that")
    args = parser.parse_args()
    try:
        if args.fault_test:
            outcome = run_fault_suite(args.require_lean)
            sys.stdout.write(json.dumps(outcome) + "\n")
        elif args.emit_verdict:
            sys.stdout.write(json.dumps(run_verification(args.require_lean, True), indent=2) + "\n")
        else:
            report = run_verification(args.require_lean)
            sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    except VerificationError as exc:
        sys.stderr.write(f"VerificationError: [{exc.args[0]}] {exc.args[1]}\n")
        return 2 if exc.args[0] in MISSING_INPUT_CODES else 1
    except (ArithmeticError, AttributeError, LookupError, OSError, RecursionError, TypeError, ValueError) as exc:
        sys.stderr.write(f"VerificationError: [UNEXPECTED_INPUT] {type(exc).__name__}: {str(exc)[:200]}\n")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
