#!/usr/bin/env python3
"""Exact verifier: Erdos 23 neighbours.

Embedded certificates: K3 (odd girth >= 7), K4 (odd girth >= 9), B25 (five-cycle threshold)
and TR (trade-off). There is no odd girth >= 11 certificate here. The script also checks the
finite steps of the equality classification and screens named finite graphs.

Only int and fractions.Fraction are used. No floating point, no bare asserts.
Every failed check raises RuntimeError.

Run: python3 -I -B probe_erdos23_neighbors.py   (also with -O, also with -W error)
  (no option)   verify everything; read-only; an existing JSON receipt must match exactly
  --check-only  as above, but the JSON receipt must exist
  --write-cert  verify everything, then write the JSON receipt
  --self-test   verify, then check that tampered certificates and receipts are rejected

Certificates are embedded (zlib + base85 of JSON). The SHA-256 digests detect accidental
changes only: someone could replace a payload and its digest together. Soundness rests on the
strict decoding, the structural validation and the exact arithmetic, not on the digests.

Normalization. The raw cut multipliers lambda_j are positive but do not sum to one. With
root-type probabilities Pr(t_j), put Z(G) = sum lambda_j Pr(t_j). When Z(G) > 0 the weights
lambda_j Pr(t_j) / Z(G) sum to one, with roots sampled conditionally on type t_j. All
probabilities assume N >= 1; for N = 0 the unnormalized bounds read 0 <= 0.

Lens numbers follow the companion note: U-1 the k = 4 bound, U-2 equality, stability and dual
comparison, U-3 five-cycle threshold and trade-off, U-4 max-cut form and screening,
U-5 cross-pillar audit.
"""
import argparse
import base64
import hashlib
import itertools
import json
import os
import zlib
from fractions import Fraction as Q
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = {}
RECEIPT = "ERDOS23_NEIGHBORS_CERT.json"
PERMS5 = list(itertools.permutations(range(5)))


def need(ok, msg):
    if not ok:
        raise RuntimeError("FAILED: " + msg)


def exact_div(a, b):
    """Integer quotient; a nonzero remainder is an error, never a silent rounding."""
    need(type(a) is int and type(b) is int and b != 0, "exact division operands")
    q, r = divmod(a, b)
    need(r == 0, "exact division has a remainder")
    return q


def say(*a):
    print(*a)


# ---------------------------------------------------------------- colour rules
def rules(k):
    """Forbidden colour triples.

    Colour i in 1..k-1: the shortest walk of positive length joining the two vertices has
    length i. Colour 0: no such walk of length at most k-1. A nonisolated vertex has colour 2
    to itself; an isolated vertex has colour 0 to itself.
    Derived from: no closed odd walk of length <= 2k-1, and minimality of the colours."""
    bad = set()
    for a, b, c in itertools.product(range(k), repeat=3):
        # walks b, c compose to a walk of length b + c between the ends of a
        if b and c:
            w = b + c
            if a:
                if (a + w) % 2 and a + w <= 2 * k - 1:
                    bad.add(tuple(sorted((a, b, c))))
                if (a + w) % 2 == 0 and w < a:
                    bad.add(tuple(sorted((a, b, c))))
            elif w < k:
                bad.add(tuple(sorted((a, b, c))))
    return bad


TF_RULES = {(1, 1, 1), (0, 1, 1)}  # triangle-free only, colours 0, 1, 2


def structures(ncol, bad):
    """All colourings of K_5 avoiding bad triples, up to isomorphism.
    One-point extension; every isomorphism class is hit because the rules are hereditary."""
    level = {(): ((),)}
    reps = [((0,),)]
    for m in range(1, 5):
        seen = set()
        new = []
        perms = list(itertools.permutations(range(m + 1)))
        for g in reps:
            for r in itertools.product(range(ncol), repeat=m):
                if any(tuple(sorted((g[i][j], r[i], r[j]))) in bad for j in range(m) for i in range(j)):
                    continue
                h = [list(g[i]) + [r[i]] for i in range(m)] + [list(r) + [0]]
                if tuple(tuple(x) for x in h) in seen:
                    continue
                new.append(tuple(tuple(x) for x in h))
                for p in perms:
                    seen.add(tuple(tuple(h[a][b] for b in p) for a in p))
        reps = new
    return reps


def ldl_pd(M, name):
    """Positive definiteness of a symmetric integer matrix by fraction-free elimination."""
    n = len(M)
    need(n > 0 and all(len(r) == n for r in M), name + " square")
    A = [list(r) for r in M]
    for i in range(n):
        for j in range(n):
            need(A[i][j] == A[j][i], name + " symmetric")
    prev = 1
    for k in range(n):
        need(A[k][k] > 0, name + " leading minor %d positive" % (k + 1))
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = exact_div(A[i][j] * A[k][k] - A[i][k] * A[k][j], prev)
        prev = A[k][k]


# ---------------------------------------------------------------- strict decoding
def reject_number(text):
    raise RuntimeError("FAILED: non-integer JSON number " + text)


def unique_object(pairs):
    d = {}
    for key, value in pairs:
        need(key not in d, "duplicate JSON key " + key)
        d[key] = value
    return d


def strict_json(raw, name):
    """JSON in which every number is an exact integer and no object key repeats."""
    try:
        return json.loads(raw.decode("ascii"), parse_float=reject_number,
                          parse_constant=reject_number, object_pairs_hook=unique_object)
    except (ValueError, RecursionError) as exc:
        raise RuntimeError("FAILED: malformed JSON " + name) from exc


def is_int(x):
    return type(x) is int  # excludes bool, which is a subclass of int


def int_vector(x, length, msg):
    need(type(x) is list and len(x) == length and all(is_int(v) for v in x), msg)


# Exact header of each certificate. These numbers are part of the theorem statements.
SPEC = {
    "K3": {"ncol": 3, "kap": 49, "cuts": 28, "basis": True, "extra": {}},
    "K4": {"ncol": 4, "kap": 81, "cuts": 79, "basis": True, "extra": {}},
    "B25": {"ncol": 3, "kap": 25, "cuts": 14, "basis": False, "extra": {"inv": 5050, "nu": None}},
    "TR": {"ncol": 3, "kap": 49, "cuts": 96, "basis": True, "extra": {"alpha": [2, 5]}},
}
BASE_KEYS = {"P", "R", "cuts", "flags", "info", "kap", "keep", "ncol", "types"}


def expected_layout(ncol, bad):
    """Root types and flag codes, derived from the colour rules and not from the payload."""
    def ok(*t):
        return tuple(sorted(t)) not in bad
    types, flags = [], []
    for a, b, c in itertools.combinations_with_replacement(range(ncol), 3):
        if ok(a, b, c):
            types.append([[0, a, b], [a, 0, c], [b, c, 0]])
            flags.append([(x * ncol + y) * ncol + z for x, y, z in itertools.product(range(ncol), repeat=3)
                          if ok(a, x, y) and ok(b, x, z) and ok(c, y, z)])
    types.append([[2]])
    flags.append([(p * ncol + q) * ncol + h for p in range(ncol) for q in range(p, ncol)
                  for h in range(ncol) if ok(p, q, h)])
    return types, flags


def independent_rows(M, r):
    """Greedy choice of linearly independent rows of an integer matrix with r columns."""
    rows, basis = [], []
    for a, row in enumerate(M):
        v = [Q(x) for x in row]
        for w, pc in basis:
            if v[pc] != 0:
                fct = v[pc]
                v = [x - fct * y for x, y in zip(v, w)]
        pc = next((i for i in range(r) if v[i] != 0), None)
        if pc is not None:
            iv = 1 / v[pc]
            basis.append(([x * iv for x in v], pc))
            rows.append(a)
    return rows


def validate(c, name):
    """Schema, header, dimension and rank checks. Runs before any certificate arithmetic."""
    spec = SPEC[name]
    need(type(c) is dict, name + " payload is an object")
    need(set(c) == BASE_KEYS | set(spec["extra"]), name + " key set")
    for key in ("ncol", "kap"):
        need(is_int(c[key]) and c[key] == spec[key], name + " header " + key)
    if "inv" in spec["extra"]:
        need(is_int(c["inv"]) and c["inv"] == spec["extra"]["inv"], name + " header inv")
        need(is_int(c["nu"]), name + " header nu")
        if c["nu"] < 0:
            raise RuntimeError("FAILED: " + name + " header nu is negative")
        need(c["nu"] > 0, name + " header nu")
    if "alpha" in spec["extra"]:
        int_vector(c["alpha"], 2, name + " header alpha")
        need(c["alpha"] == spec["extra"]["alpha"], name + " header alpha")
    for key in ("P", "cuts", "flags", "info", "keep", "types"):
        need(type(c[key]) is list, name + " list " + key)

    ncol = spec["ncol"]
    types, flags = expected_layout(ncol, rules(ncol) if name in ("K3", "K4") else TF_RULES)
    nb = len(types)
    need(len(c["types"]) == len(c["flags"]) == len(c["info"]) == nb, name + " block count")
    for b in range(nb):
        size = len(types[b])
        need(type(c["types"][b]) is list and len(c["types"][b]) == size, name + " type shape")
        for row in c["types"][b]:
            int_vector(row, size, name + " type shape")
        need(c["types"][b] == types[b], name + " root type")
        int_vector(c["flags"][b], len(flags[b]), name + " flag list")
        need(c["flags"][b] == flags[b], name + " flag list")
        int_vector(c["info"][b], 4, name + " info shape")
        want = [3, 1, b, len(flags[b])] if size == 3 else [1, 2, 0, len(flags[b])]
        need(c["info"][b] == want, name + " info entry")

    keep = c["keep"]
    int_vector(keep, len(keep), name + " retained blocks")
    need(keep == sorted(set(keep)) and all(0 <= b < nb for b in keep), name + " retained blocks")
    need(nb - 1 in keep, name + " one-root block retained")
    need(len(c["P"]) == len(keep), name + " matrix count")
    need((type(c["R"]) is list and len(c["R"]) == len(keep)) if spec["basis"] else c["R"] is None,
         name + " basis count")
    for j, b in enumerate(keep):
        P, m = c["P"][j], len(flags[b])
        need(type(P) is list and 0 < len(P) <= m, name + " matrix dimension")
        r = len(P)
        need(spec["basis"] or r == m, name + " matrix dimension")
        for row in P:
            int_vector(row, r, name + " matrix dimension")
        if spec["basis"]:
            basis = c["R"][j]
            need(type(basis) is list and len(basis) == m, name + " basis dimension")
            for row in basis:
                int_vector(row, r, name + " basis dimension")
            need(len(independent_rows(basis, r)) == r, name + " basis full column rank")

    need(len(c["cuts"]) == spec["cuts"], name + " cut count")
    seen = set()
    for row in c["cuts"]:
        need(type(row) is list and len(row) == 3, name + " cut shape")
        v, b, states = row
        need(is_int(v) and v > 0, name + " cut multiplier positive")
        need(is_int(b) and 0 <= b < nb - 1, name + " cut block reference")
        int_vector(states, len(flags[b]), name + " cut states")
        need(all(x in (0, 1, 2) for x in states), name + " cut states")
        need((b, tuple(states)) not in seen, name + " repeated cut")
        seen.add((b, tuple(states)))


def load(name):
    digest, text = CERTS[name]
    try:
        raw = zlib.decompress(base64.b85decode("".join(text.split())))
    except (ValueError, zlib.error) as exc:
        raise RuntimeError("FAILED: payload encoding " + name) from exc
    need(hashlib.sha256(raw).hexdigest() == digest, "sha256 " + name)
    c = strict_json(raw, name)
    validate(c, name)
    return c


def prepare(c, name):
    """Return tables for evaluating the certificate on one ordering of the five samples."""
    kap = c["kap"]
    ncol = c["ncol"]
    tab = {}
    one = None
    lam = {}
    blocks = {}
    for j, b in enumerate(c["keep"]):
        blocks[b] = j
        ldl_pd(c["P"][j], "%s block %d" % (name, b))
    for b, (s, e, _, m) in enumerate(c["info"]):
        P = c["P"][blocks[b]] if b in blocks else None
        if P is None:
            F = [[0] * m for _ in range(m)]
        elif c["R"] is None:
            F = P
        else:
            R = c["R"][blocks[b]]
            r = len(P)
            T = [[sum(R[a][i] * P[i][k] for i in range(r) if R[a][i]) for k in range(r)] for a in range(m)]
            F = [[sum(T[a][k] * R[d][k] for k in range(r) if R[d][k]) for d in range(m)] for a in range(m)]
        fl = {f: i for i, f in enumerate(c["flags"][b])}
        if s == 1:
            one = (fl, F)
            continue
        G = [[0] * m for _ in range(m)]
        const = 0
        for v, bb, sv in c["cuts"]:
            if bb == b:
                const += v
                for a in range(m):
                    for d in range(m):
                        G[a][d] += v * kap * (sv[a] * sv[d] + (2 - sv[a]) * (2 - sv[d]))
        lam[b] = const
        t = c["types"][b]
        key = (t[0][1], t[0][2], t[1][2])
        need(key not in tab, name + " types distinct")
        # E: entry on edges, F: on non-edges
        tab[key] = (fl, [[F[a][d] - 8 * const for d in range(m)] for a in range(m)],
                    [[F[a][d] - 8 * const + G[a][d] for d in range(m)] for a in range(m)])
    need(sum(lam.values()) == sum(v for v, _, _ in c["cuts"]), name + " every multiplier used once")
    return ncol, tab, one, lam


def phi_orderings(g, ncol, tab, one):
    """The 120 scores phi(pi g), one per ordering of the samples.

    Single scores can be positive. Only their sum Phi_Sigma has the certified sign; since the
    samples are exchangeable, E[Phi_Sigma] = 120 E[phi], which is all the proof needs."""
    out = []
    n = ncol
    for r0, r1, r2, x, y in PERMS5:
        s = 0
        a, b, c = g[r0], g[r1], g[r2]
        t = tab.get((a[r1], a[r2], b[r2]))
        if t is not None:
            fl = t[0]
            i = fl[(a[x] * n + b[x]) * n + c[x]]
            j = fl[(a[y] * n + b[y]) * n + c[y]]
            s += (t[2] if g[x][y] == 1 else t[1])[i][j]
        if one is not None:
            fl = one[0]
            p, q = a[r1], a[r2]
            u, w = a[x], a[y]
            d1 = g[r1][r2]
            d2 = g[x][y]
            i = fl[(min(p, q) * n + max(p, q)) * n + d1]
            j = fl[(min(u, w) * n + max(u, w)) * n + d2]
            s += one[1][i][j]
        out.append(s)
    return out


def cyc_colour(n, k):
    f = []
    for d in range(n):
        d = min(d, n - d)
        f.append(2 if d == 0 else (d if d < k else 0))
    return f


def canon(g):
    return max(tuple(g[p[i]][p[j]] for j in range(5) for i in range(j)) for p in PERMS5)


def cycle_support(n, k):
    f = cyc_colour(n, k)
    seen = set()
    out = set()
    for v in itertools.product(range(n), repeat=4):
        v = (0,) + v
        key = tuple(f[(v[i] - v[j]) % n] for j in range(5) for i in range(j))
        if key in seen:
            continue
        seen.add(key)
        g = [[0 if a == b else f[(v[a] - v[b]) % n] for b in range(5)] for a in range(5)]
        out.add(canon(g))
    return out


def solve_exact(A, b):
    n = len(A)
    M = [[Q(x) for x in A[i]] + [Q(b[i])] for i in range(n)]
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        need(p is not None, "linear system is nonsingular")
        M[i], M[p] = M[p], M[i]
        iv = 1 / M[i][i]
        M[i] = [x * iv for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]
                M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return [M[i][n] for i in range(n)]


def cycle_theorem(k, name):
    """D_2 <= N^2/(2k+1)^2 for odd girth >= 2k+1, with degree stability for N >= 1."""
    n = 2 * k + 1
    c = load(name)
    need(c["kap"] == n * n and c["ncol"] == k and c["R"] is not None, name + " header")
    bad = rules(k)
    ncol, tab, one, lam = prepare(c, name)
    S = structures(k, bad)
    supp = cycle_support(n, k)
    zero = 0
    zero_pos = 0
    worst = None
    single = None
    for g in S:
        scores = phi_orderings(g, ncol, tab, one)
        v = sum(scores)
        top = max(scores)
        single = top if single is None else max(single, top)
        need(v <= 0, name + " orbit inequality")
        if v == 0:
            zero += 1
            zero_pos += top > 0
            need(canon(g) in supp, name + " tight orbit occurs in the cycle")
        else:
            worst = v if worst is None else max(worst, v)
    need(zero == len(supp), name + " tight orbits are exactly the cycle orbits")
    # Root type (2,2,2) carries weight, so Z(G) > 0 as soon as one vertex v is nonisolated:
    # the roots (v,v,v) have that type. Isolated vertices elsewhere do no harm.
    tid = [b for b, t in enumerate(c["types"]) if c["info"][b][0] == 3 and t[0][1] == t[0][2] == t[1][2] == 2]
    need(len(tid) == 1 and lam[tid[0]] > 0, name + " type (2,2,2) has positive weight")
    # one-root block: R^T v = 0 only for multiples of the cycle density vector
    b1 = [b for b, i in enumerate(c["info"]) if i[0] == 1][0]
    j1 = c["keep"].index(b1)
    R, P, fl = c["R"][j1], c["P"][j1], c["flags"][b1]
    m = len(fl)
    r = len(P)
    need(r == m - 1, name + " one-root block has corank one")
    f = cyc_colour(n, k)
    dens = [0] * m
    pos = {x: i for i, x in enumerate(fl)}
    for a in range(n):
        for b in range(n):
            p, q = sorted((f[a], f[b]))
            dens[pos[(p * k + q) * k + f[(a - b) % n]]] += 1
    need(all(sum(R[a][i] * dens[a] for a in range(m)) == 0 for i in range(r)), name + " cycle density in kernel")
    # integer degree functional: u.d_v = 2n deg(v)/N - 4; u = R w, K0 = w^T P^-1 w
    u = []
    for x in fl:
        p, q = x // k // k, x // k % k
        u.append(n * ((p == 1) + (q == 1)) - 4)
    need(sum(a * b for a, b in zip(u, dens)) == 0, name + " degree functional vanishes on cycle")
    # solve P z = w where R w = u : pick r independent rows of R
    rows = independent_rows(R, r)
    need(len(rows) == r, name + " basis has full rank")
    w = solve_exact([R[a] for a in rows], [u[a] for a in rows])
    need(all(sum(R[a][i] * w[i] for i in range(r)) == u[a] for a in range(m)), name + " degree functional in span")
    z = solve_exact(P, w)
    K0 = sum(a * b for a, b in zip(w, z))
    # E[(2n deg/N - 4)^2] <= K0 E[d^T H d] <= K0 * 8 * L * eps when D_2/N^2 = (1-eps)/n^2.
    # Here L = sum of raw multipliers >= Z(G). Dividing by 4n^2 bounds the mean square about
    # the target 2/n, which is at least the variance of deg/N about its own mean.
    L = sum(lam.values())
    K = K0 * 8 * L / (4 * n * n)
    Kc = Q(-((-K.numerator) // K.denominator)) if K > 1 else Q(1, K.denominator // K.numerator)
    need(Kc >= K, name + " rounded stability constant")
    say("[%s] odd girth >= %d: D_2 <= N^2/%d  EXACT" % (name, n, n * n))
    say("   orbits %d, tight %d (= orbits of C_%d), max nonzero symmetrized Phi %d, cuts %d, block ranks %s"
        % (len(S), zero, n, worst, len(c["cuts"]), [len(p) for p in c["P"]]))
    say("   max single-ordering score %d; %d of %d tight orbits have a positive ordering: only the 120-sum is signed"
        % (single, zero_pos, zero))
    say("   raw cut multipliers sum to %d, not 1: normalize by Z(G) = sum lambda_j Pr(type_j)" % L)
    say("   N >= 1, D_2 = (1-eps)N^2/%d: mean square E(deg/N - 2/%d)^2 <= %s eps; at eps = 0 every degree is 2N/%d"
        % (n * n, n, Kc, n))
    OUT[name] = {"statement": "odd girth >= %d implies D_2 <= N^2/%d" % (n, n * n), "bound": [1, n * n],
                 "orbits": len(S), "tight_orbits": zero, "cuts": len(c["cuts"]), "block_ranks": [len(p) for p in c["P"]],
                 "max_nonzero_symmetrized_phi": worst, "max_single_ordering_phi": single,
                 "tight_orbits_with_positive_ordering": zero_pos, "raw_multiplier_sum": L,
                 "degree_mean_square_constant": [Kc.numerator, Kc.denominator],
                 "forbidden_triples": sorted(map(list, bad)), "sha256": CERTS[name][0]}


def aut_orbit(t):
    return len({(t[p[0]][p[1]], t[p[0]][p[2]], t[p[1]][p[2]]) for p in itertools.permutations(range(3))})


def equality_classification():
    """Finite steps of the written proof that, for N >= 1 and n = 7 or 9, equality
    D_2 = N^2/n^2 holds only for balanced blow-ups of C_n. The proof is in the companion note."""
    rows = []
    for n in (7, 9):
        near = {x % n for x in (-3, -1, 1, 3)}
        steps = [d for d in range(n) if all((d + e) % n in near for e in (-2, 0, 2))]
        need(steps == [1, n - 1], "edges join consecutive classes only")
        need(4 % n not in (2, n - 2) and gcd(4, n) == 1, "two neighbours on the cycle; equal classes")
        blow = graph(2 * n, [(i + n * a, (i + 1) % n + n * b) for i in range(n) for a in (0, 1) for b in (0, 1)])
        need(odd_girth(blow) == n and n * n * d2(blow) == (2 * n) ** 2, "balanced blow-up attains equality")
        # regularity alone is not enough: a 4-regular bipartite circulant on 2n vertices
        bip = graph(2 * n, [(i, n + (i + s) % n) for i in range(n) for s in range(4)])
        need(all(n * len(a) == 2 * len(bip) for a in bip), "bipartite example has degree 2N/n")
        need(odd_girth(bip) is None and d2(bip) == 0, "bipartite example has D_2 = 0")
        rows.append([n, 2 * n, d2(blow), 4, 0])
        say("   n=%d: C_%d[2] has D_2=%d=N^2/%d; a bipartite graph with N=%d and all degrees 4=2N/%d has D_2=0"
            % (n, n, d2(blow), n * n, 2 * n, n))
    need(d2(graph(0, [])) == 0, "empty graph")
    say("   so degree 2N/n alone does not classify; D_2 = N^2/n^2 > 0 excludes bipartite graphs (N >= 1)")
    OUT["equality_classification"] = {
        "statement": "N >= 1, n in {7, 9}, odd girth >= n: D_2 = N^2/n^2 iff G is a balanced blow-up of C_n",
        "proof": "written proof in the companion note; only its finite steps are checked here",
        "columns": ["n", "N", "D_2 of balanced blow-up", "degree of bipartite example", "D_2 of bipartite example"],
        "rows": rows}


def tf_structures():
    S = structures(3, TF_RULES)
    need(len(S) == 279, "279 triangle-free structures")
    return S


def theorem_b_plus(S):
    c = load("B25")
    ncol, tab, one, lam = prepare(c, "B25")
    inv, nu = c["inv"], c["nu"]
    worst = None
    single = None
    for g in S:
        w = sum(all(g[p[i]][p[(i + 1) % 5]] == 1 for i in range(5)) for p in PERMS5)
        scores = [s + nu for s in phi_orderings(g, ncol, tab, one)]
        for i, p in enumerate(PERMS5):
            if all(g[p[a]][p[(a + 1) % 5]] == 1 for a in range(5)):
                scores[i] -= nu * inv
        v = sum(scores)
        need(v == sum(phi_orderings(g, ncol, tab, one)) + nu * (120 - inv * w), "B25 five-walk correction")
        single = max(scores) if single is None else max(single, max(scores))
        need(v < 0, "B25 orbit strictly negative")
        worst = v if worst is None else max(worst, v)
    say("[B25] triangle-free and #C_5 <= N^5/%d: D_2 <= N^2/25  EXACT (279 orbits, max symmetrized Phi %d)" % (10 * inv, worst))
    say("   strict for N >= 1; max single-ordering score %d, so only the 120-sum is negative" % single)
    OUT["B25"] = {"nu": [nu, 1], "nu_positive": True, "statement": "triangle-free, #C5 <= N^5/%d implies D_2 <= N^2/25" % (10 * inv),
                  "threshold": [1, 10 * inv], "old_threshold": [1, 60000],
                  "max_symmetrized_phi": worst, "max_single_ordering_phi": single, "sha256": CERTS["B25"][0]}


def tradeoff(S):
    c = load("TR")
    al = Q(*c["alpha"])
    ncol, tab, one, lam = prepare(c, "TR")
    l0 = None
    keys = set()
    for b, t in enumerate(c["types"]):
        if c["info"][b][0] == 3:
            x = Q(lam[b], aut_orbit(t))
            l0 = x if l0 is None else min(l0, x)
            keys.add(tuple(sorted((t[0][1], t[0][2], t[1][2]))))
    allt = {tuple(sorted(x)) for x in itertools.product(range(3), repeat=3)} - TF_RULES
    need(keys == allt, "TR covers every root type")
    need(l0 > 0, "TR weights")
    for g in S:
        n122 = sum(tuple(sorted((g[x][y], g[y][z], g[x][z]))) == (1, 2, 2) for x, y, z in itertools.combinations(range(5), 3))
        # Z(G) >= l0. If F = D_2/N^2 <= 1/49 the claim is immediate because S >= 0. Otherwise
        # 49F - 1 > 0, so Z(G) may be replaced by l0: E Phi_Sigma >= 960 (49F-1) l0; S = E n122/30
        v = sum(phi_orderings(g, ncol, tab, one)) - 960 * 49 * al * l0 * Q(n122, 30)
        need(v <= 0, "TR orbit inequality")
    sstar = Q(24, 1225) / al
    say("[TR] triangle-free: D_2/N^2 <= 1/49 + %s S, S = P[xy edge, z has a common neighbour with x and with y]  EXACT" % al)
    say("   hence S <= %s implies D_2 <= N^2/25; the C_5 blow-up has S = 2/25 and forces slope >= 12/49" % sstar)
    need((Q(1, 25) - Q(1, 49)) / Q(2, 25) == Q(12, 49), "slope floor")
    need(al >= Q(12, 49), "slope above floor")
    OUT["TR"] = {"statement": "triangle-free: D_2/N^2 <= 1/49 + alpha S", "alpha": [al.numerator, al.denominator],
                 "slope_floor": [12, 49], "S_threshold_for_1_25": [sstar.numerator, sstar.denominator], "sha256": CERTS["TR"][0]}


# ---------------------------------------------------------------- lenses
def obstruction_lower_colours():
    """Sharp three-point colour barrier. A rule reads three pairwise colours. If every positive
    colour is at most c, a closed walk through three points has length at most 3c, so C_{2k-1}
    cannot be excluded by any three-point rule when 3c < 2k-1. Conversely 3c >= 2k-1 (with
    c <= k-1) is realised by a triple of pair distances on C_{2k-1}. Both directions are
    checked directly on the cycle, so c_min(k) = ceil((2k-1)/3) is verified, not assumed."""
    rows = []
    for k in range(3, 11):
        n = 2 * k - 1
        trip = {}
        for x in range(n):
            for y in range(n):
                dx, dy, dz = (min(t % n, (-t) % n) for t in (x, y - x, y))
                if min(dx, dy, dz) > 0 and dx + dy + dz == n:
                    key = tuple(sorted((dx, dy, dz)))
                    trip[key] = key
        need(len(trip) > 0, "C_%d has a closed three-point walk of length %d" % (n, n))
        best = min(trip, key=lambda t: (t[2], -t[0]))
        cmin = best[2]
        need(cmin == (n + 2) // 3, "c_min(%d) = ceil(%d/3)" % (k, n))
        need(3 * (cmin - 1) < n <= 3 * cmin, "barrier is sharp at k = %d" % k)
        direct = k - 2 >= cmin
        need(direct == (k >= 5), "k-2 positive colours detect C_%d iff k >= 5" % n)
        rows.append([k, n, cmin, list(best), direct])
        say("   k=%d: C_%d needs positive colours up to c_min=%d, first triple %s; k-2 positive colours already detect it: %s"
            % (k, n, cmin, best, direct))
    OUT["colour_barrier"] = {
        "statement": "positive colours at most c: 3c < 2k-1 means no three-point rule excludes C_{2k-1}; c_min(k) = ceil((2k-1)/3)",
        "columns": ["k", "n=2k-1", "c_min", "minimal triple", "k-2 positive colours already detect C_n"],
        "rows": rows}


def poly_sign(co, x):
    v = Q(0)
    for a in co:
        v = v * x + a
    return v


def microscope():
    rows = []
    # minimal polynomials of cos(pi/n), checked by an exact sign change
    data = {5: [4, -2, -1], 7: [8, -4, -4, 1], 9: [8, 0, -6, -1]}
    for n, co in data.items():
        lo, hi = Q(7, 10), Q(1)
        # largest root: polynomial positive at 1; bisect on sign, monotone to the right of 7/10
        need(poly_sign(co, lo) < 0 < poly_sign(co, hi), "bracket cos(pi/%d)" % n)
        d = [a * (len(co) - 1 - i) for i, a in enumerate(co[:-1])]
        need(poly_sign(d, lo) > 0 and (len(d) < 3 or Q(-d[1], 2 * d[0]) < lo), "monotone")
        for _ in range(40):
            mid = (lo + hi) / 2
            if poly_sign(co, mid) < 0:
                lo = mid
            else:
                hi = mid
        # Hoffman: D_2/N^2 >= (d + lambda_min)/(4n) with d = 2, lambda_min = -2 cos(pi/n)
        slo, shi = (1 - hi) / (2 * n), (1 - lo) / (2 * n)
        two = Q(n - 4, n * n)
        need(shi < Q(1, n * n) <= two, "ordering of bounds at n = %d" % n)
        fl6 = (slo * 1000000).numerator // (slo * 1000000).denominator
        need(Q(fl6, 1000000) <= slo and shi < Q(fl6 + 1, 1000000), "displayed bracket contains the value")
        s6 = "%d/1000000" % fl6
        rows.append([n, s6, [1, n * n], [two.numerator, two.denominator]])
        say("   C_%d: spectral lower bound in [%s, +1e-6), truth 1/%d, neighbourhood-cut average %s" % (n, s6, n * n, two))
    need(Q(5 - 4, 25) == Q(1, 25), "2-cut average is tight on C_5")
    need(Q(3728561333, 80150983996) > Q(93, 2000) > Q(1, 25), "order-six wall")
    say("   order-6 wall at k=2: only the comparison 3728561333/80150983996 > 93/2000 > 1/25 is checked here")
    OUT["microscope"] = rows


def odd_girth(adj):
    n = len(adj)
    best = None
    for s in range(n):
        d = {(s, 0): 0}
        q = [(s, 0)]
        for v, p in q:
            for w in adj[v]:
                if (w, 1 - p) not in d:
                    d[(w, 1 - p)] = d[(v, p)] + 1
                    q.append((w, 1 - p))
        if (s, 1) in d and (best is None or d[(s, 1)] < best):
            best = d[(s, 1)]
    return best


def d2(adj):
    """Exact minimum number of monochromatic edges: frontier dynamic programme."""
    n = len(adj)
    left = set(range(n))
    done = set()
    front = []
    states = {(): 0}
    while left:
        def cost(v):
            nf = [u for u in front + [v] if any(w in left and w != v for w in adj[u])]
            return (len(nf), -sum(w in done for w in adj[v]), v)
        v = min(left, key=cost)
        left.discard(v)
        done.add(v)
        nb = [i for i, u in enumerate(front) if u in adj[v]]
        nf = front + [v]
        keep = [i for i, u in enumerate(nf) if any(w in left for w in adj[u])]
        new = {}
        for st, c in states.items():
            ones = sum(st[i] for i in nb)
            for s in (0, 1):
                k = c + (ones if s else len(nb) - ones)
                t = st + (s,)
                t = tuple(t[i] for i in keep)
                if t not in new or new[t] > k:
                    new[t] = k
        states = new
        front = [nf[i] for i in keep]
    return min(states.values())


def graph(n, edges):
    a = [set() for _ in range(n)]
    for u, v in edges:
        need(u != v, "loop")
        a[u].add(v)
        a[v].add(u)
    return a


def circ(n, S):
    return graph(n, [(i, (i + s) % n) for i in range(n) for s in S])


def gp(n, r):
    return graph(2 * n, [e for i in range(n) for e in ((i, (i + 1) % n), (i, n + i), (n + i, n + (i + r) % n))])


def kneser(n, k):
    V = [frozenset(x) for x in itertools.combinations(range(n), k)]
    return graph(len(V), [(i, j) for j in range(len(V)) for i in range(j) if not V[i] & V[j]])


def coxeter():
    fano = {frozenset(((i) % 7, (i + 1) % 7, (i + 3) % 7)) for i in range(7)}
    V = [frozenset(x) for x in itertools.combinations(range(7), 3) if frozenset(x) not in fano]
    return graph(28, [(i, j) for j in range(28) for i in range(j) if not V[i] & V[j]])


def screening():
    clebsch = graph(16, [(x, x ^ m) for x in range(16) for m in (1, 2, 4, 8, 15)])
    fam = [("C_5", circ(5, [1])), ("Petersen", gp(5, 2)), ("Clebsch", clebsch), ("Mobius ladder M_8", circ(8, [1, 4])),
           ("Grotzsch-type circulant C_13(1,5)", circ(13, [1, 5])),
           ("C_7", circ(7, [1])), ("GP(7,2)", gp(7, 2)), ("Mobius ladder M_12", circ(12, [1, 6])),
           ("C_17(1,4)", circ(17, [1, 4])), ("Coxeter", coxeter()), ("Kneser KG(7,3)", kneser(7, 3)),
           ("C_9", circ(9, [1])), ("Mobius ladder M_16", circ(16, [1, 8])), ("C_21(1,8)", circ(21, [1, 8])),
           ("C_25(1,7)", circ(25, [1, 7])), ("GP(9,2)", gp(9, 2)), ("GP(13,5)", gp(13, 5)),
           ("C_11", circ(11, [1])), ("Mobius ladder M_20", circ(20, [1, 10]))]
    rows = []
    for name, a in fam:
        og, d, n = odd_girth(a), d2(a), len(a)
        r = Q(d, n * n)
        cap = Q(1, og * og)
        need(r <= cap, "conjectured cap at " + name)
        eq = r == cap
        need(eq == (name in ("C_5", "C_7", "C_9", "C_11")), "equality only at the cycle: " + name)
        rows.append([name, n, og, d, [r.numerator, r.denominator], [(r / cap).numerator, (r / cap).denominator]])
        say("   %-34s n=%2d odd girth %2d  D_2=%2d  D_2/n^2=%-8s ratio to cap %s" % (name, n, og, d, r, r / cap))
    OUT["screening"] = rows


LAW5 = [
    ["MaxCut / signed cycles (all-negative signature)", "EXACT_ISOMORPHISM",
     "D_2(G) = |E| - MaxCut(G) = frustration index of the all-negative signed graph = (min H + |E|)/2 for H = sum over edges of s_u s_v with s = +1 or -1"],
    ["Brouwer gap, k = 3", "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION",
     "both are quadratic-form certificates, but the spectral form of the cycle blow-up gives (1 - cos(pi/n))/(2n) < 1/n^2, so this particular eigenvalue bound does not recover D_2; no claim is made about other spectral methods"],
    ["binary / ternary weight quantization", "REJECTED_VOCAB_SMUGGLING",
     "the states 0, 1, 2 are probabilities of a random side given a pattern, not quantized weights; no map preserving the objective is known"],
]


def maxcut_identity():
    # exact check of the identity on all 64 labelled graphs with 4 vertices
    E = list(itertools.combinations(range(4), 2))
    for mask in range(64):
        e = [E[i] for i in range(6) if mask >> i & 1]
        sig = min(sum(1 for u, v in e if (s >> u & 1) == (s >> v & 1)) for s in range(16))
        ising = min(sum((1 if (s >> u & 1) == (s >> v & 1) else -1) for u, v in e) for s in range(16))
        need(sig == d2(graph(4, e)) and 2 * sig == ising + len(e), "signed-graph identity")
    say("   D_2 = |E| - MaxCut = frustration index = (min H + |E|)/2, H = sum s_u s_v: checked on 64 graphs")


def law5():
    for r in LAW5:
        say("   %s: %s" % (r[0], r[1]))
    OUT["law5"] = LAW5


NUMERIC_ONLY = {
    "note": "unverified floating-point solver output from the discovery phase; proves neither feasibility nor impossibility",
    "order4_k4": "margin +2.97e-4 at 1/60, -1.58e-2 at 1/70: no four-point certificate found at 1/70",
    "order4_k5": "margin -1.08e-2 at 1/81: no four-point certificate found at 1/81",
    "order4_k6": "margin -1.43e-2 at 1/121: no four-point certificate found at 1/121",
    "order5_k5": "3632 orbits, 22 blocks, largest 66",
    "B25": "margin +1.4e-5 at 1/5050, -2.0e-6 at 1/5000 (closed 5-walk density): no certificate found at 1/50000 for #C5",
    "slope": "solver reported infeasible at slope 0.332 and feasible at 0.3495; floor 12/49 not reached; not an impossibility proof",
}


def verify_all():
    """Run every check; return the receipt as bytes."""
    OUT.clear()
    need(set(CERTS) == set(SPEC), "certificate set")
    say("== U-1 / U-2: cycle theorems (U-1), degree stability (U-2)")
    cycle_theorem(3, "K3")
    cycle_theorem(4, "K4")
    say("== U-1: sharp three-point colour barrier")
    obstruction_lower_colours()
    say("== U-2: equality classification, finite steps")
    equality_classification()
    say("== U-2: dual microscope")
    microscope()
    say("== U-3: five-cycle threshold and trade-off")
    S = tf_structures()
    theorem_b_plus(S)
    tradeoff(S)
    say("== U-4: max-cut form and antipode screening")
    maxcut_identity()
    screening()
    say("== U-5: cross-pillar audit")
    law5()
    OUT["falsified"] = FALSIFIED
    OUT["numeric_only"] = NUMERIC_ONLY
    return (json.dumps(OUT, indent=1, sort_keys=True) + "\n").encode("ascii")


def check_receipt(found, expected):
    """The receipt on disk must be strict integer JSON and equal the recomputed one."""
    strict_json(found, "receipt")
    need(found == expected, "receipt on disk differs from the recomputed receipt")


# ---------------------------------------------------------------- tamper self-test
def pack(raw):
    return base64.b85encode(zlib.compress(raw, 9)).decode("ascii")


def tamper_cases():
    """(label, certificate, kind, change, expected message). Kinds: 'data' edits the decoded
    object and 'text' the JSON text, both with a recomputed digest, so the digest cannot help;
    'stale' is 'data' with the old digest; 'digest' edits the stored (digest, payload) pair."""
    def put(*path):
        value, path = path[-1], path[:-1]

        def f(c):
            for q in path[:-1]:
                c = c[q]
            c[path[-1]] = value(c[path[-1]]) if callable(value) else value
        return f

    def swap(old, new):
        def f(t):
            need(t.count(old) == 1, "self-test anchor " + old)
            return t.replace(old, new)
        return f

    def both(*fs):
        def f(c):
            for h in fs:
                h(c)
        return f

    def drop(*path):
        def f(c):
            for q in path[:-1]:
                c = c[q]
            del c[path[-1]]
        return f

    def repeat_column(c):
        for row in c["R"][0]:
            row[1] = row[0]

    def repeat_cut(c):
        c["cuts"][1] = list(c["cuts"][0])

    def bump_222(c):
        # this root type occurs in the tight cycle patterns, so there is no slack to absorb +1
        b = c["types"].index([[0, 2, 2], [2, 0, 2], [2, 2, 0]])
        next(row for row in c["cuts"] if row[1] == b)[0] += 1

    k81 = '"kap":81'
    return [
        ("digest altered", "K4", "digest", lambda d, t: ("0" * 64, t), "sha256"),
        ("payload altered, digest kept", "K4", "digest",
         lambda d, t: (d, pack(zlib.decompress(base64.b85decode("".join(t.split()))) + b" ")), "sha256"),
        ("payload truncated", "K4", "digest", lambda d, t: (d, "".join(t.split())[:-10]), "payload encoding"),
        ("payload not base85", "K4", "digest", lambda d, t: (d, '"' + t), "payload encoding"),
        ("float 81.0", "K4", "text", swap(k81, '"kap":81.0'), "non-integer JSON number"),
        ("exponent 81e0", "K4", "text", swap(k81, '"kap":81e0'), "non-integer JSON number"),
        ("NaN", "K4", "text", swap(k81, '"kap":NaN'), "non-integer JSON number"),
        ("Infinity", "K4", "text", swap(k81, '"kap":-Infinity'), "non-integer JSON number"),
        ("duplicate key", "K4", "text", swap(k81, '"kap":81,"kap":81'), "duplicate JSON key"),
        ("trailing text", "K4", "text", lambda t: t + "0", "malformed JSON"),
        ("float in a matrix", "K4", "data", put("P", 0, 0, 0, lambda x: Marker(str(x) + ".0")), "non-integer JSON number"),
        ("boolean cut state", "K4", "data", put("cuts", 0, 2, 1, False), "cut states"),
        ("boolean in a basis", "K4", "data", put("R", 0, 0, 0, True), "basis dimension"),
        ("negative nu", "B25", "data", put("nu", -1), "header nu"),
        ("boolean nu", "B25", "data", put("nu", True), "header nu"),
        ("string header", "K4", "data", put("kap", "81"), "header kap"),
        ("null matrix entry", "K4", "data", put("P", 0, 0, 0, None), "matrix dimension"),
        ("payload is a list", "K4", "text", lambda t: "[" + t + "]", "payload is an object"),
        ("missing key", "K4", "data", drop("keep"), "key set"),
        ("unknown key", "K4", "data", put_new("extra", 1), "key set"),
        ("bound constant", "K4", "data", put("kap", 82), "header kap"),
        ("colour count", "K4", "data", put("ncol", 3), "header ncol"),
        ("five-cycle constant", "B25", "data", put("inv", 5000), "header inv"),
        ("trade-off slope", "TR", "data", put("alpha", [1, 3]), "header alpha"),
        ("matrix row missing", "K4", "data", drop("P", 0, 5), "matrix dimension"),
        ("matrix row short", "K4", "data", drop("P", 0, 5, 0), "matrix dimension"),
        ("basis row missing", "K4", "data", drop("R", 1, 0), "basis dimension"),
        ("basis row short", "K4", "data", drop("R", 1, 0, 0), "basis dimension"),
        ("basis rank deficient", "K4", "data", repeat_column, "full column rank"),
        ("matrix list short", "K4", "data", drop("P", 0), "matrix count"),
        ("info dimension", "K4", "data", put("info", 0, 3, 38), "info entry"),
        ("root type altered", "K4", "data", put("types", 0, 0, 1, 1), "root type"),
        ("flag removed", "K4", "data", drop("flags", 0, 0), "flag list"),
        ("flag altered", "K4", "data", put("flags", 0, 0, 5), "flag list"),
        ("retained block repeated", "K4", "data", put("keep", 1, 0), "retained blocks"),
        ("retained block out of range", "K4", "data", put("keep", 13, 14), "retained blocks"),
        ("one-root block dropped", "K4", "data", both(drop("keep", 13), drop("P", 13), drop("R", 13)), "one-root block"),
        ("cut removed", "K4", "data", drop("cuts", 0), "cut count"),
        ("cut repeated", "K4", "data", repeat_cut, "repeated cut"),
        ("cut state 3", "K4", "data", put("cuts", 0, 2, 0, 3), "cut states"),
        ("cut state missing", "K4", "data", drop("cuts", 0, 2, 0), "cut states"),
        ("cut on the one-root block", "K4", "data", put("cuts", 0, 1, 13), "cut block reference"),
        ("cut multiplier zero", "K4", "data", put("cuts", 0, 0, 0), "multiplier positive"),
        ("cut multiplier negative", "K4", "data", put("cuts", 0, 0, lambda x: -x), "multiplier positive"),
        ("matrix asymmetric", "K4", "data", put("P", 0, 0, 1, lambda x: x + 1), "symmetric"),
        ("diagonal negated", "K4", "data", put("P", 0, 0, 0, lambda x: -x), "leading minor"),
        ("diagonal +1, digest kept", "K4", "stale", put("P", 13, 0, 0, lambda x: x + 1), "sha256"),
        ("diagonal +10^9", "K4", "data", put("P", 0, 0, 0, lambda x: x + 10 ** 9), "K4 orbit inequality"),
        ("slack: K3 multiplier doubled", "K3", "data", put("cuts", 0, 0, lambda x: 2 * x), "K3 orbit inequality"),
        ("slack: K4 multiplier doubled", "K4", "data", put("cuts", 0, 0, lambda x: 2 * x), "K4 orbit inequality"),
        ("slack: K4 type 222 multiplier +1", "K4", "data", bump_222, "K4 orbit inequality"),
        ("slack: B25 nu scaled", "B25", "data", put("nu", lambda x: 1000 * x), "B25 orbit"),
        ("slack: TR multiplier scaled", "TR", "data", put("cuts", 0, 0, lambda x: 1000 * x), "TR orbit"),
    ]


class Marker(str):
    """Self-test only: text written into the JSON without quotes."""


def put_new(key, value):
    def f(c):
        c[key] = value
    return f


def dump_marked(c):
    marks = []

    def walk(x):
        if type(x) is Marker:
            marks.append(str(x))
            return "@%d@" % (len(marks) - 1)
        if type(x) is list:
            return [walk(v) for v in x]
        if type(x) is dict:
            return {k: walk(v) for k, v in x.items()}
        return x
    t = json.dumps(walk(c), separators=(",", ":"))
    for i, m in enumerate(marks):
        t = t.replace('"@%d@"' % i, m)
    return t


def quietly(name):
    """Full check of one certificate, output discarded and receipt state restored."""
    lines, state = [], dict(OUT)
    global say
    keep_say, say = say, lines.append
    try:
        if name in ("K3", "K4"):
            cycle_theorem(int(name[1]), name)
        else:
            (theorem_b_plus if name == "B25" else tradeoff)(tf_structures())
    finally:
        say = keep_say
        OUT.clear()
        OUT.update(state)


def rejected(action, label, fragment):
    try:
        action()
    except RuntimeError as exc:  # any other exception type is a self-test failure
        need(fragment in str(exc), "self-test %s: unexpected reason %s" % (label, exc))
        say("   rejected  %-34s %s" % (label, exc))
        return
    raise RuntimeError("FAILED: self-test accepted " + label)


def self_test(receipt):
    say("== tamper self-test (digests recomputed except in the digest cases)")
    count = 0

    def run(name, kind, change):
        old = CERTS[name]
        try:
            if kind == "digest":
                CERTS[name] = change(*old)
            else:
                c = strict_json(zlib.decompress(base64.b85decode("".join(old[1].split()))), name)
                if kind in ("data", "stale"):
                    change(c)
                    raw = dump_marked(c)
                else:
                    raw = change(json.dumps(c, separators=(",", ":")))
                raw = raw.encode("ascii")
                CERTS[name] = (old[0] if kind == "stale" else hashlib.sha256(raw).hexdigest(), pack(raw))
            quietly(name)
        finally:
            CERTS[name] = old

    for name in SPEC:
        run(name, "data", lambda c: None)
    say("   control: all four re-encoded, unmodified certificates accepted")

    def nudge(c):
        c["P"][13][0][0] += 1
    run("K4", "data", nudge)
    say("   control: K4 diagonal +1 with a new digest accepted: it is a different but valid certificate")
    for label, name, kind, change, fragment in tamper_cases():
        rejected(lambda: run(name, kind, change), name + " " + label, fragment)
        count += 1
    for label, action, fragment in (
            ("division 7/2", lambda: exact_div(7, 2), "remainder"),
            ("receipt value altered", lambda: check_receipt(receipt.replace(b"2942", b"2941"), receipt), "differs"),
            ("receipt float", lambda: check_receipt(receipt.replace(b"2942", b"2942.0"), receipt), "non-integer"),
            ("receipt truncated", lambda: check_receipt(receipt[:-3], receipt), "malformed JSON")):
        rejected(action, label, fragment)
        count += 1
    say("SELF-TEST PASSED: %d of %d tampered inputs rejected with RuntimeError" % (count, count))


def main():
    ap = argparse.ArgumentParser(description="Exact verifier, Erdos 23 neighbours", allow_abbrev=False)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check-only", action="store_true", help="read-only; the JSON receipt must exist and match")
    mode.add_argument("--write-cert", action="store_true", help="write the JSON receipt after all checks pass")
    mode.add_argument("--self-test", action="store_true", help="also check that tampered inputs are rejected")
    args = ap.parse_args()
    receipt = verify_all()
    path = os.path.join(HERE, RECEIPT)
    if args.write_cert:
        with open(path + ".tmp", "wb") as fh:
            fh.write(receipt)
        os.replace(path + ".tmp", path)
        say("receipt written")
    elif os.path.exists(path):
        with open(path, "rb") as fh:
            check_receipt(fh.read(), receipt)
        say("receipt on disk matches (read-only)")
    else:
        need(not args.check_only, "receipt file is missing")
        say("receipt on disk absent (read-only; use --write-cert to create it)")
    if args.self_test:
        self_test(receipt)
    say("receipt sha256 " + hashlib.sha256(receipt).hexdigest())
    say("ALL CHECKS PASSED")


FALSIFIED = [
    "k-2 positive colours cannot exclude C_{2k-1} at k = 5, 6 (false: (3,3,3) on C_9 and (3,4,4) on C_11; only c < ceil((2k-1)/3) is blocked)",
    "the four-colour five-point lift stops short of 1/81 (it is exact)",
    "the least-eigenvalue bound is tight on odd cycles (strictly below 1/n^2 for n = 5, 7, 9)",
    "neighbourhood-cut averaging is tight beyond k = 2 (it gives (n-4)/n^2 on C_n; n = 7, 9)",
    "a non-cycle graph in the screened list reaches 1/(odd girth)^2",
]

CERTS = {
    'K3': ('4ef3c8989d23ac8cb9118ecedacfb469e3c973ea49eb0da34fb7b66214d9f164', (
        'c-pm`+m0-`aYg@Sp0feoFZv3@uLtuW2qVL=APKPaU>N>)uN_%k8LTdL)xgI%wx&9ZNyc@@4wBvf{mZ}n@`oQkexy*!s3W9ye3Y6}o_(}-#MWZ#'
        'rRBUn9wqgXYs!9ve_BRtqqe?%?fUo;6GP@4dAyu$_u93bd)i~|E#{tnJ$`sGN*k&5+ER?i$Cxdb8gk{`Hd_m=_R8}(GNObr2Np?TMt%&n9Fq~V'
        'mBK6~wv>DO=EauljI;MPkIE`D_t?tI={9f0lmf40<mCs{Vumiqq||HbDHbW}J?3<)ar7ESdeDY(qo$TdI?9-}cWj2s1_sTk2DvQ9T0=~6`(8w<'
        '7>fLxYC{dAdOh3o*FNwGhOCUnsu_X#|B0E(?4i_}A6&Uuev$8T@!iCWuf3Z#u5^A_hHqTC40pb|)^|>GOD@wbuJpmah<i8weeN7$X_y$>K3IJ8'
        '5yog$LgiU=YPp3)*cNgiXD~WrLJ1*H7O)KKxeY)ePVcW}5S~e?j>wSC%rlLW;}LU7iIsDhN8-KFLTJobk+RK@`Z!uclu~1T2wLyOD~P=7oO&*-'
        'omF;0d#T_DKMPu~tq)1Jv=2|WpqtJIt@Gs-4}Lc9VCOU^=;Gp?FBktUj(zS+=QHo8Wg6!+=WXxe#g}(1b}{Y~-zA&Z!aHqwUIQtaNTvr2bh3D{'
        'VnmHpLamGIymqDY4B6YNG^=EmA2OF4;-9ye0??4&#i1RXya5|eA?zuZyoGBU0Q*Tew1Ja1K;tQbZII+0VA~_uJ2-S{>NHxk@U*}$<&5Di@Jv&u'
        'omYCN>9UMd!dt-U^I#2U0I#X%NzU;Oy;kaR&El)|^4uq$i%zfBQWl6YjNRj0OZ}pYPs#N;updjXcikBOJSzD^DkZ#CVK#;0Wl7jnrd_FcS+Sm%'
        'rvH0|*;R=*iox^Jv@H_v)U0i7`Uw?gS0&yk2fO05DHHG1tX*w-qr$v|qi2xv4s`5cYy&E<(QS)lKM9U@kn#?6?4WE1Depks9?IT=Bj2#Pw$4SU'
        '3&jQW?-A!C`*{d29$%90X$Ws7+`sCg+?!@0NzSngXYr8e+~Yjr(Qk41bH}bF&^h_JV|P>T-*p-;4qqI5-*fOB>cZ*e={*75_t&$#6*uo(pPU3Q'
        'W_tdPTgg2o!&y)S_gD1#fz`&$AVohqwgZ?(qU8%QW4Bt28e!NOOV@@>XtCpG5w#HbX(TOLC;yp56S3I=H$nj9?zPMudjmu8Cv!1zkqjD0nN0YX'
        'B0Q4W_r7-N1Dnj=syyC$BF+asIX*I?lvxO6)`_iVz^xUj*JGOaEj7JT22t5dB776*nu!H_Jt?9xP6x_ro`e-zLjdr2L?p6`F*Oj^q(mN)%A3JS'
        'LKa~XID~RLN0baC($wNTAV|XMz=!a<Vl71tsZt0aOd~;RDzTVr5<Nt1qYGbansFc!UP2HO5NI}wfY5=0!5o%)&LN9U7EvexJz?W9v>O(4#a>CR'
        '3+B!ELnVhOkYjke9|JvGV^BGGQ(=L)@_v#l2>*Htp6jTjqkc%dLs4ngOk9!i;F`-IUJNpJ5Edm!yhyf!Pk3J7%?K5uCYkIr^^!44@fn4ItdM)I'
        'xntNkTLK@HMHo3E^B8puljsUiA0UfcoG}(D5HBD?l&C!fWFVwWh)@S|0OTmsshlB-RZZq*R+gIRiXUk6kgbwwtq?Qvo6C|VNPTR0k9bR5GUO0C'
        '6}{!y48n;>ehT>j<%Vz|i?E^u=z@0$3Pd1u8Hz-5B|qUOB)W3-Ay2OG^ii=o<8FsV2odd^n*xEAOUYOXG*$AJIQc*E=`w&*w6WH|b*3sXpk^HK'
        '4jN0k`Yc(Z(*=d|hc|^6qJi~TkCaf}D#J)It<~^(?08PNG#dXVhLYDDb~()Ond&pd1*VUQ#T}O&ya<(KBCT=}QKCN2K<@Ii6GKqChA0bmE|_&e'
        '#gd|HZd`G>gv5h0E;~3e#AS%WqzRZw*%L{!5>2X47+=uSgVur-K1+Ru_}E;c!aKwnWRU|2v1+RwrZcUsAqPRti}G85OT)(Glz}5?>eA-vhgc0}'
        '?((ev3^r7#Q_GV;3zfxY-#x8l33*$Lgl7_kAw_y5F^f@ToQR>B8@ddKk_BP?nJA4j6%i~aUhfRim~J$Nssr(g$|<G92(?)c4yBpuDyF(NLVz_A'
        'K0H_&uE^TFo)y1JdwDDKD3ek{)CzKmCvY%=^3a~+JMDB;ffbGv7lXy(mmqK9y9OrY!{Vo80c{cSD_D)-!yHrTSQWe8#9oEi_>b*|l~scn=zIX<'
        'DM=BalF>u?CW6_jx*X%!S$W3S5I-V^Nu!cJsk{)zRg@Q!OQb|;nThTxwx^G*3@4PR$VsL^0go*5t41szlq&54Ci-U}h@57X)iGQ9Z$0LHu{ddK'
        '|Gme4x?{ev|HfmBFPx9I_TM_}CpczJU2j`2n)iScAN&AFG~UvhQeDcFh4~>*c{`}Es0;y$85qM4f*;nea!g}!YEp-)YrCma#ANCT0}(u8tBG`Q'
        '4GRgp$`3%4HNf=XL5%KXLh`9*eo$#6_+HaRi$%Y!=sR71rb-Snm)Q29v1G#%OkO~*hNx}}#ES|H=0G9HoQ`lP7@`9`N<9J@KHAJw^nZ|+iE)Xu'
        'SdCZ72I^{yDxi+13NeY%C#9XLGezN4=OAEVXmdt^=j(w>P#@n5qPm1|HeMa!RVaKd?lo(9P=R^}bDUFkQO1PhSjnO4;p{F~6w#$hGDqM51t{*c'
        '>0kofgplgW=N^StAw9Tf>xHe~*1&SE+IeB?w*MFR?7Xmb+v1bOSI@n$b=yyKkEa&C066@7{@A6k`?#2S5%T%-sC{%$D4XmA24#WPK?Xr3WG~T-'
        '0Phvs<2iH~>z_n9WW7G7Y2t{HFJB)1ch5ZrEuVdycr$Om@H)ha3kSuW2v0ba{?CSV6>?D2niy@UR5VZvNAQ-@)S|%`xpNiR6|m<|9fW!`^+E1J'
        'Wc%Ei--#Yell@yNwlUX;ZzK6IX*wnX<52HJijssUlm8^8jybr(`~2x6^t&Hie!A%1J@#?qjeeJ$euqq*LCHlXR=Ras&KT)rXz_~eLtJ#)QJ#x2'
        'Jbn0BudW{)s<@nd{&b0TA1L15PHY@CSSBiE1U@Cup2`nbAK<x~BRjjtzSKVa;2_aM$~RwJ*}8<f3mI>DufkEZv&x*U-S!yqa;CK$wxbvLq(cv6'
        'r`^rzY>tJsIG^57Ux2A2Ynvk*6=jt?ZJ$Dcj^<g12*5`XaBI_u{2p}S&{Q32=+rLKqDv(}J7}k38tAyiX=ejOD#vl264FF7c~FT7$j^e+zUhq0'
        ')Tn_wXsa<)n3JGkHGU))Z4VLCk^F`cBq@H!LfUHr{*iy$hB8I7RjN-DU@W@(<ugl9;Mq2=0B=>LWC)1HS~}Tz2SHAH8;Ub4i|7;y6hn6sir7%w'
        'jTLo#qn&M;LE8%jBT~AsbLnOiZ}(Mow>Y7y<0JB#X?1+SXJf}`7~l-a&cRrqqn-H!yI=_IQYD2>L@Yxp0B*DvwNa=NtgDI1j!wMGz0p^_-P+os'
        'qFZ6bq)hEyd$LU}V$vQXFfq=9p~OPOikevfQ%4|DPFYyA^>4>B9l)&hEV3@(7LR+IFN*uck%&r3*1;vRmP*8ii277AmTZU1+Q6NGoU$t)06DAy'
        'Br(mSof{Fo79>}^F9El>{BCxyxL-RdUx76&tiz~Iq~V-%k6N29Or|di^+V@FZJM|M)tK1JoO9)xi}fYgyvtXsd(D@{yBf@Zz~kJ?6LY~M)JjN{'
        'PCdm|z?iPWXnUwW&zDT|vF_u|dE6U)(c3Q#<!K4eR*Q=cuZyyRUH<|4@Oo8@c#QE$?(=Mk^(EdGk9(_o#h2A*2qG|;8rfmlVu0sHkwdrzVtksr'
        'Ok09|2{-R@XLYZ*Uz#p}NlWfH_C$Hx5T@qHR^$V+j$*|_tOyCmfpTSZ0k8H%Z8QxkkDGQsN4CeQqIj@^3jKudg`{|A60DbRM-qublTLz*m7#Eq'
        '(2gSoOxs_GOr8weTQ9^t8KLNLV#Q#Etg8bMBbnMT6!rUnU_fw5sH~IWQM6I2Jy*Wac{(=I^(CDep8bTj54CBTEp4(zPtqMAk`J>{n$3oIzGgzf'
        'wvBM9x^wBG)8as{V7JGR54p~*aBny-V1-~*ZH_C_#iZb53br9^(wPhNgejXHrchP7HiWIw&k};dqEyhvb5=Cb<w0k72cs~UXhKN^0|jWdSag9b'
        '1aZ1*_cbfTg?ZFiId6KSIjN?2iuk*AZpd7yFR<-Hd&Gi-WYSbar)iq<q{^bv_K<r~4BBx3CV-s_Uyg?Df^{cHi?DxjTwR0!k7t%3_$R~hns(^z'
        'O5YW1i%Tz~Ez;5c8n6YGT|0HxMGD;pA@4D*5g~z>EeH#QD$yxJD-ZcU7CRnM!B9ILbn0cynDmB1cO5!6QDjOj6h-F~=$@z9^hyOEZ_cNy>6~yA'
        'b)|MajU6#!(lYvist#y&rmf-@hSWUAQ(gP-vYxm#?xMjxpe4$9vgn}M01E@IKBTWs7HHy6o8B|kXM+#9#j(zGi*)BUeb+|U(R7MEWtg**D4oP;'
        'XIUf{MAt++bz}izg56?C;CQ#2I_g=~<zW~;(a58y<-G@zC0Sic__%YfU2NyX16XBsg0dLIVMmN0BQcnAiQpnoiCi8@EGCLnO>CpPWm$~?R%#+N'
        'Ix8hZRPG(hT|nZq)n$YWI`7lPY)&xU*BIh?x`3vu63Cy$YFJcId9uo&vryd{v9#1~#-xr;I~gJ}$-wgj`i{U0$~h=m@^wiHA9N3Xy-epNj0mVB'
        'wU`vkIwXT)iQAAOq5|rM#sQ3qG6svUqJFW(TlQZ?V!>gDb`DUMr1eSR!*21cH=vh}P71)z&=RZ6bmc-%ojPYF1+Du~uMbgDBWFpq6tSyHTv+Vj'
        'ZUGdRu}ez0pj&+F47Z2|X`4FLJ$JUyTRVE%+0vB^HO}+gmcG|lU%*_USh4s5I|nCAzAh=@18;HbVmBw9j6fG~9;#w?y5V`c{$Bo<>gwv4uM`f7'
        'J=i%gap~$(!pEEQr!$(9ipIYrmG*YyO>qj>p>4XGpgqRST#7?%N6(YYciLrDI+gR_hb7eZ*sd71w5wWl^6<Ubt#7#IX;_X<yp{7lB3O`&^rjkh'
        'gk7xNsybFcN700-9f4pDDk8YZeKtjxIBp)C76B!^bnsr+%|&<~Q7b>I??h^%6xHC`@a)@UULPmPHH9uLMiu8`huY%B367yc2oxi!Hb7yj)bg`4'
        '@K$m9T%!0{!2GUTak@kRpB0ow`_&{Od+G%IgpIpxomHGhmnd$IY-~pXYn^M=ofq-+yL+5nFQYhRoD^;b^;*Mh-7IPd7j1^-VVfmcL5JM~m5Y$m'
        ')}K-f#7alk-7(uhNV;03O)9VnKn8e49N{@a>}+>Tt8Og@rBvlL?PlVTsx&)W^xHzW)rIFT);wp=)qa2JKKpY~Y)v7)t$E(RxTe28;n_j66)j7;'
        'ZaYbK-~xLz+a?Xk?jhJ!S;#2Pu!|B;A17TSs6z6lODxTfshlqE<F(p=sOiu{Sdsxk)eONZ*srqyZKh#Rrd6P99z*SPXG6f&)f{6f-8uU-owMPk'
        '*|k<vL8HJ}OQ-E`?T+d#c&z?s^Hf}n*sIn?(Zml+9_Nn5W8Pv;2|qRTpRz(Qcb!8A*{Z4~P|2mc7hN&F2WH4%R)>%vfyx5eTC@isM_&=?;^cCZ'
        'Gn~`WEm+lOBdbA*UoW<v?N$lgi89edg2h~I+i3}ZZ-zHi->LX%5?urOlyI0fr|P=!d8!^xICN=uS>cuH&vo?c-7G?1ep6inN%diD^Pb}Oyt`82'
        'icJ?Vm*Xx=dY!ICl1}=7Fsn1&PH1$O>INnE{Jv-0l>t{=UeWRCuFGhjT3pi~4LXhmPjoD*rba3;jV?fGL+=>sMRko9Fx6>K(#o-7-E#xK>3E$w'
        'oe#hls#I=*MeXG4;?oR+GH7=?00f;pf%o8p8UbU{iliRSt>$Z8F^r)Sp`w*VCZXbISEB+lQm`!(n8MHnt1KRhrlJk~+^|l~eo>{<?&(H1AQYlb'
        'o2JgcqRwT+Zf)OECuaJnE0;i|HR^Z0{p#>qkWKNfSff*?sPSe3bLzQ?XZO8y4NJ#t1Q^j~C&68pBbmP8hN<WI+`d=gtHq8Un)U|``$U(zn4n$B'
        'yqkT|-7P=ofKdV_O2MYBUon{j;Ds%8-H?oez*4JS=OIW-JMW%p6Aj{=?IanRE9w_?c$u~PC0d~HQRi%U<NSV^-Yb7Cu8lOYP`ejXbeWKMk%R#0'
        'U7feCMyg?iZqQ@tvNcJiD`~ewRz3%et~-P}RXH!txp4Cy_eQ@fy)280Q2daLp%Ykqg8>HEr4}(C1@^A~^?=n*r701M1TqwKUspJRJ0tQw%&$Om'
        'zIMjGwDqgPXyUNOO(#HT$XogLyOO#|V827DzN2d|!0w6?JhPt%)j3H!gW)U9T%7w*^UikmzH9B52W3Q82c%RqK}Y6Y=kfG4$<FC@90l&^?6m1#'
        't%&2<F5EKQWtfX`7h{*B@8<SOU(2dNhe+yJ1Dk<X+61;cf|aIOd#b#Ph1*GtFJSSRy=0e*?kmWguf4&Y(r$I^-_$#)vCmYVqP9<4qPpC6vfm5V'
        '9IE)lUJ~mH@GH<3Ups?4)!pJyToGrx99;w%+Fv(n@(HRA(;TY!tiEU07340;E>B-3cRIUe1p{a~)u8=){PM5%mo(xL-uZ{fxbE$dZ;ic;d}Hi='
        '<jb*c<cqP($Zy9!jQnQomyz4CPeyLWJ{|dV>}KSXvD=Yf#(p#MVeGdfm$5HKy0I@u-p9T%@;3IZkv8_tk&HER_VJyoKjK?4c>j0%=Hs=SKb~3k'
        '<F(5_zO(YjcV_)~wByHnLG$rw(~tK8=;M3)zGdkz%Y3{C4j;b<7xsSqeyVRYe=BP?uKaipdp_dtlIdl5d=n`91;2^G7czbP9>jVYhQB)?-we%d'
        'I6f4q*Ga#1>(-T9qi-X7>w#?uZ{4xA?#n!Wk-;x=_eIt|t<LXe>Wct<k$5j6_eD6qNZ1$f@d7wrq~{A9Fpr*gyk3ZR+Xl0%oAJJ)dlnx_+oPM~'
        '7sq~a)}#IJl0EVGUBWdA!YXNakT1HytDMoRf5d$hZxcN3A~){hD(>7CccGTv&Eq$S!7g6YYa$f4?Cq;noH{O1PbuEyNFVVVR`+cpy=kN0%dBn#'
        ';&a=6pRgZi<MyY2{^LK@yQ!CLI<V%eAGFH1QRk<$e7ZlEgS5lmt4=VL2>!)$ko~NIbhklmD4pf!0-vMf!(#V$x~_fc%q#1aYxU2m`Dat>+&qmL'
        'j`BFQm;W|t&N}TYEg$t$<V);R)EH|Ijn2RM`I1}LkJhEjsz>+P!ZJ2}2`C+P=`Siw#F(q)(pM|cg;)Cxk+hfQ@s-d@*Kf&ryM2*dmoW28r`7!T'
        's~c^s{!BzIvB+p&+;9fMsBLP$`k4<NR@R0`8sm($$CbUrcb}W*6rj2x8P6pi)w*IW+Ao=uuc4N9p*D0Sk-5V@)=oR*uHVP6=`+^87o^4WP-?MS'
        'a8^S~9iFyp(X{+?MjNT?j~0YWr?7Y{Jtm&TS<~+~XK%7EQF%rTv7imyXExhJ896svN~gu1dhna<Opg(HleZ52;y^wvmfo<~3RVttK({~t<&Xbn'
        '@TQoNpq2OfF%F%p9lHCjzn*m1Ur0N2Lt01Ohux(#;7qp{?!$)-yp6imAk8az_Om7%|2bv0u^M?Fb{q3-!r<18%RDyAGR5Y7{Z*pRDemvD_Ry~u'
        '>o);z12Emc|Mky*v%+BTZ0CUateN@tQGdGY_EEp8ar>x=ZXfG0Z=c%vFq&(afcgL9kAMH=4`uS<x8L~W1UH!&@z+27?JvLlAs@f|<G=p?n|bla'
        'QV8$=y_2)g`u<4{zI>Bzrn|n0?wh!LliWASeRGk%$9K|g?BhGCwEy$JtH{oz'
    )),
    'K4': ('11e5779d38f82521272609b004581db7e711c043ef27fc16d5684c9d8ce10bd8', (
        'c-qXpS#liPvYb5^J%eW1HyVZBuW2Oz<bVG>5-5+_Ozb3O<T;Y=)h1A=s$44?kIv)&`(OX(fBo<O`Jexp=6&7QVL$in<HvfA%eGGYF)bg{F&)Qn'
        'F4MSujLWp|%XzHZ(O>jqnU-}uw|&~D_7~H-jQe=(>p6YQ$2_j<u?)k|-zon%U-V-h_hp~A<GWAm|CqLAJNA7(9)6Gf`Hz)9T!(Yi-_GZ_t@@?D'
        'UweK0d>r++$8xO8^6SrY`>mgRTE0>KZF`NrkS<dnvMm4i<A2%#&f}rC){PH?-eH_(9o4eU>&SP}8|YWlrqAE!X`7C5p7h_#toNPgbw2do>wIqG'
        'IBzq5acs+RPUk!<db921By^qw_jD|y{{CDyPI}w)t7V$_);jd%&|93lUN;WoFz?&Q*S`D6Wn6|`Uv1Mjp2l+=rtMtU>G4;Y=404+3t!f`@A}v2'
        '%i4!=9k&fB`LQ0`yq}9sUAMIl`=T#D@iFUmZn~;r-G1w-?!Wz$51jN^I)!uBBaZu|2U*8`=BdVE(aY!Q<WaU=e{wAPN{22yrN3XX-hS1m9K#|#'
        '+>U9IFj)}VQO-M;phwV`nWuGF2i=Swa+Z)!gXBzxVi`w$G~YpwrI(!NIUYWUVVbvb7`8#uww?2$Cm;Dd9g*&1mbKZw`Me+VCfVGksRVhN^+@~7'
        ')jjzpoZvK$E3f~t>-WPfwU!Ogr61BLK3mejYi7<(-%cMfTTXN><BBW{zw<!%U;E!bZq!vve|L0UqB|g<G7!VZybbelNOBMbY3?E!K}2-N&FZA$'
        '=C#g)o?|{&8Hz5uKlGKBgKvEF>l?S3Kav3H)8}>9G3z0YkA2x>D+kM}1Zx}4lQ)%w&x3>zmDRiGCUmF6H=p%G-)7eHP6J<QI;8|MQll>Z$+wtB'
        'J<g;z+x$+OekgU<GyCXwi}*ZlqpaV^r|Apq`p3B0KuSke6lM6;r@8&kPd-cLUeCqlaTNNqdE2CsAM!Z+KFK<u%QE_#lzdu-cYB>iv1?79akJ`g'
        'hN+qOW+j`=YC_a3ej3wTdmUCT|M=csr&aE@Fu!B7*J&i*yiHj0JA0j9v43D1*>-qu7PlQ&`!dZK=NaYm#~17Nx*>vg^vyDMosF+K`RmJqU;?|n'
        '`mrDTaV{&+K)+gKfUuml`62nTlFO{uAftNCK8=H|kp%PPIS}?dzi~Tx4xfa?Tjpk7SN-?F*T62lTf{?9MnGk;A=*zVm;U^)x!d?ZCo-X*=}2|r'
        '03#iUK2194d(;65=!`aGvrbWBG!FWE;UhizE{*DHnqNvdNrpojvieA6VP>fWt^-#w2vAAbgm9(5tF)OT@lj2)v}T$(6Dg-oWjkg+i%jyUGaPX^'
        '6W(XW#_CdsbJt^nGgm#S{-L*(2<kp`2*W>IbLvBSx9)zL{<h0aZ=N18omBJkDNgA&zj4iZiA@^sTywhM=KJCcrfW{0*g!?N>^s+--!4C^In=HX'
        '>0a}k@@q7=n@5w+9N+29HMhVbjaeQ+y0~tYQ)BZl_SIkS;GuK~vkrR05w>^AKh76nZWlefUNpSf-c-%_Z=J9#l){LiU8$U-^hk!+cOl_k1VXm{'
        'bDamuxuR7Fy#7>gJN4Jc&n4qhnt7kClHuahI4D4s<{UGpx*fX2qg-mfM*dZIrBj^Hj`#!FdP(gpz2{p`%gjAuhvSX%Z}T;J8aeYt;_BONQC&Kr'
        '6y5|aZ+@fM;FQ32r!w!lpmmzgt-+FJosUf~CV0m}t}-h)vG>TLS=(j_bz`Ugxygn$?P=E}J<;DRIKVv69}-tV9sgVpsdwCUZh9aYjuV>-IubbA'
        '4jl<WxISP%D#{Je)C_z6tqhH>MOrv5@3t6K#>nrS%^|O)FSHW4FQA`Y&n~gkN9YPS8+MtARgPftW%%qAKF|JzUO&qq@IZ_HL+_%y8Q$S_kNRHr'
        'Ct+lwr-muR{-&npr8bzJUOvU>7G5`W+OYN=yiOf!5H>AI!s~#x`IQoO-@)trc5gTTg2i!O36b-R@;d}{&Qr<9Z3z4gUblo*$I8uB#J5UNmRPBI'
        '#0IrePdjq!U@fh|9okATlgR59Z8e+Nuu~fNL|ciey2(f!c8j(WM|E{gfRxV>V5wWBgjxZk8gA=QE%8`KTg_HCGu$9j+SeXd#3iPAPg5O6xLf^x'
        'vtiHgZFM_{Zn$r3b@Pg0KhuV%t!_3sY<t@9J6qlEH4Sewuua_3+UD0wQ=L}0oBcHO&7gN%9VyWay%M>FnaG!<!gZjRXeq8M-zWbzULs8zLHGr<'
        'BC>1}-2Wjt0g^7rd}7ytCwVf7T1MHjRevq3yNxpNh)%xt^;1c*1buQu6vj6dv|Z%PkqYXP&xqIPMvqP6xKt?idi|<{9d(zsAd*Ra=2+Ri*Zbt('
        '#%qpMs=1!W@_X5jyF|p(gu}0A3GVYP-{lXUW@4TtK%S-}em${so4|RJbNL(DkGoXF!<@r!BnocRE#IXOo+e_R<v<>0Bz`rmbC<q(l5+Xg>_@-q'
        ')U=*wi2G@>n0M8LBd@w$VoFVulr9jrSDm-p?)|%~Zt$yLTS`H@>UN)9Jem~TU3EK~yt}-kkcY%y4Xfr=$3>>dgqVadyj^uG$EFd<BuWoa;#Db$'
        '`3I4eXqc$IQTyZeqV%(Ao7-*nf5^yhcqH4r%pSFbK?f`CSGwU{@l4qifzD%C=Bt92f6{)n$&?SvI4|{PUlCD5&4I1bvF2;^?d5WY3Xd}KoerTJ'
        'xe199D#oEWx=05de;hBFg-vF`ld*DLznss!O)ox4BK}79?>>F{O=j>(X7x!z^GSyB*E6)YdDsW})4!6>yvr{>N+kYj0`N9@dY>A6l2(0^(0r0&'
        '{EhVN&$F;kvZsF~pLv^Je3C@`jqKlj`t-ZZ;G@*)la%I@6yq<aXm1m-4-%-qlh15A+!|t1B~$g@`e|O8l**Gzl4seg8!vHAskqhQrnXI??{xU?'
        'You<c4yUd*oo~g88y$Y|IJaN=$%i#tka#Eb{7r|meXR$KFSpbZy78KZLfh+K=as6_-Y5SyU-QaJ+<jF0??6b8zQOC~@=>D>VXRII9h$(a9df=t'
        'e=b?4Gme}8)hD_6#!o&e-X;DrULjMUM?R(AC~NfowJ<w<dM4j{^q=uUf{qlpG;o<(@9;nD&nu5~|6x6dNkIGLYot=<L2mQnc*ohDu)os=l$2(;'
        'I)Lq6{Y`)Mac;l#lMicIuLRWx;lq4I9e_1?f`8_u)0MVjd3wp7bqSZ*d+@>(r4LEZoz6O)^7sBWJ#6>B_x|=}gVTLB$dm3iPP+N$URu2Ix9Lms'
        '(R*4tW88F_nZFMK>Ao~QcR1^G%5VNQRX7zUHK9prYer46O{GuW$#2_?L95ur0p6)_Q-G$=cPgB!+O#BLX{c~&PrK4k?OPSjuh;4Zsd}w`m3r7P'
        'RD6w>e#Wun^ENH-DxAI6nbwSs&L}^|D<WIcLb7Oocu7>gNBm*DA~X6u<=e7E?H`$0$SAaRMTDkxWD*W5j;Cp6{G24gf>YaCyJM^BrIx)40+~U4'
        'r5^ItVPB;h(ni^*p}j}`VZKBnBS9XpFTYdhzpcGLsj&ZYW&EzK;I?G`pxxj}ng2oQ{g=BIZhI4+^c4K9LjO(K{b_yuH>%<{y#;s0@`o)4j|%;d'
        '3h%$syl~f~@T{@m?-crP3-3?L>%UPKzilkIub4k*Ie1d%e^Pk=oz{ih289QW1%IK?e_womP-6e(3i(Y}!ENRINw>kj)%l;4-+#4Z;l3~7Uz-Yk'
        'wb1|T#lZX8-17?Duhz`&3XnIov}a|>XJx=Ab-CZEaDG$Ad{%h;3&p_u^4u>J;eM%Zc2j=5EvG%HN<OLsJ}J!oMt$?Xiuthc_{+t>Ur%j(lWTaA'
        'Px$pTz-=z&K0)v#%km_#@gULg8_Amcgv_Hv%3n!s+-4h|<P?5A7jT<Nxz7?j$+0|1Zv1<;;a4*?xA~YSd6Yk$+W02x@FchJYdL|R=TUy1Dfsv7'
        '%9Fgtzvml%Ek|>kh<TDg`SsLBqYB75^6ZaDoSPUnF>heigrs3t+q7&V?X*>Qa5*7zLgyQ}eDf7LihjZ6ZW><JE_CDPaQWGT+<oDH{iL@(;g{nM'
        'iD_`Tu|2fL(l<c#g?bXvGz65Os{yDEMG}s^wY#OCxxrBJi3wQlFx34Q$w{=Vo`wDHFsPZy8w~aEfo{L~qt9#MQ|lwkENsJ2jmM*z*R-fP0rN78'
        'VGG;DWcGeUuYDTwG))~J{L}!a)eX@9Qv-bW`K_KE7WidpGhdKq`NjZ0dWfHY-3OnPhCHvY+2}U|96T)9^xPV(TGq0?Dq^U&zliF8LudWH+TZ7^'
        'zRb$)$K`*Ad_Mjf`I}d1yMc|jzi7XSWBlbuy8Y_UKJN8K?T_;%dVhVFRr);qU)?f*ctII`v6HldmjdR`Q^2jVPqXx2fd=Y642vQG=OQF%yVU6_'
        'd2Rj+38PGjogBV#mqlGG&n$4fpO7?-c*9Y_KBBEJIc{Vjqyoz@4VHpY7?jF}ly)BQ26`{SNd3^i*INrW11a@}vR%lhK&G^Na|)gVzXl2R^Pnly'
        'aN_lB6RIN=i{q7%mVaG_li^(f-nEJnyly&=*~fiuLhYwDT|P_4e&RwuP8qc0%24Paq(Y9xR$@5ag3+50H(^Y1bqK5o-J_0&LN`6F(^R9-H0FDE'
        'MnQ)=0K$Ee=<mX(d@M2(l6BKUjKpp0<Q8^)kdDpu51qCYLe|MoE@LD!H{1EfUB=@oSRn{ph9Y6nC+n;>(`d;%ObX=`eQ`pPC*4tX@z0b0(_MKo'
        'kTUlNqI!ZTgg3CAtAs_j##KzmvFqZwS3r&aPEpTX)^po|BOI|WO7=-UW_7!XbWb?um=Te2m&EB|mi>x(6)sMA4xRWQDVxXgzLKF$Z{wyKxw2yb'
        '*BDf8GGn7;WHJs3S?>4!dVGn;L?iD;_E|coqb@~5o`qEO?D`|w>f^$fi?EPTs5@y#3UUgcX~dzgM}UUt+5b7?J=X~!w%O_^nwt;)2Va1}pQT)c'
        '9K&Eq@muPfOoZ>8n|`hMd~ud<migDAS!(316xz*KP@~5`&yop!5$so$8Jg~feD~{qJu#?Jf3Q{qu(a!}mk6=yOU>tTTn8+@KG8y*x;*E2nI#3X'
        'vPZTcy6%yC*f2*r#0iBm0fods#^69-PYl4YOor0>0<yX*Xu=X99J~*u|MP)T?Uog(ks|D4BA>E3xp{uxyB-nYL~ikc3(iymYR~qvT%p`e&|h~Q'
        '4=&U-oYOv3zDMdN<0QMoKO`;^#-#%FQ};DZt1nC-NJj!3mW+)cf3z9Ue{7zH(>cfhxN;#FC+Id~Tt)<AkRPv>ewR7zghmI>^IoPvfdVhH9pUu#'
        'd4z3J_=RYR<dbZWZmP<~FEiaNS<~x~?S9emyn68t#MEPR2>_vk;xM_o6W4MXV1+jl{K1}0Urg^$j#m#YW4tfUMeqeCIye!yO?Xk)?pm#`_z?86'
        'xRQ&|huA+L&<8#Ex(?Y%nHB$~JixqG)V&KF56gl?k~2Z`j^ZzQ`KB=5X~?=Zr)>8tZjZd-+ty=0iXTvNCV_z;VOtMf)#TQ0*`1kARg2EL)1hDa'
        '$N~60ZjScmW5(|xhZr>};K~=(HSSVqKnZ#B15rYA7lp!tfY^Xd?<GjMJ3l9vD{b4ZR1cxwUSxXdk;7$$`A!R#>KrniSDcTlyFJMMS-htGidJ|K'
        'd3;j*vswBGlr|@urQ-6|SI9K$FBZFc>4J37&KzP#g;jg?YHtc*Mo(*z`y5?!kRcTuC~tchWGvO!sGG)MY*noJLLcFs!&9ZLZk8+bw@GteZ9FO;'
        'k3nCrs9?}<E|M(Su9L6k8p5Ds7|L?!9dScz*|}rJ7Zw@ZE<>;m6=28!$<S4=jBEiZ5Tn8kGdAl0J|yS@b^Cl331s<ow<d!Kyp?#QdFOCY-B_p9'
        '3Jvb^+%7ntnv|Zti(Y3qLtH8oXaBDQB=d1DS0a73?RQF#M5QiZtOj>o0J12%r7y+N^P%&MTsu8xY2P_YDF-q5UZW`TVLDf#Afvw*&`cQCFiAM('
        '@KDWEzpPejaFgkF&+){P3{>MhEB=;workId5W~yDy3Iq6tp^@m50`k%ve(N}4JXtFgob_Tl1Ld}KY*@kTuv9<aNAr0qD^Xrvqb=2(7M6Sj=&O$'
        'q*G4+l%~3wtx)79+x?dFsY$iy+yzx^eso~e8O<?>o?2zV{wqql$tTGn?bVDd<-%AXh59UhJybng;AwFXKsFN`ARApXx)D)yxZQwfBCy0F%`c~m'
        '>gGBuSXb&0?!4@H>Vv$Wo})Nn7S8zeGhuWE))zNRkQ%eG<2`ACI*m_8l94(Sc}1+Zu*{X_ki_HTDM{%NUZGSAGCJB$;MpKp!jbNo!%2nVZl)|%'
        'Iz>D#JD++)^ML(V$Uzd*1sjxi(9`V8SWQhjNj=1D+S`Fz^?u#z1mc?y3_gEBz_Z#IzQV|iu6mG>fV)G_2E-DRq<apZl{P$VSy$~4^LF3;$*DRD'
        '>=Dzu$6wDzw$hDzhm?VszN{W$jXbp;T-TxZ*sV1Lg!&lVI2!Sap)<0K@G2sW2DlS`zL3}plBAnXxAn5$Y0F-Eozk6`98W5zHS#JKKoq^oklV`Y'
        'p=Dx*;*rr`O2a)Lq40JD3L^clOhJav8AE0~l~F}v>;Rkzy<TV}opbY3&1Q!MYnt38I_@=|cE>vt!#Ro*{*?3D&l%YqNvc++N-`_|M4j0W|4NR$'
        '@&zqs&Iq!HQLmsPAa;Pw#9x6%nqy8cl_onaS5x2=<GkK{URf|FPp@Q}3+bnew|p^uH9arr=PMnQ36i%QL4?dbaEw6eEvyKL9k4S%SVJS>nwy_$'
        '_WIp!h5CkE_j_*7J)Y7!$(yN?^xX~_HNBNR;AbkV<%W8CB+~^gWR4&*1F9BWB;rm0+K^b_l62AOsnT9|vy~d%Bs_1tJ-B}1@|g=UPIgLqFeSUc'
        'J$UCFwo6xKT_kj;^GCY!X>--&!E1yjh?h4U370&|Y@isg|CAPi3iWUPA+vJQG+>N(^9wmtnViK53O%ykXspo!Jsl<!J2G+AC%3dbdy#Aj|97uH'
        'I93XBn~8}f>->wXl5|Q}eEJ~?at^>BsyYIEX1A^_a&huXpFz=%Y4vHzKueG3qf%|{>^1_;eJV13K5ggY1e|4qr=zMXvcxMdtZX4gGnt}t!n?f4'
        'Leknea-nyw(&!r{NJ;DpR+q0l=dn_c>w@{7ux^X21`6($3cXwbjo`*v`I8Y_RAyiT6UfcF)m<OA%;S2EH&YOpTz3*klY1D?VnWe7N&4z295KiZ'
        '7V+jO_;g~cFMjQXI%*NH2np!xJMpqo48}=#j#P$$ijC(W58J0}GD}a0mKDphZu4}GjH%Is;sVG)_CTP*`Q9d}ufrax4GW14Wl|^;?fm!9PkWm='
        'U48gecuQ)zxG72)SRW-_XY`n=rc`wH82O@eo;(#!h@_*UEU6#tq(v$dB%8XAd)1Cl@HU`F?>RZltdVa_SM~KBl&$3rR(CNAY?k{{pef<iw=}_k'
        'gnh3(l*C|VO7pN7=r*>Aa-1(^MK%YI6l}zIGARW1t8Q5rxvX}zv;CZtIk*Wt8fS+_O<&9pGV|m*9ChtDu&w$7(-?Gtjw5Dh8CbKN{}kvvWSr4~'
        'JE`*@NmuJgt08j&ly07U)+ZdU<PYAkuo9IY04aG{y=tz;aDBW?DFyth0v+UhHUlV<n<E)4c=gW}TkZKqg=p9ye`gPT;KYaOL=h;IA93U?kM5HF'
        'SgrH|dYeN(-HQU8&0mH%=p;07?tx?pX0769+CFu@)g7#_vHGk(X4>oo(A<P0mmsjPR&<ARR2;@5&e%(7+CR+9Qxo#Y9Hp5F%hD{)y*0TvKxt;4'
        '8jy$P=s#y>o>`Db#;BQ@W?Q~Y&b>Lgu|LhsJh34UjM0D6%se(APwi2dnY1j;<a}pN?o3dcna397kv;m$W+qWyGYu)O-CRF<6%%zQ(Gklcj@1>H'
        'qRD*yw*-N16*v0|)9OCgO0wVld}I2+>g8m{j+VKYN%TXcLTP6JG8ede^rD@{6B!kEd`Y4dHB9av-bwzC<5v8GvP|In*<}K(<4i<1>jGC2ucmC{'
        '3-3o&nrFg<<*GtSO9_7#M{WtA)8?ifNbw9Con|A&IS-Ybf-LBAH6je>?Ec-#|4S?>82A8Z%AdQFn>r<#SW5xn7V1Pn_2XRJ$5&QlW{g7-h-t+S'
        'ifLp?DKSU@X%eqcPfEHHb<;AWV;u==nBt-BPG6a0CMmQI&LNS6(L;S&3>^!loMZAPsDqY{wFZBr7N@inVb&YzS+}ibJxATd;y6;rrcaPwnbCog'
        '9!cS$ANhmRd~_>Kj^mWu@!y^6H&>BI{^&5DUCduU@)iO%(2%~Ynb$Ya5w7svLWg<iN0|qXk<zuy_8vM`dLPEAa=0VvubAEGA6f2YzH+jBpQUnW'
        '@<6n64xWR8$Ml+dk%EI%&d>HpzVBQ-O&dDT-?^nj-wQ-iJdbpQ%VAu!Pn79Nx{{%t@#jNbn7;e9^vjrNtX%XmlAB*Dvm)^u04{bY{P8@y`G;J9'
        '+|y@_`ii*|q$PGpK%EFLamSl83=^F)`(`q}4jM7mfo#k2cFv@QWs8RzUKG~Y7{D-#kF5J3Ku8-BiImY5SdgT1Wv~Q|RP!a-)y_b}uUu@6N%>z}'
        'o&TtCeb$@0rCrJ>wKwABKjbhyPlju@6r(ot)m+G@9!t%6>%G^5Q)Jjf(l?wnu7+fc9Qg4r>Q9CEp-QBvr*OYnkUNR~Mh8OFpGxsFmG}>e`a?N>'
        'pb;VJ&2XpK-%0eX3Z$q%72^jQ@fStC<?kZii#X&B8UO2R0@Q`?Yi=+_HLb<nFW`C5KaTm6J$T;j&>8cYPrr;FAi=XmH?U97UZkLrlIJzjq2CXb'
        '``lxvgEyAcb17~TG<QLOM*Gd3_EaHhJ^@AS4vg1|g_j*#Ez<oTKXxt!ddsV{`$~MaC^-VSj3;`;ow49sc#@d7VTT4cQq`LbHe1nzIM0xdTpAOu'
        'NtFZUa9JUG)KB`t8Qyi*>BcPK>QaruH^y|&YAcy29Uq&=IfOW*Pm)hhElR~@Pb-f;QLNWPlnx5%>|Yu7k%a9w7B3s+OnnG{ZxuSKqNxx{!Buh9'
        '=`AeU4oM@^+|m*mGG_$WQXD<_j%cujAc52p+ofF%eeYH|?L~@fJ86A~8A_4e1s}}laF#;lNmIX@CFRxoJ+7<A<7Agl>WR!DxuZ#!ix8PU9T=%l'
        ')Z+phCrb|qL;F%$>71F^4?UNhm>rsq5>Q;3oME5{b&Uh*3*tAcke@02mi~#{#9QXB<)T}fqs84VCQMY^fOPX>&AxUh*X(l|h!pKSZ{|@PyH}q^'
        'lk7ZkN%Ml~mW#(pA(#_`Om4`)*6rmW7J4<RAazLcPu;l#50W(N?p|C;4IhblS`T9V**N3JI_Our@*2z-8CX)R@(+Xa)R;UnOwHh=jp^3s&aT{B'
        'qBJ;9P02&U^dB`ik8H^!vy=uWjZ6y@Z!OD>DQX7iktum*mj0s#=dmq$WSP?7^kBUuOTMuyx5lW!mZ!Glk!AYJ2B%eRGr^zv=S+q^cunT=GUL&*'
        '9~qxC=zRa1gnnrnQe^w_J$MoAxF;c<8?Sd75@Z$a{d769clt=TZ!QeePqxcYh>hgU>8~blqw_NZsbVC>nq|AB&u-gwU1K0Qe9g=B;&|3kGR>b^'
        '=SMGUS<{wWYX8VsFrt*3A2*2IOmLcpCa2F{)lPb~ZJh8!*fP4Q(6yoF(rBTrV0)y%u&sOTG}tC)T&t;9zG$HJh9|*hpQybX15W7%dhY)GuSSGc'
        'vdW4|Pw+o_Rc5GL9<To+;_eIyfBxf$W}35WMmR0PvsX2dZYQl<qs4q5J(Z{%#F^;DPMecboKBe%x9aTcaLwSz=`hXYHf72_sQtJ@1hS5F(z!c6'
        'dp@!_n6;~3NqO?3ECpn~wB=4;>5YiIfA+(S7#p5QKNm*#$!nU$NIA~a9qENb_jn^lK1O;p$CG1c9Fyx}Fi2)gw%x%Rz2G!C%`?N*OjC>)e;1LW'
        'qb5qPSsBbS)uY!$nWg2T`#)OtC~_M&KhLPVLAJmW>DV5<CaiKd6-|Qkkm>(gbVr}<kxbQ(MsnxDe^&K!9vDMdC%2)26;}7S*YLxuZ>bl!qX3)L'
        'z(+62a#p7NTl&AH=rV<L_lwMaG-RBhEfK_{7p4DeHo04h5axEyo4%6Mr9?4EAAArz!(b9Fc?{YB<$!45G{H`Ehh-N*6uGnF`rsw4VAzT(?H`#1'
        'ZE3pu-$afnqL0MI3DO?CqydcddEFF;xky2d1D4Lyr8!jlCk~QPn`+f%Qj1n<v#qxVyw<9bodj9de)OVVn2q99{&(h@GZ%XI^Onbp7_SE(356fM'
        's3Exo7vb^Vta2KRCdzrz8=c;C@G|=&GrI9CKJ!<fV|2u{evN1zc=VDeeMfyT|MQj1&s_7}k0VQ(A#@AvGSGPTqJYVX+!9YTm)ERu+KDE`akz|x'
        'Y~(|Pa;sr?B3-hQweUm`J@GT6R}j<8R1-G(u3;cV7KSU7eZ5MK{3O^j0*b%LpPw7FFKY#E@lN@3;bMj3<3+e41I~=c;5-EGQ;4NT;o3jsD<(*W'
        'ZMv8b)A#c9DV}u!et<}+lR*7ZQ?IXINPQH(jxL<E7v(Pmk4Qwo7b2VsVa<FMJ8H6z^&xsfMb!)JEtET!&1lxi^!BQSLc&V*{_QW~=M&(LaW`_X'
        '@lN^kAF%r@rbj6zr@RnSCGt%BT%D)7Y<)CSVUw?Jgji^I;z~j%hbAfHI~*mC6*iKWVFY!o@`mi6^mW)gAvD#+Y}HN$QO*Jt=f$Z?Yrcf=sCoYV'
        '81XTummX1kK_>PZ<2+&Kw5TpCf%0B!jNmg97(EN`>W?=5rgC1wmvROQC(41dvPLStTy-z^XI*_=7^P{d-ANt<f`etN$>5DS#B1@!;HLYtBBE*Z'
        ';F{t98ckszS_?cF?Ghi$*BIxFs}nJf<40&>bW&$^L>RfaZpudsWdpEkr_Z5xJ}!<9;uGdf+$1<K0=AoF8;FRGR$w)vLaRL9;$DW-uYR#3<E0X9'
        'r(;&wY7hY*T3#h1=mS=Tz+xwdw+<fskh?yaE^xnsFe-$rCJK_cFo)xgLeR?y@2Z!Q6B5p~g6@Dbbc3Mvx+T5YP#A4FJ+SGzGpQ(83c(^PafkCR'
        '=p=`?njmQh7eifz7oQo8)Dh6;GP{(?L&|9lo`Ezyk___nHDLsCB)$h4Fot7<uBt|TGD5x#wc%F}#KT?f`zx~ywmN48y9d@+Hz+v)=aJ1BT>36@'
        'l+gn#9#=aUSoi2E16TS;4<zF36abCIpCFwYc8_G}0^iJN=wja4$cWMj9o0WHY_VHBJk*hQ^J8c5bh@g14017Pi?3lU$Yf-uEkL&R**jTR|8%I{'
        '6=ER#iU%zZhI4kvEO`L(1q|`l#GD-d0?Do`yo^1so;t#i=_A(D{L^wbOuCZSV2B3*w-oaw!;kLN7-7m~h}8>USFE^)x@;B%pUlZ3V<ImyRcjN2'
        'vH~S$&10-eP>xwY3fi(?Q}I|VoBcW5V0uEs3$yi*`!_=<eXGola`rAkjpSX6GE5K57!(tS!lLGp+x*y&%Wa^Zns#mGwi(fP!<kq2W|!ZLYASO#'
        '#m%HPnRz$Gx8}B4*k*gbGq=s8b}QN~akr`6E;m#Bjk#@Bv>DE{j@>9Xi`q@}n;lM@`ewbGA@1fjAxz#$TG3R<ey1C0^kd%F&o1pR1N&p9@F1hP'
        'UR`7pWMpTJdZ!{Eg7z{Pi_?W1vP|1jPEFvNS#u7BS=Zz9QAc2|?gj<jVN0DUd3e94vBY2-y}@Ip@8J9!@eP*F<Pn1G^R+8^t5+F8vCCTG0}5sX'
        'm(IvGgehCuPmC7#z$m&?FWUkQ#BLTLCeNk<Vx%Ofn_Wo{xM@*UHyaaWx~m<ABf$Dmtl@f>jj_#(9SUv%eTX}F2TzesE@&-`mNIqCJD(6L%I<Cd'
        'begH3=>eND?U*UAuKC%NgXSF5n5Q?rcbd&lHV=C1G{ZTjLriCy&M_TpI@4RHncgrxV7j{QS(|TcZZ^GXy2o_CFK7DZG*b=V%x2T7ra5Uso4Vzt'
        'H5E-|>ssCP^HvR;>ZMNJtKm!Cnuay?40TIQP4&D}!>(eXRjE0lt6kYrbDMgmuDz*rs^^;;W~|p8S87OuF7M$)-b2&3yt)bBpr<y=L;{|pYWyA}'
        'CnI%wEnqPzAf4w{9jJOnXFlxt4|>MN<#T~3sSAn4coB{3>I;>Pt7WY^+-ByS57&|4T}AEq#ZLdD#K2Wm><1IW9@-iB0BB55P1m_cKk+d_9(h(>'
        'P9|kvnNg;9+y&!(@N61Q4U8r`x9Xwaq41Ac3DLIA3?G*B!FFMrp<ffeq;*2yiBa%tdE-IRrJxL)rwDotjE^oE)?GFj+dxi>7Xo>{0hd(OZY*DV'
        'mv`3?ag&j6U~EIK4b$Gj*o3PMq9(pgxSCiu@$D^)Z3s0{X+xh4?IvDL<eT_5;c7#~4c|5x+Z8f3t?5=?L)Y7GFkd>{6*bka-CR@DZxr%P1yeh3'
        '6*Bd%=~~m&)Vr>>p{lnE*>o+nt7%cHZK_?Wa97l(c&Xi8Q=3Be<XOf62|2p1<g1!jYbYguk(ZS3l|QG+oE{rDtn3>luIlq<B>)Y!^Ys1?`WXN%'
        'ySwTkaM^d)MmDl;QZzTio@NhnmwEsBPJ(VV3wOLGe{QY}h#s6VB`_iqGvT)Wx4tTLJMLGa9$$U618XM6B6P@CNlMr+YuB8Akw1rz_9P%IHi*|d'
        'wO_cfvYKebWrj?7_UNr4#b)FB>lzyAIhlr2-uzwK%>KK$KUbSanyipY#Y|Y3*{P5A5BR<Sjpwy_309)Dw&BqYt$3}3RHrFluz23!?N`Fs`a;{f'
        '7Wa93VgDWff?33yL*N>tlY1+E0@*cMs-*j_zOC$MSeN4U<XNblv=`0h=S0tk{s;LBg~ssK3^j%F^+x$)c0Z7}Uur2;=Bs<!v%&o4pE6u;(OnA@'
        '5^ug4#_sykfTrfPo1-j>UYV(LgkeYK+#GW<D{=sCgEwcAq?|sd8nl#SAvCGs4_Yt0kmAbr!1+>BBJvex`#FnWf_k*PSIs(^mmdpQ5RxkG>V`=@'
        '-Aw5T>psy1HB%08x`Zq~jX&eHKACT2_87dJPH6fh{82Qs(tL4vk?}#Z&1Hf%Mkt6x+-XmvDCBHN4$W65EkHaId&4J+x7_{;Gq_nf-><gaS-+>e'
        'j4lD~22&i`rMLU*IOhG*e}1)jo9&vvyV`brZ#UL&z29Gxfp+b8SKDr^T~fP>E&+LcZ{m=5-tVtVO1t&9t8Im)o+QhFyd%l>x)$~2-?U#e1k>N`'
        'AHNGP+01Oa#r6*!<wza(sA8FbIX!nr&0XoOgyXiNQXWk<NWivlZ@*(v!}K|{(O%boL)V)m^{~yLm(BERzzOK^XRj>K`7=6S!&*QuM11J4`Qd03'
        '3a_EaBfkEk|K^7$q2SRy`kVD%oD_itIqPDxM%dGxy&&-l3Epc^5x?i3v|l6?&G*WmC(wCwl<zjS{VOk#_<p5$OO+nF!P<S~G?heSFt1|!1xugc'
        'T674VFUnu&=%o0c#0~&<DUWlLiquv()>hA}tt8Us5`>Lh(K)@nW}+*9@rH|heg1r7%f@n%SAD%r{8V;r#cI({$>diQaC;s)GhZ36^+a~&Rx*bc'
        '$(RfhG9t{VA~EP2d}-FPnbEFSaV`4Ryk@DsW$FB4E@;xu^q3vaceBq0J};NO06_C$mbZ;P5;9j;6C^}wb6qgocQ;25Zk8c+v{q4Q8q7ZC1vI)9'
        'lB2tuzh}O~Divq)MjuYE^WY|58vB>C_}^JVwwYzjl@D^I1giSB2e(hC<N$P^t<gF%f0M}_HLcX%%LSRFY@u~4KSUlZGoLMo*5bJq%J<w$gbeRc'
        'vw5;N513}K>rq_Z%=pAIViJaSV<X6NU>V-wK1CUP`i>888ktP&H<)*Hhe)j|!H5kV+*gRmjtyGz_v+u?U|@A-Xpqj(5K<X-$qjqwoG~PWivz?e'
        'k^%L;Bu^5YBqS!=SUR_c;YwV%>w)EwMh7gSBuilSy9JX4r}go!lc{Z~V67C`3rH{3OC4^in!1<Dow|CjlU)lte7V!fRK2{srmLxYdG)EQ_d1!%'
        'mKv6d^scy}drgZ&SyT5?xl>o)bTT_$TFov?1)1P_FZx9~I;#$mz0RacrqFsCriJY-*y~s_L1*HS^kaDmP37{|SS5r^FU4{j>PL#^{L~&+w$5zy'
        '+dY&ztY$bK%XgEoS-jP1JtRu92SoVOM9cS83DzSr1v6BX&8Q8#4$NV@!h624FRCVK@R4inP1|W0T%AloC*0<?nvX|FOL|(f3PL(|*V{jgYcre8'
        'R;ESlHn^G5G{|9gn+;7v-OcX3aeXtV&D7o-*JeZ0Y^Lhv9X1Qxt?s>XZDzAs%4QI|4Ne=H2DzEtZbZ{or`dfou3a@#>r&BDqnZMT1~y%8_1#p#'
        ')bdudxL3^{0;Zzgsb*?mURYDvRKRw5O=rJT&D6T4XHA=$2ES=w=yO-wrh}pCO=p{GW+!29g~%FgRu1~Bvdou%kw4FDb-q*nyr)Coa%d5wxBqU@'
        'UBn07xusII-}FoBuWP@eA~9mb+;Ts;Fyzwx?1x#0^O}R17n(nuyoR;SQQ^>D1(mJ9!~RtZef>%Q)r2ULRyg{b^<S_{kP)G&HXgKI(ALV5RrFT-'
        'X|KvcZTpM(dDa{9omw3t^Vuy0+LJ6TnHJ%B26zchnoZ1Kq=vN@<uCH)Miaar1hLf<b>NlOtAWm2PfX;3eV9Ml4)ayeAj{S0czE{sllBW%OvyOT'
        'rpj(_mcRJHB6(Jf92YxO_UHEYqTbt(6}jH>83pw0ndsH`RtV}<z_+SxRvTJ^`Yiz#Nwbzd$pE~A$L_Kk`h2&6EpljPwCiDB(=PwO0N!5vXxU|i'
        'o2r%;^n{+PqWM{8Y5D23bZo}lu00TPQ#xXg;j@j8mDY}yW*%**jM=Q4J&*Bf&Cm%f60Ory*u&{G$!52i{nc;1VcD6I1=ZGemhBJO{t|5zS;Nax'
        'ZWaT3RVk_pJ!#p~o{{s)v`NGJE$WNdAw5<P^E%E<bJ%q%FHVq8egfd=xl&vGvzm0`vY1gO2|YVS<q4?Wm27_wJee%wwUo(i=}A3?AxUMpeD$SF'
        ')S1bC7hC0aZBO-tc5A3_-Fw+Tlx6Si8Eh>o*}T-cV6uy%RpPUlo3*^C{=B7?GijZ9$w+TyRF*I>1HZr&i8~u|31`(UUaDKWHk9|IeWM1^LYY=?'
        'rMi-yc{Qx2S{bUWV#{FeFBX_lTLOkmUeEf0HDnyMLJC-`yqNu;X14cwcAJ@o@y#4JbJ|<F!vwz>)3Dmz1mBw3W?7rfy*IPnls4npEpU$myFG3u'
        '_}<K>^=wL*m)UG_*wU`u&G<H3+9jx2;BIDfbfq=jwwAx>ROwy2t+A~2559MPW{X62#AH)N7U5etx0Qr?=_pGInU{`yN>80-2Iei2&mgeJ5gl+Q'
        'Z0UCpb~N=dZjcoaC;08EfH(6>dE>;JnNMY9z>w%|=sFBZ9|eShO&FwIesU`syXH5WLkuVQ*0>bTHQeKypMAO0^pCBTKmF;Q-|SV~?nH0=W=mc-'
        'm)IO?`p5LHJqEn>o2iP;1vXpSVNtuj=4+cMH0Rj8aQCQhelv9Qtyw-bEw!ol%{LWHh3@Uzp@B`)o6g?qW>d$esJFV=v!JPUskKc3-|{d`ZEtlm'
        '4QJQ1RHv@NO$GB3o8mSVY@WAi?VE1q3}72vh~DXJ`0H~Itvffnu(P2zo6On_Om?MZA5-gy$%^`0={<|GQQga&bSA-C4m(mRZ*_=F!t`)GgT5X?'
        'ys1pXGu;X1T{InR*QYy{vd`@IeFH(GX+8(HLpsX}u7slM4b(Qcn(g%si8kb$;5AWjZ^#bt+Td}b-5XH*)&|oM?$1GOg4c#v1MDVxZNN8j<#(XA'
        'MSjhwCJKEEHB(WW<xHi^OX~o+OGgK_Z6dd+S}Ip6QPbJfy3pU=L*JUPL$y;)@3gTiVAstXZERKBrfIEq)XEQ`v`tZOwXrK%)2qCQrnGO6rD<@t'
        'm`&x{^))?x)5e^rZew6=7^SsPzr8G`9p3(?{U-W$`@8kuM00316lR-J`|oUXX&n=-(AP=}{Wp=S?yqXU$Q)=(rDasmU`SJ%w^xO8d;6RItGKHE'
        'cI`L%${dHDNP!8|1{1s`&|#QJ55zalpDAw|+-p0ezPwGHhbvhEcU=5dhxbBWbU@I!NaKd;DP-xQpqf`4d-(IXQiKaEcUOgyKbYyQg%psbhOqJ#'
        'UxNP!4uIh_vzEECnPnoz+q^m2y<G<GvwcI+NeVXUjW*PCAqZsUCuvw%{Z89@_a(lb^`O$d)4HUa94FV#ma8Fl+ua|=TTzr7uT>aK#ckd*EvYgd'
        'AG|^UW2>)J(*_1zQ=vR|Xu=fYTK7zM8_OR}w}PO^9huZ`M!=VAsBhhE5X|h&ZR}fx^$?^1^owCZmx1DMwcS=9qnN-jkFwG}gV<%W){TIex@6IZ'
        'zAiVOm`bE1>Repb0@3RmxJm$*pTxRyYIZM0rUG9&4bbDYq1O1hR@xub+z$E=s;wC=nRB>2{t81%IV?Rb)K=B11P?UCOK!K9oau|6)rK}MyQ?#`'
        'yAu(fF9z-bf~3{-EPNf@dM)8AVyAU4BILzbpeV3XpxZ6yL(AaGzf4Dw?#m$RkKxqu?D;~O;;1PzXd)qgsat~#TVJ_a);3!GA*%#|5ZTdr!NCbm'
        'OnkD-J|?Q-e#>v@E@)WwxSg(M=1aR6OOOSJYwh-3SjR~pJhbxzEswQOMA}8+2oI+JUtvTo3;*G@s#4ygCI*`(r*!9K_s3@2`b^Hp1fX*33hj)u'
        '+=gqCaQC2a9ZT(h95G{+uLN+&D473@UCm|^=guWQFt-((>Iv)Bw0#csL+Q8{Z5K?ZM3|g1pFo+{BTNdg_E}G1Dq{RPT&Z*MVvaZ&Q^(H>jBi`5'
        'pntbqq0UXb^P=;K@f;FH`W?xOj&RynHB6tw_VuG4nL@lyz%r-@MIENe2n-f7R<mB+aMIa*+^=q2*(ioawrT=`Fn>F~coG*=6MFV^1#FJB3iRBi'
        '0wXaLWbCl@TwMB-_YsUk4KfJq%Ds;up-MTvY<3#5rq?OpdDZdUlgu_)h1n>S2>RG+Kov^VBX8?PJ)o=bmg8c6g&_DWa;Kek>!BF!u>jjqeGYnm'
        'TAh5H2m{9Y@?>Uk_2>r6SVw4ELC>TbsL2;Gz_bFV{TGtPN#;aPU<n8hm3I5hj5URB!riVqpBVyEor=(#dx(nHt{Mt<2K~rnVqnQ~9u`YT78ws5'
        'iYc}jBVoNdKI#!GxeHm>3OOe0$`A6E+eIfYm?}vy>!I6U;hO#0O^M2Gn=|{mp?RTQt2XU~V{Y!M+3se<-c&l}yI*xaHnxhh^)CA#7531DHhb`5'
        'AQ$acU8WkB@!Ek)x<r2ID0VG^E}6fz=2|zV;)EKUgtY*#V};XG4GSzKxC>N@XHgVR=3zX%EZblJwn@we!q8DkbJpp)nh8&X)^)pydAsxe@On~O'
        'g3hAzgL!ZxTB_DR@V(-%q7fx0FOf9&(NKzF>Eas$e7((HVW689$baeY$=G;s5eGNYK2#e8X|KSQ)(6oM!+P=MbCbafku{vsymol6H05E_Qn{O;'
        'xBHGq*7qA`^F&^0snc7ToQYbzTan~uDJ0vvo!P~-j}UAE&~$0EIC2!2(}fM$WFGJwJ8M;3kRa^47{Mo2@DgB|)jRQLg0hZKy031&t6T9jXidAD'
        'kiT7Ydu)2Qq|!rqBIt4tBKWnYmB{Tbh%%DAl7a&jNWm7*JXC`d`1V|@Q}=-Rk0}SjM#f7=Z%wwXU*Sk)8scIS_{81~kT!6ZDCNy-r~67%o>r|Z'
        'ca!gS+wHLxcOK?Auz^`<$Z}c~*mlfj@~rNEEV47pHs(%zY*jm_UPY*>Bm02HPmW?)YlY=Xt!f~}K!X1jbaWt|pfu502P@5KrwdDKo))bsbrbQt'
        '>h{dC(89B1Bn%GS9y1P~jFb|_YCII+IT@_d`;Zf`A(s$rHG<660ND+%A#zNCHEdy4i#!sAcRbqQS%WF*w7UySGoFU5sdb2V-g0~3$;|L09Pl0t'
        '98EZmvw`oOh*_S_)bPBUlZR6A9m+-UK3wAZ#l)6&8^IP@X0X))kAUDEkR~uon9^K!x~;U_X~y35IpjL8xIM9K@x*2a*I4vn5cAGer#e{DE<01('
        '5RM6Q+@nY>SK{AQ-`>b5qUj!9W~|l1jt0ULj5cWYj#JWEH;<L}``wPELZ@)&Rp)aP+<{RxT(cf~A@Y|pqk%#@a!u#wdQ0jq^mKj-!B-xk#nmmy'
        'Z1Gl$J{k;fptR$&4pP!pH_z4VcQ<73YMo-<ZatqK11qaN?8nu8uXoxQ$26omAj2heDv$8WqGVE`1=uar%)sj{0!c*PuxZ0*Zzv_*cK2Or!<#{C'
        '`rV|xUweCUlvwA+zqgMQue_ss=5T(ck20ImG7CM%&XBW5UKxrsOx|#52WJhgG@spk*UOMMtJZY9%X+`=eCiLUlG&6AG9X*%|Ke(#PZ%XV!)|a0'
        '>n%z7>Tp@GS%&%p{L<Bm&Msh`faewIR*?eKf>wD4f&)j-dSJ#jKS2|RS!+4S=?hQJUeARUS>4IXMj1*!=IR$(6Hq%ZWVz4@P5FA`%Pm(Z!^3<o'
        'OQr!|hQ*X=?AUNjqZczSY$hsd&>IGOtGwk#9OSwZZ6h<aBrHW7gy&L)|E`|vWjS}J7zA<;b_F_Elg*RtnVNba#A5R<qaV;QnbP=_{buf<QkzUX'
        'AGKK=B+6gX(y`2FeKB#I5FOjTtyCr|(YjN(T`M$L;97RUU<KOmQ$-xK$L{4q4lYokibrPPC8omQQVWZ24)-VMY`Bl9_Jr%vSQ2MTwYq*Fy>oIU'
        'q@f)GY~$xv@xdrt4eCRBARikEp1s#ex_Y?HdFCr@9w8cGL|&$=7&jv@I&`DGkr5>m<xr${F{Ii(*<Q4L(sk>qiCwIsB(bC{yH`pL42o6&;!Tc|'
        '*CSEFlZ#nuM~D9R%3g82p5Aw-?8Y&TjIHj)CPTH~l*9@PM+%LT1r(>DH(qT>Lp4Gm@+j~vtdc*f^9*usI+cr`gDr)VM?6kw?T5;YPB474AY;5%'
        'AxUehQ3N&f-;NAM=+dj%(3^{-e0%L{c9b?0h#6R;P>h;9`><|Rpg+MZqc@>Rmp#+4+VpvI4({BnM1pp;qx*ED!*Y7Iisg)KBm&Rq6lJGu5Lo0$'
        'MRTleCt)g5LsB-{c@R)z(2N~s${q7|aYh1O(FQLgf@IzK8u;YlCwII-ie|Fv|B%j+;5>}hP9l=cYq2B`3!cukT&lc`Szy$6I?hbVNi~^=vzSXy'
        'rXmO#(H8Hs^zA_8T>wrP?eyXaZsertt-65*OkLq)FTB!onD3<7%rF(HBq<kp4v-lzd1ByID~?CRLRvZ_7SmOwfsdhx78s5p*L!u{QE8oBwxZue'
        'Z&@WyQUg>Voz2n%%T<}kiv01$h9o}PaCWFB5P2Xr8Wr0VUVHL7ayD#8iy4aow9>3MQ}8|+?w2XP{Jt<h*aaK5Gv|nIc?Vaxkg%L#GMbX4P{d)#'
        '=ARUZ=YkItJI;`4C!Fa)TrjZ&81zWZyUE8C#1h=r7?jSJi5~xJ;&686(@pm;^dbl9qn&Ahq7F!)L*R0Z{<a<nolJsH9eHv~C8nEvJI29BBk7;K'
        'W``k`>7vNm%LckLg20G#so}P8sNqPO1x=fgI?{xr9f$so<hShU)v)XqOt<&3jb?LS7nuog7fQ|rND#)0Ukb(?PtbVN4Dr;48HJ^PS=~}fj+Jj@'
        'l(--!4D(+LS1F|*WkU=fnc691hB>|pQ?wPaF5KpFr@plo>)}SJciqT6*k32gX#TZ%mawI1JDSRbjI={xt@ut&#rdzpI}IwE2$|UDGF?)s3s|G*'
        'XBWt#j<P+nL&TruvAlm~v3mSqt;5bHIh%`-pxI368@adf>L&*_j;m>i7QpCO>URL$6c=IODWdanQ<2BhLZC-2s`Nl!2|1dt4foRRX_}GLn<gi5'
        'Bqx@i5;QTuI9*5JW&yzFyp*L{u(_vMdl&j2E`AIdnYo&Me#nWkVXc-I$jA(<LxhR8W7^j?*E)$99XZeyJ=gvT`sWrJn`veqSX**dXUR%W4Dp5c'
        '<^%{0^p&8aIofnA-JYfe3599Gkw+o1q~T>Bt~K=o3+8ZdD-8^DZSPv$dstZ;8o$RYZ@Uo*laOMs!9>8YorQmAf<bm+e|T@<>7MF^OyoJbwQck8'
        '<XYojTP<0_rF%sS+b(Qx0*?n0P5jj%NBG$EEZvr-@#uPzVi9M-0IMA3U?#<h<QmDC)m;s6EVA_*kD|NQU)ORknMn3|T&Y3F=ZiD@C%$R)CPti@'
        'g}{RfM2#NcLVj?_$7v~KJ(u9E4G;F*qj{v#B0vdjo`5tVSYVEHwCPy7B@LUADw2YcXMudOda@1%Rbg#g)fi|CVTB@Wr%3$i%obb0oK12Mk*NZ_'
        'B4eb0P6tIX5Y24upo2jIP9CCqj<(52#(@zGExUIhVPP^>YmrKW=M9l22y4iryV`Uv&5WkmXv)$BBoAc*AFvOyx|&Y{M*XFm4w?DYYYeG$uV)cK'
        'vP6kg=}<Ev@SVfMTL@8xni#>eFf1`&YBlPJ3D|2^u~xROXZ7DX7yB8=Mhq8GOW^cCrUAwhd%T=&^C@9O({QA!gmkoXpn;slb(Ijr6z=DKQP<%='
        'hT>y~DsN`;{KJ_|`iRS@(?va6o_6wH_%-LR4|b=LO#3i%swZ=8Y$BS^P__qe5w8SBPgt5LtO1YaUc;lL8Eu9mm8DBX9EZO4xkKSv&6i$t2hYIn'
        ')r^FcjtZ~~rY4gNd%qn%y-1|U@X$v`1#PF1@pMC+e8*autSaZf@*5f4XEfUaxQtpFQcq<14#qwqM>^T&S<;k-{RlN_;*rNe4cg0~^iAZg6+ueO'
        'cK8Y?#vMzA{LDB}f&pzfi4OgO46Ka<>`@=m2Wlx>HG5>Lr)4@?Xy3xwjNvkBNtoVnX#%i>9L>+BW9jC!+l^3|CLnPlHTxti=17b_Pn!Jnp&yjt'
        't(G-TO=!6jDiI$Z2c@)X?$iqw2qCtLz#|8i37|-Lv=Bc7+lb^^?DCG)U#K*ISYVIlYs0}bL)tA!C`^-)b|B+IE_zu$n;eBKDq>){FHPE<6m6ws'
        '_e@oA(iz44hV$RAlweDTMFJ=@9xcv)1-2Q;wYVh^dVtcvVGVY?d~Ne6VM^0*q^>l%h*QwrvI%pn>E401u;NN3UB1F`vJO?blhqf9sS@EUHJVw$'
        'OoV0TC-WT{;lCo<9=&Cx(%^Yu(nMelcXaO>j-{E=v>aVcnpot4FbD~78;f6x)C^7fPO%|eUK{8jyrqj<s<fpCTS6@JK$-Yxv3`qdGlpw%OQQ7#'
        'P7{)K+>t)FxtOr3-F~FPG*M{>Gjp=L>pkvjmkE(g5Z*Alc_q>_hn#8C%oDc!SSExr1(MNzi)=HT%NQmhd*alN#S)05+YMLKO==pEranzp`jPlf'
        'sNYc5cg4jMQ<G^TD5p@Hp;@0{2-xK-TA_iT%nSg0cMsp;&S_E+r-xh?Oakm)X5NuIM%G>LLgWzuR_`HUm2o&=!C35oCfMq^+UjzU)jr0HvI1@2'
        '3vf;pv*yk2z!m+y7_{l<k@8w!nOj~du2HyQoPj==#q-DbmHFz#N4?LjcIHTx;c{e#MyksEa0Lm>IXg2!pafAY%3?UMPB0!F#VZ^KM(YxmcAaXi'
        '4&pH|tj3Y)md>SSB?l<o&x?Tq>QLFB*%bJo@co(>uxZw}acylx&nB3Ey#G+g<(li^0w;|ROexrl(K>WqBjU1mtajhL8H(wn9eSstfzaQdwRCf)'
        '`C)=c&4^)|J;LN$#Pu9&@s_wkJGt}D4Ak3N9Q82POl4p<=wwdj6ini9B0Td&a{y!YFgnVSdLL}N#db<{08VtpvCtqyF3)eIzeE31+-rD5bgUrG'
        'KrgwzHSN^6a)iYrOA8&?n^$PC6k$F*rpS(K9rIGN!O~8;qnzB4T99Sgv5pE$X1C!M&n}5@`59~yn|~+fiX8Y*A^i&8@I{`LH0;BmfrJ<KF%AR{'
        'd(j|F0OP5IiFq8xZZ^*zP-18D!ig|=NGHstxsdg?jP9P>wXS4jQ6+<(3-e=Ztw9-CN2&v$MHJb5)7mc)Y$xc&qcRW2dR6HbvsXE=XW9%SdF{rU'
        'Tw$(`390BXTM%$&D>EOC`Us21<$~!u%S&mLaDnxt5pgrIy4(oOG>dD?6#N%z;@0NT<??+hy>+Mrr~ctSosq#HOrqVzDN(ns&@)W~ksB%GFb+KZ'
        'Zr*+RH<<6K<`4#)^>u1B7mF9Da#s_v6kK9*9wvg4dcZzVbQ7qwOx{`Ha+<%c%PETe9A)cy!qZacG#mRKpy{8;p^UX<a-s{S$lqAH3%a~A5sYx}'
        '7k$t|UZTdE^&B(!rRc2}`s`T&uzBFn++R!WN}9YZem0_kQx5cKdXB|wr>l#5V5u)d!_F+~H8Wc!xF0sh(^FUl!$Uq3=A-EYSzu0kxFT&G!+g=t'
        'kKQ;=ewNU<T38Gx$yT|@=3?cS_vnVOEAmSQ^XTXt)fum!8<M5TtBsAGNbe{i-0di)iSf?4=sR$v9$m(RFp0UEb%f3$cBNNh7tx`rMcrqEfO@@F'
        'i%$#@Uo;peV@=yqLl_e?ZR535))0mRV7DU&Mbp+$j2QId4j%Rcs?H?K41C!ZJMGm%KA@<}HeDE6;AE-90VQ17hoS-9paYzb`Rb?)=bK(6tzc8&'
        '6udk<M16+!3LCuPAy~R>V&aoB&r~V~<DY`{syQ;C=B>CRW$J_CP9Z7WqQ2HptBc$_G+!gQ8_kI2n{}v*r_Iqx$>zZZ22YnO7-KaG)`O)Q%*WO^'
        'A+fI6*02h~HpJA$<SC3r??_ES3sTSsScn1gLG}>4ngwH><b1puYDRDItw!y@F5L&G7isn{6*q-1k8g(JfJ)hA_8q;?ZnPocufXppW+=f#=H81%'
        'U|76NyNGWcfGpR{0{L)~0o4oT@qQ3L1`i`P9_A~MGLfk%{ESyW9d>{QFwmPtk#1Rn<EjqRnGW!|hV3O`x->JCkpvcK99?9R`#9;D^jICK_K_Xl'
        'wU3vD>(D&7AtCTz12O4`(}6V0m)hF|upOYVu#QcKP>U+)y&_pxO!FgA9^K~EIE;fgYlgQhyO(QqSPXN)L8w>M=YW1zoz?W#!glA+W;b$le5=~^'
        'NRDpUuYTd(BfCp=rL4!*iSGzSK`Y!gprq51IbIAwtQbJRT&$(jecKF2;H}YT4krDecdOcUO+}eNx`Dw4Xu2zYIgw@uQ<a+}<}vE4Z{T6~j7jQO'
        'GIS29WkhKcbrOLB4Tj8o-FknLcqZc0XEO-v6#4Fi`R1UN_I+51tIiE4!+BMq_0$U?e=!{$OcU!l?LsCZKr-<)J<JM*)5}mQpgT%HMriuz0Czr)'
        'bdNwrv5+5-;z2OtGC{^69ZM%3Y)Ga%;dCV37QSh7N@6=hff6FiqsSBBZ+1&3+l&->@T;nfN?(p)ac{Ec>amTk4g%hZl$@oe>bHDmiIA=l{8Q$b'
        ')b?B>_!38b>7|^>zI&K=JgPBv;~@<4wkr3Kmx6<GBFk*Bp#LLNI(p}ZKI0@fh2R9~%xEqHk_6Qa4K^UtoN;p}X%3qvHz{l<2-=_lzSe;dP@`i6'
        '9y)Y5R5thRu+M>}+EQr<1(;{Pu+zvV5v4Lw!Z?DH0rIaP7l%5un`7Gci}e+}11GCf7{Y&&*vaH-Q2TPv#bR(!S2>RgKHy;3KpQn{rMuN5&ectj'
        'A#soDdTf%Yy5YfwX}Vv2b1Z2SQ=gkC<~a%ku}ZhZ5><81)kPApG@~j$NCJ*|u4)?PA4ml1^Z?)-*Tr@KGmI>ilS!;qx$^iNxy&h$VW)*>qlMH}'
        'BruNtwi2uh{R3+eA1ow`ru8Cvp)C#;)@pl-#6m{K8Qt}`BoTF@!iH;_TW&5T?O|8t6vTFZ^W@!8geVT04>Ltv%-{zg@3@q4bBSSFu1QbMdUek{'
        'w)|W^1JXfGb}hPCS*GQS>4OC7LBR|Aj5ARfUu7AaO6OCG4;tMY&T8GE_yb$%ak-?(&h+#`#>g$YYk^5e*9{;hylJjE9ZOoorq3yb?GzOnZb-`M'
        '-Zy=JTDUhGio=Fp=Dr#=7pOyc9GQ*LUHUc6DtR6Wo+_<9)9p;430j`qpL#8bf+J&xIM!=t5DM6wD%DT^+LRg}R6AEfc{hW%6jw{p^gKh0kXv-u'
        'LzG0>i4i-zN%!3R%9~ki+ML4J&XHLn$$~!Grg(ya<+ujfXv=_+yeKTqVP5o+vP%n;IMc-?dt&cKTYy1V0yHn=Bxp(%uQ*33Zjqa|nV%M`zT2PS'
        'Y+0EooNEg6l`L$zu9mOKL_>>_BhJf6rQz&1gqRp7opXAYcZ1mUIb|`=aG4k;Ci%NofrVzp>bh76-bqH<q{th|K-E0yW`HzRigVP5Q$hBGxqBB$'
        ';2C!_p3Ve>L&y<=o_VquK|mrGfq}w|M!q$(g_-c`nVOzu$XL0Bdo5UbL)i%wJH$y3{q9!6Dt3+Tve*uiOz(iRtU8zcfo$GbsW!G|2o8^q*(H^b'
        'oGsOP0aZJLG@STESV(B(Zy~=wG1=z3goKB3Vu6NBKjAxaQ%@$ZBlX(Thb`|FDVxkYWaOM-UyD{c;0~bJflhbMFXxh0v1xM?#dd;>!Qyj1cM{V5'
        'DFZpI)s0Ahh0fmTdN`PfnA~o|sGm-ArP{Bn)(I3v7ip%M+?<EYnbV^?;%fYk?0@90d-k>G4SUk7rEYrqp-0aV^Yyr;1MUVG6XbL+-5g9aj9sgn'
        'F!r;gM9fN;GEMp$DFqIBL}B>?!&r@hJi$t)*nVX8=E>8{QnrP=Nzr*zDu(Mta1fQ0RtU&UcF(|O`Y>}~EsN8V5G{6o3;$Z+(t&q_iw*8{Pu*Qi'
        'Gmu@ayHK{1gzl0LuEt0m4?G^yMS6xj$5!Z+;0b~_9ob4YX-CTn!7-i<Zaw!R&&jG(7FAkRpr^B2GBz`cEh*MhIxQ6uv2?_M8NVdzPSBWWr#tE9'
        'V!CDQdY!V^PLKpK0KclG!$1H<*y-6f>?QPLmIRC(S^1j#Aklo<miDq<RHa%~rB?%5GCMP}EveWtVl9*NmW;?ax&?u+*rfyS1{vR=PB`l3U7Brt'
        ')8{USd5Y{@B1l=P<pzT?k&kfK;OwMFWjtxWl5o+&u+&J}t3cZ8ds&})tE;@~0&l79$j<iMVy470sngOCEtGCSU`8+rz25-i3+^-@ogSvy#IDOt'
        '68jMfm!B}dUV(s=QV3GYF?n|+^|`Y)BDNZHR!FnL*XmNOvJ$m{mfh~T*_Ko6X|a~k>FJ0TNWX`H8NoE<-Ed<EJL#*#yL6M73f(2K9V2b0lB2Cg'
        'V#qG9W`?Nhd=%@m)Z9y@t-{xfRK3vBYXv>kohjOuWNhiNp4(|zi5^mCG}wZe2EjXSY`CZS>h59EK6brsLfKDKa=5W^Z6|5rz7h7`kZe9LR}9{t'
        'rG*UIoaPff2u*f3!s@mwdv4y7$t7t}iNE7y{?Y-$;q|;$AIKohOD$LPu6oD5EK1rICKqXnk?>MCARV+H?z*VJ@a{9nyMR+CbKL8vUvwDHKAqIX'
        'c|~Qr$JH;IX`I8l7~qT$-qTLa^@7+D7~<?lU;XwA-o7o9-v)-$hri6YUfW%;T*Q&pw40aXp+@<NwUTuFITU2J4+jJpOr9W|G_PSEDyOs7C06~4'
        'w#R8)DxE05G<tWGhY@j{4pY6xh>RC>47O^EwQMiitdVwS$OUTR;O3(knrBPFR9(@qSgd=|0X+Q@%%IaU>hh#S`@9D8T*g0(RT@VPzl?VcFe<PU'
        'N?r!;*(2P4(Qn=y$hKWwyz@w^OlMHcwe)+9#i5q!)GiEGB$@WZ4VO4d8tp2w-Ud@S9EkLUIm4P`1?e;N0H60EGqFEhlML)x1{=)Y@aDOQ!OIvS'
        'a>R%(LJK47;c8Rs?PvTTRm{X%8D-Z@$I&|{o_#!F|9W)|k_T~=$}kTc$!9g~$@DDr{Mjx*=S?#>T{Mrr`t29Id)ps?6*65mBoJ;5Tk*;<QcQnB'
        'F<HEsyU?e+A95J7QSh-;>jeurry3>$EJ9UIXh;Jpk*8Z6hQUKNl?E`01TBfw^Eh@>sC>+`11+O1)Jfm{qPV~N3_>2zwpo%#2#0jo=8t^z;oKOC'
        'P{_@k5$k?2ZGt_apg+trvMm>ZA*9OCPb}VT`ry0Ye#5(W#o!S$Ts?kV+J3F(Vkx(+@Nkv?!dY}P)Wo}=pFR=zda;Akvo47NUK*_L(6gM*cQGfs'
        '5f#)(0z4e^Cyn%o?SS{GQoNWi$cn1)HnDqcHYKq85tv9RE*Ey4v53*Ih!y82=|!5>VOP9}^|3D-fYxJplpz7vZmVON`9K#4mnZxVeYodmWfvXV'
        ')sTvwP4ayf`?jIi{23b+cha=DbJ$(EoUWf;B5^`4a#3LrabxW&UCCElj)Gr<AjUASMUX<_j&NbDB0Z%8TK20-22JQO7f%|Y7}W&tUl1gNw`TIN'
        'cJuS;K+-NXv2V8q?KT?~Ys)caMuy=ix>d3O`+g1AF4AH$GQ<#i17g$pnz-2r<%YR({0C7(G4aNQIYj{t_`cQvF^OKYbIF<LG)QJvC4J#hEkaQ6'
        '2wjYx5*`srJVf!$L#0VUwcgnWQeCC1?dVxECxgk23=G&EiX^e^hBAQMPcd-r1lp&+5Ho3;5Od*h-k(Y>c`%09cCrngbvnw!7HbtO?y}}}vJ9;p'
        '^wAW{{{qiaH5)9_p<`dG#L-Y!dh>J=%?dT$YS)D5P{F*2x4ClWBLG+eW_*y77CbBaCm`e;c*fOxN2x+>5`V{kp*ndF3Vif|x~<hWd~#X723q0a'
        'gsRzbnFOGM`w8G;TId=mc3D2ANQt1_Uz{p%#h%sxbJ4Bjx|Z3qZZJmcGi+iQwBSs^jys0~2-Sa+>t+;stuiX1*icM0WdGRANkB+ei1u;5(#~n0'
        '*A6e;860>;t|X~s&&W`*AiQh)aB-~!Anrgb9e8sQ-R^Z2%FBT*-^^vTf{IXibb-bbN(W5-*G4+KiM>`xGDiUih4Tn$-I}hfETm!A6g?7>wW(Gg'
        '9{rBI4RW9e>uMO08bwJHZxO+HeH8g%eb2$<A>Pi8Fw~k}-bKP*g@u!Z@=l11?LR%%Q_aCUlYNs-ypZ}f?cQHQieWXs-o@Al+uC4GME{Yqt3&ZV'
        'FEGAMMcc;2&+0)Dcdej##TPI#J${%N$FqzPzI0gJ@K*EaZ*D3rUg}c2Eolr%?8&#~$jHmbXW|<s&M3I@<?sdjQLKI46QyAz$3W-7epdggtxILU'
        'no70H8V(nMhNIRj5k0NfVhzmibnUF)C})h7P4P~KY4ma<_VbdzA^{EfBwdI~!Xm)BU3?huKo>9<!3A>5`kb09XSpT=n9dk_nvbMDSQc4hD-MT#'
        '>gDuV7jGqEzgc&%2QE0eJ0WAm9)KjcP3Y9YL^`H4c}=I<Ez!0}#m?f*^cVdh7`oGwg{w1{&DW>%_;H+e+S7J930a-fiQ$*sN^QvVom_T03R*Ds'
        'NG8GqsWS^YJd;Bn(`y{adJRq{)^Mrm<;VjrHO=l64uw0u1ktb~T%aJ=@ANGV#PW=6LzDBIb%QlULCJT4Z-S+%vZ8d(dz_t8+gt?(3yxb~@Lmzb'
        'x41Baj)b%w;w4@PSJW(B>P}t?mITN&R|5`BB}T$;04#mF#b{zd?OvM(uo?VSb12<RrRcN50}{EpvPpC!uuQ`=K+EE;Lr)=7&N;n79Js~z9g3wj'
        'ZildlLS;=jF5WV|7rK(wIjMp>u3FC1!wC@8vK*P6UuY-Pey43FB<Y+FsEr&fL-`&f6*NCgoI;m*OAckso*`immJ)v_nrld*`JrapQfu;lChMQO'
        '+qO4++&~xX34@ty0nT20=9nrSemapfOlJIIt<1&zxYF!t@Ci|_*$QEHg~#$Ngi5W^%{xO=oV=N7fUkeJQlf(yB+2|O$Sw&}d?YJ$<fPmlu^7L9'
        'Zk<`rd8|PwLf$JSsZ(b$J)q(DBeDD7=xGe}ID+{m==(0Xc^VHsjK#i-m7YeF_i^KQk=`GR#O@=cXK~P@IOdyh?>5AF8VEiM#BKwoXL00huy`Nf'
        'J&weB;<=|Xd#bFbVnU4C_sdWzVR#324K{QK^=1K6yYjXc{17D$e2=lzy3~kdi-tPJZorKS$qtW%SJSLSpsNv?nN3;KP>RJAIoyiX;8VRDXZ05b'
        'yyy<B*-1w1oIu2*u*`P3M$+IcAOJG83_J{Ula}<+Tg8;Q8z(4ufwIX<Vxot=T7|Mq(DTlj*37h7)A*iuh_JSWOdW#<!b>EPo~j$crd4@QEEd%z'
        '*8FS>THiyVhOZY2xARhsdot@Zixp=M%Vy4bzNiP?Ha&iZ6dOtPD(MFdY&avmSzMB5%QvVXU3fUSZp#AX=nN3p#?pW@tk-NIERy5ms@zElnjV<x'
        'w~`*W35iE}hbO6n`?Sh8S%qgAmq%%jy9C9Pbj@8><}Q`;2a_K6sfec;hi55+Z;~tDWfPv|T^=PpzR65H&D-2&XYLa!e>UlHn~ivua(I?AxXrA5'
        'mri(=b$OWcxJ^wwOWNFLW^S`750f5QUGF8^uUcT%ni4KI{1pZ#WjT+h<s34w&DiPg0}?T$AA0b)44RE@tB0X+f|;Z`Y>opgT4R4Z<>}!lxFo4#'
        'n#>)fkG}NHm%Dw}A9V7M>=>!hO&r@c6>BMdydb~YRS*piQAKa%*;fDSF-$|n%?~si)8w|LgL=-P1-AE})FE9%3J<?SUXweCaO?ZEB|>iXn!-Y{'
        '<+zHdd8J9z8>gq|&v5@uzj<?r{Rh?>T^p3?_dF{j#oQ2GbxXOkXi>?=hb*YKg6&%YFvFN|+&vNgvNDmo%j{5QAnre)L+?a%Pd++zDX!@Bir<U6'
        'koLfFa#z1QycrUpqu{}}zWr`@Z|Wv0;C2PKCrxpLb&6Ea+4)vnR<`%FevxcPXyxu6sb>h7$S0j?Gtik*ZArV98EVOf7Qgn0D3Nx8xsDT>?|Cyx'
        'DdX)Z2O95=vY9A|;LW~pewn__^k8P8-lD4j?lPEC#CfQ$J|PQq1=q`^Nf|u?JRe@rW)WrejmbTXF|q}#we+->k=ByXk|`}rZ}7Aso^+#`_|D8~'
        'rtjYJL9Hs=qt+G<wW45xxdaH^ZKN4Waeuoai8q<pBJ+wAd&}WwsxSlK7F^{WA?T9_T`Og+Pd<u<Qh_l~SUviaP&Rv1PG8w?6jko(9S_PH&q@=w'
        'Rh!$Q#j|qGqoT@f`QuqF=&s~*Q>*z?MU~r%$FsV|v%17><>tO(@ua5nu&8oZ{CHLpx-I<N)@uG#QRS}O@uaHptT1s`wz(}?JgnzDs;S(SKb{qX'
        '?n*v)m6~TomEX$i-sf8%r&XV3MQ>Bcx9QSHndOIB-TTz*)6DdJ{`s4X@t?};ev@;3o?3m78T}@Ie3vtQmRNq6*S*QVK1oa8=brDA#n1A(zX9QI'
        '(e*<J{R{!$#tHY}_)!G$5WwF8?Pn3leVlP08T>H_e~+%8A?Qa4_&!d!1;@_<h-U!)7HB_=KW>AJZz6-I5I%-o`shUO&5zdaR<mx^&?p0BUOAJM'
        '30VUZh3Ea|{hN^w3-aWHdr~fQJdsRDDQ_qE<ZIu2x!d<-^kfE2Z6;xy;9>I;aGUFmQA4||*91~dv-Ek1){dWj1ieC?wV6!zX9_t3i3U{z5#4`6'
        'y545kpL}#rmiF9Rrg_o;HQ9dh-S58P?VIM^K$@|_$H8CE(r%W#P1g?g*L+yc8nt1THY<@$9<6(z70$8})AIWn=0zaU@ap|Xyl_!E-KU=%iR_jZ'
        'eP!U%Gc=p?=xg76yW95+oylwY*x9zbI|o{uP?^A=YTJ;9Eay-DAAlW<ou;;<G3vC~u^C)(WzB^mo2zpPy5rO9eHJrRAM3?}0PR7QG<0SR$QLat'
        'TvkUFLE}>)T_xhHKQ&9>dhyf9yd1o*0VrdwyFtvv^7XCwF7e?w83uj`pO?>(dHt8{katkXZXVun3xx!Lp(c3S)8+@Sv<R6s$MrI3hNzKkCIsgp'
        '&YcR`I=UIj*;;Z7W`bk$$aa>kC9A_q4p;Xe?lN-$JGQoCl1^1I_;t$ddE;ZzLVeb?3~<<xO%~9@_OW<HGJ@t^cNJq`5J?g_bEMbL7XjeLCTWFZ'
        'F4hq*>X&A7&g+eX&gX3(JQEFI+FdaMR!@7Ot$|$$*G5}s|IxAqP7U@y*2olbK<!n~rwT>Z(t(hxxZphIc-s8XiAifkZr2_=3BXs67_-u2jX=xu'
        'a2a|aSXC!>agNM2>yEIswXWz(oKvpydgGMyS@Tn=HiCz0jT#Hr+;6B`A<?whhiz;%7?0w4o&g)hClgu}(ws6CSDPo?ANBR2=;1Ofg=HX*TM;HN'
        'ET1mU?-3FpnZ()#{8HVfLm|o`QF*U%zWJp2p=SAmt<6?g@4U`7e{`E1kPSIFeOZi`;)eR96sIu7rM^x#9y2~~B?eiqy)FtEg`sO2Hf&VbiqP25'
        'n~>g+qP)*I+IYnLNT%75lx44d31Ia>XYBmb2&;hN*S+G#+PFSfYLW+peRZnUUXUQ^&Ar=iGYcNMVYw65ubLQ^;FV->k^e#a<;{=^huF1J1f|nJ'
        '!+;+c1|U|Id$-T%^(CfTr5wv97N;~>F2VkHKpfCzST6!ia?|9C*V;Xv&#{v387K3Ud{8JQBYI^ebr8da%}*%dSi4?Ru=Zu+wam*Jq9daHU^Tz|'
        'TFa(4UN+WdOx6@pwyj(^OL*li?NhzW9a{BkQhO3yJdqHP+<|l!Rj05S9Z<LfC~Wbn#WKc~on9hktCjbX545nwOh){uJ*YGL)*(@-#4-_a5#vgS'
        'B&@ZW^nk!kuAmtFPQv$TI4*{5m}O2U7Rag5F+7dMD1T0{aO@RG)|NP9<GJ==?xu1wJq3GsJbEWXv29Z=IF!-R_pYd6A?nw=S7|rJEH9`%j+3hT'
        '{IjB3He*iL4g_Rh2K`#n4MX)YZPzy8nY<7R&JB+|_3G>)X}f(f&y|<#t%n)4Wac)wNGs<~szG?tnKFV;Z>6y_f^LxPn)@fIlWYXWc6ji<J4xbu'
        'OQm@exV)cyAe^BTYARzk(<HU6#fB{-L#LD@M!l=TnVkq|C27H$E?z_)UGLzsjlA2z@~c|T#&*Q>((_7odrge#<n|q2K=U8D=?kW?(_A#{0Ay1h'
        '`{xAZ*ts*C@Fi?OSDq$p?RN5MC^UK97;imckcRnkGVHhnNmti0`Bi$CiWXvEHTvk3`ZPfrN$tc5%LVU9xysl?;<UOC5dIF6;<>K~dQvEy%(y8l'
        'TvXGR)k%JcP7t0gj9N1VU3XH}@^bQNpxe>^a}sfc3YaPoCW`biD|oz;eP71Ug&MS`V9~u*eRc-dv~;9<<eH|d)n3<d)(&n6b-WqfzzC}`7A$d^'
        'jCq9Xw!Un0H)!1gbd^ad>-Un+vXf-tm?rbSK<77DwV;{Xh~cVxj&zfkU$F%h7SkOa5ctwXt_V$S8K4bfnQO@bHi8VfX;cr~>_y;zdcPofAt2Su'
        '*);q7X3x?9q|P)Mi;Kxeks56v3n%wys9wo~8Z@w0n>)ipc|p`vN#+G~Kdo-TkOD0vdmO}&(j?h46sxVYbg2bd3ds#A3{}HzHb0YAIn7uoe%F(f'
        'ue_0b3e;r>cDRO3Zi>CkRx-z$b1_qp#HZrx6wCn$Pwl^&sfiuV|53wW1!tu$$eNhs3Tv3o|IJ;dcS(bsCamjwQ<NrK?MC{;V7lmYTS^?*BYR$4'
        'qF92HVmTRi;u33EQPR&uY8Na1PGj>jxz0q3GgM#2ARKTey?;8(=3lx+Zssc$KUF2<D=(%!io&SLtGkRT4@yPzWu$fM6gnMFjV$Pz>YgUBHXUeQ'
        'R|3(Fw8uq(#AOL%y4QbqmCd_^DNY;Kw7w}z6SH<N`8X60P8!;%ek@cKgrrSM!=l;^7Gd+)u~=>+_BD+ida<Ann8d)D3CkLWX>Pwc%JeH~kh=v-'
        '#cw*(WGt^HpT*_l3A(%5J|m%6of899Z`Bjw2_V+-LNHr&NeP-8$n20TP)zsw=_S*@G<%$8EDgZB!la<()%3?<>8aP&nvN9(We2J2;{z0{t0UKp'
        '02*L^q05HH8h%NC-#leHmbAysl!e|meMt$+JBeo);g=?It=4m>HsJ=}F0RZ7WIFP1NV#FlhQ%6qX@0-?$#gHxG^ZU4_3!%9WGru`Kai;erSOw?'
        'GZSr2?%0_t{DV?ar!&mJU#Zn@voO=xB#>47xbtup@wpSmtE-z7d`ZQ)Bm%Qv(R}j6X7o0F4&Vgqi%yN(wN{xLUo8$E*#;t$Ij>GX>FZ9_uE~yC'
        'mTgYU#G)%mJ&};z1m>`Da@%7i(q0b$$^HN#9f_*f15n9gl~J+oo{JspRbPZ*5?FGuopv(=r@{kBj=cupSY?ii2ai1k!&;O?&JeHHiV-Q045j0)'
        'lNNeHr{z-E@!F0}y$`Tra<<KF!8XH^=Au%krnj#b3+7L+p)O5UZ~eTq;{5*Y+wtM!-?y*BmyumxhhGB)|8j@7w=<1}m~O7&^ZVzW{Xg7Jo%~eA'
        '!|UW-oQacva)tkTJMFw*U-#z66B~Hh*EH03fj`>;mAn>18`J4%S*FIbB9*h|$JGZ2qO3_07JM$Qhq7j4x{8Va_JSYu3v7pZ$MqFXFP$B|9sWG8'
        'wBMJ=v=hJoMLfkidP($f5gf5zScY*R)?<c=_CePc+=gI#kLjGfHShyUYH!7Hi0)NagJ&52?G-=hVjGI@cSRix=_HGDEqn~o54rjIPuo4@6EKvG'
        '!>$*d-fe1z{*Ca;ej9(pu3-Q7j{m&q$&s4RHN5}+8n&$zhk5M=bDEUELqFLnWf2M-;(zz!CQf+~@fdbU)74far_D|=d(oZ#RR@zYuWYb2D!{?f'
        '#XmiGg(;gW2QHr_@i%en?vV}*!pj1M{{H-@sSHhw@*3jnvyGOHpsS@4!sT)^lHzT-io=_}^A6kh@aQ#E%a(P$0&zV$r9`)wGVfL$aW5O$Oib9<'
        'Fi$U~4N-p+l+PoMF9@YMzo;VR>~ga$`o=b{O2I*U%Q|th3`1;y4Is4gnjhnknd9}a{6MAAcm$wS);dglGmz;W(z=G#31v-5??Mts{CWbGT>{T)'
        'xDTG#;XK^&^Z5v@U!tGYjFcNuz?B4+bkq(OHc0Q@u)}B39%H>psF8lUdAM{DVLRVU&P%6L8&Xp8CgL%4)e9T7-BtOzi+m3L4!+{rA3#S=(Wnx1'
        'O_flk9!L|M(P^NjL>xaA!`~FQf0d<@$F(+5zsVyBg!Nl-(>L~$B<2gibR&nqEpGoRN<WduiznlCk+<SDeMSudTHk=jjUfKNh}*x*QoD+u3*<k='
        't(Z7M++G0hg^hmpv%nhRp~Jhq97EdFmyE>u#<%*H-?K7jq$A0de7%wuUn=TsC{fG_9{9qg0qK7F!xu&hV3AHaJX$(~knWdcg!+E>`>V_A>zhyO'
        'NUp{!!s!;??P5OTofj1S0@?ASFJ$+LhQ3h5rvrZZt(V>ZGMRDjFE#y=@b=r!<Nf-MAEd8YYEk7(x{Mj2ymsM`rQWI*v{PnXtG^O@`^mkY%W+6#'
        'M*H?!XyV$$PB^<4qYT;M%gr6E_`8-1kkvcpsTR%u$v4*%>w#%`hKrmPG`r_KtF6`DQM6LR2;;och+%WpS&HBmL*AdpXDMJYSxdqclUGL>b!KVq'
        'wLvn^Y^AJBgCF&tS-ODLbb)GO8y6{K1fI&(a$GhOT44R0P9mDJt4W@HsP3e5bL>VFCJ9M4)toFx#eDqX_h%o|JYMl9y(d`hdj6G`>gul`y*JPv'
        '_d&m(cLrQL<)`7=Jco%VYc|w?@~%tg*cY;NY*E-Q!iASW#FO#Ohf|W^DWHM!$>bemZsVf{;RJ$QjTd=w-y18;_ABjFqro0<WvQVBA2FIC)rXR('
        'is7t<px|UH?yUnSX5Afep4p$B=GJ#)A!z0Q1aWDuW{l%Qzi<w))*$#R%WqU}d2-8eb!+Gm_qimNjg=>B?(E05+CSz&1j*d#3nNvsj%AIeg*LXc'
        'no5{a)|W7{JG^3St7(|kYh!AqMCw%&kUU1Z!Fl+tww0ZWJ#uYq29^+2(Mu??sFWCkWz^$LUI9M_li{v*(b}@pQ&RQBJVaJlP*rdm3)HfWwJnEP'
        'aduYKR%4b>4MWWW90N^_=hb<=G8=FnCcUBx!k97}s_2m3XffyD*@DNMel3|`Z^lrqc!ZMr$b#c531Ro&Zr*#nxF4GpAdC(XkLdZAi+!A>W{7xY'
        'hQm6glBFoNBOJYOY@0ll#m1}YEC~lHG3w&p@s%Rf?iGLoHjl+Z6*wTt)v%IMnCB;nJQz}}MFhSK36IZQ^06|IXlQhtuxwRz1Sp2_bI?g|5S?T-'
        'T|=xnUaT-IXr+E>)_SJi=Zom#qy%BZsfXD-&!dYZX?l9&)5xE3`!H>JVtXqSz0mt@8hh$JFZ14vRO)hyU>+Y;W6+aD8+$_ET}56Ko6}Yw8bdAY'
        '>8vt}*Tqi7W0Pv!B(NQzAR^oKmYQ3dy##FVw)&}7f)^hQ#4z+&U5sB)#hAVVkivq%ZK#eyMnjlDtdzM96M*b_AV<L$|C~G#WFwRLrS*HDCbLe4'
        'jjsGqO5Ye<fT%+ULi>|DLBdOZS^Bhwp~Ox6UdN|TrH_I<zw1c!i&QTYO>2Y^)%|LAi*xliPAk|nxCvmM-VZjgEv$-hs%`Nk!?m-T!PA+gDlV7M'
        'qQ-g^k3Vm?cRSXVu86ssw-hdrSi!t|P0M(-<xof1T@d1<&eeOBW+qV<kH2!W*wD=c5(@qIvHEEmzz8?leMvKep}|c6^8_V$)G&wInYp1kR3O%i'
        '2XgfaPQr|EB;5w44mSa82dJ-j(yC^6!}Qj`$fXU_!UXfQIr5`hf$vV94_qvD_)H=1Gfl^{&zY6qwN)MR2%u{@1~yXeCi7x5Bdr_e_-C<}_ao^n'
        'rS$t!jwpdzqK$OO&6T7bY+BsJFb|Q!>h9lo2z^>vuseB6PxHpjku*ct)ws!FJ4W_2$zJ+XiHsIEMc2f`goUm@LGQ-VH0z4~v82`eJsw`aOs$JP'
        '%$hu%*r+_=F3s?9&`jbxXYPlQpUO#3?8jtgr_#ZJcsnjkXw#i?x|C)Sn@Tr<Y==o0zcLN!Vq1qc>6PEyO4`Jx)lDe#G`+2pIIC!F8I-5Dw7%->'
        '8CI?k*WwjyQ-QeUH0Ebz_~v;ykD}7^$^up!_yR(Xf*H`B2uX3OC)=7}dKtb!qkj!4{uS8!-+@N|8dUrXu=l?Kjs6|1_!ltme*+r*dr<Mu!`}Zq'
        '8vR>f@sFe4|2P``J23GtVc!1^H2SxI;@?5N|1D_ruYttB2YdfM8qIumrey=bCGu#Vvs?Wyvz0p6g{3{-AOD1vJ*={6wLFu?>>5wi9|}Ny_G42|'
        'VSo20TpS^qq1P0DOxx0Mt^dYAx(8Or&9YnfGhnnpVuyDrew72>vf2TFJ9JCr@$#Bs_nXZMU2DSe$3GxW59>mA^HlWq`kAct<)CQO=e#ABG;w00'
        'KUlh8l;|E8Pt31oW>{%!oUWWcTcf!~gU_s`w2D9r9s>0SXzPF@oMtolX{kc9{`C8I$&17DdU9dMX(-<KWA<um`QnqA7M<9~=I)m2@?lOuudnW('
        'gSVcm;0pDaq#ll8O17^$RMb*3?233H(Qe?hz#8EtU)DX1(I0&0uB9Pqc~~=r$>CDj1%9;k+Ne!K1j=jP)^l^yy8Xh&fU9BBkJBCVpDYGZw~OLa'
        'hN&4}Wqi<(ZNp~`Tcle|EB+TgqM5l+)t9j4>8)_@&>&sI+d2^;6rBt;`3)ketr83i4tu!zl60&(%;l)){8jgStKLPVpCM|5SQ#1wzD;D-K}B<d'
        'fBFN$N2Hw#U2U@0jt{n#&3r3NjBq!z9GVH0mmSl54Mq}P>LXVAvZ897mCu$X$@o44)CjC1ItW<X@K}QnfBNmiyQYgsJC|x3a+e1;&5l88r<6b%'
        '+shq;TE}4z+p0h3Rd0`yaU_>sS&<0pGZ@W~DuaQJViR=z*>_J!(*0^Whi2`XzNW;*!Hp=1vy~(S`G^6nxYmAuH7aDaJri>+r__=n5zR+Pnz2-i'
        '0TQzQ`40$8*MLd$uIVnCy=yAlL@!T}wz-4m7-+_77DG69@@SAP04blLGCoo)Xf7)IbHMRF)jlP9?#97QZp?J)vD{@+BVEH4c9PaH``)y|w=<Oc'
        '*co9SE5UlYN$0?Z(Yd%zlea*+X>K)#*hG`hxw)f|Ug51edR9r-Uc^(Z5P^r1WU>Cp7|QYk9b-*5O;AP5{#JyivZxm03HpkuI<VxS6!|WuT%fVh'
        '(5h&vI4^?<z1<207uHv%`~Y!y2OQL<GNwzdUXBAC;o79{$;${~m^6=Hp*IEq*BYUnQN**-i8HT0my7yhXMSfiI}h{_I`*QN(YctMaP!RV3JZGW'
        'yHAc|s`*El;APIv+731&O`|m!(#`{_31STi9+t@S-$?MeT?%+I<Af7p!bpEzRGG8Y&3$Q-TjtbJeO)#C9Llwl{gUz`_Q%TRka>2`-0ab;(=5aX'
        'vssG4%)v1LuGZC@NN~;-U7^g(a_DH6niCCS%%ePK2-D`GHkRFDa<XPO>3pV(+w?7v%8XuW0T2N3?KVw|`HX$PGkgj1lHS7rKhQp2O=q;<%{4|y'
        'a~!F+>T#7sP6xA8c#lnQBn8BK%=GImPRKKhczXTD#1PeSQIN0lC{s1+P6VK6x_K{YGOxZ*Y>P=KJ@O2zToHGmcn5hD=f76yqE1r?A)(B^L0YMU'
        'VVBEl{;QE>l{~*kUpL4?t(dl^O|Mfb<1AN5wV?gAxWUX&{d;U7u`?*r=Z#@gAH6OHt)5KhD`-4<R-CN*ZsJDWnjU|2PUwWaM4Dm)HZWpc-~}?U'
        'y%++y4G2s;EC2`^&Cp9|1aZJz9%hB8rE1!v*<h}<I*^bR8Ne};GhNJ@2xH$#izWG6q56He{Fdo!_iNdnel8PGIof>~=c?vlvxjlBi6=#1EOh1I'
        'z6@hm>y*Yg!clHO?ra{{Ykk^anzWKF5(<S@51jVmUOXs*Mq2`XjRRJUl9s{K_SLYvBPydSLT*{blVYiK4$JC+_?^g677~UhND{}Pmg_;+cRCdO'
        '0hKXq3|>W`XcST%i?qJdx;jppD9<pji&%_im#e;K(zwiIIx>P3V3{v|eYhabscK5dR%Og)0y9~0!~r&PJ*ubO!?|?B*z`HYFph9{)V2-I5AL`>'
        'vLv+*a3^xJKbpt`L!o18Zrsr@R5Q))l{hX2=&4RWJc6=G;wo3j+$Ad;na8Gu92!l_neKPLq7yiJPvdR$5CMVWYGSsYfW251=NgRRB7v$y<?M-w'
        'h||r_E1N?{JtiBBk5zOQb%Q3FRUu?3bw%^>*|a^ALEr#BKy<R17t>I4)9GQFVQdPW!k9-%j(Msv-kPqP8EbY;&Gz!R=IB^FV*l^$L~tEbQ)Li#'
        'K8DXpw{!m_a9!mXjv^O@5L9AS6XfFo`)Xx^S?%SNyeI1=Jbe0AoWjGk1CzunRM{lXC6jtjxH><i0|e`p9*4<daC<bv1@dg>Ydt)pZGhrQnvFkX'
        'hlnYzBr+sr-GvU(Iiamx)C=>3w+<K6EMsbQ%4D1)8<|*MQY^O!`C+c()g;H}|5~``sjh5tu3|2FXMK%xzW5I(=DUTnx5`L6g<oy<WPv^z_$J7v'
        'S4PV}7*ZAhH*dOvNPQBZz{`LZ4`i^ojm+(2UIfVr6Ch;txW>Jp=?W9>SYsXfHK5I1^b5qahfT6R2iogG)F+p?71v6`jDdF2Nr!6*tJqb#31Xa}'
        't8_H4n+<qkA&xnz;kRW!LQP#W8hXy>MO1=Z9>xA3@n@>i#u+<CQonY%t(zIdTsF}Gj*eiU_?@<GzX~m^W}vDKB?OGR^|kT+II3!VhO-K<tINiB'
        'L$+Q;%?Z+PtklP~#i5w5W=b-HBRYl^_Ia&+B!E)_v1=Xe3w|eV47d|cI{izU#?a>w#5hEFk0FS2d47S4WVr?w5GICg5AzIQ!7m16vQ6U^E5gr8'
        '0@&524c9aI5RcXD;Fmj<5}7dHvl#l#IaLTWFw;=-cQB*@D}huC;?2QZVs{|Zc~!1mMDaE(VtWY(MpaIV0cfznL0+#IN%15b4!uJ82wpnuPP`a6'
        '=gmdG+)LWT(B_oH*BN3!WTB?TiEQH(XF@#jBG0#7U<DPK97G|ylXpvyb2}U@LTLefuR@cg-dqE_d*w$10P1jTm1AZH%48<@catPcF6KF&R~ST{'
        '@k&UOIa!xVfeIl&zw1NxNl0UAC)H?94a|U<VV4@AkMQp;Yze%bNHHKzxaV{!-591OrxeBsLb^hP>2efD$6h5{2cp5FHVUjBSv#s2wm@2ZMU%4K'
        '6M11bkJ8&Pn2=>53_Xk53mOR7AMh0WFv!2yhr(-urE~`oLDW<MFK|=fvi=&rGqS-&NyvAoO$LykP<wP;Tqoh)l`3Vt!sr(LwXh{1cY}(FbDDEb'
        'x6*84>T}9sJ4&c62Xb_!+!M3Fv%8qi$~M_4=vmMGT1+qz5T3`i*b>Wfq4CLORX^Oen)1dB9w+r=bLZ+^=nJ~`b;7cSdeg%&o4Uli#st$AlHMqa'
        '2bEBeqw2ORmThse4Dd9SmyeW0#?cx7W$+T9y8*@ybDD!r=aQB&mAVOK9wdEzJoWDM8XRlOW@2c$hv~d%h(|AH70@$$mZQ?26u0S)6nKZG-f4Ec'
        '<Q0Xdcd2fdqOVRY(bXYkoI#QfMaeMBxw$;4x7o~1g_nbn-6{;<3^Y@<muB=&_v&BB^v+jK;uT4^ATYw01l}Di2FwW;{pMf7G^TE+IK~;uM6BF}'
        '1NRk%7+eN15ldB1pTDkd7;CS+oGYs|T~KFN;<fi(&%?H&uTnjyWbDdH&fQ$NbfTRQpH}%<e~tO_DA_O$#}&7Z9^Z45#^!wts4~^yOpm>CI+=`!'
        'FggRk9=bHV{X&Wj<)nuW=hBU1YIMqB93fO!Y~onA&(hjj%(3hzWNy8DtL!84T1M2oZB=Y0SHIQHpN&LE0VG<C*fny6jQVM1w5Y{!37-vXFj&_f'
        'LYT;F+K#HqxlnAlLi?{gW9G&psgvo545TvxY+*}7+zl?ikWM)1=3>$;rZ%S}z77%WOtGOhmdSY0gHsc;oVr&-(L%yBbG4StppSLEXh%0#pH}a3'
        'Aw5*tludr05$@WefV-)$Lj#sOT);2;QC#`-QnHN2t|=0=nOlscSWD-$Ohkmx5%xvA(y(^G#K1V|pwp?OB@8|8A{fUv+PEKHFljt<Uc{a2#wz7f'
        'QTW>x<Dk;=mou$`G`GnU&QJ!CMR6&hdSOp^?KXQ6#hiltZuVru(YjsybgOr~Eky<MN^@sswj~wc(qXSmPNpCtY>t4h1uKcO10@E+Nv9l+B<)}-'
        'a7tgCo@JIDnq|Lcs9zQbOVETKQ>|fT*?5_4Hj4;)%<fJ$5+5q2o&ZS{+?;s8BTcn3+S9~~aUR_yuIO0Fqf`*d?a0c$vWbxfYx$eVIlRK<jPqU*'
        'O5p1RhaJy+`QUINY578HL+W0q2I1qfj?UJ2SCThWoh(A}ME^mCV>zltPC*D2C#>`=vwYMyW<SlkcyEq$RKLI2u<0$?F+KL*QCex$fJ|ez4D2g;'
        'm`Sh5(`1sNhsP1xMP$-YbpXMRUef!9+jz5ip|(x#UPs7ka`xNIHEqmFo1=D+k*72{49Y<*h;e%2N4Y+TB5LAdl;?md;_BtuSVA<iQ%XK)-Y$y%'
        'R-=l#N-GFtE<5wEnLx~(S0rp&q9LN>4DvESNlcwMu;G~Sz|DE2{d?)}OBC}Efdf0JT+e9yKo|P8r(uKFaxSre0|D;f<67X(n#8d-_)L&U(vs<I'
        '=d4$xHKnj-l>4$o)k`Z`7RZ!#OUAYYV&=axZIeldjG0@wmoZAi)d>p|(!88;x|3!PQ@cYf+kwKWNk7<Ld(-HRoY(_mazIqso8mmLG}(qyX<BJ_'
        'JvlZ0L^sYd_u{wC`e~N@TB)klS+Yiu$?cYp&2(aB!Fm#>Wg#+vZc$&0R03!>kk}DUIO*<WUN$q8y$flc>14}I(qWoSOuVy<N2rZr5Q?l<7iBr?'
        'CiPiBmx2B~Dbd9r{whjm9krGJTJ0+8F0EkDliZo4ZMnr)W~?Q4T1uh?(h>Y+?2@p%LB>Em&1<I@>gF@mzDsGIDBBbC1{=Z4hfZ|48rPw0rDc2i'
        'tQIcjc)95HUS<BMOh-92OMy|w%IZth3o_juN!rLUwhUS3b|N7WF?5RnBX;@1-2of}^`sZ?-lrMO(D4w*I6K*GfZybB-V07mZ@#!cY$_lX?GaJY'
        '&ocD?U)#0pO0FBpf4S=tKvM7f8MAHl!Z5B4V+`BCcotsFzYil)B?U{AN|e|*_C3|7s!|k1<|C4sAt}@({g>peG}WT10s*);d{&@E!Nd|EN6`m~'
        'oh9m%kVTzt@fZ^iNDX&lZxa2eTUl40&K^9TxKc)@q)=#pCi0FAq}Ssm$&rX8kuPazNuX-pPg7NzYDqE#ig61*tH7dyVF`pI2t*P)Yv`xZi@M(G'
        'N{R!dRy(yasu9x-EbCAwl9ag7pw95ZdFp8Z^yYipB{+XJ^7K4fOFDb#Bdl0&HI_UjJ=?D6fnQofKon4n?V?f!mV{Ux61$nPD-kv_nmtd<IgQAp'
        '+EEo8C<MDvbYXE2)|PYp4d;O2{s>McEITZxvBzOiwul};nA9_}n~*K=)`BM9Hhfnsb0C563nmmwBDr9NX*lN5<C(fR$>{n;s2eBKpj~E5R!?L^'
        'WSeiDmgt<vsh_QLe2>P+MmP~|Mdt@QS2lySYGepG^1Q=fq$wegYtzDXkN(<r5M^Mmchbeg$ztm=q?gea7^N20GaS90cv-Yd2fHR~Rc3gjZaHo='
        'c<V2R6DC853!97?=nMyDPcn1hSaQeyMKcaydOk|{sURmr7=Z$^8RVOmii<X5HWDF}{9r$@^?yKl6n706<p60jS-CA5nH#W3h0%`tz!9I9-t|#O'
        'pstN4!a!9_!r2MuS{=RQcnK8nIqPcI!cDdAPpEoZ{9M4DI9Y7ROh&d3$L)Jo#V)0AQJDZ4V&L8)o5DVRh}Hq^!;cveO)(h5`R<uXKkPCpWN7*T'
        'K%aR&uywE{dtBnZRcXY<0Uv=j8)rq4c;Tj)*k+!Nw(KEYE6IeQ8r)5-9fiZ<8)swEK#{65#!qyAjo#RTKYKK<wsxUt0}HZUdW8ccXDeNWuLYDC'
        '!3++8;4G<i-R;rEb0P9#DCn%Wn?qnTEfjoMf#i;68ORI{OqT1ROFGaFCQ!jq&TysyMJyep2^C!v>kxWS3?TBg0?%kv$UbE}V?1y*b*v=iRH=%Q'
        'og~X8nVgm!(=#K{7_f9pleMT3piwP^A{9c{T50P5bI3#uoGvVA9!MEy93yA@G$3rA)OtAeKLz8)?NOUKTY@w`Nf%uejxnxW(2+5F9K%P{O3rVD'
        'mTh5YYnM2MrJ4kXkO>Lk<ZN6)OL;`pDlj5gTX2kV6g8|+(t`Yx{2YY9Olz(BSG0_5C0#Z$GcgQ`W(S3MID3OdK%5{NE%>IB)o8|rG8#|;?b!|s'
        '3q%0wXbKD*28fppIP9R>VRKs$u)Qg}qY8)1Xr#Hcnrvc@Lkj?PnASlshkgLi6JQBo|8;hk1)&1Z%Ec*iR%i=`#bB@oT1%qSe$TZZO<2Fwj-riY'
        'yPWA$yOii(Q8T)uWYNgf!2C}v4rE{i;29)&<TFFNKAaiHoq+ecwJw}dvqMMQnF1siz`02RKPYeTrJ2_R3hq8w6VHic>BgcJm2gk$SRR3hn<M%T'
        'FVevEmZOa>1${ijhy&_)`ZrZ+{PM(lfELu=%%WLFBXr|(&<vn1PHjV()2#}lalESaRwI=tW6?Xhw`2(=)6^rd8r{P903bDRQO0#0MYTL{jX`6#'
        'SjGXV5Y!y>=+ehhx?y2rLf~%a<;e*E9gCxtpdN^^AFHfpsGi==VuIA5H%4Z%1A_M*y9DIT(1f03$0I5qc-RuX{lVyiFc6s>oa>6)K6)mDEz$<o'
        'tVQ93EwIhMQ8S*{E78oNeRPxQGSd0!X12-TxwojSz<R(97u8nup;57gEGMECHc<tg0~&A;;*8H0lm(_Qaq9!Y`Ifjo1243iMWta_RwBrzjWn_a'
        'lL)vW;9GYnp)<&O08BCvsT@!o>PG`D9Y|X&Xqn7o=w3{=4OZnYuAewKsUa7WC3-p4Kf1+q@#y3rtm;@t(2;E+-X&{G;EDs2CEgS*6UZEmL>h(|'
        'lw3gL29#5by*2rF0ILkigz5*Rz|9R>5a3M~q=V>pfelEeZf7@87zd!#S@+uj)@2?{N4-B(dH_rjReldPMxLB$2~zTSk~+wVAE^G0T6VQxs-_b~'
        'l<YBCLpn`p+JZ8+z(5YA(+E^pu?}Yu5Yk{gj&YV4TVNq$RAiP%>Ip{y2>QGDaf6xIaCe4k0fP<<+R#l_0^7qIqTxc3Bu;AZ>_5rUqQl+-LvPV5'
        'nHq`Ru1C7EEgh%XI6F0pNStN$3dQ}|Y`hq<L{X~_N;a9Uqhy9!mhbrGd?U0uhD5ob4(+@%XCGv<j-`(dxKiLkg1Q9U>eyEn-IW9LPI3B>voJ^x'
        '=~nn$y;;|psSP+Maq@ANGAy+!6Ld*$98TaQ!nkoJD~=<uKe7Z`5=|stv$%)i2C1!2Y?-QQQA4`Xk`<)$1CEBcinwtG77zg=>X9x%(*d000~spn'
        'R-==QT(RW=(0&@BjGe&oxRRY~0!9(9Mq`Bq6`%h&G1VW3<(IN)@EzkU1aKtOtoeoV*R$6!AqNdYHPX_MB5|F?NlZK;vGZ!g5+yBaNcWd6o^5iX'
        'kBNwG=346qmXsU497tKogocB(aVOjHmjHi0-U`=LjC`QGd5m)I0f4jyRv_&Yy&<;#XTdk|jCezFhcA6-qmA>-Q2;#xnra-CTZEp3p&D={afN!&'
        'iKCdfL2BdGh^d-R^pET=Sw1>JF|6;gN-gUU9UrO$!dawYYI(#M@BnH&d8!^+bccw<81n+VNCYdLMaP!b@&E{Hj64rvGuwDX&-Dcb-SapIXxuRJ'
        'j$w`>85*r?T$+Sm8fd6Hoj8l?35ls!Tc$cXQ9-iHWEmxsgf1Vj|DH!>k@ao6B@Z#-LW8y2jhYDAH?CeFo}Fg{15_uDIL;Idqb1P*yW^mZH#*F~'
        '{(zEv5eg@6o-D&JXpaCI61k`0sYGH)ys<jd>L(_ikXU*#VWOW!1toh-7m!X4j4sIE4X^=#iio2pxv<BUM(3&lV7RTGD1hz0jl~S@Q%15=K_MH<'
        '{pbNxxWzB*FbXC~1qD;2XTvl!YEJ`HiNiF^NId8dFHyW8weN}fQWdQ_DA{1i;?W7hOW?u8rQ&sQqKXONmS7cIxS{O;D{bLfApJy|%^3TFlx}Hq'
        'f=+5ElzX8*e1<1ZZkiP*R48mieH7N%;&+KsB?i;rBJrQaKNQC&HS1!!R5h#KNw(CwYGh83ZzdTZP+aU>9RFqP360sa$J&5>i(n8|zeSJ3g&h*X'
        ';&R?8u&h2lZJthA;nM^m+|aNM?h#l+g7+je)u1bhE5vVBkMP6aQKOz%Em6s;ZgflOf|1#2nHU^scv^JHN5aTrWq<(QlK64`VS!l6JwD24o2=4o'
        '##uh}4!~S(__89XZ@5s<FhPA1Y(wJqBqY_SOT&u9VODQ2ae36Hrv^*4v8Wu~P`Y|_e#iqdE(Dg?u6Q1-ejNc8EQNdM*8!DHaHNCIf}XUfc>~}R'
        'j9E}s1q~G(QxGV@H#BtD=roDGG_Xj#W^oP0^+~L{nygJRtJ0ATmMo!Uju32t&c(`s5R-t~+m3r<$J75t+blF#;)x>3Q78znxU;~jiXJ8?nF2tH'
        'ZD{;1(W%B=Nl+o4v$}@r^r%HoE!U=&MFr^=OP7#L502L$^6xFh*rS~Q6Ye~DN(vI9qH7XIk`w~V3+kL;tBN5iI<_G{8@8c=yN09^ZfQ)hInCk>'
        's-vU!d^1*wVonr~Y%EzbIw^5qLt(QMXgi}QY$+b!5?h+Okz~b&#Vg({xT@fViiT}~k75}brb`H_an=?|h=Z)o-{#|N_FFBLYGTzivWaw&$b`I5'
        '^fdrN|M~Oh>$m^<?e`x)e)yNG_Y<c)YPHJpDoR}BRg<{Nt0Yn6Rgsv;t03`1-eZY7c@HIK<UNv@mG?m6fxO!i59QsIcp~qX#8Y`UBz}=sEb*(n'
        'LWvjT6-m4#uR!8Od6y+#mUmHNfxJr+i{xF9SSatS#A110B;JsBD)E-Q6NxwF9ZI|{??B=Md0B~%<Ygp2l(&=kSl)-k3i1+(Rpg1pO7d2T)#NP_'
        'E6St9s`8>lo}g^X%uVB~_#Vm6>1Uh#B5%qpP*Y}JnljtbJTnYU*{*BKwp4SpUz+E}r#ad=&2ux<9POc|%pf&StxZ$5^_rvg+>{xqrpyBEKVG=K'
        'A8z==!8Y}yp%R_aJPn;1|I5eT_y@}6>(!g5VN~OP;k{o_f6dbvtMR{V@Wtx5KtY!dzetrlR4&!L<K~L<)%ag@^%FBwa{VHkeQWTI{{{D6VA~pB'
        '#hh0Tsv2Kp#UEY0c^VNOSm>JIbxqj1CSY9?s;&uA*Mz5Q0@F1i>6-3WO&GeSTU8T!t_eEVbew7e%{Bd@n&5IxSh=RlQq%pY2_n~ok83&@H6i1g'
        'enU-|xF$ec6B@1w3fF{#YXZSFA>f+eZ%x>@Cg58J^%mehr*<?4$UKZB50R3h2=P%kSA^CUfddCXK(*Mh02eBV2@Bw&0&J%M$0-Ov3!=pWET#Z='
        'xq-<Rqp-!e>jii58Maysj}*hN#fWJ!<Wh{16r-@kxN9-;QjDz@qbtRDN-<trjFA>&G{rD#G1^~@v=)P-#dzlJWYNte(aq%0&9u(tknt!l-PAwk'
        'RVnFnGud-9$#WBKy_wXxiO$~40o??1Z|3@L=6Y^s*KVeUZl;88=5lT(-)`n^ZszK4rh0Cscy8uqY9$uxBo*o;6zU`s>Le2CBoXQ)5b7ik>Ld>8'
        'Bn|2$4C*8c>Ld#4Bnj#y2<jvU>Ldp0Bn9du1nMLM>Ldc{BmwFq0P2AMb%6gmpnn~}zYf@62k5T@^49_Q>wx=pfc-k4KE0`ZlxU;$`fs^z)(!k{'
        'AJ@+u57i$9GmEGbr?L6A@RtwxlW6cT-ad?t4@13+2*ZI3u@B5IMoJe0oZ@h%xuy;-f`}LM1Q(;uOpJLu>dM5Aw<D@dwDurcx&&cdLLNRg_#rg3'
        'Z1-d6=ydbvH+Cv8r%Cpk;7HGXx$H$i%U_FC!!_jZVz$6vgTMSmxa%SWbP?aU7KMk4nA%0;=OSiy5!ty2$y~%zE`lHrDi8|1@$0ojU#I)QS^o#e'
        '^dB71e*l9&fV3Z^7MuFD$jyC+`pYJNfQdhVw;v$Y576VL=2^1leoWEa4<jxd<$rMI;Q?;_0D^vS<l(`A^`=hD-1rA&A&<(}9+a*<C|i3_boQX&'
        'tO#;CHkQAv%Ik|`^C-3Y=#a}JTl6SjTD_jC@l~|-qZ+aYg?|r9&mL6lJt#SQQ0Vud)a*f-*@F_Z2lZhOY62gWl|85hd{9ny(_R&%5*1-6(j|V4'
        'oFCd2fAVv<!Y^IZUsvt^6sfqWr!GP#RgC0K)pAKQR63|s;gH5<0Oh9Mxv6m;DvZWI$WUY;qH4Z(b1yx0=s5hMn)%z|9c=;{UH<uh|NTGcb%|!I'
        '=)vn=KSKOZcm;kgtgrMZ?0)v|iXQK$8I4uZkQR_{UjFv)^<8{-0HgCXf+H3q3(4n>$CUnk9ZBavON@5eCd?fS<5Qqp|L?P6(FUGu&YRdHLF+|$'
        'cO%+bqi1ga{-(=}Ux(_F3lHcy+mnUo^U~=BGXt>S5Q9duT~F?jJM-c`2mX_!2Eq3Ox#Fkosk_f7^wX#UN7D38uX#U#nI*=l>sxE>>RoQqb9cRd'
        'cS0lN0SvI->zBXXtiD4*t@Fc7uF>$`H|}8a^8@qmM=*pif=u1z<b?Ff2fHtPF3t5(bb}}Pv(L}eUeLNg+oA6V_9x%Qb#!MsR-Lc(Go}&R!IO^k'
        'W5a~w=k{g8g!8Aqs-n)fB=sHaeq3hm&SpArQu?uP9U3H$y0X7(%l&Qgx80ZrDf#r?Ea7Ogj3D*KuA0-8d$Lu)=hR0<0p^gP8dw!uIMi0_eNfg2'
        'QVo*byH8Q>;|5(KdapA+K1EH`$E9&-DfYi*sdjDOdyq?qZDpKqzL4KGwq<5Cv+lNae>lV0-I&>nX3fT~C;8bIOW{5(MGFoOurj?D{@FIpSPBnn'
        'cQ=5DAX)n1%hH$MoaFdydUWj`Q+@FHO!ju&Wwghkp~$FUu8tWr4(w9yeY*Mz6?YgxYTc1U{AdsFpZIQ<n<1L}u<VDt2?$?Zr|fsQ+k=||h;H1c'
        '{{7VYIZcz-!Q0G(i;r9xD%>4-4aq|O{OW#G$18DgT?f_x?o^*~={~)#{euz3>HFEuElJov=ig<Vj+}N%r|CWOLpO)%ZKBQ`s*vu~&W#|`qlNN$'
        'qkNz>?Yii#?|s47y?z}e37!;*!;uDcCt7ux)NuwMLYa{8DP-zFTLX<eesdl|<{G=d9LhX?+Buz&JiKL(Ia>2cT?&`(`27dnD|>x<86dhK`QMz1'
        '+&%H_JJB!kt(!?TlG%^B$DdivW<x{tOY!ua>eG-}KF97#&aDUs(nFDScPib@AYTD#Psp$TtcBc(dv7K`yOFF9?Xjnpm-wmq6Qy%O?zccP>voX&'
        '(1G#jdsMUYZ9y7GR*qB0?C8N9t0nVK!w{uU(S30FJI?t>;md4Zk?u~^_R*Zmzqqx+&>0`qfx&SnYH05oeo8xYG`~uVzH~p3sOYQtav4>Sb*{M>'
        '9H_G<w?*_W^SJWRNk(^C7~!YjNn`C(A2cWMB>X-Wbnepb1v!wqwB!x?{w(r07|z690h^8=EqSWIgV*k@=y|OA`QQ^DJR{fbHr-XZZqvQp&_%Zn'
        'w5=!3ea;5$k)U-MW@YA<x63T?OjK#1GA2NEZ_Xh(b^$Vb#z4Gj@(B6H&nP4}&ZFg?D9sqyxB<}CaMk`Ch0-7PCmKkQDS<O^EHgmi7_l3o3o`fM'
        'LTd9mBd6fc2fLu7!FS-l(y@k}7jy<~?O=!wzS2Zu$@b0!WN(gu_+S41r@s;rH^;htVTvc%<EX4air2nCtk}Om3pu|q0RL*^2fJ6>zsQO8>f*Oz'
        'h(El#@dcj9`PI8u?_UTC`d1Gwz*j%NVgxk!*ATtzmH>Vm-R=2(nNBVcD0&q-Q5KlJ-cl?Rg3<QtXl<zH<Ls6ZF2ifL;Volpmzq_Zh~YIQ13VFa'
        'G6Nkiv5kGZeINjf^e8$Cjel$@(Np3&*0+@O-sR4F4r|_qwcYTP+-h>4+g&F2I6_z=>HQpVUv^V^M^`3o;-opsY~PdS-}9yqWu39zblHstP~X1V'
        '`PKFEMLfjyp4Kae_`mqs_>F0I6U!Z}Uy`{D@m|{8bjn<27R={;gLgd~-*<Y)$-RD^%We}0ZupNW+)v*5*2X9~Q#RIZ?Qn)yK~Y=$?H_;nCzM6Y'
        '#88XbYni_fVR;GW-sNQ+-mtvv;+!ro<Au8AW%N77<z;+I@4v<ow#&<S@6-DdZo5Vtepvq=$3FjDb>e_g{`a5$_1o{0k1ziCBfgURkI#*BFzYPD'
        'Z~WuW|NQ%Jzjv?S{{5eS{Xup3BS|!_zt>uicLBz`$bI+Dd!O##d9UZ~9WU?r<eebWLLx25cS7==R^Dmlop%k2eb<XLzx-t{Ei6~wk030c-Cw6&'
        '{_^=wv}8a3@BaZBttQ<'
    )),
    'B25': ('58ea1e9d85678491261f3fd299e5f0b9332af4a284f4d5edb52950ed87fc7a4a', (
        'c-pO9+m0o<ar~EgJ_GPlyzN&QeqHE65G2EpAPKN#z%cypjtG*O+1+PnCBc@Z>8?IiMdl?kGMVK0pKt&2?WdoA{<-9t%6ff&R!?=LSFQa0@eAMQ'
        '>T5jyhx2=GefHG8e$f6c^QkN4U%vD62kj5{LV3z4qyOghvyZRz(gr^8`ktTB^BSwXX3Ni0=Ii@dtCTc3s*0!Ko>!i2J$YozvFDL`!cT8MzaIRz'
        ';-|D8ydeL|Gv3{ipV@lL<yFQUY2YQV@2#y>YpIxo3BpG{IIB75hnKA}Q|qrM_mu|!*5^}JlXlXx@@nrsj@PYG@Tb*Bo4x+<{x2WKfX93W#>T<T'
        '%n#2DNv99uH_6%iuR>asl20&*_>=gDiSYTLh%L+#Ug4rP0sFgxsDo}yhe7;iZ}u{ioj;EM^Yo{5lNuh9(*whtoj-Qmj0eTRH{9As!a!SY&odK7'
        'FrS1^mFki{f14O_UTJ2$wUj>Qf`&?}&`RbbYMHZ@BKKG`mri?0xiq{v+K@@d)f}X5V>bh{xxTTXJ4XA=R~xz?F*^y;af`7>-}|EtUH1>pbnP<e'
        '-(~IEah)9Te{fh6>{bLm@kabt)+0*T?=)GPa)L^N_zj}W)_l%xer6>8M;mxcz0N_$b+EXvygxi+^`{RPwhtLXsl9)&6PR}^F!K1vdnpf$2?P7F'
        '55IB9A35K3dGni+!cW&Bn;T^P3IoNJ-lNn1^FI8}A%En2K6Ep$w+{Ig21<m1H!lCxhua4uvPqa|ZJaJ9d#+E=%=_IWZ0J6nx0CSk2BY$cg#p_X'
        'ePVGEH%JFXU9S)N^n2}(cIleATa1s`e`<L&n00$1(u8rk`F|Mu<o~S?-f=EYPCchmTl*D2{Q{7`42QwgUDod~@&|zY6@LGDKz##`KZL@s09-!U'
        '_7&}qLHP{;|MP(Q6(E0vhYl-lxNk7>M~M6de}4r~f6<KtoiMlj>Vor){67H7JGcBH8ocv-SI$4|#!ju`^S=1t6P@gx=fCyKAHcyE*RQ|s#@CL_'
        'Xq>26L@{Zb5t!&c+fn|Ak8V+4?C8xST;%p~v#~qLXh)XrIF$`jcD=Z~O+$e<epW$_f)BcP@%`{A@9wyRk9u(xoNUeGwSiT*WVRRnXqT=~-hMv('
        'bYJ@8XT15m|Isd$@g$7A{RT7mxg;Psc-MnZk%E+#60<b^KK%D5CxnIh>b1bgUWMv@{NL|Ls!JJocE=dt3y3ceO?kD^YySFcUwKp_`gw0@9oAK{'
        '5DcGOnJ+J8Cd3}-rmT`+a--1N5u<=S_~S@Lldexn&<~)erCOgtvNZA6nO^IuwN25NoHOhZk3#;x0Q+^+iC1y(E#*eb29!;_U)1qTJd6hqhmq!X'
        'hf|9F+$X$7wg)5OC-E{&vO*Uxm=UfJqVZu^QmyOtG*HPWZ9J=4p&(b99&bgwo#lDNy>O{N4^a*>Z)4F&@K#LVO74x2II1Jg<ijuZNRCRA<kAsW'
        '<s`QZ3n5sN1KLV*n5)Fpi3Adp9x7oje0mELBctT-{wO)uSrn3w=ZbTh<YtiE6&Rr52r*yD4U^n3DYbm1G)$V0Ni&(`7yzy<n<=^GOh!JWiSYoK'
        '7}x+$2~UNij`7rVe%M*WfFxl{4WEYm)~ij51hFb3xWW4EO1oEJP>7-xTEv*HUzt%~Ib3D=6&pt;?}0j2!Hgh){VxF>Dua4nh?<Mp!D4bbNc+b^'
        'O0<99z=7Y}YeEr-#00eK&+b%a!ogfzHztca2<RMEGBS-CcfipU74qz>J*u!|4hHiY4-*!Qreem=Pz?oc2;;;2Ni7i%Ko#-lwWG!zTyS&us$jxq'
        'FQy-pj1TFKGu^?}bqCjcB;7{RY{cb`c;3N@nqCAn=y5;4F6H)X_F}qn5&3vZ#kg~&>rqpK&#D=2IfkNq?LwP#sozT~C-%<El-faLLqbEH>*4NA'
        'X1&*POkFM-8w$q%z-EaMAa5l-uK^8|I`4&YF5qq?-xZc7CGJSzfb8JsP~%>0esqo44JT^J#A1WNt7pT^X!cL<kjNs0_4;Hb`2ZeTy(UTe)F><q'
        'S0_dUI5zY%oH5TfzcNcUqcJUA+4x`(jdKTCE<P6Kj1!@8f@2TlVNI3bD>4sQ9vU2q9rX-ouAc|TawB%LF?GEYPrZVKNblIk6<KnTc@VW|Wx>H='
        '*r4x1k2|_Km09t%o}elhkB{ZbF&~l1$~M8c0o?=V4OAWw423TY8swOJyFZyFo6%f7nMm#^UbR8Iz0XavG69QJzX7~@r6Ymw!J_K9B)twMK(ISp'
        'T9sI^KSYz{mC68$=K%hQ$0Xr{^r1q5ZT}HJARFQs@+5MAW{=TiA5Z{{r4v>#tX-|*C9+`V5S_M+F~A%cpU=mVU812v)DuC7BEA#BZH!2&Uqh&)'
        'F+r>t2RI45@2P;=wN&1M&MH5Mq1UNDLV^IttV-sn7&R%|>M%D<5E{ZnISafTG9`1*P{6}{k(13d%k=`k1&w`%l4IsTN+1`^2-u+fAWz%}$Y{J7'
        'BpC1yE5OZkXYhJS5n_hn?xLG1$LBO!g;?ivMh{t4j0ofzPpb*TY}69$uG1ahTWJzPp%FlWBs&`r4WfE6kHsTt+AwBJMvS!}MAh;_DmJp7F&6Tt'
        'XR#~;v&9pUF#;ZOF}=FLt#e8RrY;f*ap7ScS8sp>uzD6~9#a-g%oStP*a|Fo4|PQgym}$-?fJKC`dj(4vg$UCt)j>Dwyv^jyUHT9*?JiytXm27'
        'xf-OiOIMljD#h@{N2x%Ptv^*rrL3B%EOQ&PHPejEXmmI}ZpP>kwd%N^(Rg`<CD1ikMJ1G0&;*Euc~9xUg#9mbe2|<{hy-mtO(Skly}S;>1s%~('
        '`x?xvk4bCANIKw6t9biUK%R36MxAnRkoVTq_I&pivo6<)PXczz;P4!adsx?~6z7zf@E0II%&;&a7)zz71(bgfH6c;pY*Una7!>NJnPW}XsuQRu'
        '#lBfF%#~mVvE-diROyj%<e}Zlm=m*pAxq&KNRcvzRC05t%EABLU(C!*Ek2>`dC&DTfbDjw^q5nrP9tAph9&o^?Xy!gNPjz!BAnbs6mR=kJ5Ke?'
        '<3YV$&x1nbXGP`A42F4C1=I~7W?mnh#mp<{#U^s}m+Mv4MiZzC4?g;trn6_6s@hdmTSqIR4_5`l^rx~Sb)_UiYH9tdw445*$*rngXtgNguI@l)'
        'm&{?z%v>=x9eiM91sPUdpa_H@%&QPe^)KT^%N2^mBOwcnP}B<-y5>0m2r1o5m@o!__rnQ+^ceIU`$KSjyQKUB`WcUEt`;jTx&$~5AZCsq{KYKH'
        '6cc8G)UZCVh(ZF;Q-Aiq#2^Uz8H$SqR)pLQ6a^{!0yzN>Of(ccXJ4Ak3h-<Uerf%4<pilAiP;~_;UZZ$o(2os#k3p!Jzj?RVyJwPEcm~Bj9J=M'
        '%$*Dp7Ni10nKovzU{TQMs*R-c#hkS#1!csWrG-GGTyx5D;OZF1dKBFIvoIMD1_+l?7g#XrVjhG41qe=tT9A@7QnpEz524?KrAL^H%LZlc`|dN>'
        '%C2U@RPOxFq)OV8YATBC@l&#Aw9{rf&YWtw6Oi}q$+O<7iSn<SRA010V`YKF7(#_uX)z|?vVAT9fH{qunyJR71C|VSJE<GIJhPZVJ`0qF(2E#3'
        '7`QT=bCI43*M$>d2%~^OP0D<K5W)If;$vuobSG)dn5GjmqcRr$J#1Q}F>DTqW+>pUbB)dPW7C<;m?;NDm;^3EDFJ1XKk%XZ8drfc6N*JAoC6x2'
        '_fx|zDfO&$NAZfwm;=FdPUbu&FaQsl7H9%GUr2Kl2##ac7PR9N;z|dy?#7M`WZr-?#$y>de7{eYo(jQ;man=48GaG>kRUTiECLqUM#W`<7Gs#_'
        '0?wR`Z8|}7YU5-eM9>g+46PmE0w@GeiiUS}<ufaVYg_#Dp2OgCxD?r_L8QGMSzPAQ4I|Zq_d!|6d?{vJfUe7M9TM+7A8-=ww9^QiQyk|7A(mPU'
        'a@cm93+ND?=^9|vme1;FmP+0#6i8EB6oAX*F~u?m**e^I>dBiWI+h+dpEf3H)XnIQ5d;gYF&16$cEoddFrRYkGbPz<@N762(1FVXg-^bpf_Tm)'
        '3>kohiLTA)PZDYgo25CH76d|l8K~1XBRYX0SV*-f<j`#}=h)z06s*nlVp9PImAYs;w7@0Pht<K1$O9QgCnn~;mO}FBIa^3_JVA(z+K6bNZbo{X'
        'B!s}~(a5pe5idZ4xlpt<Q;^N-xa3}u?5v&4>uWa;J9PrfsVx(=#LaRZPZ5k+I~5HiE^wYp6fC$}Bnt3tFz0ySZezw4G-Pu*iexc4Xw7OKULZJm'
        'wI`vLz*)L;vIOJQ&PJWPIpJ}Z5Mru@A_r`THU|Ln8y~f6C0v6T8CvtHM>PTt$*%|&(h*=cf+<a=&`$va;7+6)i(*oJ0eWJkkd^>bW7UBA0R|$c'
        '!GIQn#!x21HCX8k)`tJ*y1=B)ro_lxuRd$@XxIr56FS9+Ma~Ly-ON6x0@TfO^{s_FN-zX4z1{^<cx%$i7@>(jf#@c<D%ZjBNc>1#1^H{EKY$Zr'
        'FV_fwUz5uTBtY;v@F>^>{$cj{!bC7l;^HXCN?AU@%oC(DcLA=juE}OvE`lt!Fz`l7kL@)k#V|f_Fs)TEPawAgl&#%?Fxzfgq4>D!%vi*cl$up_'
        '<|Kd+F9aX5Sk`a=ahZ7vSBH9HTw?!2VpgU~08j&ob5pd2??RcmiD-i$BjYB|f|KLTll4g4^t8QFU`lsshS4GmLL>uiVR}0m-zr;_2Js0BU0TDR'
        '6K@%6C4PYWaCfL4ffXTDxd-r!17pt-Zcl98gro`W;yanNycR+g@hRbcHrN4*2=IIY_%o?+WfBcbdUg(ER%+Uhvh~pdY-if+g$xJ7fj2|+P!v4r'
        'p#sF9fMCEp>JX5t!tM)B3A;qHK&`-RAx<@LKOJB-HFQXi1WvX-({5Jll^Dxl3?V+pl#d^|g+}!Uf!Y|`1cnu^T2@?x-I5XlBxt$Ff*zRHR8=3j'
        '0Su7!BNzx*YFOWfC#k83E9~$~t^!b4Np-Z*xU#4gi)WB*(ttn)z#~*TG+#F_iUt}~ZgLDmM3lw6k##}e_-QfnAWHNFQL3jARz?dHNCOi=7&vqw'
        'ywXv~c5KiDA`<eoN<r{sP4*?+E^RmTK_7@&8!Rp;nZE}|3YKXK52CbTX5a&)Ke@0znP&;RAH2DC7{LUT3dHHzl}iUi&4&1?#^hRoYgJ9M7$4*-'
        'f<pqToEFI%u#$Cj$4$p1_x0#IW|OXN7p0F8C<>@tTamDJ*bjz<D2rG)$phiy2nb!ZUF5-oi#AmglO1zi9&hPNH6d^yt-=z$U{{j^z&m;dREloy'
        '{^O<@wC?hZV}-9QIP}Bt4B@bRBqF*Oe=_F)<^um83L%Y4NnB}%%`f&*!wT_>`cVpgPkZUngOMS<<EO(>@N@H_V4YX*CeJWJU{z&ofXR^DgCr<('
        '$Mm&wISb}kHoL}D(+*)IO-z=*L(dI=5ENUqv{)1XJ_4pgk@<P>pJ1Fp?Jh?jCTtW!Ln1BWxVVzo<iL16Jc;9ja6yo&mNIY~9WpbITWq43;_V*V'
        'J#@x!^by}LbUHAZzXw-xBMn+Np~k^NYow|QKd{LO@{qNP4y}*^L14&P#;GkM)fu~E#aW1l`4BimAc`RG7#gt2{XTe<o2Z*W6s(UG9tNVG)%pvW'
        'aH(?lHo!ud^spcT3udE%w$~VG3Z%rsyhlw7ND=NGMjfJp^Sd_%YjqQFsfK|<_yv5J9lqfG7#u5#9o7auAwgei7noDvA~Cpo==8YcaPLs+5amuE'
        'ohn#rP=64pkCY6ZiAR#kxh|~*Zlj^j@{BbZ2eAMjf@cUy0rCTsIy$-YyFUdZ4O%yO`WRo73KO9$YL7=#2YP>DlPD5&Bvgg{JWvq=bW+pP;Jo@K'
        'b6gsyogl)nj!>96vE{8d39|0nc7GUe8^jjf2G@KcTGmlm%><~F9Ti#lLkg1h%*r6jXR-rA&&0)Z8(mztH5J=++YkwcJla&~VdrAP^C1m*(O4%f'
        'J99%&0WkC?WaBy!OrSy0gYC#nz_i8$tYdfNZ8SnIbXqBpcCkNQ-K=m;*yz5S9Td8|ELMeiH<vwVU6A@@8kE^^IblR#`-xS_`{=T}G4W_HjeH-S'
        'RF1^my^|L6Zca>h!wD1_Gn;YoH@IUy)g|`WZen9v^of=wPf)f95E1i+aF>>80qD$?*fayHnOty7cx=mTk6B!w>gT@J?tQzU!uucy(9fRK564!9'
        'tllDaT(6x4@}V5<erP!lE$Q5+x|;4|^=RKGR@>O%aXAf~oV{02Eg_X1CD%kvi8ePl2m}NAChAN9!Sh&|S*nMW#@^UxGkB8Hmf5lj(9NW+58M42'
        's+sh&Xr?Z8;572+rS>2$Ja&x{G9qZ~jzvKpI6`6z6_KI<v5L@(1wH!Vi`8v79UG$%pBMWaS=ny*^Ik^7<o6B)U@Ti?)PC_WYRjI@9o=GGlRn!;'
        'B&wL>ivs|1sU;cm2R5lc3?|NMfS402K`CXQZW6U*;}`D72l3Lq0?6fmij6BRll4h(yu`&8Eo&1}@*KOb7Wz{A(BecY%M-wI_R;`lK-*e^t-pX!'
        'EIN_mvFuQrdRy6Pt>&9dz?r)Q9pJ}3)GXJv>+^+UAxh$>NBoD)OA352y~$o~a#5|ScGE6&rTON);<;F9TH0|5$K^^M#r3ejq#t3D;9Kf2WS1bK'
        '9veZYx(8LC13ds}AthEIA-!rqBVoqF?BmhK21NI?ns)ghNIlxn!;U1xSfy46ZUY{fqefc}>h<Xsu+>WH%qsR0(}Lg7W8fXfQmg4s{kwZAT+8kV'
        'vt6BMg9$(P&j8a9q6TSnWux6-sUOzc;Epd=!0;SG)FP{4WYua`+WlET-$rpU><z7dP1fDnEeE$qbVknihLwQ221vnUqY=AOeVQ!MXVO46F2d=`'
        'amY1}fr935b!l;uYr8N8cAp7UxrPL%!rRB0;*P+bB}%rIf$cqDOs7T(R;32+2|mZx8FCI-xdN}k-KH7jg{)$C=mm6yJ-s)0hR9;D>!=jm)Xdg3'
        'X;UP*h3RAi9mU4$h1slfw+r;qTW@<Muk^B;yqOCxw#OWGl4hN`4pPs-tqyAR?I0`CaTgs$_SjjUZfrQg=N5H1K{G33J=g5OGV61(n>@inXoxRg'
        ';WtGGHKTQH`b;<SgRB`A){710f^Q{y3VgvG4*1sHyD4AN3jeXP=V(CP3mf*IabRCPnH%=Cq_weI0kz%D>l?daxrW{3M9vpNH1$~X349M2nS+|`'
        '2DSQZ5Awrk4-&HOFX&apT+q9;7%%9}Auc@ErIf?S;2`m3$j>}V$Ul^lZscbG+Spyv!EWvzx!7HkVK+Ho;77(DLTHV_#=zGB$(%J<v1>QX*O7li'
        'Z{u?AhTf-d=&gHYcLOC;<P9M;&Ff%k8t|)1yMdpv`2atQP#e3o2%5;Q*TwFnjuPj*MhBfN1s)M%tH&C{U&p54vu?~my*69Gbv?}#xEn&R>Y2j0'
        'E6JbWSs1XPOPlWH&rQiAlBokbjjPhT9ED65=t82!!otRo&Ki{Z3L7FAEOc+cyaeC5Z=i-wngWmTu<F6akvIU9yRI9v>(*!6nQ*}l3eVX<SXD-M'
        'qS17qelC1XpDkBJ2D3=SI^=_kD^^;2M}E5(^=8LCQY-tJxl!tL818H)5dBMo13`?W$vK2YR*O0TiXElgZ{3Vtu|8FHmBCPw2j2ADn8ZyfLTarJ'
        'Qmqe{!uCvemjR+lWj@BWKDGfd)rQ4CvR33BOfY6X>_i{*l*SmpG2zG!ohp5%5NblRm=obRAXM;JGh)}OPxTNVBD@#@H@WR_nJ%-@TKP7%dYKL2'
        '?y!^RuoE>`iJgpj*-5E0CT^D5IO8`4Y<$pZ(pL^KV#J9c96-rEHQKHz)MvSQPhXc5bi<E%J&KDZva(eVJ8AW@6Ije)C;76Ip>8NkPAz{6c}*bt'
        'f%rNhbhhLSB7|0tHHN(bkIX^MYJ)28BoFi1RephFH{8(v8hR5ODvh1A%T69+CjqpDN;eC)Ox5$Zkk1&sciQWeFz}?nAVNruG3E>K)*L<5?AA3J'
        'CVMddc`gdh3k}+Rc0fBH&@SrLAZWv14YXNa@sfk*<({p2_U6e<VEKUn8!ZfcDe#97Pd&(dg5BNSa9z}`H|W*pdJw-~7@Tcf&?YJgw2L|@H)ucI'
        'L3@l)U$Gj5XXc)%hQ!S?8YlZkfg?2xTq$q|52!K5T;w%8GEa>bY-;tXZp7D~x((Xg6DrWo+qMYWMf^LI&2B9zlv}(A;YqpWsFu4~R^wdX8L%@#'
        'BS?WXSRnQ2VxVhq6r9uy*Ociq#5mc+NJ7i*8kRx1u81pBwPdRb#$uV(lR}xr$_|!=TXyPso2N5@<QwUA4rsK<se;E(iz|+}4n*#pZm_OJpJe9^'
        'byq_dcNJA_47jz=P!Y7EStuoi+Da%kcp7dAs;6xsnF;JZ&|Rm1fffa_;9=APjKi)&QE<;-w5HTB-51dpLIZrMSp{(N=oEm)RXQ5e{;4Rr!&Jc)'
        ')$z_YHn>S=ySC^Dn`Dw2i5RTd>7#3eU3KkXPMzz3nN2m4BtHj9&wFiZ+vunWSR)+|+hYK10^gwq(gqkFx6Q!3xFm#kOw2{CQi<zxOJ$`@Hs86V'
        'G<bRK78vA6S*F6Z891e^7w9|{o_VwaBh}g0F*`R4Xq}PE88#q_!p5PI!6o*99<AeXKr-|_pdq@)cMm0vd<){=+@oa5TF-zUt?ugGO`M5i@7gx9'
        'M@eq40RbBJK98#rlZTCiOKqS%<3)3N)Bz2m&t}5Y9m1%@wn836qh1zXE82Ddp2$VEUA3Cr9oY53q}uJhHeQQpkLaY#{F;Po#6@9aU<=rR4fY*#'
        '&Xmp^YAkNr3U}MHCYxbuR-@A5vY&cQ7MCEoAkL3I(DvgO*|Ib$qlb2SU)zk95p)v7VMED+^u(poMi^ad@1~ewhT28L=s1ZiKxBX(DT7GVKAV9b'
        ')HcX-QFWn*PeEkY3YU3_n`khOpqMBW8%l3@PL+<>+Q&8_R=T)A!+I5X99OQv8X<pJgATc1BhDa|*G2dsm&)-v^})!B++odG+)B+rqH0VaaTt{d'
        '+f}yZ*&k(B71=pg%I+zK79UQdsv!3;w(%kuS7jlST?1VU#f}`&YoouovAUhOc3dQ3EEHbC#H!>(Ub5wc$*U8K7_27r$^L4jnQP05-L|wR2eF7B'
        '!E@bh++c&9m~w(pd?b~?t7c&`7KAqy=c|faI%`fBRb_#KK$CPfMSxQWvH&5$frIO~$p$-d^|(-cC?r`tc&Lw~GyIg#RW9dp_LX}+M!qH`Y<Ey~'
        'G&3j(F6^!o3^v$_YbOXLj6~L#)QY2tBvor@Qhk?^LXdHE54aj&E#Qg!ac~~DS+^9|Pn3xd<;rgaN$rBijd&hv9ODgP9oPb(1UGi?2{s!{C8)=x'
        '5=NqK;fVz0o>jvfi##E%cBoF-yVYyr>i?^;7RfbsWHc<-G<F$ut!6DESOexm$J+jdJGljs=jD_~yJOa)7I@s#o_kBVw{Y)g>1qOF>pwFBWP)6*'
        '*&SzlNbHEf6V-%JS*|6K$K9Q+##z<z%JBi7Qrb(P9O|R<7{FG!4_`YN#zVV#xCec4cj1fB19;J?vY=48DTIKX4)!mco1dQU%~gkJ4R+x1)Efl6'
        'XYR!aZen9!<X%NT6136oezdABuWb0oblLd1#Gh#js_7SY9I)+lAvYR2@_=nWtidu*pq4wNlk3_?+?9P^6wGL_z_)MHVX3-}Ee9aZu%;Klf~^}&'
        'q*?3Tqde+0N#3!scb-^53+TwixPg>)gQVRUg$?XFM+3Y*?{i@jpg3tP>T4%jz>vY8bfgA2a8<`BFG5vhER{z*sq&4R;WvabB)ekrVBu+>YsNH|'
        'H6pEnY$FWnHW7w#X0hvD>#iHYo0U-`lF)Y$7@#G%pcZb_K%_o?#5A#9Bml@K2my#l13`r4Vlw=PHKkryJKu>Fw^wP)Oj4r+&q?AY&B7=5u4Niw'
        '<MtT0Ow+arGz>FyS$Y&z#<<b7>Ig5ShIl)>C@~C7gjP`DEZh~wjQB~4zT6F(L{z_n?k8r;x*4oTEE+&jIpl}UJ5|flKse$Ew@zRlIx@$6+datb'
        '(sb|g^nof9?{gC`7-rVSm7=wZq9<lx{m_{@(B#s2V*Nq#pVjpZ0r=gOyRX^iQWuZ1;>K{YrrGy)28_Dvs1RnA<#bOTEOLi8H*!-A>Nl~*;X<Zu'
        '!hW>VgGaTosgC@!vz4y#gaBpGdH|%Eqz*g)DSl)1K@VVRRqO#%ypqsD&*M%La%HuMN!nvm4#QA~DRckmVb^TU8ls4O$OyN{_2k8HNS=73T!`f#'
        '+yiT5DT)$)cwT|>)qV3~qZx0eNx)1y7nPSnHH{q_Vg>P`J`UCi@eNW9ssa|cgI&W7*5JbRkz(jvn$&)5sIcjn32yEgMT@H3B`me1&N9001T{!1'
        'nE`hYG`La%C)gXSSTNJMDkm-l+&4sxkQH&@IG7o2Fo7%1FiHXtJ4togK!^5b-pEq9vAw)luNeCP25#&eZ66fIbSkSP!sA_}dUkRuH$E}cBa~ym'
        'VXNcS2Ou!_a%(l!n>@ofS-fNmp@0;V(&|^n?`@wn2V#@D4lu<y<}P`*rZbFyjig;V@aIN*kE9-@LKJXl4UqK#2(DYXnVRxlq(0PE$#S%dh&N-Z'
        '+9d-N>0Mg`5F-$;)x^b$DCLp4!<lC%IEs`OBELmdk69rQ7`{f>dIJLVDmT|)1SZ=!;tfMQIO;wCNRcm!U_=K+o=0tK>iSH(&Fj*tz*jCC2%**j'
        'n1uz0+K5{Y1i{11aLpWC!g078g19|?qlnJZ5sGA<TP+l6yTE!$pi`^MT#OZjP-`K~qk`kBBi2QN;9q99ZV4_^8zqaNNjnKK24ItP$71EC@y1k*'
        '{#|-y%*Dxo1=$$5LI`kJHNbKZFz1T)8Z__H^pQgH%%sXbZYrq)u2VHds{>OtGUz<ZxQkH&53(Uzc?589HN-L?aL)=R>S{NUhH<{&XoE+{?Vek('
        'yQaNw+zs2=xX&ueR2c|Y#{MdTg&?vET_jgJV+kMHox&NmsB_s<)z$;vmGoT_%-ZrkPaCNk&mH2~sq?Idae#=sIw@{wFE$>|%|hW4=tBc-Rsd^z'
        'H6n?R?hLH%1Bw^Vr2Bdo<u%9NF?AlphU1a;Nl7+g0NdnI(X4s1w}s_xE-_FOgwjlbG2C-A^^<oqAt)MMchMYmh(G3>_I(hw`ZzN)aHiczTgP7c'
        '$y_+lY4ea?)h^ZVFoHrC!_ydj#@LrS*$Ez!c)C~K@6_>dT()j10F6Q7Qn{R4b`OMZ>-RR2*UTf0)4o!){Gsx}*yWC^>O1d7Vw3jEXce7AUrS@$'
        'YTIe~t7^9@)Tpg1tkRc#11tBqA@7ng<ll$RW3AGG7CqQx!kyZi^YX02rVHH4p>F<6W93V>2;m4z`~G#J6}Qwr>c9SU13Pyf)hf6FW^w_D3v=bF'
        'Symi$dZ#DNx2fQ*T}oUjVEv(Pd2*ux&&Gvr+fE9AGNdtl)T69}f*{46)I%!g+-2@h;6e=5{Or9gR1UW_^Jy?sI=l2$*`-MBFwr`u#g!iJxZv3m'
        'MXf{{7J`fps^3pq`?j4wkaBVVksegiQFGblqu{@0%%)kNc&?Mxz`e4M%UY07rl*+0-rlp*G0(D3KAtSKz!?XNTF<kOq)o(QUTS4G`C|Uuk}+Od'
        ')y#V%Vyeu@?j>%+0-sq(*=RD4aQ)%3%Ha8g+!(E+br4FI?2M=4aPg0~ar@_du@6;e`sfNbC$qtvg%@$?i(Kx-*QQ<JHf{XCcRyRfk5ak0*dn48'
        ';gPldr*d&$=frY4U2Djl3y|8j|B$WopgnHv2M(%{l~hLEI33(aO+QI{wixLU*7w$W7%!E|4<Ub*Bd~6;_w7RaiV2BT?78pbGP7R8UE{p)?Biq^'
        '?hrDrr>6j2*O9M{yQ0s02?aXA6S$eUz8^ik=-}n1ayu(XTtn@Yql7_OCmo>OhPFgd(k#Ex^#zV{+-Gc0-=3Y%*^ZC+6kQ)s>5q_S^P5I^fNJq4'
        '$kR*PDn6meVfn(8d$8NF>(i!KNRM@9kW|c`P3Q#Py|ytjhkB_2PRG*I)+u3#zH$5G(J**Q+lJ7xkPo0mrb5l|l+tq`k_Z<S3ZLU6V8dlU{aJhS'
        'RTCT2ZEg4WAm1aw;FYmA>U4Id)_unP4!{<Qw!RKz1-HHCYZ^Uso$P2-x7Xwu`EV$<j_ni9!R_k4u=MQ&A}icDRQB#^<_315Fe2}MN*=SixJD#@'
        'rW|tK7nHuTt(rU1O4IgP{+;pv{0_yQJqAW9LV&#?=OY*&Kyuf-_G+5E(-ZhZ$j^<{+RXveDXJ<9#5<P)6s!Bvk^~XEvz>)IJ%qF8(gE=*r>0X8'
        's$q6{c&ye1W`-vmG@Wg%+jPXCK>S8;ZLSuGCv~g_I%UklqOC`v4@kT*$vo9eIB51xoZ!!M<m+(}l65=_w!_*8%a}A+K{)sNGV@-Kj%n2;vP>Z_'
        '+?Iz2Vqi*pGq(-)6E=WTV=t!jY{Pz^m38Bw{cjN0SCH&SvB4;Doy<IZ6G@{~muGnNwFnfj_+pg%?zQQl@H=h6K$Y=4I<kenKxSH1Z%#a6;OPg9'
        ')$PY?ljYr_1Fpx8jpf<jqz3nUXcdD;O0lVt+y1gD^>p#dPBEGTb83NjC8{HbY`f!}%g*V>@k5`DNE*L#(&3TULXcy#LDuo*VCSxGn>MYY@Cy=l'
        '6z7pxMX{F$x9@n_xSLnsf1oWNjN+Y{Y2QS3_f9PKj4+CyErmSmfK9UdwsCJ0n5b2-oNHh@GJ%H`f^7mfaR?OJxMkp5&N@Q;y^+ZP`#@Q6aW{3>'
        'xz8Qq0g~?yDj5313YPF}=-`ukjSB@VW#qb<Z>G5Uxxx*zTWK^Z<nyZV-23Le4{)$ghOh@|nH27Zf$UuKW;>QY7_m008Ti&^9v+h|Qe7A~aC09w'
        'V|ShVv>CbXYGW%rHc^+@LP6w0$m1c_d|~Q4H0EdRuNDFDwmk$c{GQu#y0@u#*>rN|eGoi+AxgooFPl@U=sDBPCY)Xy#|&)i5Rnj_Z}4(NH((1M'
        'Zk8T&eJ7naML*#`%Pm<htDA6SwI6B_jXP-+>F4>vDQ*+okJ=>=_G&i~gTejbqIXQ|H=E;OROyTIl_^?IWJ!fHYvY*4zl@T6R(=g=Zm8zo?e^`O'
        'wmBbrs6mS#l%HBVn@ZBLKOkQJ1?8{Jrmq!6<$E^o+40Q;LndYUgfr_)8jXk@rV>K8g)oP5gS6n&HZWJTjh-@KG~Msx6?{nNhqE4|)0X-E-IaH('
        'n>WGgSmT{Mv*!H1dmptg{;+seL2fbNX395fwAAV55P@KC!g)BEQ528VCtx{lU)VAwUQ@OUcYe$jPDZ8upGw%z?_3I?-R-lvc*A-=uz3DXZgcuT'
        't-#}jj#~$?oY*tNkR#m`B2sGcPG@1xMm#Eec)IB9NM%0j_G_y2$ud{m#-j+YwInhR9eqkO=lNs0ajv!wi{H+kfkJC1YFx7vi{E9fQ`|YFk6Q$='
        'MA$OIlQ7-%!8rD1oPl>;{&C~*i9#2S4VR9G9$US-ymMogaJE1{`v`|~e<?$Ud1(YC-}}Mh2h#GZT9xX&WOYkAUfr-1KP0<18?@x;W)RM&jZ`|j'
        'GMW+M?2R}d!FL0Zd*!v;pvOB~k;B=`0ntuqrXoSoB_uApOkIH=?^wsf+{Qc9?jKQGH61T(Scd;0WGf@QiIZm$PNj`gI=OOo;aF=S=QI2Qi_Bfk'
        'ctglOb3S0-0u+8mZ422?K<yNYlOIug7qYCJV|5Kn{VfkZ`C-VMEPpT}?TpeHl|!`0*$=2K05(uEk3E*{YPKmKsDD18b~n`4)OQv7mSVkFxodW}'
        'ZguN77aMP~Z)x$(4{wfia|Nf&hcX&>x+LOi=8W>g8}xOY$7RiaKi#0pK+}ena|{~~Q~4T;Pl5RqVM8&}N^)MDim_O=jE`EaCFFpf4OvbQXt9}_'
        'bEOXoN*;@kR)xAAi;t^*j>R_Lt>uwSt7>07O9@_3zg1_iy;=p*YjL+=<)xcj=kRRba$e8=EC&i%fRQ5ShT+ns4L7!Wl(~@X;AD>Kc6*iVbAIte'
        '9>xMK9M!B-D|rqO8<Dw0SVdk`SKv00qLY%6vd*Fd%Xmc0T)XW!u?q^h7r)?oofqmW5w)ScYr~PgvkWlDt+u0`uiw+_fZ?6yqP~AsHmgozqdD&l'
        'ybwoGiJviV>dR+=21C67i~BojRqJKv;WvmZI_y%_*R*tEDp&Z<3N&|i6(ULFaI{IOsN<2|eP$lU0aF2vU;=nD(-a=ixF}~GQ^b#OCz8IBkl(ff'
        'nAZ|}VN18T*+M#6cZr2-nK~SUP*k417hS8ycmsWmt+{m{%5Y@wQn2^azY=pjp0IPyY3E5m+_+o^!oWVT;NhAm`v`eBIm-v^H7fe@jiRH6rMXtP'
        'pNocC7dQRV)VULk$NzC(f%LTXAJlLqU?XVU7`DH3j)7h{1Tz>rDdRUb>P$0jCEHb6Fm(=te$u!pZJ%e@*u4nL(J5{(T<3<Iy+w`dt#yClB+bxF'
        '!L?vg@IhcYbN5&Ca5Nqyp3fQkRef7sXH#;EjLy~P%C<Joopz9^qqWA_Aj&2RosE0GN8<W{+oIdS)q@G)4xn(+ckJ&nriOUDF^^Ki9EkopzP#*R'
        '%pJfvd0rU5(1^!cu;XOun*s{ka%j4p+jsTVU*?YH5N3>K4Xz54gAbx{*<=@_3eWcIJh-s&i%{_-JS*wU#m3&!4FlZ1puGZ}Uv9#0mV`WbSl9m2'
        '>$KZ8uTz>wm`Mh6Fm1RbY!H>FZfSo$HLNeOP-hnD;LsP%(FA#FGPf*oT?kKs9{FXi+z&_d(02uGfO2qf&otLCvox!4ja*@bQD6*Utb4aq<-lKT'
        'Ug!3E;Y{!9K*J}v3!lx!0J$-QGY2IPK1Fc2&S{R}hG{n83UN8u7#MUROn^K)iL_M6qY(JbrfP@NLE-yMRao<BwBBePane!hpoBT7If$8NunW_M'
        'iQ<j|o~Zon#SM<!+clZB>1dyh)b3Er8!s+S8%P>R89tbQnrFCGnk@uHm=x{+ikbu$1;uT&f(}42zddE2+P*`Ug^GjIhLR3Y1`yFVk6Q$5G*bwA'
        'xKgk&5F%F5aog}o62l~uSvvavMk|XJhSd&}7p5E_%s1U5t~r_^xE@>#K7<!H{_`OH-+(fF``2$j{rPWy`qS&%@Ba3m|MBf7Pzcz=GhYcn^eXs='
        '|God4&d)$?{jYu^@!%%($!K}+@=yAI(&uOJ&dklZ{0bg~%J8o8<v(!@dWY`LED*-QmR}rfwpX&5D}NZQ-y83X!_b{&Z_$2@J=l*EdpBgip6-wf'
        'H-3kg$Jxcfe7O-sPv6&2_nj`S&o4^*^W*eYm}JjHz6>_M8z$-aB5iKGJ-<H6_tT63!!YvkeoF5Yng1W2;S;(7Lg?oH$;M~oH%6yve);4b&6`ic'
        'KmPEi-~OBYVp|=e-V4m_HDAo6UTjL>w%ZqDKO4YaEDP~aiI>t5j`95s{Pd@f?&m+h`iAo6C3{>`cl_$d-@GW@clE#Pb$Zp`^`8BPzxT<%I5Jke'
        'Uc}0O=t1`}@kaX?l>6_0{=;8{dGdjx1zp*?h*;f*QO=J%0ptA0Gjq?6{QiscBX`lCAGt^KH`kQa)Q5Nd*SDV<zc%*UAAkGTZ$DuW-~Raf-{YsR'
        '^Tx;j{JX#W>Dx~gKl}~<bbW)$>)U_+_g{Z6Yy5e;`Rmia%mL$-e1!4!FXd>`|B}OB@`t~a@Rt()l66mhb5A~3zTQ*LmCt{nxBc(`0iVMfyZ'
    )),
    'TR': ('4cebfd551b1f3ee2d70af7a8d52b8058ca8322faa6d9bc8e9062dda78039b9e8', (
        'c-qx{*{&o>a^1i5b6&vrWxhhtYoi|q#8476AO{fjAPD?-o?{+vW|<MW+`0oUEcR4Zq(_9?c5HET&;S41fBWrEzyJPwZY|ATZeMlumg2ajnMX+3'
        'E_~&fEB@Fw`$A45j(#yxKg3vjt$6&?dru>eFZADEaf}?s{Nwh!zNkfh-6Ox9bCg;K-kx#|rC}_t_83Q~7|?o3CD(!HmN852cxQ|WW9QR*zG6!~'
        'jFxb9hCWj2_1%N6Zi#{4)eQ1mucg=CKyVwlH&)Q2Ofe#QO>MO3URP&tHP(r_hT2B$93QiACEhS3#o5!v_*!R8JqAp;<s3=k%O_ln&#g{;z^r2k'
        'J=Ij=ErO6za`y6YY}9#}j6B0kTAtn4@-U9Nv1fU>fyQuqr(?Z)k3PoB!}Ql)sO<Dl3~`hcn`h(Kz`$O4v2^_1N4O(lj52E%x<Y8R%m|6bRBFh*'
        '4P(ChI#MikmUK%YwU$dOxRyrAA!FjH&5?7#r&wc{9TeT-#I$hTDVOodN#BV<DNxl@k}s5NPt&pGq+CXe(;s7$sggclAL5nEkiyxUJ;hW)Ij@s)'
        '61o(I6M>V<Ss2E5&uu3^W4y}BB;<s#(atnbY4=*GleKU4QcSU?IYV$-?%%pUeWj5w#p1cIlaHg$h9}+81IENq`gGsgwK8WK;PpFmzqZ`hMtTJi'
        '*M|EJHm(5TXXbusyRWVE3L!2n_Z@0n0mM6Vcf{z#-E<w-^yx;c5_n0Bl3-+A6XPasvo#8B-kw;c&=F(KUj=74;{>et+P9u#has3EIos4vnc5vk'
        'Odgs1T+J3d=kby}YU_9QV;5(t(CZdo1MwMG-=OFfZeL^T3p77t_m6=13Rd4B=mmCP!|H29zryZc2jVMOeT|`4$bAW{ui^X*-S2?-m91YH?pq_h'
        '#D`1MeF++u0PzD`zp~u-R(b^xm!|s?HLeljjjiwGMOEo81hOc1Gv1WX)b>ifOj3@UXZ5;z%GC{~d`hlUFH72-2R5cV_9{;eH@suGl8BR-X~S6}'
        '*U!1SMJaG%auV6;qj`SCHh<~RNBd5%Y{p!U-XHXhuO4tQ+8(Z#XhNVk|AEQ>4h^UkghIrr6bPc17+L|NVlU7tC|FM=0Riw~A^@xP2K&e0nQo;g'
        'P!2Lnjx#4F+llUllZ$v7UW2#ISqoG)^%VJnuhuxrx(3f&n0W8Er_y@vLj;+}Omo0df%|!k4y+%k_X1_R;pqwThUVf9%qdcD@_<O|$TDY)g@d9*'
        'L(jERQ9)2_gGK>&S!1G(bZ`R$DdjLLpe4aD3wQ_=!n`&&+-$(S+`$3H(BvtT?*Tq!s1lHCHi6BW@@%={yATHd^ji%bj`c`YKnMkv8?7k-elQkr'
        '8W6JLMFkfU5VGY)v%+LL*eC8~i$$5Dvj7mZ30}~KVMjB}Kn+YI;3*X^O9MbL@hQP_C(MBQ)gcAgBW0LL7%Uq%r%sW5rPOMw0p>8<fY!}$qlO|3'
        'hgT^9B8QFB2DXlvgp?<4G7-~*0WluOOIn5Q3@AHv5r1YE^P8Qn0on#F8hH-z=8NJA4ZeUTf|rZj^JsY4pw&VT;hFLv7{RC^W641S6n*r=qiy9i'
        '%~4@_7U`_O`vTY2c@Y5H@mx%#g33b1eHFZ~;uGswxss@cne<L+@HIWn1fa>H=NY2UK_CK9+JH}ZRxH5L86=h77Ui_rRLBHptg=brwuvVux`GJ;'
        '2Bq{>V<!H9^>{Q`O5QfuBdCK2`3e{xsHg#uMyte3;NimxLPN{FwnD?)CT_-M8f|)XCppI@n-M%mAlP6kP!+sB7l2MFqvcdt6ijq!;*~mrf(FI_'
        '^)p2aE4TsGp`CCzFkU<eh9vbm1s*l{ZDmfgohEsy35RShU;vCz!VS1KC@Lmh8#o5dz%%f4XukO60@jPo7EC#kB5}$Pr_4z)&|{C;ycwF;Yo|jd'
        'Gh>fUX+RNjDPk5-7RZSR0iV$D28NcH(JXMVu#g;}zfcTXEP$gg-+KVF!J$JTGkrBQ(`lzdCN5)<P6yni50*fCHoyc-5*IPAm>C5pq~(p)fCqqN'
        'NtM-27&a>;Iv8?R?<~wIv{N1@GtVG5CvXBW1MHCM022a6k+0Awpl=uGg?b}afr-&dw+B<FvB6r=(L<3ldo?ptXs1RhG3Ak)O$3UD9K|C*@W2B2'
        '!94kxKo4c^)HyKq9g5Z-7##?i)tiAiwN?%CLR0S8gkWHB1Yp4pm*6Hbw`~b@@aj>WFEjt)k=ntc!y&VIvoup`(<3i0W0K8@VJUP2>OLg+K_Jzj'
        '?aVnEVnQfKg~eiub^&oL9%*0fe*>i<A>fF9_$ox4$hsIN88GE~cMT?i7vFtr*ASP%GXl-wI>8*O>0p+`;sWeGKz9jM(33*Nrj}GX4xJ|w0w`dX'
        'vK(TTE)Y$rXGGPJkxqr_GX9GQ?VyXW&vb)RMDRL^zc4D;AH@&$Ci3`(pdV3LtWA9QY~Ur$99cgUMS>>?3T7DSj(TQJ0tR*Xs3tiDNH35cvrPyp'
        'wn8^UXNy<SH^96REFiuMfDTvz{2O!(lb!TDo8yk06bYw2c1Hq`t0HX9Qh#j?8pEUmmYyPG5xOAODc~|;qd*aHiUppmK$#;Axxu^`?lKu-QcKfl'
        'a}u;cUMmc;zG$NGA`L+dofv}wdgX?v-(XI3FO@MFd|jesnfr7;1KbU8O?Sd_VlhIT1WhbnmL@<Gk%`U8#e`uJbYgL`Gy(olSlcYzBuy|z4v0Yv'
        '9Y@c1BAWD*`2V&*47LEdW@amsRUaT(gU`l{IBoa>c*a1uWtImC;Dtj9Bfw<DZjzq?MPOo+%VA7e;mW}YK&4b>Dnt_Kpi5=ik)a6kJW3iN4#YmZ'
        '2AYh#iaE&`DW;)DzUrN7qA8nKF;h#gZK|QBm%pxoTTD*DoES`YP9jE!6P^=}3d}^}1!1ytGEp%);r+Up6oH*FD67p>Y^GZvMg^nm$+8p+XaHga'
        'wuzGm=YYJD2|@XhUD4~|3gd^B$U#S%)W488RAgilV~&x6#PF~>NU_LGjnN9}>WGaH!_mvb-oTwiuR;eZ`8qR@5IkK*gU(zjb&^n;jZ#O9Bhgb}'
        '({{w(QLyRu)c%MrbBfNvIOTT^#<a&w#_5?&*+_z~gnNfCouWdBNG0w^qz2HEYEJEp+2DT>10p00460K@u!y(b=!L;PQXUd3MTJEPM49-ww2o;4'
        'UH6<b#Vm;xSY4sDq|Ld0g;}#<LuNIBI|MMh@q9NKDM3so5O;S^L}H>%AfUo9L~S=1c?JfsUIMxrgM)zt34VaR1BoFSeILL9n#Q>l))a%3Gnwo`'
        'rgs8!vN3^}6g>o(JWYsB@w~RFY>XBsMU#z_rwQ@L0@E1GoS{LjxlIREhR)v4IP>uKqZ2jp7)2y-V)Br<iVFN_8_+_MG>dU9MnN+e03&n=@))QW'
        'l31!Vi9~=d%7Uw4>%3D&(>t$jE)X!yGi7xuY8q&I>4de_%><;>n4&uM{E;%Mz+6b<B;rCE6OIYgiP1^PWM{H5ftU=vY>XTe;!g#pX@CpIwzJnO'
        '+g0i}$G;7g?UP!E@?5XzT=grxQkg3z`V>Sm$PhcFjm%@!Nf8OQ5TuZSx1?jq2O(0Xd^CaaapaCu?3(#`{ZcQPQ*rLatlPB4Uo?ih@7+bE1X+1S'
        'R9DtgXx~{vW)WmC`-M);COL2HP`fIU+1Z$ji8bi*ak51%_O**-oRhSV23KYVcFpw1eXG};T$C7O+(`7f_%gV3(IohRt;d>!)IUP*uq#<Q-pQp4'
        '@HK?gOBR6HmwL&(y?s*HRcqEOY6SX~GYeHM6^Bw#F?+~`=*l=W(3Nu`1Pa47WKE7OKd}(l<t!RN+P8Mi!WH{;=Qs?J+|@f{wgGlk?ZkA;%R}i&'
        'xi+vc*4qHefG}yhIFfx!w=AM}*LFPYzSK)Q_OcJ=0u5UqE*_|K_r1G#7`z#Y(<>8<62b~lLUI(=suOq=s7f>#_zS>uUYWW)j?EJ+&L>$x<FX(W'
        'n+`eyss>#HK^*8Uo}o=xJC#06*o@@&EHS|)Amz^?BjJIGB{7eDlPXv0^odZHj7UZn4S@NDvP5Q=2PCi-_H=3)<~_5N#A>72(xhnKEZGjJ@0BhI'
        '3KzCJQz!)5aD-AZ1L6>Lr4<X#2{98BJ683Hd~lzvCT0o>5IAc^U_1jS!L+Ei!crsrXJzSC6lP`wWFtw5O?hTB%XnB~nUp438IREwaAFZez;@w|'
        'Gb}r?xI#f@25%jyVJBLOOgda^V{I4{8sv(=D%jN%@;AU57{YoUCWS`?)~zufri52RQeiDbRy?&J>;QI3>Di=eyt5gC3tSmqaZ?J!8Fq}oX}}>%'
        'jum<tDN#W)xd)O5f=<jlBuVwT_6t{?q_j3VgeqYGqJdgj<c(Zx=1KvAn+c}E;BEtEh<CJfgO*9~(}l67cPd@SLYp60j_9|`Qg^LfUy!BTK5!f0'
        '6>lntw~92DBv$Sdo(Ya(uHq8#poae&Y~`wj6?kC^WE7GtH#B_e(vLZ~G|HPYi`K05%F5O@3sXKPVPl`o4raoFI_s@c4Q*3^4lIG#nD_#nkYciO'
        'i(q}iMml4g7PwN(>^d{RfP&sY5ey@X&C>}+)>~U*_lQ*0p*#&7U0pugXq{=8`rS)cxo7jsnHdA?{9KFz8>BMKjwLuEQbmAC0AP3&asgy#C<h)2'
        'RB9~Mvxt*cLs=UWCc;b!C_J)+t`ssW@?!cMR-ExV12OG$(slf^`5~?Z^d|<uK*bsmkjfO01tEMJ(%w{LEtk;_VpWhBxaI;JXkhKFb`U<L9$skY'
        '@Kr3;B$miqrvf<SGkEbf>@37I(8<{G(9My{03bsGC8!EL3B%sZO2lG90B|AJlhvREWJ2}~U)0HS=pulr25C5hnGfQqMDL2t4gd{f%!18AOa)EC'
        'o`E*GE)7Y&6G|ZInwZ*m<TZjhaLxcPS=(Y#fJ8yY;Vn?o8{n#v!CZ^lUc->tfuDyKZ@b$%O!=H>jcqow)|o=dsu40M&P;+}wpp<c2LTU4Al4M2'
        'tvyL94JJa8NX8htZI`BA!@;s)o&yzUwrUnm=S-fCXF4%t8whCt=3HVV^dxCM>U2AKHT)MQN<-$!h@chWrg>cRYR+pIBs<VESaD`+Hlg}vGF86W'
        '<lt_YY|JT(A58rE@(lO@n`K}&D~4Bzvs^e}KG*p)a~KYh4f8yxn8}(wIGr=ediL22nUh0Q5eXR(A1q-r-{g~^KawTxaK%CbbGYWtoWC$cHo!A9'
        'F<Uira7yO|Ys_<V15`8aW4g)3YDCVf`FY1u7O_}3V9wT@nYjxO#}4cqmZ-ftqi}lXWNW;$>D}lE3*2Kn76Rj_%ON4sBc$IjTTsabjgZ5LEPYfY'
        'bigh)x3LH-csmn2FC+}cg$b1$iS0REsz6<8uDC=Y4e=Ww7zo8CBEZI!rX(a1k~so(sX}x)Gndt~fpmhF$|aux#ABxb_zWI$LleAsBG@n;gp)!j'
        'gIEd%1U};K5mwjsL6A_3;Dv<1(Ba++pEWapjDU(Ly#z?QN#`3#XUPh28JH;9D#A%<XA?X}!YQdc6ac=4OSteAnUP(+$?EMC&j*dBVyq2T02v}G'
        'S4~=H=TYLKeP`7WBoz2k;*Km<%Ql`Am^?F>1-?z@A5dHvvt)<(C!&Ht0@B34=mwp{4)Wk-U>6KXI=l+G_%$+{A7pWPGFf4K*;!xDt7=~8B$3y^'
        'p)Y-bH#zEBAiE)&qeMkqomG^~MyCmJNg1HC4=^sD4m~Kc6oOD!l4A^~<7I~(TU5AO4X~{cdAiXI!C@jNV6m3vpOM!=bh0l(mCz)nL=on|hs>r}'
        'B;b>HE=^IHVM>(7XfO+r05x#XPX#fSFeNmZH}-rtIM)>hA#9kkC<5Z=>|91*w`OPm&Mnc&boP5dp`kK;5sLtXQ9CH>N0&>YM+V{ab8O#`<%q~a'
        'n^cIXMo5Mu6XeKF3Gg!$N}$6lvr%(%s%i3bl(IPjqLID{c(_=KtS@#rF%}afbLo<kv#kN1BTGxwkS-OvokFz>!YKG1==L%*C=-JaxE6?}f;4C<'
        '9zC1%Y9n5P^>IBs(p=~2?5%9y8f=3YtojsDIk15<<@=!@Y(qmr37Lf?9V3`BTjl73Hn5lpnx1-r8kq>)SaAqk!G^4g)HC??>dL}|;ZBHaut63{'
        'C%ZS<Ye8-z4q?9;mkuWH5<eDLa3PNn`As%PH5Q`Sb4E7-lIddx3{)y;K(r$5;V^ZW5!Cm_b}L{X%SP<1ZCUDmQ0FRgRm?PWF%vXJHSsB77!nJ@'
        'K8C`OPU9R%<K!~zT*YblmbG3@f*_tG?Ko{U{?XxymbBa$*KoCnl4HmOPXldWyB%YwoK_-J>7}F>8?%=H6ZpjT#VP91S78wf!(x8ndhpCg%(L9V'
        '9dK@daYlHkrjwbG7V!<Ruh6S=YE|0fVOEg~Ff>WlHW|6Wg|H`vW&s$4ivb{meXB$QghYf@*Agg{04AQKPLA&p$5OxH9K`94$+`>}Twt;6G+Qh3'
        '>=McpafL;)*h(p|Aq}LOzcas}0O~Nt8J|;26P{6shyh^~)UZi)6R;BzEr2Vz_ElILogpRRgpm-m1XF`K<B#Ah2!!IuGCEtpnwUOyBU9vT&6`rh'
        'V&sm90jzAS_D$&-AMCec7>Fngf?ZoQGJ7*bd)28s=eOO2!KjB9vplDtDn+GGR=nUCBnboakm^uXL29a!9|KIF7-2O6fdzBz%wc14$ZO`4y;;(?'
        '0riJjN`}(ePz@cfEE7P0Q5qsA`vB-l0asm&8gquK2SOT?A81Dx@gA{@d3fgyy}NKY>L6y@p=qlVrO^rN8|;u=Ak54;Q~VPbk<!WTzCrF#>Vs`x'
        'O*$JSzLq?NZK#<bj6@a@(%MxA0kHVN?Gngo5%Do*!*dv~N`D~|n@EtYtZKI0kEXR1qiH0weZF&u&QTbMD%3cG^y+G|G!hfzh$=}S*R$$@`Lqi_'
        '0wE6|Q1T7*fjVicK};|b(@U0q*{}zM7=&NBkqvw7zXzI)e$;(np|GbLpU~qf#qIdhM`=5vaqix^LGuxYqzX6A6rG|v`6+SqaGfT`<c(=DqIYI_'
        '$V02t;w#-L!bgGTAnng=ge<c1#qg-GJRn`%kSQA^!Qm-}${lI&LQ(dLa?w#DU>9NUFjQkU3unyBI~V9Yg#oHzjW<NoPm`XfkRc4vP+EQlb&Vhl'
        'mF21i=T4gfn8-)=Eh2zmnUFrPXJH^rwTfQDT)A*Wmoq0ocdQjmra`h6VyT3M+ZLSexJ`qZ?dQ!G-n$HgQv(~dK~+!{p`#B;7Arekra~wSA+aL_'
        'T9~4+nfn!TUfcQ@{}CII>Tx-PYq^b~4wt9$Y9;Ox4oYgN8IolYF6MRtsl{m;#h9b_?$Egk2c!xxYJR4mPIyWk+n$k;vkj8<SGWfz@!U5jJ6gJM'
        'zLR}K!5iZrF8<JF0>cDuL*$ZlI5rmT?9Wmpmr%H1+hS0S(JYE_uHLyp?<5?0D!Q2cIn^}j8GT?^hn6<V0Mf=|*?>_y%M8>XPCKy@oyh50#BDV8'
        '5YHlujP!#|N-#UewLDOhCYMjRFk1srjnp)lF*k26(D{aqoeo^g>`XOHc$+lwDQw}FrV0Fm+ZRFa1gNpKuN5}Nuss=XBU-TUJgr<@Q+Jo&YBp$T'
        'l1m;ezTP3I3({NwW4_&-p1B2sO$R7ybf%YHY)TtsGw3+zI>{}G(U8?Zd8%~XCX%@FS#JAi(kpMp2}|HD-@Qu&EkUvzLIZ6JL|u?(@r!rt=KRb#'
        'IM`Hd+1BS(Q|0GqjFdN=b7gsFbl8*B&k)YC)dTEC)X$i3S6{R~VcERpxGwk8{KzE{7G%2!)CFfQYEj4T9G`gv1y02lGdtBylb#WV7#%7;moLHN'
        '2kU`wkz^ht2CXew@kMJDmcaYGb|-(9A!!1kv9$%AE*jH-#T>diI`an#nGQ|1(K)45fjP497OKTK_S;qoiFVP<ib__4(ZYnK>zdPQ-e+l%r3@BJ'
        'Tac-7n1w0Mf19IIUtl1qXkxau6;WlSG_hZ#utzDaot`j{DxrJ?62va+p|JMWSx)5w2fSwDIZ8*r5qudGP4<ds_WyE^jl|k;y`4Qn<O)PVv2fRh'
        'bdN>qp=?aiw;<R>EF5Hm8rKk3>ei(0P2~aixIK&O6L^ypSg9R?DA4~tRwkEe{%q)NxR)D9#I;v05N9CNsx25j`YLv(b+#?8aEx3N79ptT`ZSm4'
        'B1<}rO<sxJ!Hret$fl?xg@+6Ri}Nh3Le-?8!P2+9b2HA7WG~_xEEfW0Ar%TN{VNDhKq(_?=Eh|;&SdUChQDT@ECFQ}5Thr9`pC8qcx3L9UMD_?'
        'kc@XqkiG{F0hx*P#S<4<MF8r-Z?4Ye#O_RyEz3$bZqS5MayKFW2`|y}v2k+ifyu|1rnI=1z)!I-FF_TX<r>@2x?nV6ZpbD#MoRc7@h~Qy<!lHx'
        '2gD@l$x=B}ge@KAnWJUDg`4DRnajNh{((UqZbD|jJ(6tfDMV%lugF~3uXbqlp=pQoRU*o%O@e!N<kJ5-mICG())5q3BqDHNkZj(nt2*th#w)Wb'
        'nMqznqRdhv>_x12O1+zFNNm}Z<s{&)EcmkMRA>rhrP`=jj@M|@v#kP7Hk)fom%WS$J2NNlO{A`{0T~Z%l^Mu}gKeT}H(QqvH8a^Ca@mYiQuN_K'
        'c;s=i?%WV_hjp^ULYoZ%+bq>owjOWQ+H&85F;4Bt>*Jwd+zi|ncup>|N<PF$Itvn$1orH8Hb8TC8N7a2D>IGjQR0W-@wg%><+0l6p15O|0g*`L'
        'mv60X1q^HpV%e}uM;j&y$GI}3J<Zy<Ww8jUJT@T6h85^?9t<pROnF)4SS^AOYAWl*q1hyXtn2|~ehmM_zTm&Z-CX!*GwZF=WvyP{#I9midD+jf'
        'IqPOT*dgBK7_7$iog~}+A?hJbW~{JD+eDe%Wh-Uu+PINaT9n`+lXR8+`n?P|LzgZ%1d(L(tq^aMRLM+`jyd)^mKER(fzxpEYz)NRtQF$F$W?JX'
        'S5S*3fAEWSPe^q#Frb*@7_y>5ds}-)!4nAxS$!Hb@U-^nhAdkjF%*(PJXPeh2p;CbLkbFm=_LDCK^It#nXBSCQ7Ut6wvY#=1Z$vyU?8+qI$Hx%'
        'l{Nq#Q_}2-Fc>l&M<q{Z%ze4|S1xkq0NWuGH>Hij`k*|h$vV0mzr_8Ub!{YJPfh2c2oh1t?&!o+0l7NauEt{8rvg<5y9u*GhuFUtF6Z~P%?L09'
        '4y|$kvLl+1W3WvYSO#85AX%7P;w3j$>Tx?`M!<LHekrNv7s+-2)le0wKFaXbS)^udc4E5cltEd$rwVG>)hp*dMt18D9=g)lTnfy}UKbo=b*_ks'
        'kyUrL?MnA<0L;<BLFt(Ft*%epB^$vZ1UA{j;R-qeBUkJF#v!w8Z!M<4rVft5Zq{&eY*brqTY*dVG2CgeQwU?Sn|0!HeORi6hePyX*$7hKA_X-#'
        '1{M!k1f#c^qA>=&21sV(YIR<RRVj?qHf5yUxR<2_Z**RTRWa@u?WWwwQ|@JFw+NDzD949zTeZYh@T5res%(;f12aFxiXXt#k6`A<IPp`Q`U%YZ'
        '04jchP(Op2A4A2DaO$Tp^K+Q^DNy|gW_}J7KLe__Fr%@hi`6v#F-upoF<o?$H5TdnesXK);$WByx_V&6C^00jO%CSRF|Z3MHBK``a`vrOV=8E('
        'bd34Y%{EuA^|9+yY>!KWJpN3IPDjk{LSPLn4M80qnVGB2nCdw>{_N(1w{EgrD#HySw6%jHaFMHsuW5lh57Ii?5BVM|*E}r*DYVp4ra&@mfjb9T'
        ')IoBY<d860VUz7!lUT^JOL+7j^6b@+!R(Qxsmf9*tA${r03lCt0#ECj;A&hMGxO{=o+{Y5ONpK_vGb7Yu{=QuX)^>8`)YIP+z=$kAyjsC-&l$r'
        'YfGpSWK>>|aY3w+W&|0LN}8iciByV=$QPtt5OSvWf;5}65tIpbjp;bMC#&q~YSaRjap8?&nLGuHP~2qMgDBE@AP`rJp(w0l47Om3b+(zL0h6j$'
        'i$o|Tu`bMZJ)YFUzuC>j9Z!?B_9|Nnh+5n_Hd)&5YZpqKv#_suvddZ^dPp-q%`Nlnz#EI(Mf#yl;|>8SH5m}zT9#_xriN8J9{(qM2q%q0b`Xay'
        '1$CY!HK_E=KnG}*T5z2#LKKNy=;9dk4R*xJqCx|&r3r~W5wbxj(ZZsX{J77qvS^IRCJ;!ZKndZqe{U2yeMyc7Yuv;pdpz0O+xv}6fMBImJGR7}'
        '7%wDsAx{;aO3X>ogl8giay(?_g!o)|7m~V==Y{aL%v6XMlDd$m6P}99r09g_B<AF(GE*tO7T$%Rt^|4|JckShe`Zoj#?`eV`?ae$1hzlQ!6EjE'
        '8$Ng}2N#dIc9dFjpBSGasxR&X4~)w!&v28#D4>ihk7*rvg&3k>1Z{w;u{mB|D_rB3C0`!g6~qf)p}A8tlZz^$$xNxqVe&L9qSxdmrpo;*g*BkP'
        '88AflPj=b!Bvp4FPAXg3Ag?GZPdvy}_VqQkN3t)Ltv7wugW=lN;w{}D7j`A0mv$gt<MJ}z#*h?b%a-OVEWe=Pic}{iCC5lq!i*fH(8zHVJ}2x%'
        '#s#G(!qg#|)7@BLwsUdGshpBvv>>A8MqXkJ>&#r2y!*)R2}zjsL*l_ltG}1Y)H>6VC#J~}l?mUZwdrnfxm$eX`5LT_`<b}$6>%agM~dI47{Vc&'
        'Ljs3<1{G#RSBhs8vC|L!c*w>SSO`?)#wFTypwW~?IS2u^*X5`*JXWGS=!=|s$tSII7;p=68%g@OEQlNe*D8QO7Wgu3RT68iO~jGc>eD%rxT58f'
        'Y$NbW0gXT-%ShdXZ9-oWctOk+(N_dsgnZ_S6t;I<u>oDN?g}2Z+C7R0FF>3`#IHOy19sY`WP?19Hp;qmV)Kt2Ob0xqjls>a@e^p6Wq$`@y0F_Z'
        'vHKwLkdwal6P}{G)0|Ia85I{;V8(MVhhy?2hFj&HQ^9jHR|{xo8K$4f;*KF62%uDGK&l^hEZ`jH`I0&u2Vnbyn!f6fDbg`>rGQIyqav%#AVpMe'
        'E$XmANfKV}pl5<}aU~U22js-lxw?&9RIQ&Zq*3>OamoCq0kQj}7^aq>AGQ$o-<y)i?G0R#5?g7xNb^JJS+>)|E`xL^ovt*3pll6Bz8TkH`a4Ci'
        '4;r3XD06j9g8=iE>Rl9#)u<hOZL`=PoLmlClAO&TXJk{u3fL*#Cen=mcqPkrv~^;2TFb#Zwb8Ukqe_dvH1>31nnf<=4%JaQAEH>~pi0d_4Mmm8'
        '1Yxshq?UQov2c{_k(0a30^2Saq=h2q%Tn1IoAAIvp0RfH9Pf<H(o&0-Ev~fmN8?Y6(zcs-am?Wv6<`&8w}q?iZ!_77rP484dIguOC#8X29_GY$'
        'IB7zd8S+kYYVaW^mE47NE@bEgW^&q+a{_ZxGTA8#Z^6A0*oAN?#L^`ECI;p8(+}LOff(-wm&CJ-S026PWTHC@=SqkwFq4zTXIo%fP8JVr&$1=='
        'RA49R7$t1YBBR+O5~LFj99%tYS}L#)J4v%_=Him&0Xw*~4;qiDU)K+Zf7}k{z~+r+3IJ*<s$nXNO#(zY!|I1(Zy9?Jq}XxPJa&q?GqKaZcm8q&'
        '#rv-#gw#mHJ}hsz|2o`>0`LZ{ZQR=?w(e|}@A*Q)EY7cz8c;H`!5o&u4Sj2uLFj<y!iGRueNLUdiaebQt`&wOK8Q^k?DVUHJt}e_RFzJ3Hgrf5'
        '4d2O47t}shlx6E@gJb27vN0K5>m0{>xy^w!eet6m|5|$s5<A@4J>PICN;?ScMb=%oR9|^ggKR}ET{>l?qn-zSK-ZB4!Qs;@C00t=qk(V-x*%Py'
        '>_TMAYUQHJJPt40#Jfopo)tBvudc)Yz^Y;Oa_pfT_slZ^7{6o&Lt_;rQ=3)xZt%F_Ak8m4{J6;ZP;$n*IQJo4TEu4_871e>7jD;(-bZ7<F+nH5'
        'bK94Uzqrq*Mebwd@hj|Slrz5jV81xey^1VqkHmAKXv+wbhzl@Y>0y%7R=7o+za+pl42n6hQFyMi6IAwF07ksMnujMx*@(g8;o04EE7C-~4x;9v'
        '-Eyc24{wTToeR>kC_Ag#Tst5;So0<NvIAC@fd-H2kWNWcJ(IsN-$>W@Gu)9w_a!;ui33zc{<Mr#;4(Mq%ZYQHP(`JTTsA5F))68{sr2AE+&IE|'
        'HTOWq5!ZofhwhsKI_WF#jRE$4Zd(srX^=fSeGo+=*)RRiY%>k){UWfl<7=(;aLaq-=5q!#jP($jat(%y5Zn69095-__9g%$U*BH%D;QA3TbCrP'
        '9mnbuIuHbxAU{9B@;wxp4epGutNbhn&q!E5+p`Sco1QAZ>YbClvR*0Ick>Vdt_@1d4qzG+=W%{KJx_8vo~$m1Rxx0gz=m`YuGzz*$YYjocBhJO'
        'x~HPQ<NT)H&4A`m>rn#^Jm{<d!|3$Zv3snt@K7-}*JtU4Qt)%wqlT}hXUeb2XOcJWEB*TN$lr^}JSebH--0A=Tqoh0AVP4EA}6gW@*3_b=$PG`'
        '<(cZM+Ntc7`%1aJn+s`)TWAxM5Sk9Ps*J|U+JUf8-ynD6-3A;rcs01K>|5cS#5cE<;QdbSN0+9vl-ao{QSSCMit>iB3Uh`tX6I&Qs_RbKRMN_9'
        'CD`5$sz3}I@Be_S{q4WY57Wk5_~Z{}j!fv|kspmcMt(3>N4_2FM!p$)H}d7!hmkMFo<=?$dol9K*vpZZW1oz?82fbOY3z%U4`W}Byc_#wq#OHo'
        'q>lYy<T3W6kuvtfkr*qH>(_gA`}&TSty$=w<NL4ptp|Kv@%`()Qht3$7r)*M?CVNSU*A#UJ^W$7*LReA4L=R|`i|0b_{D(xXMCU#-%^f?*?oNn'
        'jXxXyfnh$X<7bb4EA<z%_=-Q8^4E8O=cOut(|EsWs2>^3yWwvk;9JK0(VV|&!yj1Vk8Jx}X8cQY7W@CiygxANr@sAj)c?rDKM?f?0{%c!AE3eq'
        'BK!a@J^+ai#Q%Yfe*iEa82<-``AwJcZMX4l*YR!l@r^j_*WAdrUCFoI$+zM8+n(avnEq||@@)kEw&(b^_xQF4`4Db?k?5E1@)v#8FJsUT;+b#9'
        'G~Xs#o!z7PK2NvTxAB>sUa--98=q&p&#mkg0LwDfxAUdv%6*{yO9gzX2ror`60U4n|9e$uKC8@pR+agzBJ)`_=Cex7XH}TbDlnf_Up}k6d{%Y&'
        'tm5)nwdJ!)%V$-V&nhgRdG!-eyo~}ru0yS8;oB}DeZ<hH$n~DJ4*T#ay?~crj(#sF_=OnnKi1`321vgUcK)5SWW6c<B(VK26sW#&{r^b=)qkJ3'
        '^V?D3FJ-hBk4bM+y(d06KE_X{XT+0lwm(bp-=<uz^fsL!`z<!S4L;u%A->{=;Q0nBpKDJ10Hj{Ip2SG)kK1p5{_EfV=bwN3)9>k4@vndQzyI=o'
        'xWvYtaQu;saQmJ75Axss-_6%VZ*u$*M|!$zkF!5s?8jXt=fN|E;<_t6+_gq(Xj%D79Xx61_ItXRhrLrq^H&fiS3Ye<X@7r5iT~gD<jz;rxI2sd'
        '272cFlA|Y_@BBl4*p+SE`8+;}h)?6$j?2@$ip?vY=9Qex?)Wj}7rDxr8z0=ub`7=`)o0SxfU4v$WSrNWdmbN8?6u$8qC7mEL3}bkJdulzk4ZKp'
        '-@1Q;|KDq>lYi&KGtPQ;)`<8hv&tq%XG-ag@xgtP|DNA+)+l!i4_4<vtk29y$$K_9oVXb_5BPIwY0L90p?fQg`VzY@JwEqz-@!ND$KTKh%OW1='
        'ytCe8G`Gulj*bs}3Xiz;$I;CZ8ciVG$>13a^xLbOpKHNAjdC;3n(NCdt}sYN<Hm&xoKd=G<8Ot$wFa}c`|)q>UCtN2x1IHOd_r-2WY^Otgf~x!'
        '#&DiKMMHRQFX05K?xr)RFHl^#&htB?SGh}=7qy<9{i%=e_Na7gEH{gI6S#6B7tD9}g$r8K1FYKn`ucsH2X_*lxt|hJ9aqjLT{)lBxs`wGe|jm='
        '@Y&7Jl<^TlrA6|>rG$Hz;>IOsT4zcU8;{x<V9(D@PsfLAry}#<Pd`3)JmEzB-7`;5c+Ray83!+0{!l@92_%nD@9w#Ga_7*=f{M}8y(jTVd>6f4'
        '4GnisH0M!ed&51vouzt`l)EoH;m^rQto!63TW@hb3=5B=Cy#J_9Piz~vOxGc<=0}a^e4Os#lpqC;ZlFn={f7(lGEIFa}_Fum*e7N$i{=I!*(L^'
        '<katG@pODR1yJT;dynw2PkqMu%GqaJJmN7;coX#H5Np1&g8MM<&I(@K6P$y)zbEsM*yv{(uXOe_)&)#gUWY$z7Psv@57<tqcz0j8^njOvJbyur'
        'hu-^~?8@Y}@$lH;bY(l~F+yIpCVNaD1D)px>}Pg$@9WRbcI1cXp9O4&nKmw*<zW(RrHyb7*wVA~<zf6=t>vNV`BCrVE4TcZV71BPu==*vb4qg#'
        'tRLc!Q8It<=S{Nn;HX9#KHGT}BAL^<zUL&MJJ-Nga93!E4>ojX3x06CGx-OnxWWUT8kVeD@ZRJ$T77zFcytRqW`bLJFYinj$Z4eIKGLjZCr#I>'
        'S#T){551~p-*1L<!${@smDiE~g$b^#QGTlR@OO9ceo+>BxS3~v)q6jiK8?6?$usl!gYG@;bxIX4?|2p0$0G<1Db!Ei!L=q<=>GAqfBqj*lv^Y-'
        'x}|p;H|~kM$)4n!9J+T){2}yP;=a6F;wj`(08CGA;OK{;>-pvF8`8x~*1U$?@pkydi^6_a`{;G@s*m2Y-tg&@pU#Z?PH#Lq{aX*(kMTF^FbMa5'
        '{nJ1GGi94sn8}iDUbXLbeB@7{A0N3N>-fl@YC1l0L)7t+n{<zlc#WKIyG*6>UH|*ffBWrEW#YqM{(?_uVln2Q{^6hh`rDuK?YDpVe}DUnXx;C3'
        'rDXkE*G=~d{a(*MeUlD}**DRB6YsuB?wjPkS?jLx;+}Y1Ip33xE05m*qW<{Te*<nJuJH'
    )),
}


if __name__ == "__main__":
    main()
