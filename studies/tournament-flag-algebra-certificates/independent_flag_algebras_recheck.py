#!/usr/bin/env python3
"""Independent exact recheck of the flag-algebra certificates in this directory.

Written from first principles as a second, zero-shared-code verification path.
It imports NOTHING from the other scripts here: it only reads the raw JSON
certificates (and, as plain data for the final "report match" column, the
verifier's verification.txt).

Methods deliberately differ from the main checker:
  * 7-vertex tournaments are enumerated by one-vertex augmentation of the
    6-vertex classes plus an invariant-refined canonical form, and completeness
    is certified by the orbit-stabilizer identity  sum N!/|Aut| = 2^C(N,2).
    Small classes use direct orbit sweeps.
  * Flag products are counted over (ordered root tuple, unordered extension
    subset) pairs, then converted to ordered-vertex counts by ((l-t)!)^2,
    instead of over the N! relabellings of each model.
  * PSD testing is an exact Fraction LDL^T elimination (not Bareiss).
  * Every lower-bound construction is re-evaluated by a generic exact engine
    (substitution blow-ups / recursive splits over isomorphism-class
    distributions), not by the main checker's closed formulas.

Exact arithmetic only: int and fractions.Fraction.  A self-audit at start-up
rejects float literals, true division, '**', bare asserts, non-allowlisted
imports and inexact math.* attributes in this very file.
"""

import ast
import hashlib
import itertools
import json
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
SNAP = HERE  # certificates/ and verification.txt live next to this script
NAMES = ("G3", "E7", "P7", "other7", "E5", "sandwich", "twotop", "cone",
         "Reg7", "C3", "Mantel", "two_triples")


class AuditFailure(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise AuditFailure(msg)


def out(*parts):
    sys.stdout.write(" ".join(str(p) for p in parts) + "\n")


# ---------------------------------------------------------------- self audit
ALLOWED_IMPORTS = {"ast", "hashlib", "itertools", "json", "math", "os", "sys", "fractions"}
ALLOWED_MATH = {"factorial", "comb", "gcd", "prod"}
BANNED_CALLS = {"float", "complex", "eval", "exec", "compile", "__import__", "pow", "round"}


def self_audit():
    with open(__file__, "rb") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        need(not isinstance(node, ast.Assert), "self-audit: assert")
        need(not isinstance(node, (ast.Div, ast.Pow)), "self-audit: true division or **")
        if isinstance(node, ast.Constant):
            need(type(node.value) not in (float, complex), "self-audit: float literal")
        if isinstance(node, ast.Import):
            need(all(a.name in ALLOWED_IMPORTS for a in node.names), "self-audit: import")
        if isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module in ALLOWED_IMPORTS, "self-audit: import")
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id == "math":
                need(node.attr in ALLOWED_MATH, "self-audit: inexact math." + node.attr)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            need(node.func.id not in BANNED_CALLS, "self-audit: banned call " + node.func.id)
    out("SELF-AUDIT OK  float_literals=0 true_div=0 pow_op=0 assert=0 math_attrs<=",
        ",".join(sorted(ALLOWED_MATH)))


# ------------------------------------------------------------ exact helpers
def ipow(x, k):
    need(type(k) is int and k >= 0, "ipow exponent")
    r = 1
    for _ in range(k):
        r = r * x
    return r


def fdiv(a, b):
    a, b = Fraction(a), Fraction(b)
    need(b != 0, "division by zero")
    return a * Fraction(b.denominator, b.numerator)


def dec_up(x, d):
    """Decimal string of Fraction x >= 0 rounded toward +infinity at d places."""
    x = Fraction(x)
    need(x >= 0, "dec_up sign")
    scale = ipow(10, d)
    c = -((-x.numerator * scale) // x.denominator)
    return "%d.%0*d" % (c // scale, d, c % scale)


def dec_near(x, d):
    x = Fraction(x)
    need(x >= 0, "dec_near sign")
    scale = ipow(10, d)
    c = (2 * x.numerator * scale + x.denominator) // (2 * x.denominator)
    return "%d.%0*d" % (c // scale, d, c % scale)


def popcount(x):
    return bin(x).count("1")


# --------------------------------------------------------- strict JSON load
def _pairs_hook(pairs):
    obj = {}
    for k, v in pairs:
        need(k not in obj, "duplicate JSON key %r" % (k,))
        obj[k] = v
    return obj


def _reject_number(tok):
    raise AuditFailure("non-integer JSON number %r" % (tok,))


def strict_load(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=_pairs_hook,
                      parse_float=_reject_number, parse_constant=_reject_number)


def is_int(x):
    return type(x) is int


# ------------------------------------------------ encodings (report spec §2)
# Pairs are ordered by larger endpoint then smaller: index(a<b) = b(b-1)/2 + a.
# Triples (a<b<c) by reversed lexicographic order: index = C(c,3)+C(b,2)+a.
# Tournament bit 1 <=> the smaller endpoint beats the larger one.
def slot_list(family, n):
    if family == "3graph":
        return [(a, b, c) for c in range(n) for b in range(c) for a in range(b)]
    return [(a, b) for b in range(n) for a in range(b)]


def nslots(family, n):
    return math.comb(n, 3) if family == "3graph" else math.comb(n, 2)


T_SLOTS = {k: [(a, b, 1 << (b * (b - 1) // 2 + a)) for b in range(k) for a in range(b)]
           for k in range(9)}


def t_decode(code, n):
    """Tournament code -> list of out-neighbour bitmasks."""
    o = [0] * n
    for b in range(n):
        for a in range(b):
            if (code >> (b * (b - 1) // 2 + a)) & 1:
                o[a] |= 1 << b
            else:
                o[b] |= 1 << a
    return o


def t_encode(o, verts):
    c = 0
    for a, b, bit in T_SLOTS[len(verts)]:
        if (o[verts[a]] >> verts[b]) & 1:
            c |= bit
    return c


def s_decode(family, code, n):
    """Graph / 3-graph code -> frozenset of sorted vertex tuples."""
    return frozenset(e for i, e in enumerate(slot_list(family, n)) if (code >> i) & 1)


def s_encode(family, edges, verts):
    c = 0
    for i, e in enumerate(slot_list(family, len(verts))):
        if tuple(sorted(verts[p] for p in e)) in edges:
            c |= 1 << i
    return c


class Labelled:
    """A labelled structure with an induced-substructure encoder."""

    def __init__(self, family, n, code):
        self.family, self.n, self.code = family, n, code
        if family == "tournament":
            self.o = t_decode(code, n)
        else:
            self.edges = s_decode(family, code, n)

    def ind(self, verts):
        if self.family == "tournament":
            return t_encode(self.o, verts)
        return s_encode(self.family, self.edges, verts)


def min_code(family, code, n, fixed=0):
    """Minimum code over relabellings fixing the first `fixed` vertices, and
    the number of such relabellings that fix the code (stabilizer order)."""
    s = Labelled(family, n, code)
    root = tuple(range(fixed))
    best, stab = None, 0
    for tail in itertools.permutations(range(fixed, n)):
        c = s.ind(root + tail)
        if best is None or c < best:
            best = c
        if c == code:
            stab += 1
    return best, stab


# ---------------------------------------- tournament canonical form (refined)
def tkey(o, n):
    """Canonical key of a tournament: min code over vertex orders that list the
    vertices by an isomorphism-invariant label; second value = |Aut|."""
    sc = [popcount(o[v]) for v in range(n)]
    lab = [(sc[v], tuple(sorted(sc[u] for u in range(n) if (o[v] >> u) & 1))) for v in range(n)]
    groups = [[v for v in range(n) if lab[v] == L] for L in sorted(set(lab))]
    best, hits = None, 0
    for combo in itertools.product(*[itertools.permutations(g) for g in groups]):
        verts = [v for part in combo for v in part]
        c = t_encode(o, verts)
        if best is None or c < best:
            best, hits = c, 1
        elif c == best:
            hits += 1
    return best, hits


def tournament_classes(nmax):
    """classes[n] = {key: (out, aut)} built by one-vertex augmentation."""
    classes = {1: {0: ([0], 1)}}
    for n in range(2, nmax + 1):
        new = {}
        for key in sorted(classes[n - 1]):
            o_old = classes[n - 1][key][0]
            for S in range(1 << (n - 1)):
                o = [o_old[v] | ((0 if (S >> v) & 1 else 1) << (n - 1)) for v in range(n - 1)]
                o.append(S)
                k, aut = tkey(o, n)
                if k not in new:
                    new[k] = (o, aut)
        classes[n] = new
    return classes


def orbit_sweep(family, n, admissible=None):
    """Direct orbit enumeration over all labelled codes (small n only)."""
    total = 1 << nslots(family, n)
    seen = bytearray(total)
    fact = math.factorial(n)
    reps, labelled = {}, 0
    for code in range(total):
        if seen[code]:
            continue
        if admissible is not None and not admissible(code):
            seen[code] = 1
            continue
        s = Labelled(family, n, code)
        images = [s.ind(p) for p in itertools.permutations(range(n))]
        orbit = set(images)
        aut = images.count(code)
        need(len(orbit) * aut == fact, "orbit-stabilizer failure")
        for c in orbit:
            need(not seen[c], "orbit overlap")
            seen[c] = 1
        reps[min(orbit)] = aut
        labelled += len(orbit)
    return reps, labelled


# ------------------------------------------------------- exact PSD (LDL^T)
def psd_rank(Q):
    """Return rank if the symmetric integer matrix Q is PSD, else None."""
    n = len(Q)
    S = [[Fraction(x) for x in row] for row in Q]
    rank = 0
    for k in range(n):
        p = S[k][k]
        if p < 0:
            return None
        if p == 0:
            if any(S[k][j] != 0 for j in range(k + 1, n)):
                return None
            continue
        rank += 1
        inv = Fraction(p.denominator, p.numerator)
        rk = S[k]
        for i in range(k + 1, n):
            f = rk[i] * inv
            if f == 0:
                continue
            ri = S[i]
            for j in range(i, n):
                ri[j] -= f * rk[j]
            # keep the lower triangle consistent for the zero-row test
            for j in range(i + 1, n):
                S[j][i] = ri[j]
    return rank


# -------------------------------------------------- certificate validation
def decode_pattern(family, obj, n_expected=None):
    need(type(obj) is dict and set(obj) == {"n", "edges"}, "pattern keys")
    n = obj["n"]
    need(is_int(n) and n >= 0, "pattern order")
    if n_expected is not None:
        need(n == n_expected, "pattern order mismatch")
    need(type(obj["edges"]) is list, "edge list type")
    arity = 3 if family == "3graph" else 2
    seen = set()
    code = 0
    index = {e: i for i, e in enumerate(slot_list(family, n))}
    for e in obj["edges"]:
        need(type(e) is list and len(e) == arity, "edge arity")
        need(all(is_int(v) and 0 <= v < n for v in e), "edge vertex range/type")
        need(len(set(e)) == arity, "degenerate edge")
        srt = tuple(sorted(e))
        need(srt not in seen, "duplicate edge/arc")
        seen.add(srt)
        if family == "tournament":
            if e[0] < e[1]:
                code |= 1 << index[srt]
        else:
            code |= 1 << index[srt]
    if family == "tournament":
        need(len(seen) == math.comb(n, 2), "incomplete tournament")
    return n, code


def validate_schema(name, cert):
    need(type(cert) is dict, "top level not an object")
    need(set(cert) == {"version", "name", "family", "N", "H", "F", "D", "U", "models", "blocks"},
         "top-level keys")
    need(is_int(cert["version"]) and cert["version"] == 1, "version")
    need(cert["name"] == name, "name/file binding")
    need(cert["family"] in ("graph", "tournament", "3graph"), "family")
    need(is_int(cert["N"]) and cert["N"] >= 1, "N")
    need(is_int(cert["D"]) and cert["D"] > 0, "D")
    U = cert["U"]
    need(type(U) is list and len(U) == 2 and is_int(U[0]) and is_int(U[1]), "U shape")
    need(U[1] > 0 and math.gcd(U[0], U[1]) == 1 and 0 <= U[0] <= U[1], "U fraction")
    for key in ("H", "F", "models", "blocks"):
        need(type(cert[key]) is list, key + " type")
    for row in cert["models"]:
        need(type(row) is list and len(row) == 3 and all(is_int(x) for x in row), "model row")
    for blk in cert["blocks"]:
        need(type(blk) is dict and set(blk) == {"type", "Q"}, "block keys")
        Q = blk["Q"]
        need(type(Q) is list and len(Q) >= 1, "Q type")
        for row in Q:
            need(type(row) is list and len(row) == len(Q), "Q not square")
            need(all(is_int(x) for x in row), "Q entry not int")
        need(all(Q[i][j] == Q[j][i] for i in range(len(Q)) for j in range(i)), "Q asymmetric")


# ------------------------------------------------------------- flag tables
def flag_table(family, t, type_code, m, admissible):
    """Columns: distinct minimal codes (under root-fixing relabelling) of all
    admissible labelled m-vertex extensions of the labelled type."""
    free = nslots(family, m) - nslots(family, t)
    shift = nslots(family, t)
    canon_of = {}
    for e in range(1 << free):
        code = type_code | (e << shift)
        if admissible is not None and not admissible(family, code, m):
            continue
        canon_of[code] = min_code(family, code, m, fixed=t)[0]
    cols = sorted(set(canon_of.values()))
    pos = {c: i for i, c in enumerate(cols)}
    return cols, {code: pos[c] for code, c in canon_of.items()}


def pair_counts(model, N, t, type_code, m, idx):
    """cnt[(i,j)] = #(ordered root tuple theta inducing the type, unordered
    (m-t)-subset S1 of the rest) with flag(theta+S1)=i, flag(theta+S2)=j."""
    cnt = {}
    for theta in itertools.permutations(range(N), t):
        if model.ind(theta) != type_code:
            continue
        rest = [v for v in range(N) if v not in theta]
        for S1 in itertools.combinations(rest, m - t):
            S2 = tuple(v for v in rest if v not in S1)
            ij = (idx[model.ind(theta + S1)], idx[model.ind(theta + S2)])
            cnt[ij] = cnt.get(ij, 0) + 1
    return cnt


# ---------------------------------------------------- target definitions
def tour_from_rule(n, wins):
    o = [0] * n
    for a in range(n):
        for b in range(n):
            if a != b and wins(a, b):
                o[a] |= 1 << b
    for a in range(n):
        for b in range(a + 1, n):
            need(((o[a] >> b) & 1) + ((o[b] >> a) & 1) == 1, "rule is not a tournament")
    return o


def g3_rule(red_first=True, pivot_beats_red=True, same_forward=True):
    colour = (None,) + (("r", "b") * 3 if red_first else ("b", "r") * 3)

    def wins(a, b):
        if a == 0:
            return (colour[b] == "r") == pivot_beats_red
        if b == 0:
            return not wins(0, a)
        same = colour[a] == colour[b]
        forward = a < b
        return forward == (same == same_forward)
    return wins


def cyclic_rule(dists):
    return lambda a, b: (b - a) % 7 in dists


def is_cyclic_triple(o, x, y, z):
    return (((o[x] >> y) & 1) and ((o[y] >> z) & 1) and ((o[z] >> x) & 1)) or \
           (((o[x] >> z) & 1) and ((o[z] >> y) & 1) and ((o[y] >> x) & 1))


def locally_transitive(o, n):
    for v in range(n):
        for nb in ([u for u in range(n) if (o[v] >> u) & 1], [u for u in range(n) if (o[u] >> v) & 1]):
            for x, y, z in itertools.combinations(nb, 3):
                if is_cyclic_triple(o, x, y, z):
                    return False
    return True


def diamond_count(o, n):
    """# 4-sets with a vertex beating (or beaten by) a cyclic triangle."""
    c = 0
    for q in itertools.combinations(range(n), 4):
        hit = False
        for v in q:
            others = [u for u in q if u != v]
            if is_cyclic_triple(o, *others):
                if all((o[v] >> u) & 1 for u in others) or all((o[u] >> v) & 1 for u in others):
                    hit = True
        c += int(hit)
    return c


# --------------------------------------------- exact distribution engines
def substitute(template, parts):
    """parts: list of (part_index, sub_out, size); within a part use sub_out,
    between parts follow the template."""
    owner = [(pi, so, x) for pi, so, s in parts for x in range(s)]
    K = len(owner)
    o = [0] * K
    for u in range(K):
        pu, su, xu = owner[u]
        for v in range(K):
            if u == v:
                continue
            pv, _, xv = owner[v]
            win = (su[xu] >> xv) & 1 if pu == pv else (template[pu] >> pv) & 1
            if win:
                o[u] |= 1 << v
    return o


def add_mass(dist, o, n, p):
    k = tkey(o, n)[0]
    if k in dist:
        dist[k][0] += p
    else:
        dist[k] = [p, o]


def uniform_dist(classes, s):
    """Uniform random labelled s-tournament, by isomorphism class."""
    d = {}
    tot = Fraction(0)
    for key, (o, aut) in classes[s].items():
        p = Fraction(math.factorial(s), aut * (1 << math.comb(s, 2)))
        d[key] = [p, o]
        tot += p
    need(tot == 1, "uniform distribution normalisation")
    return d


def carousel_dist(s):
    """Carousel (circular) limit sample of s points.  Points on a circle, arc
    u->v iff v lies in the open half-circle after u.  Writing each angle as
    phi+eps*pi with phi in [0,pi) and eps a fair independent sign, vertices
    sorted by phi satisfy: i<j, i->j iff eps_i = eps_j."""
    d = {}
    for eps in itertools.product((0, 1), repeat=s):
        o = tour_from_rule(s, lambda a, b: (a < b) == (eps[a] == eps[b]))
        add_mass(d, o, s, Fraction(1, 1 << s))
    return d


def compositions(k, p):
    if p == 1:
        yield (k,)
        return
    for i in range(k + 1):
        for rest in compositions(k - i, p - 1):
            yield (i,) + rest


def blowup(template, weights, k, part_dist, skip_monochrome=False, keep=None):
    """Sample k points of a weighted blow-up of `template`; inside part i
    with s sampled points the induced tournament is distributed by part_dist(s).
    Returns {key: [prob, out]} (optionally only for keys accepted by keep)."""
    W = sum(weights)
    res = {}
    for occ in compositions(k, len(weights)):
        occupied = [i for i, s in enumerate(occ) if s]
        if skip_monochrome and len(occupied) == 1:
            continue
        pr = Fraction(math.factorial(k), math.prod(math.factorial(s) for s in occ))
        for i in occupied:
            pr *= Fraction(ipow(weights[i], occ[i]), ipow(W, occ[i]))
        if pr == 0:
            continue
        lists = [[(i, v[1], occ[i], v[0]) for v in part_dist(occ[i]).values()] for i in occupied]
        for combo in itertools.product(*lists):
            q = pr
            for c in combo:
                q *= c[3]
            o = substitute(template, [(c[0], c[1], c[2]) for c in combo])
            if keep is not None and not keep(o):
                continue
            add_mass(res, o, k, q)
    return res


def recursive_split(k_max, x, bottom):
    """Top part of mass x (same construction, recursively) beats a bottom part
    of mass 1-x sampled from bottom(s).  Returns mu[k] for k<=k_max."""
    y = 1 - x
    mu = {0: {"empty": [Fraction(1), []]}}
    two = [0b10, 0b00]  # template: part 0 beats part 1
    for k in range(1, k_max + 1):
        acc = {}
        for j in range(k):
            pr = math.comb(k, j) * ipow(x, j) * ipow(y, k - j)
            for _, (p1, o1) in mu[j].items():
                for _, (p2, o2) in bottom(k - j).items():
                    parts = ([(0, o1, j)] if j else []) + [(1, o2, k - j)]
                    add_mass(acc, substitute(two, parts), k, pr * p1 * p2)
        scale = fdiv(1, 1 - ipow(x, k))
        mu[k] = {key: [v[0] * scale, v[1]] for key, v in acc.items()}
    return mu


def iterated_blowup(template, k_target, keep):
    """Balanced iterated blow-up of a 7-vertex template (all parts recursive)."""
    p = len(template)
    mu = {1: {tkey([0], 1)[0]: [Fraction(1), [0]]}}
    for k in range(2, k_target + 1):
        acc = blowup(template, [1] * p, k, lambda s: mu[s], skip_monochrome=True,
                     keep=keep if k == k_target else None)
        scale = fdiv(1, 1 - p * Fraction(1, ipow(p, k)))
        mu[k] = {key: [v[0] * scale, v[1]] for key, v in acc.items()}
    return mu[k_target]


# ======================================================================= main
def main():
    self_audit()
    out("STUDY_DIR", os.path.relpath(SNAP, HERE))

    # ---------------------------------------------- enumeration / orbit sums
    TC = tournament_classes(7)
    expect_t = {1: 1, 2: 1, 3: 2, 4: 4, 5: 12, 6: 56, 7: 456}
    for n in range(1, 8):
        tot = sum(Fraction(math.factorial(n), aut) for _, aut in TC[n].values())
        need(len(TC[n]) == expect_t[n], "tournament class count n=%d" % n)
        need(tot == 1 << math.comb(n, 2), "tournament orbit-stabilizer sum n=%d" % n)
        out("ENUM tournament n=%d classes=%d sum_N!/Aut=%s =2^%d" % (n, len(TC[n]), tot, math.comb(n, 2)))
    for n in range(3, 7):
        reps, lab = orbit_sweep("tournament", n)
        need(len(reps) == expect_t[n] and lab == 1 << math.comb(n, 2), "sweep tournament")
    for fam, rng, expect in (("graph", range(3, 7), (4, 11, 34, 156)), ("3graph", range(3, 6), (2, 5, 34))):
        for n, e in zip(rng, expect):
            reps, lab = orbit_sweep(fam, n)
            need(len(reps) == e and lab == 1 << nslots(fam, n), "sweep %s n=%d" % (fam, n))
            out("ENUM %s n=%d classes=%d labelled=%d" % (fam, n, len(reps), lab))

    def k3_free(code):
        e = s_decode("graph", code, 3)
        return len(e) < 3
    reps, lab = orbit_sweep("graph", 3, k3_free)
    out("ENUM triangle-free graph n=3 classes=%d labelled=%d" % (len(reps), lab))
    need(len(reps) == 3 and lab == 7, "triangle-free sweep")

    # --------------------------------------------------- targets (my own)
    def key_of(o):
        return tkey(o, len(o))[0]

    G3o = tour_from_rule(7, g3_rule())
    P7o = tour_from_rule(7, cyclic_rule({1, 2, 4}))
    C7o = tour_from_rule(7, cyclic_rule({1, 2, 3}))
    regular = sorted(k for k, (o, _) in TC[7].items() if all(popcount(x) == 3 for x in o))
    need(len(regular) == 3, "three regular 7-classes")
    kG3, kP7, kC7 = key_of(G3o), key_of(P7o), key_of(C7o)
    need(len({kP7, kC7}) == 2 and kP7 in regular and kC7 in regular, "P7/C7 regular, distinct")
    other = [k for k in regular if k not in (kP7, kC7)]

    def equal_parity(o, n):
        return len({(n - 1 - popcount(x)) % 2 for x in o}) == 1
    E5 = sorted(k for k, (o, _) in TC[5].items() if equal_parity(o, 5))
    E7 = sorted(k for k, (o, _) in TC[7].items() if equal_parity(o, 7))
    sandwich = tour_from_rule(5, lambda a, b: a == 0 or b == 4 or (a, b) in ((1, 2), (2, 3), (3, 1)))
    twotop = tour_from_rule(5, lambda a, b: (a, b) == (0, 1) or (a < 2 <= b) or (a, b) in ((2, 3), (3, 4), (4, 2)))
    r4 = {(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)}
    cone = tour_from_rule(5, lambda a, b: a == 0 or (a >= 1 and b >= 1 and (a - 1, b - 1) in r4))
    need(sorted(popcount(x) for x in tour_from_rule(4, lambda a, b: (a, b) in r4)) == [1, 1, 2, 2], "R4 scores")
    C3o = tour_from_rule(3, lambda a, b: (b - a) % 3 == 1)
    MY = {
        "G3": ("tournament", 7, [kG3]),
        "P7": ("tournament", 7, [kP7]),
        "other7": ("tournament", 7, other),
        "Reg7": ("tournament", 7, regular),
        "E7": ("tournament", 7, E7),
        "E5": ("tournament", 5, E5),
        "sandwich": ("tournament", 5, [key_of(sandwich)]),
        "twotop": ("tournament", 5, [key_of(twotop)]),
        "cone": ("tournament", 5, [key_of(cone)]),
        "C3": ("tournament", 3, [key_of(C3o)]),
    }
    out("TARGETS |E5|=%d |E7|=%d regular7=%d LT7=%d" % (
        len(E5), len(E7), len(regular), sum(1 for o, _ in TC[7].values() if locally_transitive(o, 7))))

    # minimal-code masks quoted in the report (spec cross-check)
    def minmask(o):
        return min_code("tournament", t_encode(o, list(range(len(o)))), len(o))[0]
    masks = {"G3": minmask(G3o), "sandwich": minmask(sandwich), "twotop": minmask(twotop),
             "cone": minmask(cone), "P7": minmask(P7o), "carousel": minmask(C7o),
             "other7": minmask(TC[7][other[0]][0])}
    e5m = sorted(minmask(TC[5][k][0]) for k in E5)
    e7m = sorted(minmask(TC[7][k][0]) for k in E7)
    out("MASKS", " ".join("%s=%d" % kv for kv in sorted(masks.items())), "E5=%s" % e5m, "E7=%s" % e7m)
    need(masks == {"G3": 99328, "sandwich": 9, "twotop": 2, "cone": 8, "P7": 238754,
                   "carousel": 232512, "other7": 232706}, "report mask table")
    need(e5m == [9, 200], "report E5 masks")
    need(e7m == [32834, 32859, 32899, 32900, 35908, 35970, 36097, 36102, 39040, 232512, 232706, 238754],
         "report E7 masks")

    # G3 orientation robustness: colour start / pivot rule / converse
    conv = [((~x) & 0x7F) & ~(1 << v) for v, x in enumerate(G3o)]
    variants = {
        "converse": key_of(conv),
        "blue_first": key_of(tour_from_rule(7, g3_rule(red_first=False))),
        "pivot_beats_blue": key_of(tour_from_rule(7, g3_rule(pivot_beats_red=False))),
        "same_backward": key_of(tour_from_rule(7, g3_rule(same_forward=False))),
    }
    out("G3 scores=%s self_converse=%s" % (sorted(popcount(x) for x in G3o), variants["converse"] == kG3),
        " ".join("%s_iso=%s" % (k, v == kG3) for k, v in sorted(variants.items())))
    # Sikora-Kuc Prop. 5.10: H_(BR)^k = R_(2k+1) (carousel); G_k = H_(RB)^k has a unique pivot.
    need(variants["blue_first"] == kC7 and variants["pivot_beats_blue"] == kC7,
         "SK Prop 5.10(a): H_(BR)^3 must be the carousel R7")
    need(variants["converse"] == kG3, "G3 self-converse")
    need(sorted(popcount(x) for x in G3o) == [2, 2, 2, 3, 4, 4, 4], "SK Prop 5.10(c) degrees")
    out("G3 SK-5.5 cross-check: H_(RB)^3 = the certified G3; H_(BR)^3 = carousel R7 (SK Prop 5.10(a)) OK")

    # --------------------------------------------- models for each family
    models7 = sorted(TC[7])  # keys
    model_obj7 = {k: Labelled("tournament", 7, t_encode(TC[7][k][0], list(range(7)))) for k in models7}

    def small_models(family, n, admissible=None):
        reps, _ = orbit_sweep(family, n, admissible)
        return {c: (Labelled(family, n, c), aut) for c, aut in reps.items()}

    PAIRCACHE = {}

    # ---------------------------------------------------- certificate loop
    claimed = {}
    with open(SNAP + "/verification.txt", "r") as fh:
        for line in fh:
            w = line.split()
            if w and w[0] in NAMES and len(w) > 2 and w[1].startswith("U="):
                d = dict(x.split("=", 1) for x in w[1:] if "=" in x)
                claimed[w[0]] = d

    summary = []
    g3_info = {}
    for name in NAMES:
        with open(SNAP + "/certificates/" + name + ".json", "rb") as fh:
            raw = fh.read()
        digest = hashlib.sha256(raw).hexdigest()
        cert = strict_load(raw)
        validate_schema(name, cert)
        fam, N, D = cert["family"], cert["N"], cert["D"]
        U = Fraction(cert["U"][0], cert["U"][1])
        p, q = U.numerator, U.denominator

        # forbidden family and admissibility
        if name == "Mantel":
            need(fam == "graph" and N == 3 and len(cert["F"]) == 1, "Mantel spec")
            fn, fcode = decode_pattern(fam, cert["F"][0])
            need(fn == 3 and fcode == 7, "Mantel forbids exactly K3")

            def adm(family, code, n):
                e = s_decode(family, code, n)
                return not any(all(pr in e for pr in itertools.combinations(tr, 2))
                               for tr in itertools.combinations(range(n), 3))
            models = small_models("graph", 3, lambda c: adm("graph", c, 3))
            hfam_targets = None
        else:
            need(cert["F"] == [], "no forbidden patterns expected")
            adm = None
            if fam == "tournament" and N == 7:
                models = {k: (model_obj7[k], TC[7][k][1]) for k in models7}
            elif fam == "tournament":
                models = small_models("tournament", N)
            else:
                models = small_models(fam, N)

        # receipts <-> models (bijection by isomorphism class, aut equality)
        need(len(cert["models"]) == len(models), "model receipt count")
        order = []
        seen_keys = set()
        for mask, aut, _ in cert["models"]:
            need(0 <= mask < (1 << nslots(fam, N)), "receipt mask range")
            if fam == "tournament" and N == 7:
                k = tkey(t_decode(mask, 7), 7)[0]
            else:
                k = min_code(fam, mask, N)[0]
            need(k in models and k not in seen_keys, "receipt not a fresh admissible class")
            need(models[k][1] == aut, "receipt automorphism count")
            seen_keys.add(k)
            order.append(k)

        # targets
        if name in MY:
            tf, h, tkeys = MY[name]
            need(fam == tf, "family")
            need(len(cert["H"]) == len(tkeys), "number of target patterns")
            got = set()
            for pat in cert["H"]:
                hn, hcode = decode_pattern(fam, pat)
                need(hn == h, "target order")
                got.add(tkey(t_decode(hcode, h), h)[0])
            need(got == set(tkeys), "target patterns differ from the independent definition")

            def hits(model):
                c = 0
                for sub in itertools.combinations(range(N), h):
                    if tkey(t_decode(model.ind(sub), h), h)[0] in got:
                        c += 1
                return c
        elif name == "Mantel":
            h = 2
            need(len(cert["H"]) == 1 and decode_pattern(fam, cert["H"][0]) == (2, 1), "Mantel target edge")

            def hits(model):
                return sum(model.ind(s) for s in itertools.combinations(range(N), 2))
        else:  # two_triples
            h = 4
            need(fam == "3graph" and N == 4 and len(cert["H"]) == 1, "two_triples spec")
            hn, hcode = decode_pattern(fam, cert["H"][0])
            need(hn == 4 and popcount(hcode) == 2, "two_triples target")

            def hits(model):
                return int(popcount(model.code) == 2)

        # blocks
        type_keys = []
        blocks = []
        for blk in cert["blocks"]:
            t, tcode = decode_pattern(fam, blk["type"])
            need((N - t) % 2 == 0 and 0 <= t < N, "root order parity")
            m = (N + t) // 2
            tk = (t, min_code(fam, tcode, t)[0])
            need(tk not in type_keys, "duplicate type block")
            type_keys.append(tk)
            cols, idx = flag_table(fam, t, tcode, m, adm)
            Q = blk["Q"]
            need(len(Q) == len(cols), "Q dimension vs flag count")
            r = psd_rank(Q)
            need(r is not None, "block not PSD: type %s" % (tk,))
            blocks.append((t, tcode, m, idx, Q, r, len(cols)))

        # model scores (integers), slack receipts
        fact = math.factorial(N)
        scores = []
        for k in order:
            model = models[k][0]
            s = D * hits(model) * math.factorial(h) * math.factorial(N - h)
            for t, tcode, m, idx, Q, _, _ in blocks:
                ck = (fam, N, t, tcode, k)
                if ck not in PAIRCACHE:
                    PAIRCACHE[ck] = pair_counts(model, N, t, tcode, m, idx)
                w = ipow(math.factorial(m - t), 2)
                s += w * sum(Q[i][j] * c for (i, j), c in PAIRCACHE[ck].items())
            scores.append(s)
        r_list = [p * D * fact - q * s for s in scores]
        need(min(r_list) >= 0, "SOS inequality fails on some model")
        need(r_list == [row[2] for row in cert["models"]], "slack receipts differ")
        den = q * D * fact
        slack = [Fraction(r, den) for r in r_list]
        tight = sum(1 for x in slack if x == 0)
        need(max(Fraction(s, D * fact) for s in scores) <= U, "U below max score")

        if name == "G3":
            g3_info = {"blocks": blocks, "order": order, "slack": slack, "D": D, "models": models}

        summary.append((name, U, tight, min(slack), ",".join("%d/%d" % (b[5], b[6]) for b in blocks),
                        len(models), sum(Fraction(fact, models[k][1]) for k in order), digest))
        out("CERT %s sha256=%s family=%s N=%d models=%d U=%s min_slack=%s tight=%d rank/dim=%s types=%s" % (
            name, digest, fam, N, len(models), U, min(slack), tight, summary[-1][4],
            ",".join("%d:%d" % tk for tk in type_keys)))

    # ------------------------------------------------- G3 stability audit
    t1 = g3_info["blocks"][0]
    need(t1[0] == 1, "G3 first block is the 1-root block")
    _, tcode, m, idx, Q1, _, d = t1
    cols = sorted(set(idx.values()))
    # recover the column -> representative flag code
    rep_of = {}
    for code, col in idx.items():
        rep_of.setdefault(col, code)
    wv = []
    for col in range(d):
        o = t_decode(rep_of[col], 4)
        outdeg = popcount(o[0])
        wv.append(3 if outdeg in (0, 3) else -1)
    need(len(cols) == d == 12, "12 one-root flags")
    D = g3_info["D"]
    M = [[1000 * Q1[i][j] - D * wv[i] * wv[j] for j in range(d)] for i in range(d)]
    rM = psd_rank(M)
    need(rM is not None, "Q1 - w w^T/1000 not PSD")
    order, slack, models = g3_info["order"], g3_info["slack"], g3_info["models"]
    lt_tight_ok, min_bad, dom_ok, n_lt = True, None, True, 0
    for k, s in zip(order, slack):
        o = models[k][0].o
        lt = locally_transitive(o, 7)
        dc = diamond_count(o, 7)
        need((dc == 0) == lt, "diamond-free <=> locally transitive")
        n_lt += int(lt)
        if (s == 0) != lt:
            lt_tight_ok = False
        if not lt:
            min_bad = s if min_bad is None else min(min_bad, s)
            if s < Fraction(dc, 35 * 125):
                dom_ok = False
    need(lt_tight_ok and n_lt == 10, "G3 tight set != the 10 locally transitive classes")
    need(min_bad >= Fraction(1, 125) and dom_ok, "G3 stability slack")
    # contrast identity 4(p^3+(1-p)^3)-1 = 12(p-1/2)^2 (cubic: 5 points suffice)
    for pp in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(5, 7), Fraction(1)):
        need(4 * (ipow(pp, 3) + ipow(1 - pp, 3)) - 1 == 12 * ipow(pp - Fraction(1, 2), 2), "contrast identity")
    need(12 * 12 == 144, "square of contrast coefficient")
    out("G3-STABILITY w=(3 if root outdeg in {0,3} else -1) rank(1000Z-Dww^T)=%d/12 PSD=yes" % rM,
        "tight=locally_transitive (10/10) min_nonLT_slack=%s >= 1/125 slack>=d_diamond/125:%s" % (min_bad, dom_ok),
        "contrast=12(p-1/2)^2 coefficient 144/1000")

    # ------------------------------------------------- lower bounds (generic)
    UNI = {s: uniform_dist(TC, s) for s in range(1, 8)}
    CAR = {s: carousel_dist(s) for s in range(1, 8)}
    car7 = CAR[7]
    lt_keys = {k for k, (o, _) in TC[7].items() if locally_transitive(o, 7)}
    need(set(car7) == lt_keys, "carousel 7-support = locally transitive classes")
    need(CAR[3][key_of(C3o)][0] == Fraction(1, 4), "carousel C3 density 1/4")
    kR4 = key_of(tour_from_rule(4, lambda a, b: (a, b) in r4))
    need(CAR[4][kR4][0] == Fraction(1, 2), "carousel R4 density 1/2 (BLPP / Coregliano)")
    words_g3 = car7[kG3][0] * 128
    words_reg = sum(car7[k][0] for k in regular if k in car7) * 128
    out("CAROUSEL support7=%d (=LT classes) words(G3)=%s words(regular)=%s d(C3)=1/4 d(R4)=1/2" % (
        len(car7), words_g3, words_reg))

    L = {}
    L["G3"] = car7[kG3][0]
    L["Reg7"] = sum((car7[k][0] for k in regular if k in car7), Fraction(0))

    def regular_only(o):
        return all(popcount(x) == 3 for x in o)
    for nm, k in (("P7", kP7), ("other7", other[0])):
        dist = iterated_blowup(TC[7][k][0], 7, regular_only)
        L[nm] = dist[k][0] if k in dist else Fraction(0)

    chain7 = t_decode(0, 7)  # higher label wins (transitive template "0")
    dE5 = blowup(chain7, (233, 1392, 9730, 77290, 9730, 1392, 233), 5, lambda s: UNI[s])
    L["E5"] = sum((dE5[k][0] for k in E5 if k in dE5), Fraction(0))
    dE7 = blowup(t_decode(64, 5), (14794, 7179, 56054, 7179, 14794), 7, lambda s: UNI[s],
                 keep=lambda o: equal_parity(o, 7))
    L["E7"] = sum((dE7[k][0] for k in E7 if k in dE7), Fraction(0))
    chain_fwd = [sum(1 << b for b in range(a + 1, 7)) for a in range(7)]  # earlier beats later
    dS = blowup(chain_fwd, (265, 1582, 11000, 74306, 11000, 1582, 265), 5, lambda s: UNI[s])
    L["sandwich"] = dS.get(key_of(sandwich), [Fraction(0)])[0]
    muT = recursive_split(5, Fraction(317488, 1000000), lambda s: UNI[s])
    L["twotop"] = muT[5].get(key_of(twotop), [Fraction(0)])[0]
    muD = recursive_split(5, Fraction(200258, 1000000), lambda s: CAR[s])
    L["cone"] = muD[5].get(key_of(cone), [Fraction(0)])[0]
    L["C3"] = UNI[3][key_of(C3o)][0]
    # Mantel: balanced complete bipartite graph; edge density of a 2-sample
    L["Mantel"] = Fraction(1, 2)
    # two_triples: independent fair pair-bits, triple present iff bit-sum odd
    cnt = 0
    for bits in itertools.product((0, 1), repeat=6):
        pb = dict(zip(itertools.combinations(range(4), 2), bits))
        ntr = sum(sum(pb[e] for e in itertools.combinations(tr, 2)) % 2 for tr in itertools.combinations(range(4), 3))
        cnt += int(ntr == 2)
    L["two_triples"] = Fraction(cnt, 64)

    # ------------------------------------------------- summary table
    out("")
    out("TABLE name | exact L | exact U | tight | L<=U | independent | report_match")
    all_ok = True
    for name, U, tight, mins, rd, nm, lab, dig in summary:
        ok = L[name] <= U
        c = claimed.get(name, {})
        match = (c.get("U") == str(U) and c.get("L") == str(L[name]) and c.get("tight") == str(tight)
                 and c.get("rank/dim") == rd and c.get("min_slack") == str(mins))
        all_ok = all_ok and ok and match
        out("ROW %s | %s | %s | %d | %s | %s | %s" % (name, L[name], U, tight, ok, "PASS" if ok else "FAIL",
                                                     "MATCH" if match else "MISMATCH"))
    need(all_ok, "summary")
    sharp = [nm for nm, U, *_ in summary if L[nm] == U]
    out("SHARP (L==U):", ",".join(sharp))

    # ------------------------------------------------- comparisons / decimals
    Ud = {nm: U for nm, U, *_ in summary}
    elo = sum((Fraction(1, math.factorial(j)) for j in range(21)), Fraction(0))
    ehi = elo + Fraction(2, math.factorial(21))

    def Cm(m, e):
        return Fraction(math.factorial(m), ipow(2 * m, m)) * (ipow(e, m) - fdiv(1, ipow(e, m)) - 2 * m)

    def Am(m, e):
        return math.factorial(m) * ipow(fdiv(e, 2 * m), m)
    C5lo, C5hi, C7lo, C7hi = Cm(5, elo), Cm(5, ehi), Cm(7, elo), Cm(7, ehi)
    need(dec_near(C5lo, 12) == dec_near(C5hi, 12) == "0.166087705387", "C5 decimal")
    need(dec_near(C7lo, 12) == dec_near(C7hi, 12) == "0.051762500207", "C7 decimal")
    need(Cm(5, elo) < Am(5, elo) and Cm(7, ehi) < Am(7, elo), "C_m < A_m")
    a = Fraction(14422495703074, 10000000000000)
    b = a + Fraction(1, 10000000000000)
    need(ipow(a, 3) < 3 < ipow(b, 3), "cube-root bracket")
    B5lo = Fraction(5, 16) * (8 - 9 * b + 3 * a * a)
    B5hi = Fraction(5, 16) * (8 - 9 * a + 3 * b * b)
    checks = [
        ("G3: 7/32 - U == 7/64", Fraction(7, 32) - Ud["G3"] == Fraction(7, 64)),
        ("E7: C7 - U > 0.02232008", C7lo - Ud["E7"] > Fraction(2232008, ipow(10, 8))),
        ("E5: C5 - U > 0.06817091", C5lo - Ud["E5"] > Fraction(6817091, ipow(10, 8))),
        ("sandwich: C5 - U > 0.07400412", C5lo - Ud["sandwich"] > Fraction(7400412, ipow(10, 8))),
        ("E5: 1.5668/16 - U == 41391077551/5040000000000000",
         Fraction(15668, 160000) - Ud["E5"] == Fraction(41391077551, 5040000000000000)),
        ("E5: 1.5668/16 - U > 0.00000821", Fraction(15668, 160000) - Ud["E5"] > Fraction(821, ipow(10, 8))),
        ("E5: 16U == 493500608922449/315000000000000 < 1.5668",
         16 * Ud["E5"] == Fraction(493500608922449, 315000000000000) and 16 * Ud["E5"] < Fraction(15668, 10000)),
        ("E5: L5 > 717435971/(16*458066416)", L["E5"] > Fraction(717435971, 16 * 458066416)),
        ("E7: L7 > 71/4096", L["E7"] > Fraction(71, 4096)),
        ("P7: 120/2801/7 == 120/19607", Fraction(120, 2801 * 7) == Fraction(120, 19607)),
        ("P7: 120/19607 - U == 4376007362773/14117040000000000000",
         Fraction(120, 19607) - Ud["P7"] == Fraction(4376007362773, 14117040000000000000)),
        ("P7: 120/19607 - U > 3.099e-7", Fraction(120, 19607) - Ud["P7"] > Fraction(3099, ipow(10, 10))),
        ("P7: U - L == 8854689259/4117680000000000000",
         Ud["P7"] - L["P7"] == Fraction(8854689259, 4117680000000000000)),
        ("P7: U - L < 2.151e-9", Ud["P7"] - L["P7"] < Fraction(2151, ipow(10, 12))),
        ("P7/other7: 64U < 1", 64 * Ud["P7"] < 1 and 64 * Ud["other7"] < 1),
        ("other7: 1/64 - U == 5039022572021/560000000000000",
         Fraction(1, 64) - Ud["other7"] == Fraction(5039022572021, 560000000000000)),
        ("twotop: 5B/2 - U > 0.26437451", B5lo - Ud["twotop"] > Fraction(26437451, ipow(10, 8))),
        ("cone: 5B/2 - U > 0.18796375", B5lo - Ud["cone"] > Fraction(18796375, ipow(10, 8))),
        ("B in BLPP interval (0.157500667,0.157500672)",
         Fraction(157500667, ipow(10, 9)) < fdiv(B5lo * 2, 5) and fdiv(B5hi * 2, 5) < Fraction(157500672, ipow(10, 9))),
        ("P7/other7 L == 5/817 == 7!/(7^7-7)",
         L["P7"] == L["other7"] == Fraction(5, 817) == Fraction(5040, ipow(7, 7) - 7)),
        ("L_D closed form 5x(1-x)^4/(2(1-x^5))", L["cone"] == fdiv(5 * Fraction(200258, ipow(10, 6)) * ipow(1 - Fraction(200258, ipow(10, 6)), 4),
                                                                   2 * (1 - ipow(Fraction(200258, ipow(10, 6)), 5)))),
    ]
    for label, ok in checks:
        out("CMP %-62s %s" % (label, "OK" if ok else "FAIL"))
        need(ok, label)
    out("CMP C5 in [%s, %s]  C7 in [%s, %s] (12 d.p.)" % (dec_near(C5lo, 12), dec_near(C5hi, 12),
                                                          dec_near(C7lo, 12), dec_near(C7hi, 12)))
    out("CMP 5B/2 in [%s, %s]" % (dec_near(B5lo, 12), dec_near(B5hi, 12)))
    report_up = {"G3": "0.109375000", "E7": "0.029442418", "P7": "0.006119954", "other7": "0.006626746",
                 "E5": "0.097916788", "sandwich": "0.092083583", "twotop": "0.129377151",
                 "cone": "0.205787918", "Reg7": "0.015625000", "C3": "0.250000000",
                 "Mantel": "0.500000000", "two_triples": "0.750000000"}
    for nm in NAMES:
        got = dec_up(Ud[nm], 9)
        out("DEC %-12s U_up9=%s report=%s %s" % (nm, got, report_up[nm], "OK" if got == report_up[nm] else "MISMATCH"))
        need(got == report_up[nm], "9-decimal upper for " + nm)
    report_L = {"E5": "0.097890255495", "E7": "0.017533813258", "sandwich": "0.092040160965",
                "twotop": "0.129377075156", "cone": "0.204865768114"}
    for nm, s in sorted(report_L.items()):
        got = dec_near(L[nm], 12)
        out("DEC L_%-10s %s report=%s %s" % (nm, got, s, "OK" if got == s else "MISMATCH"))
        need(got == s, "witness decimal " + nm)
    out("")
    out("INDEPENDENT RECHECK PASS 12/12 certificates")


if __name__ == "__main__":
    try:
        main()
    except AuditFailure as exc:
        out("INDEPENDENT RECHECK FAIL:", exc)
        sys.exit(1)
