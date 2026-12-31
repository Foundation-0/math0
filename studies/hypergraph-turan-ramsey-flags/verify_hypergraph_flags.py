#!/usr/bin/env python3
"""Standalone exact-rational checker for plain Razborov flag-algebra certificates.

Scope: r-uniform hypergraphs (r = 2: graphs / 2-edge-coloured complete graphs,
r = 3: 3-graphs) with a finite family of forbidden (not necessarily induced)
subgraphs.  Everything is recomputed from first principles:

  * all admissible models on n vertices are enumerated up to isomorphism by
    one-vertex augmentation and an exact canonical form (colour refinement
    followed by minimisation over all refinement-respecting placements);
    completeness is cross-checked by the orbit-stabiliser identity
    sum n!/|Aut| == sum (n-1)!/|Aut'| * #admissible links;
  * flags are enumerated from the type, canonicalised with the type labels
    fixed, and the certificate's flag lists are matched against them;
  * the products p(F_i, F_j; G) are counted over (root embedding, disjoint
    extension pair) with exact integers;
  * every Gram block is tested for positive semidefiniteness by an exact
    rational LDL^T factorisation (zero pivots force zero rows);
  * every model slack, the claimed bound, the claimed minimum slack and the
    number of tight models are checked exactly;
  * the opposite-side construction (weighted, possibly iterated, pattern
    blow-up) is checked to be H-free by an exhaustive recursive embedding
    search and its limit objective density is recomputed exactly.

Only int and fractions.Fraction arithmetic is used.  No floats, no division
operator, no assert statements, stdlib imports only.  Usage:

    python3 -I -B verify_hypergraph_flags.py [certificate.json ...]

Without arguments all certificates/*.json next to this file are checked.
The JSON report on stdout is deterministic.  Exit status 0 iff all pass.
"""

import hashlib
import io
import itertools
import json
import os
import re
import sys
import tokenize
from fractions import Fraction
from math import comb, factorial, gcd

SCHEMA = "hypergraph-flag-cert/1"
MAX_N = 7
ENUM_CAP = 6000000
ALLOWED_IMPORTS = {"hashlib", "io", "itertools", "json", "os", "re", "sys",
                   "tokenize", "fractions", "math"}


class CertError(Exception):
    """Raised for any certificate or engine inconsistency."""


def need(cond, msg):
    if not cond:
        raise CertError(msg)


# ---------------------------------------------------------------------------
# Self audit of this source file: no floats, no '/', no assert, stdlib only.
# ---------------------------------------------------------------------------

def self_audit():
    path = os.path.abspath(__file__)
    with open(path, "rb") as fh:
        src = fh.read().decode("utf-8")
    toks = list(tokenize.generate_tokens(io.StringIO(src).readline))
    bad = []
    for tok in toks:
        if tok.type == tokenize.NUMBER:
            low = tok.string.lower()
            if any(c in low for c in ".ej") or low.startswith("0x"):
                bad.append("float-like literal %r line %d" % (tok.string, tok.start[0]))
        elif tok.type == tokenize.OP and tok.string in ("/", "/=", "**", "**="):
            bad.append("forbidden operator %r line %d" % (tok.string, tok.start[0]))
        elif tok.type == tokenize.NAME:
            if tok.string in ("assert", "float", "complex", "eval", "exec", "__import__"):
                bad.append("forbidden name %r line %d" % (tok.string, tok.start[0]))
    for ln, line in enumerate(src.splitlines(), 1):
        mt = re.match(r"^\s*(?:import|from)\s+([A-Za-z_][A-Za-z0-9_.]*)", line)
        if mt and mt.group(1) not in ALLOWED_IMPORTS:
            bad.append("non-allowlisted import %r line %d" % (mt.group(1), ln))
        if re.match(r"^\s*import\s+.*,", line):
            bad.append("multi-module import line %d" % ln)
    need(not bad, "self-audit failed: " + "; ".join(bad))
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# Strict JSON and canonical rationals
# ---------------------------------------------------------------------------

RAT_RE = re.compile(r"^-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?$")


def _no_dupes(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, "duplicate JSON key %r" % (k,))
        out[k] = v
    return out


def _no_float(s):
    raise CertError("float literal in JSON: %s" % s)


def _no_const(s):
    raise CertError("non-finite constant in JSON: %s" % s)


def load_json_strict(raw):
    need(isinstance(raw, bytes), "raw JSON must be bytes")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        raise CertError("certificate is not valid UTF-8")
    need(not text.startswith("\ufeff"), "BOM not allowed")
    try:
        return json.loads(text, object_pairs_hook=_no_dupes,
                          parse_float=_no_float, parse_constant=_no_const)
    except CertError:
        raise
    except (ValueError, RecursionError) as exc:
        raise CertError("malformed JSON: %s" % exc)


def rat(s, what):
    need(isinstance(s, str), "%s must be a rational string" % what)
    need(RAT_RE.fullmatch(s) is not None, "%s is not a canonical rational: %r" % (what, s))
    cap = sys.get_int_max_str_digits()
    need(not cap or all(len(p.lstrip("-")) <= cap for p in s.split("/")),
         "%s exceeds the integer digit limit" % what)
    if "/" in s:
        a, b = s.split("/")
        v = Fraction(int(a), int(b))
        need(v.denominator == int(b) and v.denominator > 1,
             "%s is not in lowest terms: %r" % (what, s))
    else:
        v = Fraction(int(s))
    need(s != "-0", "%s: negative zero" % what)
    return v


def rat_str(v):
    v = Fraction(v)
    if v.denominator == 1:
        return str(v.numerator)
    return "%d/%d" % (v.numerator, v.denominator)


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def keys_exact(obj, required, what, optional=()):
    need(isinstance(obj, dict), "%s must be an object" % what)
    ks = set(obj)
    missing = set(required) - ks
    extra = ks - set(required) - set(optional)
    need(not missing, "%s missing keys %s" % (what, sorted(missing)))
    need(not extra, "%s has unknown keys %s" % (what, sorted(extra)))


# ---------------------------------------------------------------------------
# Combinatorial engine
# ---------------------------------------------------------------------------

class Space:
    """r-subsets of range(n) in colex order; graphs are bitmasks over them."""

    def __init__(self, r, n):
        self.r = r
        self.n = n
        self.subsets = sorted(itertools.combinations(range(n), r),
                              key=lambda s: tuple(reversed(s)))
        self.index = {s: i for i, s in enumerate(self.subsets)}
        self.E = len(self.subsets)
        self._img = {}

    def img(self, pos):
        """Index table of the relabelling v -> pos[v]."""
        key = tuple(pos)
        t = self._img.get(key)
        if t is None:
            t = tuple(self.index[tuple(sorted(pos[v] for v in s))] for s in self.subsets)
            self._img[key] = t
        return t

    def bits(self, mask):
        return [i for i in range(self.E) if (mask >> i) & 1]

    def apply_bits(self, bitlist, pos):
        t = self.img(pos)
        out = 0
        for i in bitlist:
            out |= 1 << t[i]
        return out

    def edges(self, mask):
        return [self.subsets[i] for i in self.bits(mask)]

    def mask_of(self, edges):
        out = 0
        for e in edges:
            out |= 1 << self.index[tuple(sorted(e))]
        return out


_SPACES = {}


def space(r, n):
    key = (r, n)
    if key not in _SPACES:
        _SPACES[key] = Space(r, n)
    return _SPACES[key]


def refine(sp, mask):
    """Iso-invariant vertex colouring by iterated refinement."""
    n = sp.n
    inc = [[] for _ in range(n)]
    for e in sp.edges(mask):
        for v in e:
            inc[v].append(e)
    col = [0] * n
    ncls = 1
    while True:
        sig = []
        for v in range(n):
            ms = sorted(tuple(sorted(col[u] for u in e if u != v)) for e in inc[v])
            sig.append((col[v], tuple(ms)))
        ranks = sorted(set(sig))
        rk = {s: i for i, s in enumerate(ranks)}
        col = [rk[s] for s in sig]
        if len(ranks) == ncls:
            return col
        ncls = len(ranks)


def placements(cells):
    """All position maps sending cell c (in order) onto consecutive slots."""
    n = sum(len(c) for c in cells)
    offs = []
    o = 0
    for c in cells:
        offs.append(o)
        o += len(c)
    for choice in itertools.product(*[itertools.permutations(c) for c in cells]):
        pos = [0] * n
        for c_idx, perm in enumerate(choice):
            base = offs[c_idx]
            for t, v in enumerate(perm):
                pos[v] = base + t
        yield pos


def canon(sp, mask):
    """(canonical mask, |Aut|) of an unlabelled r-graph on sp.n vertices."""
    col = refine(sp, mask)
    cells = [[v for v in range(sp.n) if col[v] == c] for c in range(max(col) + 1)] if sp.n else []
    bl = sp.bits(mask)
    best = None
    cnt = 0
    for pos in placements(cells):
        m = sp.apply_bits(bl, pos)
        if best is None or m < best:
            best = m
            cnt = 1
        elif m == best:
            cnt += 1
    if best is None:
        best, cnt = 0, 1
    return best, cnt


def canon_fixed(sp, mask, k):
    """Canonical form of a flag: vertices 0..k-1 fixed, others permuted."""
    bl = sp.bits(mask)
    best = None
    for perm in itertools.permutations(range(k, sp.n)):
        pos = list(range(k)) + list(perm)
        m = sp.apply_bits(bl, pos)
        if best is None or m < best:
            best = m
    return best


def restrict(sp_big, edgeset, verts, sp_small):
    """Mask (in sp_small) of the sub-hypergraph induced on the ordered list verts."""
    out = 0
    for i, s in enumerate(sp_small.subsets):
        if tuple(sorted(verts[a] for a in s)) in edgeset:
            out |= 1 << i
    return out


class Theory:
    """r-graphs avoiding a finite family of (non-induced) subgraphs."""

    def __init__(self, r, forbidden):
        self.r = r
        self.forbidden = forbidden          # list of (v, tuple of edges)
        self._copies = {}
        self._models = {}

    def copies(self, n):
        if n not in self._copies:
            sp = space(self.r, n)
            cs = set()
            for v, edges in self.forbidden:
                if v > n:
                    continue
                for inj in itertools.permutations(range(n), v):
                    cs.add(sp.mask_of([tuple(inj[x] for x in e) for e in edges]))
            self._copies[n] = sorted(cs)
        return self._copies[n]

    def admissible(self, n, mask):
        for c in self.copies(n):
            if mask & c == c:
                return False
        return True

    def models(self, n):
        """dict canonical mask -> |Aut| of all admissible n-vertex r-graphs."""
        if n in self._models:
            return self._models[n]
        need(0 <= n <= MAX_N, "n out of range")
        if n < self.r:
            res = {0: 1 if n <= 1 else factorial(n)}
            self._models[n] = res
            return res
        prev = self.models(n - 1)
        sp = space(self.r, n)
        sp_prev = space(self.r, n - 1)
        shift = sp_prev.E
        nlink = sp.E - shift
        need(len(prev) * (1 << nlink) <= ENUM_CAP,
             "model enumeration too large (%d candidates)" % (len(prev) * (1 << nlink)))
        res = {}
        labelled_from_prev = 0
        for pm, paut in sorted(prev.items()):
            good = 0
            for link in range(1 << nlink):
                m = pm | (link << shift)
                if not self.admissible(n, m):
                    continue
                good += 1
                cm, aut = canon(sp, m)
                if cm in res:
                    need(res[cm] == aut, "automorphism count mismatch")
                else:
                    res[cm] = aut
            labelled_from_prev += (factorial(n - 1) // paut) * good
        labelled = sum(factorial(n) // a for a in res.values())
        need(all(factorial(n) % a == 0 for a in res.values()), "|Aut| does not divide n!")
        need(labelled == labelled_from_prev,
             "orbit-stabiliser completeness check failed at n=%d" % n)
        self._models[n] = res
        return res


def flag_table(theory, k, tau, m):
    """Map raw labelled extension mask -> canonical flag mask (or None)."""
    sp = space(theory.r, m)
    base = space(theory.r, k).E
    free = sp.E - base
    table = {}
    for x in range(1 << free):
        f = tau | (x << base)
        if theory.admissible(m, f):
            table[f] = canon_fixed(sp, f, k)
        else:
            table[f] = None
    return table


class BlockCounter:
    """Counts flag pairs; memoises root orderings and relabelled extensions."""

    def __init__(self, theory, k, tau, m, raw2idx):
        self.r = theory.r
        self.k, self.tau, self.m = k, tau, m
        self.raw2idx = raw2idx
        self.sp_k = space(self.r, k)
        self.sp_m = space(self.r, m)
        self.sigmas = list(itertools.permutations(range(k)))
        self._match = {}
        self._ext = {}

    def matches(self, raw):
        """Orderings sigma of a sorted k-set with induced labelled graph == tau."""
        got = self._match.get(raw)
        if got is None:
            got = []
            bl = self.sp_k.bits(raw)
            for si, sg in enumerate(self.sigmas):
                pos = [0] * self.k
                for a in range(self.k):
                    pos[sg[a]] = a
                if self.sp_k.apply_bits(bl, pos) == self.tau:
                    got.append(si)
            self._match[raw] = got
        return got

    def ext_index(self, raw1, si):
        key = (raw1, si)
        if key in self._ext:
            return self._ext[key]
        sg = self.sigmas[si]
        pos = list(range(self.m))
        for a in range(self.k):
            pos[sg[a]] = a
        raw2 = self.sp_m.apply_bits(self.sp_m.bits(raw1), pos)
        got = self.raw2idx.get(raw2)
        self._ext[key] = got
        return got

    def count(self, n, gmask):
        """Integer counts cnt[(i,j)] over (root tuple, disjoint ordered pair A, B)."""
        k, m = self.k, self.m
        sp_n = space(self.r, n)
        edgeset = set(sp_n.edges(gmask))
        cnt = {}
        verts = range(n)
        for S in itertools.combinations(verts, k):
            sis = self.matches(restrict(sp_n, edgeset, S, self.sp_k))
            if not sis:
                continue
            rest = [v for v in verts if v not in S]
            exts = [(a, restrict(sp_n, edgeset, S + a, self.sp_m))
                    for a in itertools.combinations(rest, m - k)]
            for si in sis:
                idxs = [(set(a), self.ext_index(raw1, si)) for a, raw1 in exts]
                for sa, ia in idxs:
                    if ia is None:
                        continue
                    for sb, ib in idxs:
                        if ib is None or (sa & sb):
                            continue
                        key = (ia, ib)
                        cnt[key] = cnt.get(key, 0) + 1
        return cnt


def type_products(theory, n, gmask, k, tau, m, raw2idx):
    return BlockCounter(theory, k, tau, m, raw2idx).count(n, gmask)


def product_normaliser(n, k, m):
    return (factorial(n) // factorial(n - k)) * comb(n - k, m - k) * comb(n - m, m - k)


def induced_counts(theory, n, gmask, h, targets):
    """Number of h-subsets of the model inducing each target canonical mask."""
    sp_n = space(theory.r, n)
    sp_h = space(theory.r, h)
    edgeset = set(sp_n.edges(gmask))
    memo = {}
    out = {t: 0 for t in targets}
    for s in itertools.combinations(range(n), h):
        raw = restrict(sp_n, edgeset, s, sp_h)
        c = memo.get(raw)
        if c is None:
            c = canon(sp_h, raw)[0]
            memo[raw] = c
        if c in out:
            out[c] += 1
    return out


# ---------------------------------------------------------------------------
# Exact linear algebra
# ---------------------------------------------------------------------------

def ldl_psd(mat):
    """Exact LDL^T of a symmetric rational matrix.

    Returns (is_psd, rank, pivots).  Symmetric elimination without pivoting:
    the matrix is PSD iff every pivot is >= 0 and every zero pivot has an
    identically zero remaining row."""
    s = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    pivots = []
    rank = 0
    for p in range(s):
        d = a[p][p]
        if d < 0:
            return False, rank, pivots
        if d == 0:
            for j in range(p + 1, s):
                if a[p][j] != 0:
                    return False, rank, pivots
            pivots.append(d)
            continue
        rank += 1
        pivots.append(d)
        row = a[p]
        for i in range(p + 1, s):
            if row[i] == 0:
                continue
            l = row[i] * Fraction(d.denominator, d.numerator)
            ai = a[i]
            for j in range(i, s):
                if row[j] != 0:
                    ai[j] -= l * row[j]
                    if j != i:
                        a[j][i] = ai[j]
    return True, rank, pivots


_PSD_CACHE = {}


def cached_psd(mat):
    """ldl_psd memoised on the full matrix content (a pure function)."""
    key = tuple(tuple(row) for row in mat)
    if key not in _PSD_CACHE:
        ok, rank, _ = ldl_psd(mat)
        _PSD_CACHE[key] = (ok, rank)
    return _PSD_CACHE[key]


# ---------------------------------------------------------------------------
# Certificate parsing helpers
# ---------------------------------------------------------------------------

def parse_graph(obj, r, what):
    keys_exact(obj, ("vertices", "edges"), what)
    v = obj["vertices"]
    need(is_int(v) and 0 <= v <= MAX_N, "%s: bad vertex count" % what)
    edges = obj["edges"]
    need(isinstance(edges, list), "%s: edges must be a list" % what)
    seen = set()
    out = []
    for e in edges:
        need(isinstance(e, list) and len(e) == r and all(is_int(x) for x in e),
             "%s: malformed edge" % what)
        need(all(0 <= x < v for x in e), "%s: edge vertex out of range" % what)
        need(list(e) == sorted(set(e)), "%s: edge must be strictly increasing" % what)
        t = tuple(e)
        need(t not in seen, "%s: repeated edge" % what)
        seen.add(t)
        out.append(t)
    need(out == sorted(out, key=lambda s: tuple(reversed(s))),
         "%s: edges must be listed in colex order" % what)
    return v, tuple(out)


def parse_uint(x, what, lo=0):
    need(is_int(x) and x >= lo, "%s must be an integer >= %d" % (what, lo))
    return x


# ---------------------------------------------------------------------------
# Constructions: weighted (optionally iterated) pattern blow-ups
# ---------------------------------------------------------------------------

def pattern_embeds(r, nparts, allowed, recursive, hv, hedges):
    """Does the r-graph (hv, hedges) embed (not necessarily induced) in the
    blow-up of the pattern, where recursive parts carry a copy of the whole
    construction (iterated blow-up of infinite depth)?

    A copy with at least two vertices has a top level at which it is not
    contained in a single recursive part; hence it embeds iff there is a map
    phi: V -> parts, not constant onto a recursive part, such that every edge
    either has all vertices in one recursive part (deferred) or its image
    multiset is an allowed pattern edge, and every fibre over a recursive
    part embeds (fibres are strictly smaller, so the recursion terminates)."""
    memo = {}

    def emb(vs, es):
        if not es:
            return True
        key = (vs, es)
        if key in memo:
            return memo[key]
        memo[key] = False
        nv = len(vs)
        loc = {v: i for i, v in enumerate(vs)}
        by_last = [[] for _ in range(nv)]
        for e in es:
            by_last[max(loc[x] for x in e)].append(e)
        phi = {}
        found = False

        def ok_edge(e):
            img = tuple(sorted(phi[x] for x in e))
            if img[0] == img[-1] and img[0] in recursive:
                return True
            return img in allowed

        def leaf():
            parts_used = set(phi.values())
            if len(parts_used) == 1 and next(iter(parts_used)) in recursive:
                return False
            for p in sorted(parts_used & recursive):
                fv = tuple(v for v in vs if phi[v] == p)
                fe = tuple(e for e in es if all(phi[x] == p for x in e))
                if fe and not emb(fv, fe):
                    return False
            return True

        def rec(i):
            if i == nv:
                return leaf()
            v = vs[i]
            for p in range(nparts):
                phi[v] = p
                if all(ok_edge(e) for e in by_last[i]):
                    if rec(i + 1):
                        return True
            del phi[v]
            return False

        found = rec(0)
        memo[key] = found
        return found

    vs = tuple(range(hv))
    es = tuple(sorted(tuple(sorted(e)) for e in hedges))
    return emb(vs, es)


def multinomial_orderings(ms):
    out = factorial(len(ms))
    for p in set(ms):
        out //= factorial(ms.count(p))
    return out


def construction_density(r, nparts, weights, allowed, recursive, objective, canon_targets):
    """Exact limit objective density of the weighted pattern blow-up."""
    if recursive:
        need(len(objective) == 1, "iterated constructions require the edge-density objective")
        (h, tmask, w), = objective
        need(h == r and tmask == 1 and w == 1,
             "iterated constructions require the edge-density objective")
        num = Fraction(0)
        for ms in allowed:
            if ms[0] == ms[-1] and ms[0] in recursive:
                continue
            term = Fraction(multinomial_orderings(list(ms)))
            for p in ms:
                term *= weights[p]
            num += term
        den = 1 - sum((weights[p] * weights[p] * (weights[p] if r == 3 else 1)) for p in recursive)
        need(den > 0, "degenerate iterated construction")
        return num * Fraction(den.denominator, den.numerator)
    if r == 2 and all(tm in (0, (1 << space(2, h).E) - 1) for h, tm, _ in objective):
        return clique_objective_density(nparts, weights, allowed, objective)
    total = Fraction(0)
    for h, tmask, w in objective:
        sp_h = space(r, h)
        work = 1
        for _ in range(h):
            work *= nparts
        need(work <= 2000000, "generic construction density limited to small patterns")
        acc = Fraction(0)
        memo = {}
        for phi in itertools.product(range(nparts), repeat=h):
            wt = Fraction(1)
            for p in phi:
                wt *= weights[p]
            if wt == 0:
                continue
            raw = 0
            for i, s in enumerate(sp_h.subsets):
                if tuple(sorted(phi[a] for a in s)) in allowed:
                    raw |= 1 << i
            c = memo.get(raw)
            if c is None:
                c = canon(sp_h, raw)[0]
                memo[raw] = c
            if c == tmask:
                acc += wt
        total += w * acc
    return total


def clique_objective_density(nparts, weights, allowed, objective):
    """Exact blow-up densities of complete / empty graphs (graphs only).

    For K_h: sum over phi in parts^h of prod w * prod_{i<j} B[phi_i][phi_j],
    where B[p][q] = [{p,q} allowed] (the diagonal encodes clique parts).
    For the empty graph the complementary relation 1 - B is used, diagonal
    included.  Counted by bitset recursion with integer weights."""
    den = 1
    for w in weights:
        den = den * w.denominator // gcd(den, w.denominator)
    ints = [w.numerator * (den // w.denominator) for w in weights]
    uniform = len(set(ints)) == 1
    full = (1 << nparts) - 1
    nb = [0] * nparts
    for p in range(nparts):
        for q in range(nparts):
            if (min(p, q), max(p, q)) in allowed:
                nb[p] |= 1 << q
    total = Fraction(0)
    for h, tmask, w in objective:
        rel = nb if tmask != 0 else [full ^ x for x in nb]

        def cnt(t, cand):
            if t == h - 1:
                if uniform:
                    return ints[0] * cand.bit_count()
                acc = 0
                c = cand
                while c:
                    low = c & -c
                    acc += ints[low.bit_length() - 1]
                    c ^= low
                return acc
            acc = 0
            c = cand
            while c:
                low = c & -c
                p = low.bit_length() - 1
                c ^= low
                sub = cand & rel[p]
                if sub:
                    acc += ints[p] * cnt(t + 1, sub)
            return acc

        dh = 1
        for _ in range(h):
            dh *= den
        total += w * Fraction(cnt(0, full), dh)
    return total


_CONS_CACHE = {}


def check_construction(obj, theory, objective):
    """Memoised on (construction JSON, forbidden family, objective)."""
    key = (json.dumps(obj, sort_keys=True), theory.r, repr(theory.forbidden), repr(objective))
    if key not in _CONS_CACHE:
        try:
            _CONS_CACHE[key] = ("ok", _check_construction(obj, theory, objective))
        except CertError as exc:
            _CONS_CACHE[key] = ("err", str(exc))
    tag, val = _CONS_CACHE[key]
    need(tag == "ok", val)
    return val


def _check_construction(obj, theory, objective):
    keys_exact(obj, ("kind", "parts", "weights", "pattern_edges", "recursive_parts",
                     "claimed_density", "description"), "construction")
    need(obj["kind"] == "weighted-pattern-blowup", "construction kind")
    need(isinstance(obj["description"], str), "construction description")
    r = theory.r
    nparts = parse_uint(obj["parts"], "construction parts", 1)
    need(nparts <= 512, "too many parts")
    ws = obj["weights"]
    need(isinstance(ws, list) and len(ws) == nparts, "construction weights length")
    weights = [rat(w, "construction weight") for w in ws]
    need(all(w >= 0 for w in weights), "negative construction weight")
    need(sum(weights) == 1, "construction weights must sum to 1")
    allowed = set()
    pe = obj["pattern_edges"]
    need(isinstance(pe, list), "pattern_edges must be a list")
    prev = None
    for e in pe:
        need(isinstance(e, list) and len(e) == r and all(is_int(x) and 0 <= x < nparts for x in e),
             "malformed pattern edge")
        t = tuple(e)
        need(list(t) == sorted(t), "pattern edge must be a sorted multiset")
        need(prev is None or t > prev, "pattern edges must be strictly increasing")
        prev = t
        allowed.add(t)
    rp = obj["recursive_parts"]
    need(isinstance(rp, list) and all(is_int(x) and 0 <= x < nparts for x in rp)
         and rp == sorted(set(rp)), "recursive_parts must be a sorted list of parts")
    recursive = set(rp)
    for p in recursive:
        need(tuple([p] * r) not in allowed, "recursive part cannot also be a clique part")
    for v, edges in theory.forbidden:
        need(not pattern_embeds(r, nparts, allowed, recursive, v, edges),
             "construction contains a forbidden configuration")
    dens = construction_density(r, nparts, weights, allowed, recursive, objective, None)
    claimed = rat(obj["claimed_density"], "construction claimed_density")
    need(dens == claimed, "construction density mismatch: computed %s" % rat_str(dens))
    return dens


# ---------------------------------------------------------------------------
# Certificate verification
# ---------------------------------------------------------------------------

_THEORIES = {}


def get_theory(r, forbidden):
    """Theories are cached by the canonical forms of the forbidden graphs."""
    key_parts = []
    for v, edges in forbidden:
        sp = space(r, v)
        key_parts.append((v, canon(sp, sp.mask_of(edges))[0]))
    key = (r, tuple(sorted(set(key_parts))))
    if key not in _THEORIES:
        _THEORIES[key] = Theory(r, list(forbidden))
    return _THEORIES[key]


_PRODUCT_CACHE = {}


def model_products(theory, n, models, k, tau, m, raw2idx, flags_key):
    key = (id(theory), n, k, tau, m, flags_key)
    if key not in _PRODUCT_CACHE:
        bc = BlockCounter(theory, k, tau, m, raw2idx)
        _PRODUCT_CACHE[key] = [bc.count(n, g) for g in models]
    return _PRODUCT_CACHE[key]


def build_problem(cert):
    """Parse everything except the Gram data; returns a dict used by both the
    checker and the (separate, numerical) generator."""
    keys_exact(cert, ("schema", "id", "title", "uniformity", "forbidden", "n", "sense",
                      "objective", "bound", "blocks", "claims", "construction", "novelty",
                      "notes"), "certificate")
    need(cert["schema"] == SCHEMA, "schema tag")
    need(isinstance(cert["id"], str) and re.fullmatch(r"[A-Za-z0-9_]+", cert["id"]), "id")
    need(isinstance(cert["title"], str), "title")
    need(isinstance(cert["notes"], str), "notes")
    need(cert["novelty"] in ("N0", "N1", "N2_provisional"), "novelty tag")
    r = cert["uniformity"]
    need(r in (2, 3) and is_int(r), "uniformity must be 2 or 3")
    fb = cert["forbidden"]
    need(isinstance(fb, list), "forbidden must be a list")
    forbidden = []
    for i, g in enumerate(fb):
        v, edges = parse_graph(g, r, "forbidden[%d]" % i)
        need(len(edges) > 0, "forbidden graph must have an edge")
        forbidden.append((v, edges))
    theory = get_theory(r, forbidden)
    n = cert["n"]
    need(is_int(n) and r <= n <= MAX_N, "n out of range")
    need(cert["sense"] in ("max", "min"), "sense")
    obj = cert["objective"]
    need(isinstance(obj, list) and obj, "objective must be a non-empty list")
    objective = []
    seen = set()
    for i, term in enumerate(obj):
        keys_exact(term, ("graph", "weight"), "objective[%d]" % i)
        h, edges = parse_graph(term["graph"], r, "objective[%d].graph" % i)
        need(r <= h <= n, "objective graph order must lie in [r, n]")
        sp = space(r, h)
        cm = canon(sp, sp.mask_of(edges))[0]
        need(theory.admissible(h, cm), "objective graph is not admissible")
        need((h, cm) not in seen, "repeated objective graph")
        seen.add((h, cm))
        w = rat(term["weight"], "objective weight")
        need(w != 0, "zero objective weight")
        objective.append((h, cm, w))
    models_d = theory.models(n)
    models = sorted(models_d)
    objv = []
    for g in models:
        val = Fraction(0)
        by_h = {}
        for h, cm, w in objective:
            by_h.setdefault(h, []).append((cm, w))
        for h, lst in sorted(by_h.items()):
            cnts = induced_counts(theory, n, g, h, [cm for cm, _ in lst])
            for cm, w in lst:
                val += w * Fraction(cnts[cm], comb(n, h))
        objv.append(val)
    blocks = cert["blocks"]
    need(isinstance(blocks, list), "blocks must be a list")
    parsed_blocks = []
    for bi, blk in enumerate(blocks):
        what = "blocks[%d]" % bi
        keys_exact(blk, ("type", "flag_vertices", "flags", "Q"), what)
        k, tedges = parse_graph(blk["type"], r, what + ".type")
        m = blk["flag_vertices"]
        need(is_int(m) and k < m and 2 * m - k <= n, what + ": need k < m and 2m-k <= n")
        sp_k = space(r, k)
        tau = sp_k.mask_of(tedges)
        need(theory.admissible(k, tau), what + ": inadmissible type")
        table = flag_table(theory, k, tau, m)
        valid = set(v for v in table.values() if v is not None)
        sp_m = space(r, m)
        fl = blk["flags"]
        need(isinstance(fl, list) and fl, what + ": flags must be a non-empty list")
        canon_list = []
        for fi, fg in enumerate(fl):
            fv, fe = parse_graph({"vertices": m, "edges": fg}, r, what + ".flags[%d]" % fi)
            fm = sp_m.mask_of(fe)
            need(fm in table, what + ": flag %d does not extend the type" % fi)
            cf = table[fm]
            need(cf is not None, what + ": flag %d is inadmissible" % fi)
            need(cf == fm, what + ": flag %d is not in canonical form" % fi)
            canon_list.append(cf)
        need(len(set(canon_list)) == len(canon_list), what + ": repeated flag")
        idx = {c: i for i, c in enumerate(canon_list)}
        raw2idx = {}
        for raw, c in table.items():
            if c is not None and c in idx:
                raw2idx[raw] = idx[c]
        prods = model_products(theory, n, models, k, tau, m, raw2idx, tuple(canon_list))
        parsed_blocks.append({"k": k, "tau": tau, "m": m, "size": len(canon_list),
                              "products": prods, "N": product_normaliser(n, k, m),
                              "all_flags": len(valid)})
    return {"theory": theory, "r": r, "n": n, "models": models, "aut": models_d,
            "objective": objective, "objv": objv, "blocks": parsed_blocks,
            "sense": cert["sense"]}


def parse_gram(blk, size, what):
    q = blk["Q"]
    keys_exact(q, ("denominator", "upper"), what + ".Q")
    den = parse_uint(q["denominator"], what + ".Q.denominator", 1)
    up = q["upper"]
    need(isinstance(up, list) and len(up) == size, what + ".Q.upper must have one row per flag")
    mat = [[0] * size for _ in range(size)]
    for i, row in enumerate(up):
        need(isinstance(row, list) and len(row) == size - i, what + ".Q.upper row length")
        for t, x in enumerate(row):
            need(is_int(x), what + ".Q entries must be integers")
            mat[i][i + t] = x
            mat[i + t][i] = x
    return den, mat


def gcd_all(den, mat):
    g = den
    for row in mat:
        for x in row:
            g = gcd(g, x)
    return g


def compute_cert(cert):
    """Recompute every quantity of a certificate; raises on any unsound part."""
    prob = build_problem(cert)
    bound = rat(cert["bound"], "bound")
    blocks = cert["blocks"]
    grams = []
    ranks = []
    for bi, (blk, pb) in enumerate(zip(blocks, prob["blocks"])):
        den, mat = parse_gram(blk, pb["size"], "blocks[%d]" % bi)
        need(gcd_all(den, mat) == 1, "blocks[%d].Q is not in lowest terms" % bi)
        ok, rank = cached_psd(mat)
        need(ok, "blocks[%d].Q is not positive semidefinite" % bi)
        ranks.append("%d/%d" % (rank, pb["size"]))
        grams.append((den, mat))
    slacks = []
    for gi in range(len(prob["models"])):
        sos = Fraction(0)
        for (den, mat), pb in zip(grams, prob["blocks"]):
            acc = 0
            for (i, j), c in pb["products"][gi].items():
                acc += mat[i][j] * c
            if acc:
                sos += Fraction(acc, den * pb["N"])
        if prob["sense"] == "max":
            s = bound - prob["objv"][gi] - sos
        else:
            s = prob["objv"][gi] - sos - bound
        slacks.append(s)
    neg = [i for i, s in enumerate(slacks) if s < 0]
    need(not neg, "negative slack at %d model(s); worst %s" %
         (len(neg), rat_str(min(slacks))))
    labelled = sum(factorial(prob["n"]) // a for a in prob["aut"].values())
    h = hashlib.sha256()
    for g, s in zip(prob["models"], slacks):
        h.update(("%d:%s;" % (g, rat_str(s))).encode("ascii"))
    cons = check_construction(cert["construction"], prob["theory"], prob["objective"])
    if prob["sense"] == "max":
        need(cons <= bound, "construction exceeds the claimed upper bound (contradiction)")
        gap = bound - cons
    else:
        need(cons >= bound, "construction is below the claimed lower bound (contradiction)")
        gap = cons - bound
    return {
        "prob": prob, "bound": bound, "slacks": slacks, "ranks": ranks,
        "labelled": labelled, "digest": h.hexdigest(), "construction": cons,
        "gap": gap, "min_slack": min(slacks), "tight": sum(1 for x in slacks if x == 0),
    }


# Published IDs bind claims and attribution to a reviewed statement.
# The proof matrices, flags, model statistics and slack digests remain unpinned.
# To update a statement, review these fields and hash the canonical JSON below.
STATEMENT_FIELDS = ('id', 'title', 'notes', 'novelty', 'uniformity', 'n', 'sense', 'objective', 'forbidden', 'construction', 'bound')
PUBLISHED = {
    "G01_mantel_n4": "828ef10dfcc90bbe95ea7e38b5e64fc9f3e27e1d8bbdafdfa552ac5984659318",
    "G02_turan_K4_n5": "d8f948d393c889ae0f89b9452e8fbc0f435c9ccffdeae7abce54f55bfee9a947",
    "G03_goodman_n3": "6fff906eec106e1fffe4a4b47c1c9d758fd9ac5ccfda2c0cd09cad438e104be6",
    "G04_C5_in_triangle_free_n5": "c80e1e063a0b0741ccc85a94130d78f2dcc4fb1c6d8164b7eb026d32fc86dfa4",
    "G05_ramsey_K4_n6": "de8088df9f342bf772ee4e497dbf2d20a4f4fe97ba8ca6de2463d11660fad663",
    "G06_ramsey_K4_n7": "012846c106be74e9092589444c68c3cf389278ab709d12eb9fa356fce969917c",
    "H01_F5_n6": "ba27075d5653fe9d51f7ea45500f5fbb2f3fac7701ac171b06bf6a724c08743e",
    "H02_K4_n5": "533957df4bbdaef312d5bba1588293a0fd868835713e88c40a527ec51da4e899",
    "H03_K4_n6": "31c5d324cf6b54b216eaaa7ddb4e3cf1234a9bf21f60571cfb53ddba4c576060",
    "H04_K4minus_n5": "1e6f7c86a662125a9ca561e0724e01659529e49cb4ecb4b96f05d3879f2c20df",
    "H05_K4minus_n6": "ee32612f0e81dc2ca46d66b10c34eab7e086daafe57a4236ee8e86f58aafd431",
    "H06_C5tight_n6": "b507d63e7b5e2cb690a830562c1fb2058d5da551106aee41de80d4849d0b3838",
    "H07_C5minus_n6": "ad63c0b0da7736e3f21d154b36edf6f9afa683ad009b60ea819d8f1ee513ca4b",
    "H08_K4minus_F32_n6": "103b164d13f62b73b10266ddf63a06955429292dac2e90549cbb59488891ab93",
    "I01_induced_K4minus_n6": "a5c00b5b6e56b03222c0111cc046e8fbcf8ab6894a003d02a6c5d52040dba17b",
    "I02_induced_K4minus_in_K4free_n6": "40ff316eadad19d10a76b355995406345d7bed459fbd6445909eb60f8dcf51b3"
}


def check_statement(cert, prob):
    for text in (cert["title"], cert["notes"], cert["construction"]["description"]):
        need(not any(55296 <= ord(ch) <= 57343 for ch in text), "unpaired surrogate")
    expected = PUBLISHED.get(cert["id"])
    if expected is not None:
        doc = {key: cert[key] for key in STATEMENT_FIELDS}
        data = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("ascii")
        need(hashlib.sha256(data).hexdigest() == expected, "published statement mismatch")
        need(all(b["size"] == b["all_flags"] for b in prob["blocks"]), "incomplete flag list")


def verify_cert(cert):
    res = compute_cert(cert)
    prob = res["prob"]
    check_statement(cert, prob)
    claims = cert["claims"]
    keys_exact(claims, ("models", "labelled_models", "tight_models", "min_slack",
                        "psd_ranks", "slack_digest"), "claims")
    need(is_int(claims["models"]) and claims["models"] == len(prob["models"]),
         "claimed model count %r != %d" % (claims["models"], len(prob["models"])))
    need(is_int(claims["labelled_models"]) and claims["labelled_models"] == res["labelled"],
         "claimed labelled model count mismatch")
    need(is_int(claims["tight_models"]) and claims["tight_models"] == res["tight"],
         "claimed tight model count %r != %d" % (claims["tight_models"], res["tight"]))
    need(rat(claims["min_slack"], "claims.min_slack") == res["min_slack"],
         "claimed min slack mismatch (computed %s)" % rat_str(res["min_slack"]))
    need(claims["psd_ranks"] == res["ranks"],
         "claimed PSD ranks mismatch (computed %s)" % res["ranks"])
    need(claims["slack_digest"] == res["digest"], "slack digest mismatch")
    bound, cons, gap = res["bound"], res["construction"], res["gap"]
    sense = prob["sense"]
    return {
        "id": cert["id"], "published_statement": cert["id"] in PUBLISHED, "status": "PASS", "sense": sense, "n": prob["n"],
        "uniformity": prob["r"], "bound": rat_str(bound),
        "construction": rat_str(cons), "gap": rat_str(gap), "sharp": gap == 0,
        "models": len(prob["models"]), "labelled_models": res["labelled"],
        "tight_models": res["tight"], "min_slack": rat_str(res["min_slack"]),
        "psd_ranks": res["ranks"], "blocks": len(cert["blocks"]), "novelty": cert["novelty"],
        "bound_decimal": decimal_round(bound, sense == "max"),
        "construction_decimal": decimal_round(cons, sense != "max"),
        "gap_decimal_upper": decimal_round(gap, True),
    }


def decimal_round(v, up, digits=9):
    """String of v rounded to `digits` decimals, toward +inf if up else -inf."""
    scale = 1
    for _ in range(digits):
        scale *= 10
    x = v * scale
    q = x.numerator // x.denominator
    if up and q * x.denominator != x.numerator:
        q += 1
    sign = "-" if q < 0 else ""
    q = abs(q)
    s = str(q).rjust(digits + 1, "0")
    return "%s%s.%s" % (sign, s[:-digits], s[-digits:])


# ---------------------------------------------------------------------------
# Engine self tests (known isomorphism-class counts)
# ---------------------------------------------------------------------------

def engine_selftest():
    out = {}
    g = Theory(2, [])
    out["graphs"] = [len(g.models(n)) for n in range(1, 7)]
    need(out["graphs"] == [1, 2, 4, 11, 34, 156], "graph class counts wrong")
    h = Theory(3, [])
    out["3graphs"] = [len(h.models(n)) for n in range(1, 6)]
    need(out["3graphs"] == [1, 1, 2, 5, 34], "3-graph class counts wrong")
    # brute-force labelled count cross-check for 3-graphs on 5 vertices
    lab = sum(factorial(5) // a for a in h.models(5).values())
    need(lab == 1 << 10, "labelled 3-graph count on 5 vertices wrong")
    tf = Theory(2, [(3, ((0, 1), (0, 2), (1, 2)))])
    out["triangle_free"] = [len(tf.models(n)) for n in range(1, 7)]
    need(out["triangle_free"] == [1, 2, 3, 7, 14, 38], "triangle-free counts wrong")
    # exact LDL sanity: PSD, singular PSD, indefinite
    need(ldl_psd([[2, 1], [1, 2]])[0], "LDL PSD test")
    need(ldl_psd([[1, 1], [1, 1]])[:2] == (True, 1), "LDL singular test")
    need(not ldl_psd([[1, 2], [2, 1]])[0], "LDL indefinite test")
    need(not ldl_psd([[0, 1], [1, 5]])[0], "LDL zero-pivot test")
    return out


def main(argv):
    audit = self_audit()
    report = {"verifier": "verify_hypergraph_flags.py", "schema": SCHEMA,
              "verifier_sha256": audit, "python_floats_used": False}
    report["engine_selftest"] = engine_selftest()
    here = os.path.dirname(os.path.abspath(__file__))
    paths = argv[1:]
    suite = not paths
    if suite:
        cdir = os.path.join(here, "certificates")
        paths = [os.path.join(cdir, f) for f in sorted(os.listdir(cdir)) if f.endswith(".json")]
    results = []
    ok = True
    if suite:
        expected = {name + ".json" for name in PUBLISHED}
        if {os.path.basename(p) for p in paths} != expected:
            report["error"] = "published certificate inventory mismatch"
            ok = False
    for p in paths:
        entry = {"file": os.path.basename(p)}
        try:
            with open(p, "rb") as fh:
                raw = fh.read()
            entry["sha256"] = hashlib.sha256(raw).hexdigest()
            cert = load_json_strict(raw)
            data = verify_cert(cert)
            need(not suite or entry["file"] == data["id"] + ".json", "ID and filename differ")
            entry.update(data)
        except (CertError, ValueError, RecursionError, OSError) as exc:
            ok = False
            entry["status"] = "FAIL"
            entry["error"] = str(exc)
        results.append(entry)
    report["certificates"] = results
    report["all_pass"] = ok
    report["count"] = len(results)
    sys.stdout.write(json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
