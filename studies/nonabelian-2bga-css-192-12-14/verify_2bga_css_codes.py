#!/usr/bin/env python3
"""Independent exact verifier for the non-Abelian 2BGA sub-200 CSS code census
(stdlib only, ZERO floats, NO bare asserts).

Run (R4 x3):  python3 -I -B verify_2bga_css_codes.py ;
              python3 -I -O -B verify_2bga_css_codes.py ;
              python3 -I -B -W error verify_2bga_css_codes.py
Every check is an explicit require() raising RuntimeError (unaffected by -O).
Prints one deterministic JSON document (no timings) to stdout.

CSS code checks
  1  SmallGroup(96,17) Cayley table rebuilt from GAP-numbered right-multiplication
      permutations (data copy in css_data/lit/), full group axioms, non-abelian.
  2  2BGA code a={0,1,15}, b={0,20,85}: H_X=(L(a)|R(b)), H_Z=(R(b)^T|L(a)^T) rebuilt here,
      equal to the engine's code file; CSS orthogonality; row weight 6, column weight 3;
      GF(2) ranks -> k=12; Tanner connectivity; 4-cycle count.
  3  exact distance 14: explicit weight-14 X and Z logicals (in kernel, outside the
      stabilizer row space by rank test) + exhaustive independent cluster enumeration
      (scripts/pydist.py, branching rule differs from the C engine) proving no logical
      of weight <= 13 on either side.
  4  calibrations: Gross BB [[144,12,12]] and [[192,16,12]] over SmallGroup(96,12).
  5  Top-20 shortlist: exact distances.

Self-contained: reads only files inside this folder."""
import sys, os, json, hashlib
from fractions import Fraction


HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "scripts"))
import pydist  # noqa: E402

FAILS = []


def require(cond, msg):
    if not cond:
        raise RuntimeError("REQUIRE FAILED: " + msg)


def sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


# ------------------------------------------------------------------ GF(2) helpers
def rows_to_ints(rows):
    out = []
    for r in rows:
        v = 0
        for q in r:
            v ^= 1 << q
        out.append(v)
    return out


def gf2_rank(vecs):
    piv = {}
    for v in vecs:
        for p, row in piv.items():
            if (v >> p) & 1:
                v ^= row
        if v:
            p = (v & -v).bit_length() - 1
            for pp in list(piv):
                if (piv[pp] >> p) & 1:
                    piv[pp] ^= v
            piv[p] = v
    return len(piv)


def read_code(path):
    with open(path) as f:
        t = f.read().split()
    n, mx, mz = int(t[0]), int(t[1]), int(t[2])
    p = 3
    rows = []
    for _ in range(mx + mz):
        w = int(t[p])
        rows.append([int(x) for x in t[p + 1:p + 1 + w]])
        p += 1 + w
    return n, rows[:mx], rows[mx:]


def css_basic(n, HX, HZ):
    X = rows_to_ints(HX)
    Z = rows_to_ints(HZ)
    for x in X:
        for z in Z:
            require((x & z).bit_count() % 2 == 0, "CSS orthogonality")
    rx, rz = gf2_rank(X), gf2_rank(Z)
    roww = sorted(set(len(set(r)) for r in HX + HZ))
    colX = [0] * n
    colZ = [0] * n
    for r in HX:
        for q in r:
            colX[q] += 1
    for r in HZ:
        for q in r:
            colZ[q] += 1
    # Tanner connectivity (X checks)
    par = list(range(n))

    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a
    for r in HX:
        for q in r[1:]:
            ra, rb = f(r[0]), f(q)
            if ra != rb:
                par[rb] = ra
    comps = len(set(f(i) for i in range(n)))
    # 4-cycles: pairs of checks (same type) sharing >= 2 qubits
    def fc(R):
        cnt = 0
        for i in range(len(R)):
            for j in range(i + 1, len(R)):
                s = (R[i] & R[j]).bit_count()
                cnt += s * (s - 1) // 2
        return cnt
    return {"n": n, "rank_HX": rx, "rank_HZ": rz, "k": n - rx - rz, "row_weights": roww,
            "col_weights_X": sorted(set(colX)), "col_weights_Z": sorted(set(colZ)),
            "tanner_components_X": comps, "four_cycles_X": fc(X), "four_cycles_Z": fc(Z)}


def check_logical(n, Hker, Hstab, vec):
    v = 0
    for q in vec:
        v ^= 1 << q
    for r in rows_to_ints(Hker):
        require((r & v).bit_count() % 2 == 0, "logical not in kernel")
    S = rows_to_ints(Hstab)
    require(gf2_rank(S + [v]) == gf2_rank(S) + 1, "witness is a stabilizer")
    return len(set(vec))


def lower_bound(n, Hker, Hstab, L, pool):
    """exhaustive: no logical of weight <= L. returns total nodes."""
    chunks = [list(range(i, n, 32)) for i in range(32)]
    res = pool.map(pydist.css_lower_bound_job, [(n, Hker, Hstab, c, L) for c in chunks])
    found = sum(len(fl) for fl, _ in res)
    require(found == 0, f"logical of weight <= {L} exists")
    return sum(nd for _, nd in res)


def first_logical(n, Hker, Hstab, L):
    E = pydist.Engine(n, Hker, Hstab)
    for r in range(n):
        f, _ = E.search(r, L, first_only=True)
        if f:
            return f[0].bit_count()
    return None


def exact_distance(n, HX, HZ, d, pool, wX=None, wZ=None):
    """prove d_X = d_Z = d: lower bound L=d-1 on both sides + weight-d witnesses."""
    out = {}
    out["dX_lb_nodes"] = lower_bound(n, HZ, HX, d - 1, pool)
    out["dZ_lb_nodes"] = lower_bound(n, HX, HZ, d - 1, pool)
    if wX is not None:
        require(check_logical(n, HZ, HX, wX) == d, "X witness weight")
        require(check_logical(n, HX, HZ, wZ) == d, "Z witness weight")
        out["witnesses"] = "engine witnesses re-verified"
    else:
        require(first_logical(n, HZ, HX, d) == d, "no X logical of weight d found")
        require(first_logical(n, HX, HZ, d) == d, "no Z logical of weight d found")
        out["witnesses"] = "found by pydist"
    out["d"] = d
    return out


# ------------------------------------------------------------------ groups
def table_from_right_perms(gens, m):
    word = {0: []}
    fr = [0]
    while fr:
        nf = []
        for j in fr:
            for t, g in enumerate(gens):
                x = g[j]
                if x not in word:
                    word[x] = word[j] + [t]
                    nf.append(x)
        fr = nf
    require(len(word) == m, "generators generate")
    T = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            x = i
            for t in word[j]:
                x = gens[t][x]
            T[i][j] = x
    require(all(T[0][j] == j and T[j][0] == j for j in range(m)), "identity")
    for i in range(m):
        require(sorted(T[i]) == list(range(m)), "latin rows")
        require(sorted(T[j][i] for j in range(m)) == list(range(m)), "latin cols")
    for a in range(m):
        Ta = T[a]
        for b in range(m):
            Tab = T[Ta[b]]
            Tb = T[b]
            for c in range(m):
                require(Tab[c] == Ta[Tb[c]], "associativity")
    for g in gens:
        s = g[0]
        require(all(T[j][s] == g[j] for j in range(m)), "generator perms reproduced")
    require(any(T[x][y] != T[y][x] for x in range(m) for y in range(m)), "non-abelian")
    return T


def bga_rows(T, a, b):
    m = len(T)
    inv = [T[g].index(0) for g in range(m)]
    HX, HZ = [], []
    for g in range(m):
        HX.append(sorted([T[inv[s]][g] for s in a]) + sorted([m + T[g][inv[s]] for s in b]))
        HZ.append(sorted([T[g][s] for s in b]) + sorted([m + T[s][g] for s in a]))
    return HX, HZ


def same_rows(R1, R2):
    return sorted(tuple(sorted(r)) for r in R1) == sorted(tuple(sorted(r)) for r in R2)


def bb_rows(l, m, A, B):
    n2 = l * m

    def idx(i, j):
        return (i % l) * m + (j % m)

    def shift(t, i, j):
        v, p = t
        return idx(i + p, j) if v == "x" else (idx(i, j + p) if v == "y" else idx(i, j))
    MA = [[0] * n2 for _ in range(n2)]
    MB = [[0] * n2 for _ in range(n2)]
    for i in range(l):
        for j in range(m):
            c = idx(i, j)
            for t in A:
                MA[shift(t, i, j)][c] ^= 1
            for t in B:
                MB[shift(t, i, j)][c] ^= 1
    HX = [[c for c in range(n2) if MA[r][c]] + [n2 + c for c in range(n2) if MB[r][c]] for r in range(n2)]
    HZ = [[c for c in range(n2) if MB[c][r]] + [n2 + c for c in range(n2) if MA[c][r]] for r in range(n2)]
    return 2 * n2, HX, HZ


def track_A(pool):
    res = {}
    with open(os.path.join(HERE, "css_data/lit/groups_96_12_17.jsonl")) as f:
        gl = [json.loads(l) for l in f]
    G = {tuple(r["gap_id"]): r for r in gl}
    # ---- headline code
    T17 = table_from_right_perms(G[(96, 17)]["generators"], 96)
    a, b = [0, 1, 15], [0, 20, 85]
    HX, HZ = bga_rows(T17, a, b)
    n, fHX, fHZ = read_code(os.path.join(HERE, "css_data/lit/sg96_17_k12.code"))
    require(n == 192 and same_rows(HX, fHX) and same_rows(HZ, fHZ), "engine code file == rebuilt code")
    basic = css_basic(192, HX, HZ)
    require(basic["k"] == 12, "k=12")
    require(basic["row_weights"] == [6] and basic["col_weights_X"] == [3] and basic["col_weights_Z"] == [3], "(3,6)-regular")
    with open(os.path.join(HERE, "css_data/lit/sg96_17_k12.qdist.json")) as f:
        eng = json.load(f)
    require(eng["dX"] == 14 and eng["dZ"] == 14 and eng["k"] == 12 and eng["orthogonal"] is True, "engine record")
    dist = exact_distance(192, HX, HZ, 14, pool, eng["logical_X"], eng["logical_Z"])
    kd2n = Fraction(12 * 14 * 14, 192)
    require(kd2n > 12, "beats Gross k d^2/n = 12")
    res["SmallGroup(96,17)_[[192,12,14]]"] = {
        "group": "SmallGroup(96,17) = C3 : (Q8 : C4) (GAP numbering; data copy sha256 "
                 + sha(os.path.join(HERE, "css_data/lit/groups_96_12_17.jsonl")) + ")",
        "a": a, "b": b, **basic, **dist, "kd2_over_n": f"{kd2n.numerator}/{kd2n.denominator}",
        "logical_X": sorted(eng["logical_X"]), "logical_Z": sorted(eng["logical_Z"])}
    # ---- calibration 1: Gross code (own BB construction)
    X = lambda p: ("x", p)
    Y = lambda p: ("y", p)
    n, HX, HZ = bb_rows(12, 6, [X(3), Y(1), Y(2)], [Y(3), X(1), X(2)])
    basic = css_basic(n, HX, HZ)
    require(basic["k"] == 12, "Gross k")
    dist = exact_distance(n, HX, HZ, 12, pool)
    res["Gross_BB_[[144,12,12]]"] = {**basic, **dist}
    # ---- calibration 2: SmallGroup(96,12) [[192,16,12]]
    T12 = table_from_right_perms(G[(96, 12)]["generators"], 96)
    a2, b2 = [0, 7, 29], [0, 36, 94]
    HX, HZ = bga_rows(T12, a2, b2)
    n, fHX, fHZ = read_code(os.path.join(HERE, "css_data/lit/sg96_12_k16.code"))
    require(same_rows(HX, fHX) and same_rows(HZ, fHZ), "sg96_12 code file")
    basic = css_basic(192, HX, HZ)
    require(basic["k"] == 16, "k=16")
    with open(os.path.join(HERE, "css_data/lit/sg96_12_k16.qdist.json")) as f:
        eng = json.load(f)
    dist = exact_distance(192, HX, HZ, 12, pool, eng["logical_X"], eng["logical_Z"])
    res["SmallGroup(96,12)_[[192,16,12]]"] = {"a": a2, "b": b2, **basic, **dist}
    # ---- Top-20 shortlist
    with open(os.path.join(HERE, "css_data/shortlist/index.json")) as f:
        idx = json.load(f)
    sl = []
    for e in idx:
        n, HX, HZ = read_code(os.path.join(HERE, "css_data", e["file"]))
        basic = css_basic(n, HX, HZ)
        require(basic["k"] == e["k_recorded"], "shortlist k matches recorded value")
        with open(os.path.join(HERE, "css_data", e["file"].replace(".code", ".qdist.json"))) as f:
            eng = json.load(f)
        d = min(eng["dX"], eng["dZ"])
        dist = exact_distance(n, HX, HZ, d, pool) if eng["dX"] == eng["dZ"] else None
        require(dist is not None, "shortlist dX==dZ")
        sl.append({"rank": e["rank"], "group": e["group"], "n": n, "k": basic["k"], "d": d,
                   "w": max(basic["row_weights"]), "components": basic["tanner_components_X"],
                   "kd2_over_n": f"{Fraction(basic['k'] * d * d, n)}"})
    res["top20_shortlist_exact"] = sl
    return res


def main():
    from multiprocessing import Pool
    doc = {"verifier": "verify_2bga_css_codes.py", "floats_used": False}
    with Pool(8) as pool:
        doc["cssCodes"] = track_A(pool)
    doc["status"] = "ALL CHECKS PASSED"
    print(json.dumps(doc, sort_keys=True, indent=1))


if __name__ == "__main__":
    main()
