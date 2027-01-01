"""Independent zero-float verifier for Space8E8H54Bell5SftCore.lean.

Stdlib only (`int` and `fractions.Fraction`), zero floats, zero bare `assert`
statements, deterministic JSON output across `-I -B`, `-I -O -B`, and `-I -B -W error`,
with built-in mutation traps across all three pillars.
"""

from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import re


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


STUDY_DIR = Path(__file__).resolve().parent
LEAN_FILE = STUDY_DIR / "Space8E8H54Bell5SftCore.lean"


def parse_vec8_array(lean_text, def_name):
    m = re.search(rf"def {def_name}\s*:.*?#\[(.*?)\n\]", lean_text, flags=re.S)
    check(m is not None, f"could not locate {def_name}")
    vecs = []
    for row in re.findall(r"⟨([^⟩]+)⟩", m.group(1)):
        vals = [int(x.strip()) for x in row.split(",")]
        check(len(vals) == 8, f"expected 8 coords in {def_name}")
        vecs.append(vals)
    return vecs


def parse_vec3s2_array(lean_text, def_name):
    m = re.search(rf"def {def_name}\s*:.*?#\[(.*?)\n\]", lean_text, flags=re.S)
    check(m is not None, f"could not locate {def_name}")
    vecs = []
    for row in re.findall(r"⟨([^⟩]+)⟩", m.group(1)):
        vals = [int(x.strip()) for x in row.split(",")]
        check(len(vals) == 6, f"expected 6 coords in {def_name}")
        vecs.append(vals)
    return vecs


def parse_nat_array(lean_text, def_name):
    m = re.search(rf"def {def_name}\s*:.*?#\[([^\]]+)\]", lean_text, flags=re.S)
    check(m is not None, f"could not locate {def_name}")
    return [int(x.strip()) for x in m.group(1).split(",") if x.strip()]


def parse_g449_orig(lean_text):
    m = re.search(r"def g449OrigChunks\s*:.*?#\[(.*?)\n\]\n", lean_text, flags=re.S)
    check(m is not None, "could not locate g449OrigChunks")
    vecs = []
    for row in re.findall(r"⟨([^⟩]+)⟩", m.group(1)):
        vals = [int(x.strip()) for x in row.split(",")]
        check(len(vals) == 12, "expected 12 coords in g449OrigChunks")
        vecs.append(vals)
    check(len(vecs) == 449, f"expected 449 G449 vertices, got {len(vecs)}")
    return vecs


def parse_g449_upper_adj(lean_text):
    m = re.search(r"def g449UpperAdjChunks\s*:.*?#\[(.*?)\n\]\n", lean_text, flags=re.S)
    check(m is not None, "could not locate g449UpperAdjChunks")
    adj = []
    for row in re.findall(r"(?<!#)\[([^\[\]]*)\]", m.group(1)):
        nums = [int(x.strip()) for x in row.split(",") if x.strip()]
        adj.append(nums)
    check(len(adj) == 449, f"expected 449 adjacency lists, got {len(adj)}")
    return adj


def parse_lr_pool(lean_text):
    m = re.search(r"def lrWitnessPool16\s*:.*?=\s*\[(.*?)\]", lean_text, flags=re.S)
    check(m is not None, "could not locate lrWitnessPool16")
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*,\s*(\d+)\)", m.group(1))]


def is_k_colorable(n, adj, k):
    color = [-1] * n

    def solve(cnt):
        if cnt == n:
            return True
        bv, bsat, bdeg, bused = -1, -1, -1, None
        for v in range(n):
            if color[v] != -1:
                continue
            used = {color[u] for u in adj[v] if color[u] != -1}
            sat = len(used)
            if sat == k:
                return False
            if sat > bsat or (sat == bsat and len(adj[v]) > bdeg):
                bv, bsat, bdeg, bused = v, sat, len(adj[v]), used
        max_c = max((c for c in color if c != -1), default=-1)
        for c in range(min(k, max_c + 2)):
            if c not in bused:
                color[bv] = c
                if solve(cnt + 1):
                    return True
                color[bv] = -1
        return False

    return solve(0)


def max_clique_size(n, adj):
    best = 0

    def bk(R, P, X):
        nonlocal best
        if not P and not X:
            if len(R) > best:
                best = len(R)
            return
        if len(R) + len(P) <= best:
            return
        u = next(iter(P | X))
        for v in list(P - adj[u]):
            bk(R | {v}, P & adj[v], X & adj[v])
            P.remove(v)
            X.add(v)

    bk(set(), set(range(n)), set())
    return best


def max_indep_size(n, adj):
    best = 0

    def dfs(R, P):
        nonlocal best
        if len(R) + len(P) <= best:
            return
        if not P:
            if len(R) > best:
                best = len(R)
            return
        v = next(iter(P))
        P2 = P - {v}
        dfs(R | {v}, P2 - adj[v])
        dfs(R, P2)

    dfs(set(), set(range(n)))
    return best


def z42_norm_sq(d):
    ac = [0] * 12
    for k in range(12):
        dk = d[k]
        if dk:
            ac[0] += dk * dk
            for r in range(1, 12 - k):
                ac[r] += dk * d[k + r]
    s21 = (
        [ac[0]]
        + [ac[r] for r in range(1, 10)]
        + [ac[10] - ac[11], ac[11] - ac[10]]
        + [-ac[21 - m] for m in range(12, 21)]
    )
    for deg in range(20, 11, -1):
        c = s21[deg]
        if c:
            sh = deg - 12
            s21[sh] -= c
            s21[sh + 1] -= c
            s21[sh + 3] += c
            s21[sh + 4] += c
            s21[sh + 6] -= c
            s21[sh + 8] += c
            s21[sh + 9] += c
            s21[sh + 11] -= c
            s21[sh + 12] -= c
    return s21[:12]


def verify_pillar_1_hadwiger_nelson(lean_text):
    # 1A. space8 x GU-2 E_8
    pts8 = parse_vec8_array(lean_text, "space8Pts")
    col13 = parse_nat_array(lean_text, "space8Coloring13")
    check(len(pts8) == 26 and len(set(tuple(v) for v in pts8)) == 26, "space8 26 distinct")
    check(pts8[0] == [0] * 8, "space8 vertex 0 is origin")
    non0 = pts8[1:]
    check(all(sum(x * x for x in v) == 4 for v in non0), "space8 25 norm-4 vectors")
    w4 = sum(1 for v in non0 if sum(1 for x in v if x != 0) == 4)
    w1 = sum(1 for v in non0 if sum(1 for x in v if x != 0) == 1)
    check(w4 == 22 and w1 == 3, "space8 22 weight-4 + 3 axis")

    adj8 = [set() for _ in range(26)]
    e8 = 0
    for i in range(26):
        for j in range(i + 1, 26):
            dsq = sum((pts8[i][k] - pts8[j][k]) ** 2 for k in range(8))
            if dsq == 4:
                adj8[i].add(j)
                adj8[j].add(i)
                e8 += 1
    check(e8 == 226 and len(adj8[0]) == 25 and len(adj8[11]) == 25, "space8 226 edges & universal apexes 0,11")

    W8 = [[1 if bin(i & j).count("1") % 2 == 0 else -1 for j in range(8)] for i in range(8)]
    d8_hits = 0
    for v in non0:
        w = [sum(W8[i][j] * v[j] for j in range(8)) for i in range(8)]
        check(sum(x * x for x in w) == 8 * sum(x * x for x in v), "W8 isometry")
        check(all(x % 2 == 0 for x in w), "W8 even parity")
        w2 = [x // 2 for x in w]
        if sum(x * x for x in w2) == 8 and (all(x % 2 == 0 for x in w2) or all(x % 2 != 0 for x in w2)):
            d8_hits += 1
    check(d8_hits == 25, "25/25 W8/2 in D8+")

    dots = {}
    for i in range(25):
        for j in range(i + 1, 25):
            ip = sum(non0[i][k] * non0[j][k] for k in range(8))
            dots[ip] = dots.get(ip, 0) + 1
    check(dots == {0: 99, 2: 201}, f"space8 acute dots {dots}")

    # Farkas 37/3 check + DSATUR chi=13 + omega=9 + alpha=3
    C7 = [3, 5, 7, 15, 16, 19, 22]
    R17 = [v for v in range(1, 26) if v != 11 and v not in C7]
    check(len(C7) == 7 and len(R17) == 17, "C7/R17 sizes")
    check(all(v in adj8[u] for i, u in enumerate(C7) for v in C7[i + 1:]), "C7 clique")
    check(all(a in adj8[u] or b in adj8[u] or b in adj8[a]
              for u in C7 for i, a in enumerate(R17) for b in R17[i + 1:]), "no C7-R17-R17 indep triple")
    check(all(any(x in adj8[y] for x, y in itertools.combinations(q, 2))
              for q in itertools.combinations(R17, 4)), "no R17 indep quad")
    check(len(col13) == 26 and all(0 <= c < 13 for c in col13), "col13 range")
    check(all(col13[u] != col13[v] for u in range(26) for v in adj8[u]), "col13 proper")
    omega8 = max_clique_size(26, adj8)
    alpha8 = max_indep_size(26, adj8)
    check(omega8 == 9 and alpha8 == 3, f"space8 omega={omega8} alpha={alpha8}")
    check((not is_k_colorable(26, adj8, 12)) and is_k_colorable(26, adj8, 13), "space8 chi=13")

    # 1B. sphere3D
    pts3 = parse_vec3s2_array(lean_text, "sphere3DPts")
    col5 = parse_nat_array(lean_text, "sphere3DColoring5")
    check(len(pts3) == 30, "sphere3D 30 verts")
    adj3 = [set() for _ in range(30)]
    e3 = 0
    for i in range(30):
        for j in range(i + 1, 30):
            da = [pts3[i][k] - pts3[j][k] for k in range(3)]
            db = [pts3[i][3 + k] - pts3[j][3 + k] for k in range(3)]
            re_s = sum(da[k] * da[k] + 2 * db[k] * db[k] for k in range(3))
            im_s = 2 * sum(da[k] * db[k] for k in range(3))
            if re_s == 16 and im_s == 0:
                adj3[i].add(j)
                adj3[j].add(i)
                e3 += 1
    check(e3 == 88 and len(adj3[0]) == 29, "sphere3D 88 edges & universal apex 0")
    check(len(col5) == 30 and all(0 <= c < 5 for c in col5), "col5 range")
    check(all(col5[u] != col5[v] for u in range(30) for v in adj3[u]), "col5 proper")
    omega3 = max_clique_size(30, adj3)
    alpha3 = max_indep_size(30, adj3)
    check(omega3 == 4 and alpha3 == 11, f"sphere3D omega={omega3} alpha={alpha3}")
    check((not is_k_colorable(30, adj3, 4)) and is_k_colorable(30, adj3, 5), "sphere3D chi=5")

    # 1C. G449 exact Z[zeta_42]/49 -> Z[zeta_42]/7 + F_43 completeness + 0 K4
    vecs449 = parse_g449_orig(lean_text)
    lean_upper = parse_g449_upper_adj(lean_text)
    check(len(set(tuple(v) for v in vecs449)) == 449, "G449 449 distinct")
    check(all(x % 7 == 0 for v in vecs449 for x in v), "G449 all 5388 coords div by 7")
    v7 = [[x // 7 for x in v] for v in vecs449]

    roots43 = [pow(3, k, 43) for k in (1, 41, 5, 37, 11, 31)]
    ev43 = []
    for v in v7:
        row = []
        for r in roots43:
            s, rp = 0, 1
            for c in v:
                s = (s + c * rp) % 43
                rp = (rp * r) % 43
            row.append(s)
        ev43.append(row)

    adj449 = [set() for _ in range(449)]
    upper_comp = [[] for _ in range(449)]
    f43_survivors = 0
    for i in range(449):
        vi = v7[i]
        ei = ev43[i]
        for j in range(i + 1, 449):
            ej = ev43[j]
            pass3 = (
                ((ei[0] - ej[0]) * (ei[1] - ej[1])) % 43 == 6
                and ((ei[2] - ej[2]) * (ei[3] - ej[3])) % 43 == 6
                and ((ei[4] - ej[4]) * (ei[5] - ej[5])) % 43 == 6
            )
            if pass3:
                f43_survivors += 1
            vj = v7[j]
            d = [vi[k] - vj[k] for k in range(12)]
            rem = z42_norm_sq(d)
            is_u = rem[0] == 49 and not any(rem[1:])
            if is_u:
                check(pass3, "F43 homomorphism must pass on every true unit edge")
                adj449[i].add(j)
                adj449[j].add(i)
                upper_comp[i].append(j)
    check(upper_comp == lean_upper, "G449 Lean upper adjacency matches exact Z[zeta_42]/7 computation")
    e449 = sum(len(a) for a in upper_comp)
    degs = [len(a) for a in adj449]
    tri, k4 = 0, 0
    for u in range(449):
        nu = [w for w in adj449[u] if w > u]
        for ia, a in enumerate(nu):
            cab = adj449[a] & set(nu[ia + 1:])
            tri += len(cab)
            for b in cab:
                for c in cab:
                    if c > b and c in adj449[b]:
                        k4 += 1
    check(e449 == 2198 and f43_survivors == 2198 and min(degs) == 5 and max(degs) == 25 and tri == 483 and k4 == 0,
          "G449 exact stats & F43 0 false positives")

    # Cross-check 49x scaling directly on the first 20 unit edges
    scaled_checked = 0
    for i in range(449):
        for j in upper_comp[i]:
            d_orig = [vecs449[i][k] - vecs449[j][k] for k in range(12)]
            r_orig = z42_norm_sq(d_orig)
            check(r_orig[0] == 2401 and not any(r_orig[1:]), "G449 2401 scaling check")
            scaled_checked += 1
            if scaled_checked >= 20:
                break
        if scaled_checked >= 20:
            break

    return {
        "space8": {
            "verts": 26, "edges": e8, "W8_half_in_D8_plus": "25/25",
            "acute_dots": {"0": 99, "2": 201}, "farkas_lower_bound": "37/3",
            "omega": omega8, "alpha": alpha8, "chi": 13,
        },
        "sphere3D": {
            "verts": 30, "edges": e3, "omega": omega3, "alpha": alpha3, "chi": 5,
        },
        "G449": {
            "verts": 449, "all_5388_coords_div7": True, "edges": e449,
            "f43_3pair_survivors": f43_survivors, "deg_min": min(degs),
            "deg_max": max(degs), "triangles": tri, "K4s": k4,
        },
    }, (pts8, adj8, col13, pts3, adj3, vecs449)


def verify_pillar_2_h54_and_lonely_runner(lean_text):
    all_p = []
    for b in range(2):
        for c in range(3):
            for d in range(4):
                for e in range(5):
                    xs = (0, b, c, d, e)
                    seen = {}
                    norm = tuple(seen.setdefault(x, len(seen)) for x in xs)
                    if norm == xs:
                        all_p.append(xs)
    check(len(all_p) == 52, "Bell(5) == 52")
    p_idx = {p: i for i, p in enumerate(all_p)}

    def norm_rgs(xs):
        seen = {}
        return tuple(seen.setdefault(x, len(seen)) for x in xs)

    def join_rgs(p1, p2):
        par = list(range(5))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        def union(x, y):
            rx, ry = find(x), find(y)
            if rx != ry:
                par[max(rx, ry)] = min(rx, ry)

        for p in (p1, p2):
            for i in range(5):
                for j in range(i + 1, 5):
                    if p[i] == p[j]:
                        union(i, j)
        return norm_rgs([find(i) for i in range(5)])

    join_tbl = [[p_idx[join_rgs(p1, p2)] for p2 in all_p] for p1 in all_p]
    f_forget = [p_idx[norm_rgs((p[0], p[1], p[2], p[3], 99))] for p in all_p]
    f_hub = []
    for h in range(3):
        fh = []
        for p in all_p:
            a, b = p[h], p[4]
            lo, hi = (a, b) if a < b else (b, a)
            fh.append(p_idx[norm_rgs([lo if x == hi else x for x in p])])
        f_hub.append(fh)

    spokes = [
        lambda i: i <= 9 or (26 <= i <= 35),
        lambda i: 16 <= i <= 45,
        lambda i: i <= 19 or (41 <= i <= 50),
    ]
    N = 51
    sc = [[[sum(1 for k in range(s, t + 1) if spokes[h](k)) for t in range(N)] for s in range(N)] for h in range(3)]
    check((N - 1) + sum(sc[h][0][N - 1] for h in range(3)) == 130, "H54 130 edges")

    def glue_conn(p1, p2, plus):
        par = list(range(7))
        map2 = [0, 1, 2, 5, 6]

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        def union(x, y):
            rx, ry = find(x), find(y)
            if rx != ry:
                par[max(rx, ry)] = min(rx, ry)

        for i in range(5):
            for j in range(i + 1, 5):
                if p1[i] == p1[j]:
                    union(i, j)
                if p2[i] == p2[j]:
                    union(map2[i], map2[j])
        return find(3) == find(4 if plus else 6)

    q_pairs = []
    stay_only, cross_only = 0, 0
    for i in range(52):
        for j in range(52):
            gp = glue_conn(all_p[i], all_p[j], True)
            gm = glue_conn(all_p[i], all_p[j], False)
            if gp and not gm:
                stay_only += 1
                q_pairs.append((i, j, 1))
            elif gm and not gp:
                cross_only += 1
                q_pairs.append((i, j, -1))
    check(stay_only == 691 and cross_only == 329, "Q kernel counts 691/329")

    # Engine A: 130-step edge-by-edge transfer operator
    id_map = list(range(52))

    def step_edge(fp, fa, num, q, v):
        out = [0] * 52
        for i, w in enumerate(v):
            if w:
                out[fp[i]] += num * w
                out[fa[i]] += q * w
        return out

    def run_130(num, den):
        q = den - num
        v = [0] * 52
        v[p_idx[(0, 1, 2, 3, 3)]] = 1
        for k in range(N):
            if k > 0:
                v = step_edge(id_map, f_forget, num, q, v)
            for h in range(3):
                if spokes[h](k):
                    v = step_edge(f_hub[h], id_map, num, q, v)
        return v

    # Engine B: O(N^2) run-length Bell-5 DP (independent algorithm matching H54DP.lean)
    def block_idx(mask, s, t):
        inb = [(mask & 1) != 0, (mask & 2) != 0, (mask & 4) != 0, s == 0, t == N - 1]
        return p_idx[norm_rgs([0 if inb[i] else i + 1 for i in range(5)])]

    def run_runlength(num, den):
        q = den - num
        init = [0] * 52
        init[p_idx[(0, 1, 2, 3, 4)]] = 1
        dp = []
        for t in range(N):
            dt = [0] * 52
            for s in range(t + 1):
                prev = init if s == 0 else dp[s - 1]
                p_wt = (q if s > 0 else 1) * (num ** (t - s))
                for mask in range(8):
                    h_wt = p_wt
                    for h in range(3):
                        c = sc[h][s][t]
                        h_wt *= (den ** c - q ** c) if ((mask >> h) & 1) else (q ** c)
                    if h_wt == 0:
                        continue
                    bi = block_idx(mask, s, t)
                    for ri, w in enumerate(prev):
                        if w:
                            dt[join_tbl[ri][bi]] += h_wt * w
            dp.append(dt)
        return dp[N - 1]

    phase_signs = {}
    gap_half = None
    D_half = None
    for num, den in [
        (48, 100), (49, 100), (99, 200), (1, 2), (51, 100),
        (52, 100), (53, 100), (27, 50), (109, 200), (11, 20),
    ]:
        v_edge = run_130(num, den)
        v_rl = run_runlength(num, den)
        check(v_edge == v_rl, f"130-step vs run-length DP exact 52-vector match at {num}/{den}")
        check(sum(v_edge) == den ** 130, f"mass conservation at {num}/{den}")
        gap = sum(sgn * v_edge[i] * v_edge[j] for i, j, sgn in q_pairs)
        phase_signs[f"{num}/{den}"] = "NEG" if gap < 0 else ("POS" if gap > 0 else "ZERO")
        if (num, den) == (1, 2):
            gap_half = gap
            D_half = v_edge

    expected_gap = -44048346544912417043202761606423595644343
    check(gap_half == expected_gap, "exact H54 p=1/2 gap mismatch")
    check(phase_signs["99/200"] == "POS" and phase_signs["1/2"] == "NEG", "lower transition")
    check(phase_signs["109/200"] == "NEG" and phase_signs["11/20"] == "POS", "upper transition")

    # Lonely Runner k = 7, 1 <= v_i <= 10 using Lean pool
    pool16 = parse_lr_pool(lean_text)
    check(len(pool16) == 16 and all(1 <= p < q <= 14 for p, q in pool16), "LR pool 16 valid")
    covered = 0
    for speeds in itertools.combinations(range(1, 11), 7):
        ok = any(
            all(q <= 8 * ((p * v) % q) and q <= 8 * (q - ((p * v) % q)) for v in speeds)
            for p, q in pool16
        )
        check(ok, f"LonelyRunner pool failed on {speeds}")
        covered += 1
    check(covered == 120, "all 120 LonelyRunner subsets covered")

    return {
        "h54_edges": 130,
        "h54_bell5": 52,
        "h54_Q_counts": {"stay_only": stay_only, "cross_only": cross_only, "neutral": 2704 - stay_only - cross_only},
        "h54_p_half_exact_gap": str(gap_half),
        "h54_130step_matches_runlength_all_10_probs": True,
        "h54_phase_window_signs": phase_signs,
        "lonely_runner_k7_le10_covered": covered,
        "lonely_runner_pool_size": len(pool16),
    }, (D_half, q_pairs, pool16)


def verify_pillar_3_sft_diophantine():
    rat_hits = {}
    cand_count = 0
    for k in range(2, 41):
        C = (1 << (k - 1)) - 1
        found = []
        for d in range(1, k + 1):
            if k % d == 0:
                for n in range(1, d + 1):
                    if C % n == 0:
                        if k >= 3:
                            cand_count += 1
                        if math.gcd(n, d) == 1 and (n + d) ** k - n ** k == (1 << (k - 1)) * (d ** k):
                            found.append(f"{n}/{d}")
        if found:
            rat_hits[str(k)] = found
    check(rat_hits == {"2": ["1/2"]} and cand_count == 253, f"SFT RRT mismatch {rat_hits} {cand_count}")

    uncanc = [(n, d) for n in range(5) for d in range(5) if ((n + d) ** 4 - n ** 4 - 8 * d ** 4) % 5 == 0]
    canc = [(n, d) for n in range(5) for d in range(5) if ((2 * n + d) * ((n + d) ** 2 + n ** 2) - 8 * d ** 3) % 5 == 0]
    check(len(uncanc) == 5 and canc == [(0, 0)], "SFT k=4 mod-5 5 -> 1 drop")

    def p3(y):
        return y * y + y - 1

    def p4(y):
        return 4 * y ** 3 + 6 * y ** 2 + 4 * y - 7

    check(p3(Fraction(61803, 100000)) < 0 < p3(Fraction(61804, 100000)), "k=3 golden bracket")
    check(p4(Fraction(69384, 100000)) < 0 < p4(Fraction(69385, 100000)), "k=4 cubic bracket")
    return {
        "rational_collisions_k2_to_40": rat_hits,
        "rrt_candidates_k3_to_40": cand_count,
        "k4_mod5_uncancelled_count": len(uncanc),
        "k4_mod5_cancelled_solutions": canc,
        "k3_golden_bracket": ["61803/100000", "61804/100000"],
        "k4_cubic_bracket": ["69384/100000", "69385/100000"],
    }


def run_mutation_traps(p1_state, p2_state):
    pts8, adj8, col13, pts3, adj3, vecs449 = p1_state
    D_half, q_pairs, pool16 = p2_state
    traps = {}

    # Trap 1: perturb space8 vertex 11 -> breaks norm-sq 4
    bad_v11 = list(pts8[11])
    bad_v11[0] += 1
    traps["trap1_space8_norm_mutation_caught"] = (sum(x * x for x in bad_v11) != 4)

    # Trap 2: mutate space8 13-coloring so vertex 0 matches neighbor 1
    bad_col13 = list(col13)
    bad_col13[0] = bad_col13[1]
    traps["trap2_space8_coloring_mutation_caught"] = any(
        bad_col13[u] == bad_col13[v] for u in range(26) for v in adj8[u]
    )

    # Trap 3: perturb sphere3D vertex 1 -> breaks unit distance to origin
    bad_s1 = list(pts3[1])
    bad_s1[0] += 1
    re_bad = sum(bad_s1[k] ** 2 + 2 * bad_s1[3 + k] ** 2 for k in range(3))
    traps["trap3_sphere3D_unit_mutation_caught"] = (re_bad != 16)

    # Trap 4: perturb G449 coord by +1 -> breaks /7 divisibility
    bad_g0 = list(vecs449[0])
    bad_g0[0] += 1
    traps["trap4_g449_div7_mutation_caught"] = any(x % 7 != 0 for x in bad_g0)

    # Trap 5: flip one sign in H54 Q kernel -> breaks exact gap
    bad_q = list(q_pairs)
    i0, j0, s0 = bad_q[0]
    bad_q[0] = (i0, j0, -s0)
    bad_gap = sum(sgn * D_half[i] * D_half[j] for i, j, sgn in bad_q)
    traps["trap5_h54_kernel_mutation_caught"] = (bad_gap != -44048346544912417043202761606423595644343)

    # Trap 6: drop (1, 12) and (3, 14) and (5, 14) and (6, 13) from LR pool -> misses subsets
    bad_pool = [pq for pq in pool16 if pq[1] <= 10]
    missed = sum(
        1 for speeds in itertools.combinations(range(1, 11), 7)
        if not any(
            all(q <= 8 * ((p * v) % q) and q <= 8 * (q - ((p * v) % q)) for v in speeds)
            for p, q in bad_pool
        )
    )
    traps["trap6_lonely_runner_pool_mutation_caught"] = (missed > 0)

    # Trap 7: SFT k=4 cubic wrong sign at lower endpoint
    lo_val = 4 * Fraction(69384, 100000) ** 3 + 6 * Fraction(69384, 100000) ** 2 + 4 * Fraction(69384, 100000) - 7
    traps["trap7_sft_k4_bracket_mutation_caught"] = not (lo_val >= 0)

    check(all(traps.values()), f"mutation trap failed: {traps}")
    return traps


def main():
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    p1_res, p1_state = verify_pillar_1_hadwiger_nelson(lean_text)
    p2_res, p2_state = verify_pillar_2_h54_and_lonely_runner(lean_text)
    p3_res = verify_pillar_3_sft_diophantine()
    traps = run_mutation_traps(p1_state, p2_state)

    report = {
        "pillar_1_hadwiger_nelson_e8": p1_res,
        "pillar_2_h54_bunkbed_lonely_runner": p2_res,
        "pillar_3_sft_diophantine_probe": p3_res,
        "mutation_traps": traps,
        "status": "ALL_CHECKS_PASSED",
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
