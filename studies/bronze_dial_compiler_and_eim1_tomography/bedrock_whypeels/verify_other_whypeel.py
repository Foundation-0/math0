#!/usr/bin/env python3
"""Verify draw order, scene sharing, text dial rendering and other EIM-1 artifact results.

See --help for the local input directories.
"""
import argparse
import collections
import itertools
import json
import math
import os
import re
import struct
import sys
import zlib
from fractions import Fraction as F

def artifact_paths():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--artifacts-dir", help="Directory with bronze_dial_full.json and images/")
    parser.add_argument("--messages-dir", help="Directory with the message and page extracts")
    parser.add_argument("--daughter-dir", help="Directory with the Daughter page files")
    args = parser.parse_args()
    root = args.artifacts_dir or os.path.join(os.path.dirname(os.path.dirname(__file__)), "artifacts")
    messages = args.messages_dir or os.path.join(root, "messages")
    daughter = args.daughter_dir or os.path.join(root, "daughter")
    required = (
        (root, ("bronze_dial_full.json", "images/01_source-static-552.png")),
        (messages, ("eim1_timed_messages_extract.json",)),
        (daughter, ("meta.json", "script_0.js", "html_structure.html", "style_0.css", "bilingual.css")),
    )
    missing = [os.path.join(folder, name) for folder, names in required
               for name in names if not os.path.isfile(os.path.join(folder, name))]
    if missing:
        if args.artifacts_dir or args.messages_dir or args.daughter_dir:
            parser.error("missing artifact files: " + ", ".join(missing))
        print("SKIP: raw artifacts are absent. See --help and the study README for the input directories.")
        raise SystemExit(0)
    return root, messages, daughter, os.path.join(root, "images")


RESULTS = []


def check(cid, ok, detail):
    ok = bool(ok)
    RESULTS.append((cid, ok, detail))
    status = "PASS" if ok else "FAIL"
    print(f"[{status}] {cid}: {detail}")


def read_text(*parts):
    with open(os.path.join(*parts), "r", encoding="utf-8") as fh:
        return fh.read()


def read_bytes(*parts):
    with open(os.path.join(*parts), "rb") as fh:
        return fh.read()


def decode_png_rgb(raw_bytes):
    """Pure-Python 8-bit PNG decoder (RGB/RGBA, filter types 0..4, CRC checked)."""
    import numpy as np

    if raw_bytes[:8] != b"\x89PNG\r\n\x1a\n":
        raise ValueError("Invalid PNG signature")
    pos, idat = 8, bytearray()
    width = height = color_type = 0
    while pos < len(raw_bytes):
        length = struct.unpack(">I", raw_bytes[pos : pos + 4])[0]
        ctype = raw_bytes[pos + 4 : pos + 8]
        chunk = raw_bytes[pos + 8 : pos + 8 + length]
        crc_got = struct.unpack(">I", raw_bytes[pos + 8 + length : pos + 12 + length])[0]
        if (zlib.crc32(ctype + chunk) & 0xFFFFFFFF) != crc_got:
            raise ValueError(f"CRC mismatch in {ctype!r}")
        if ctype == b"IHDR":
            width, height, bit_depth, color_type, comp, filt, interlace = struct.unpack(
                ">IIBBBBB", chunk
            )
            if bit_depth != 8 or comp != 0 or filt != 0 or interlace != 0:
                raise ValueError("Unsupported PNG header parameters")
        elif ctype == b"IDAT":
            idat.extend(chunk)
        elif ctype == b"IEND":
            pos += 12 + length
            break
        pos += 12 + length
    raw = zlib.decompress(bytes(idat))
    bpp = {2: 3, 6: 4}[color_type]
    stride = width * bpp
    arr = np.frombuffer(raw, dtype=np.uint8).reshape(height, stride + 1)
    out = np.zeros((height, stride), dtype=np.uint8)
    prev = np.zeros(stride, dtype=np.uint8)
    for y in range(height):
        ftype = int(arr[y, 0])
        line = arr[y, 1:]
        if ftype == 0:
            cur = line.copy()
        elif ftype == 1:
            cur = (
                np.cumsum(line.reshape(-1, bpp), axis=0, dtype=np.uint64)
                .astype(np.uint8)
                .reshape(-1)
            )
        elif ftype == 2:
            cur = (line.astype(np.uint16) + prev.astype(np.uint16)).astype(np.uint8)
        else:
            ll = line.tolist()
            up = prev.tolist()
            row = [0] * stride
            for i in range(stride):
                a = row[i - bpp] if i >= bpp else 0
                b = up[i]
                c = up[i - bpp] if i >= bpp else 0
                if ftype == 3:
                    pred = (a + b) >> 1
                else:
                    pa, pb, pc = abs(b - c), abs(a - c), abs(a + b - 2 * c)
                    pred = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                row[i] = (ll[i] + pred) & 0xFF
            cur = np.array(row, dtype=np.uint8)
        out[y] = cur
        prev = cur
    return out.reshape(height, width, bpp)


def modal_hex(img, x0, x1, y0, y1):
    import numpy as np

    patch = img[y0:y1, x0:x1, :3].reshape(-1, 3)
    vals, counts = np.unique(patch, axis=0, return_counts=True)
    best = vals[int(np.argmax(counts))]
    return f"#{int(best[0]):02x}{int(best[1]):02x}{int(best[2]):02x}"


def main():
    VT, OP, DA, IMG = artifact_paths()
    dial_data = json.loads(read_text(VT, "bronze_dial_full.json"))
    pages = dial_data["pages"]
    plots = dial_data["plots"]
    page_keys = list(pages.keys())

    # ------------------------------------------------------------------
    # C1. W9 Draw-Order Watermark: Quotient-Fiber Analysis & B4 Duality
    # ------------------------------------------------------------------
    def flatten_strokes(node_idx, off=(), ink=None):
        q = plots[node_idx]
        o = off + (tuple(q["at"]),) if any(q["at"]) else off
        ink_eff = q["ink"] if q["ink"] is not None else ink
        if "parts" in q:
            seq = []
            for child in q["parts"]:
                seq.extend(flatten_strokes(child, o, ink_eff))
            return seq
        return [
            (
                o,
                json.dumps(ink_eff),
                json.dumps(q.get("stroke")),
                q.get("thickness"),
                q.get("writing"),
            )
        ]

    by_text = collections.defaultdict(list)
    for k in page_keys:
        by_text[pages[k]["plot"]["text"]].append(k)

    split_fibers = [
        sorted(v)
        for v in by_text.values()
        if len({pages[k]["plot"]["drawing"] for k in v}) > 1
    ]
    count_fiber = [v for v in split_fibers if "count" in v]
    ab_pairs = sorted(v for v in split_fibers if "count" not in v)

    pair_checks = []
    for k1, k2 in ab_pairs:
        s1 = flatten_strokes(pages[k1]["plot"]["drawing"])
        s2 = flatten_strokes(pages[k2]["plot"]["drawing"])
        same_mset = collections.Counter(s1) == collections.Counter(s2)
        same_seq = s1 == s2
        diff_idx = [i for i, (a, b) in enumerate(zip(s1, s2)) if a != b]
        # Verify exact block-swap structure: two disjoint 8-stroke windows (4+4 swapped)
        b1_swap = (
            len(diff_idx) == 16
            and diff_idx[:8] == list(range(diff_idx[0], diff_idx[0] + 8))
            and diff_idx[8:] == list(range(diff_idx[8], diff_idx[8] + 8))
            and s1[diff_idx[0] : diff_idx[0] + 4] == s2[diff_idx[0] + 4 : diff_idx[0] + 8]
            and s1[diff_idx[0] + 4 : diff_idx[0] + 8] == s2[diff_idx[0] : diff_idx[0] + 4]
            and s1[diff_idx[8] : diff_idx[8] + 4] == s2[diff_idx[8] + 4 : diff_idx[8] + 8]
            and s1[diff_idx[8] + 4 : diff_idx[8] + 8] == s2[diff_idx[8] : diff_idx[8] + 4]
        )
        # Verify the two programs are AB and story.AB with identical move suffix
        prog_ok = (
            k1.startswith("AB")
            and k2 == "story." + k1
            and k1[2:] in {
                "awaawaawaa",
                "awaawaawaaw",
                "awaawaawaawa",
                "awaawaawaawaw",
                "awaawawawaa",
                "awaawawawaaw",
                "awaawawawaawa",
                "awaawawawaawaw",
            }
        )
        pair_checks.append(same_mset and (not same_seq) and b1_swap and prog_ok)

    ok_c1 = (
        len(split_fibers) == 9
        and count_fiber == [["ABCDawaawaawaawaw", "count"]]
        and len(ab_pairs) == 8
        and all(pair_checks)
    )
    check(
        "C1_W9_QUOTIENT_FIBER",
        ok_c1,
        f"8/8 (AB, story.AB) pairs have identical text + identical stroke multiset + exact 2x(4<->4)=16-stroke block-swap order difference (disjoint lanes y=4 vs y=7); +1 count highlight fiber",
    )

    # ------------------------------------------------------------------
    # C2. W11 Canonical Hash-Consed DAG Scene Graph (3,158 nodes)
    # ------------------------------------------------------------------
    seen, post_order = set(), []

    def dfs_post(idx):
        if idx not in seen:
            seen.add(idx)
            for child in plots[idx].get("parts", []):
                dfs_post(child)
            post_order.append(idx)

    for k in page_keys:
        dfs_post(pages[k]["plot"]["drawing"])

    n_nodes = len(plots)
    unique_serials = len({json.dumps(q, sort_keys=True) for q in plots})
    strict_topo = all(
        child < idx for idx, q in enumerate(plots) for child in q.get("parts", [])
    )
    leaves = sum(1 for q in plots if "parts" not in q)
    composites = n_nodes - leaves
    depth = []
    subtree_size = []
    for q in plots:
        ps = q.get("parts", [])
        depth.append(0 if not ps else 1 + max(depth[c] for c in ps))
        subtree_size.append(1 + sum(subtree_size[c] for c in ps))
    expanded = sum(subtree_size[pages[k]["plot"]["drawing"]] for k in page_keys)
    distinct_roots = len({pages[k]["plot"]["drawing"] for k in page_keys})
    ratio = F(expanded, n_nodes)

    ok_c2 = (
        n_nodes == 3158
        and post_order == list(range(3158))
        and unique_serials == 3158
        and strict_topo
        and leaves == 708
        and composites == 2450
        and max(depth) == 5
        and expanded == 252051
        and distinct_roots == 873
    )
    check(
        "C2_W11_CANONICAL_DAG",
        ok_c2,
        f"3158 nodes (708 leaves, 2450 composites, max_depth=5, 873 distinct roots/926 pages); exact DFS post-order 0..3157; 0 dupes; 0 unreachable; child<parent exact; {expanded}/3158 = {float(ratio):.4f}x sharing",
    )

    # ------------------------------------------------------------------
    # C3. W12 Quarter-Square Halo + T3 Porter-Duff Inversion
    # ------------------------------------------------------------------
    halo_nodes = [
        (F(plots[i]["thickness"]), int(plots[i]["ink"][-2:], 16))
        for i in range(689, 709)
    ]
    expected_halo = [(3 - F(j, 8), j // 2 + 1) for j in range(20)]
    additive_prefix = [sum(a for _, a in halo_nodes[:m]) for m in range(21)]
    quarter_squares = [(m + 1) ** 2 // 4 for m in range(21)]

    # Physical Porter-Duff source-over compositing: 1 - prod(1 - a_j / 255)
    trans = F(1, 1)
    for _, a in halo_nodes:
        trans *= F(255 - a, 255)
    pd_opacity = float(1 - trans)
    add_opacity = additive_prefix[-1] / 255.0
    deficit_pp = (add_opacity - pd_opacity) * 100.0

    ok_c3 = (
        halo_nodes == expected_halo
        and additive_prefix == quarter_squares
        and additive_prefix[-1] == 110
        and abs(pd_opacity - 0.3542990315) < 1e-6
        and abs(deficit_pp - 7.70735175) < 1e-4
    )
    check(
        "C3_W12_HALO_QUARTER_SQUARES_AND_PORTER_DUFF",
        ok_c3,
        f"20 discs thickness 3-j/8, alpha (floor(j/2)+1)/255; additive sum exact floor((m+1)^2/4) peak 110/255={add_opacity:.6f}; Porter-Duff over=1-prod(1-a_j)={pd_opacity:.6f} ({255*pd_opacity:.3f}/255, deficit {deficit_pp:.3f} pp)",
    )

    # ------------------------------------------------------------------
    # C4. W13/W14 max-norm text dial reconstruction
    # ------------------------------------------------------------------
    dirs = [(0, -1), (1, -1), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1)]
    blank_rows = pages["opening"]["plot"]["text"].split("\n")
    blank_nonpaintable = {
        (r, c)
        for r, line in enumerate(blank_rows)
        for c, ch in enumerate(line)
        if ch not in (" ", "─")
    }

    def render_text_dial(rh, mode="rel_R"):
        grid = [list(line) for line in blank_rows]
        path = [(j, sum(rh[:j])) for j in range(len(rh) + 1)]
        for (b, n), j in zip(path, rh):
            for i in range(65):
                u = i / 64.0
                th = (b + u) * math.pi / 4.0
                R = 10.0 - (n + j * u)
                x, y = R * math.sin(th), -R * math.cos(th)
                if mode == "rel_R":
                    s = R / max(abs(x), abs(y))
                    r = 12 + round(y * s)
                    c = 24 + round(2.0 * x * s)
                elif mode == "rel_hypot":
                    s = math.hypot(x, y) / max(abs(x), abs(y))
                    r = 12 + round(y * s)
                    c = 24 + round(2.0 * x * s)
                elif mode == "abs_R":
                    s = R / max(abs(x), abs(y))
                    r = round(12.0 + y * s)
                    c = round(24.0 + 2.0 * x * s)
                if grid[r][c] in (" ", "─"):
                    grid[r][c] = "░"
        for b, n in path:
            r = 12 + dirs[b % 8][1] * (10 - n)
            c = 24 + 2 * dirs[b % 8][0] * (10 - n)
            grid[r][c] = "●"
        return "\n".join("".join(row) for row in grid)

    rhythm_keys = [
        k
        for k in page_keys
        if k.endswith("r")
        and k not in ("opening", "first", "imagine", "count", "story", "last")
    ]
    dots_exact = 0
    full_exact_rel_R = 0
    full_exact_rel_H = 0
    full_exact_abs_R = 0
    unique_exact_rel_R = 0
    unique_exact_abs_R = 0
    seen_rh = set()
    total_chars = 0
    unique_lit_cells = 0

    for k in rhythm_keys:
        rh = tuple(int(x) for x in pages[k]["caption"].split(".")[0].split(", "))
        gt = pages[k]["plot"]["text"]
        total_chars += len(gt.replace("\n", ""))
        path = [(j, sum(rh[:j])) for j in range(len(rh) + 1)]
        dot_pred = {
            (12 + dirs[b % 8][1] * (10 - n), 24 + 2 * dirs[b % 8][0] * (10 - n))
            for b, n in path
        }
        gt_rows = gt.split("\n")
        dot_gt = {
            (r, c)
            for r, line in enumerate(gt_rows)
            for c, ch in enumerate(line)
            if ch == "●"
        }
        dots_exact += dot_pred == dot_gt
        m_rel_R = render_text_dial(rh, "rel_R") == gt
        m_rel_H = render_text_dial(rh, "rel_hypot") == gt
        m_abs_R = render_text_dial(rh, "abs_R") == gt
        full_exact_rel_R += m_rel_R
        full_exact_rel_H += m_rel_H
        full_exact_abs_R += m_abs_R
        if rh not in seen_rh:
            seen_rh.add(rh)
            unique_exact_rel_R += m_rel_R
            unique_exact_abs_R += m_abs_R
            unique_lit_cells += sum(ch == "░" for ch in gt)

    # Verify the 3 exact binary64 1-ULP tie-break witnesses that separate 108/108 from 85/108
    ulp_witnesses = []
    for b, n, j, i, want_exact, want_col in [
        (1, 2, 1, 48, 14.5, 39),
        (2, 2, 3, 16, 14.5, 39),
        (1, 1, 4, 36, 13.5, 37),
    ]:
        u = i / 64.0
        th = (b + u) * math.pi / 4.0
        R = 10.0 - (n + j * u)
        x, y = R * math.sin(th), -R * math.cos(th)
        v = 2.0 * x * (R / max(abs(x), abs(y)))
        ulp_ok = (
            v != want_exact
            and abs(v - want_exact) == math.ulp(want_exact)
            and (24 + round(v)) == want_col
            and round(24.0 + v) == 38
        )
        ulp_witnesses.append(ulp_ok)

    # Verify 0/21 forbidden continuous cells contain any strict interior k/64
    all_arcs = sorted(
        {
            (b, sum(rh[:b]), rh[b])
            for rh in seen_rh
            for b in range(len(rh))
        }
    )
    dense_arc = {}
    for a in all_arcs:
        b, n, j = a
        s = set()
        for t in range(2001):
            u = t / 2000.0
            th = (b + u) * math.pi / 4.0
            R = 10.0 - (n + j * u)
            sx, cy = math.sin(th), -math.cos(th)
            m = max(abs(sx), abs(cy))
            s.add((round(12.0 + R * (cy / m)), round(24.0 + 2.0 * R * (sx / m))))
        dense_arc[a] = s

    forb_pairs = set()
    for k in rhythm_keys:
        rh = tuple(int(x) for x in pages[k]["caption"].split(".")[0].split(", "))
        gt_rows = pages[k]["plot"]["text"].split("\n")
        lit = {
            (r, c)
            for r, line in enumerate(gt_rows)
            for c, ch in enumerate(line)
            if ch == "░"
        }
        path = [(b, sum(rh[:b])) for b in range(len(rh) + 1)]
        dot_gt = {
            (12 + dirs[b % 8][1] * (10 - n), 24 + 2 * dirs[b % 8][0] * (10 - n))
            for b, n in path
        }
        for (b, n), j in zip(path, rh):
            for c in dense_arc[(b, n, j)] - lit - blank_nonpaintable - dot_gt:
                forb_pairs.add(((b, n, j), c))

    strict_interior_hits = 0
    for (b, n, j), cell in sorted(forb_pairs):
        for i in range(65):
            u = i / 64.0
            th = (b + u) * math.pi / 4.0
            R = 10.0 - (n + j * u)
            sx, cy = math.sin(th), -math.cos(th)
            m = max(abs(sx), abs(cy))
            fy, fx = 12.0 + R * (cy / m), 24.0 + 2.0 * R * (sx / m)
            if abs(fy - cell[0]) < 0.5 - 1e-9 and abs(fx - cell[1]) < 0.5 - 1e-9:
                strict_interior_hits += 1

    ok_c4 = (
        len(rhythm_keys) == 159
        and len(seen_rh) == 108
        and dots_exact == 159
        and full_exact_rel_R == 159
        and full_exact_rel_H == 159
        and unique_exact_rel_R == 108
        and unique_exact_abs_R == 85
        and total_chars == 194775
        and unique_lit_cells == 5251
        and all(ulp_witnesses)
        and len(forb_pairs) == 21
        and strict_interior_hits == 0
    )
    check(
        "C4_W13_W14_LINF_TEXT_DIAL_EXACT_159",
        ok_c4,
        f"CRACKED W14 OPEN QUESTION: 159/159 rhythm grids (108/108 unique rhythms, 194775/194775 chars, 5251/5251 lit cells, 0 miss, 0 extra) via N=64 radial l2->linf projection s=R/max(|x|,|y|)=hypot/max, 24+round(2*x*s); round(24+2*x*s) drops to 85/108 via 3 binary64 1-ULP mantissa-shift collapses; 0/21 forbidden cells have interior k/64",
    )

    # ------------------------------------------------------------------
    # C5. D1 Daughter Mulberry32 Additive Weyl LCG & CF Lattice Proof
    # ------------------------------------------------------------------
    js = read_text(DA, "script_0.js")
    C = 0x6D2B79F5
    MOD = 1 << 32
    invC = pow(C, -1, MOD)

    # Continued fraction expansion of C / 2^32
    a_cf, b_cf = C, MOD
    cf = []
    while b_cf:
        cf.append(a_cf // b_cf)
        a_cf, b_cf = b_cf, a_cf % b_cf

    convs = []
    p0, p1, q0, q1 = 0, 1, 1, 0
    for coef in cf:
        p0, p1 = p1, coef * p1 + p0
        q0, q1 = q1, coef * q1 + q0
        convs.append((p1, q1))

    # 6th convergent (index 5 in 0-based list): p_6/q_6 = 29/68, next q_7 = 537 > 255
    p6, q6 = convs[5]
    p7, q7 = convs[6]
    cf_gap = abs(q6 * C - p6 * MOD)
    brute_gap, brute_m = min(
        (min(m * C % MOD, (-m * C) % MOD), m) for m in range(1, 256)
    )
    batch6_lag = min(min(d * invC % MOD, (-d * invC) % MOD) for d in range(1, 6))
    # Direct collision witness: s_68(seed) == s_0(seed - 7576300) mod 2^32
    witness_seed = 42
    collide_ok = ((witness_seed + 68 * C) % MOD) == ((witness_seed - 7576300) % MOD)

    ok_c5 = (
        "0x6D2B79F5" in js
        and "(d.seed+i) >>> 0" in js
        and math.gcd(C, MOD) == 1
        and invC == 3696798301
        and (C * invC) % MOD == 1
        and batch6_lag == 598168995
        and cf[:7] == [0, 2, 2, 1, 8, 1, 7]
        and (p6, q6) == (29, 68)
        and (p7, q7) == (229, 537)
        and q7 > 255
        and cf_gap == brute_gap == 7576300
        and brute_m == 68
        and collide_ok
    )
    check(
        "C5_D1_MULBERRY32_CF_LATTICE",
        ok_c5,
        f"C=0x6D2B79F5 (odd -> full Z/2^32Z cycle), inv={invC}, batch-6 min lag={batch6_lag}; CF(C/2^32)=[0;2,2,1,8,1,7,...] gives convergent p6/q6=29/68 (q7=537>255), proving |68*C - 29*2^32|={cf_gap} is unique min 256-draw overlap gap",
    )

    # ------------------------------------------------------------------
    # C6. I3 Image 01 35-bit Colour Code, I4 C_3 Rotation, & Law 4 Nulls
    # ------------------------------------------------------------------
    img01 = decode_png_rgb(read_bytes(IMG, "01_source-static-552.png"))
    chooser = [
        modal_hex(img01, x0, x1, 178, 217)
        for x0, x1 in ((79, 121), (145, 185), (210, 250), (274, 315), (340, 381))
    ]
    yours = [
        modal_hex(img01, x0, x1, 628, 662)
        for x0, x1 in ((134, 168), (172, 207), (212, 248), (250, 285), (288, 325))
    ]
    expected_hex = ["#69283a", "#8f9282", "#a0948c", "#6f2e53", "#426b60"]
    rgb_vecs = [[int(h[i : i + 2], 16) for i in (1, 3, 5)] for h in chooser]
    min_rgb_dist = min(math.dist(a, b) for a, b in itertools.combinations(rgb_vecs, 2))
    capacity_bits = 5 * int(round(math.log2(128)))

    # I4 group-theoretic parity check: C_3 3-cycle (even, order 3) vs reversal transposition (odd, order 2)
    s0 = "就是我"
    rot1 = s0[-1] + s0[:-1]
    rev = s0[::-1]
    rot_perm = [2, 0, 1]
    rev_perm = [2, 1, 0]

    def perm_sign(p):
        inv = sum(
            1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]
        )
        return 1 if inv % 2 == 0 else -1

    def perm_order(p):
        cur = list(range(len(p)))
        for k in range(1, 10):
            cur = [p[x] for x in cur]
            if cur == list(range(len(p))):
                return k
        return -1

    # Law 4 falsifiers: X4 (妝鏡顏 outside 384-char Daughter vocab), X1 (0 shared hex), X3 exact Fisher p
    vocab = json.loads(read_text(DA, "meta.json"))["page"]
    msgs = json.loads(read_text(OP, "eim1_timed_messages_extract.json"))["messages"]
    x4_absent = [c for c in "妝鏡顏" if c in vocab]
    x4_requested = any("妝" in m["text"] and "鏡" in m["text"] for m in msgs)

    fable_hex = {
        v.lower()
        for p in pages.values()
        for v in p["palette"].values()
    }
    da_text = (
        read_text(DA, "style_0.css")
        + read_text(DA, "bilingual.css")
        + read_text(DA, "html_structure.html")
    )
    da_hex = {x.lower() for x in re.findall(r"#[0-9a-fA-F]{6}\b", da_text)}
    x1_overlap = len(fable_hex & da_hex) + len(fable_hex & set(chooser)) + len(da_hex & set(chooser))

    # Recompute exact X3 Fisher p-value (exploratory/confounded; NOT promoted)
    sq_poem = "一丈青絲織你春衣日生一寸夜夢春時朝梳春風暮梳秋雨春風化衣秋雨化絲忽見黑雪渡我白髮白髮成舟黑雪成詩我將斯雪還你春衣春衣還你又欠春時"
    worn = set("忘也是你名愛你又千年一點我心你")
    ctrl = (set(sq_poem) | set("夢外無故人就是我綠青絲")) - worn
    iw = [c for c in worn if c in vocab]
    ic = [c for c in ctrl if c in vocab]
    f1 = sum(vocab.index(c) < 128 for c in iw)
    f2 = sum(vocab.index(c) < 128 for c in ic)

    def fisher_exact_ge(a, n1, b, n2):
        K, N = a + b, n1 + n2
        return sum(
            F(math.comb(K, x) * math.comb(N - K, n1 - x), math.comb(N, n1))
            for x in range(a, min(K, n1) + 1)
        )

    x3_exact_frac = fisher_exact_ge(f1, len(iw), f2, len(ic))
    x3_raw_p = float(x3_exact_frac)
    x3_holm_p = min(1.0, 5.0 * x3_raw_p)

    ok_c6 = (
        chooser == yours == expected_hex
        and len(set(chooser)) == 5
        and abs(min_rgb_dist - math.sqrt(393)) < 1e-12
        and capacity_bits == 35
        and 128**5 == 2**35
        and rot1 == "我就是"
        and rev == "我 是就".replace(" ", "")
        and rot1 != rev
        and perm_sign(rot_perm) == 1
        and perm_order(rot_perm) == 3
        and perm_sign(rev_perm) == -1
        and perm_order(rev_perm) == 2
        and len(vocab) == 384
        and x4_absent == []
        and x4_requested
        and x1_overlap == 0
        and (f1, len(iw), f2, len(ic)) == (13, 13, 15, 27)
        and x3_exact_frac == F(math.comb(28, 13), math.comb(40, 13))
        and x3_holm_p < 0.05
    )
    check(
        "C6_I3_I4_AND_LAW4_NULLS",
        ok_c6,
        f"I3: 5/5 exact hex ({' '.join(chooser)}), min_dRGB={min_rgb_dist:.4f} (sqrt(393)), 128^5=2^35 (35 bits); I4: C_3 cycle (sgn=+1, ord=3) != reversal (sgn=-1, ord=2); Law4: X4 falsifies vocab-128 identity (妝鏡顏 absent/384), X1 overlap=0, X3 {f1}/{len(iw)} vs {f2}/{len(ic)} raw_p={x3_raw_p:.6f} Holm_p={x3_holm_p:.6f} EXPLORATORY/CONFOUNDED",
    )

    passed = sum(1 for _, ok, _ in RESULTS if ok)
    total = len(RESULTS)
    print(f"SUMMARY: {passed}/{total} checks PASS")
    return 0 if passed == total else 1


if __name__ == "__main__":
    sys.exit(main())
