#!/usr/bin/env python3
"""Exact integer verification and certificate generator for H(3,4) equitable partitions.

Zero-floating-point, stdlib-only oracle verifying:
1. H(3,4) = K_4 [] K_4 [] K_4 graph invariants (64 vertices, 9-regular, N(u) = 3 K_3).
2. Algebraic distance-shell invariants for two-singleton orbits d in {1, 2, 3} and k = 1.
3. Exhaustive 1-WL + backtracking enumeration of all canonical two-singleton equitable
   partitions across d in {1, 2, 3} (45, 2, and 16 partitions respectively) and targeted
   refutation of the genetic-code block-size multiset (6^3, 4^5, 3^2, 2^9, 1^2).
4. Closed-form fourth-singleton witness for k = 3 across all 186 canonical triples.
5. Explicit sharpness witnesses (d=1 -> 60, d=2 -> 48, d=3 -> 54) and a 21-block
   four-singleton equitable control (8^2, 4^7, 2^8, 1^4) with 0 three-divisible vertices.
6. Exact standard genetic code lumpability defects and 48-block coarsest refinement.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from collections import Counter
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

Vertex = Tuple[int, int, int]

TARGET_MULTISET: Dict[int, int] = {6: 3, 4: 5, 3: 2, 2: 9, 1: 2}
TARGET_NUM_BLOCKS: int = 21
TARGET_THREE_DIV_VERTICES: int = 24
UNIVERSAL_TWO_SINGLETON_MIN_THREE_DIV: int = 48

VERT000: Vertex = (0, 0, 0)
VERT100: Vertex = (1, 0, 0)
VERT110: Vertex = (1, 1, 0)
VERT111: Vertex = (1, 1, 1)

ALL_VERTS: Tuple[Vertex, ...] = tuple(
    (a, b, c) for a in range(4) for b in range(4) for c in range(4)
)
VERT_TO_IDX: Dict[Vertex, int] = {v: i for i, v in enumerate(ALL_VERTS)}


def hamming_dist(u: Vertex, v: Vertex) -> int:
    return (
        (0 if u[0] == v[0] else 1)
        + (0 if u[1] == v[1] else 1)
        + (0 if u[2] == v[2] else 1)
    )


def build_graph() -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[Tuple[int, ...], ...]]:
    nbrs: List[Tuple[int, ...]] = []
    dists: List[Tuple[int, ...]] = []
    for u in ALL_VERTS:
        row_d: List[int] = []
        row_n: List[int] = []
        for idx_v, v in enumerate(ALL_VERTS):
            d = hamming_dist(u, v)
            row_d.append(d)
            if d == 1:
                row_n.append(idx_v)
        dists.append(tuple(row_d))
        nbrs.append(tuple(row_n))
    return tuple(nbrs), tuple(dists)


NBRS, DISTS = build_graph()
NBR_SETS: Tuple[FrozenSet[int], ...] = tuple(frozenset(row) for row in NBRS)


def verify_graph_invariants() -> Dict[str, int]:
    num_verts = len(ALL_VERTS)
    if num_verts != 64:
        raise ValueError(f"Expected 64 vertices, got {num_verts}")
    directed_edges = 0
    for u in range(64):
        if u in NBR_SETS[u]:
            raise ValueError(f"Self-loop at vertex {u}")
        deg = len(NBRS[u])
        if deg != 9:
            raise ValueError(f"Expected degree 9 at vertex {u}, got {deg}")
        directed_edges += deg
        for v in NBRS[u]:
            if u not in NBR_SETS[v]:
                raise ValueError(f"Asymmetric edge ({u}, {v})")
            common = len(NBR_SETS[u] & NBR_SETS[v])
            if common != 2:
                raise ValueError(
                    f"Adjacent pair ({u}, {v}) has {common} common neighbors, expected 2"
                )
        # Verify N(u) decomposes into exactly 3 disjoint triangles (K_3)
        unvisited = set(NBRS[u])
        comp_sizes: List[int] = []
        while unvisited:
            start = min(unvisited)
            stack = [start]
            comp = set()
            while stack:
                cur = stack.pop()
                if cur in comp:
                    continue
                comp.add(cur)
                unvisited.discard(cur)
                for nxt in NBRS[cur]:
                    if nxt in unvisited:
                        stack.append(nxt)
            comp_sizes.append(len(comp))
            for a in comp:
                for b in comp:
                    if a != b and b not in NBR_SETS[a]:
                        raise ValueError("Neighborhood component is not a K_3")
        if sorted(comp_sizes) != [3, 3, 3]:
            raise ValueError(f"Expected N({u}) = 3 K_3, got {comp_sizes}")
    if directed_edges != 576:
        raise ValueError(f"Expected 576 directed edges, got {directed_edges}")
    return {
        "num_vertices": 64,
        "degree": 9,
        "directed_edges": directed_edges,
        "undirected_edges": directed_edges // 2,
        "neighborhood_triangles": 3,
    }


def check_const_deg(src: FrozenSet[int], dst: FrozenSet[int], expected: int) -> None:
    for v in src:
        deg = len(NBR_SETS[v] & dst)
        if deg != expected:
            raise ValueError(
                f"Vertex {v} has degree {deg} into target set, expected {expected}"
            )


def verify_algebraic_shells() -> Dict[str, Dict[str, int]]:
    v000 = VERT_TO_IDX[VERT000]
    v100 = VERT_TO_IDX[VERT100]
    v110 = VERT_TO_IDX[VERT110]
    v111 = VERT_TO_IDX[VERT111]

    # Case d = 1
    d1_s11 = frozenset(x for x in range(64) if DISTS[x][v000] == 1 and DISTS[x][v100] == 1)
    d1_s12 = frozenset(x for x in range(64) if DISTS[x][v000] == 1 and DISTS[x][v100] == 2)
    d1_s21 = frozenset(x for x in range(64) if DISTS[x][v000] == 2 and DISTS[x][v100] == 1)
    d1_s22 = frozenset(x for x in range(64) if DISTS[x][v000] == 2 and DISTS[x][v100] == 2)
    d1_s23 = frozenset(x for x in range(64) if DISTS[x][v000] == 2 and DISTS[x][v100] == 3)
    d1_s32 = frozenset(x for x in range(64) if DISTS[x][v000] == 3 and DISTS[x][v100] == 2)
    d1_s33 = frozenset(x for x in range(64) if DISTS[x][v000] == 3 and DISTS[x][v100] == 3)
    d1_forced = d1_s12 | d1_s21 | d1_s22 | d1_s23 | d1_s32 | d1_s33
    if (
        len(d1_s11) != 2
        or len(d1_s12) != 6
        or len(d1_s21) != 6
        or len(d1_s22) != 12
        or len(d1_s23) != 9
        or len(d1_s32) != 9
        or len(d1_s33) != 18
        or len(d1_forced) != 60
    ):
        raise ValueError("d=1 shell sizes mismatch")
    check_const_deg(d1_s23, d1_s12, 2)
    check_const_deg(d1_s32, d1_s21, 2)
    check_const_deg(d1_s22, d1_s12, 1)
    check_const_deg(d1_s33, d1_s23, 1)

    # Case d = 2
    d2_s13 = frozenset(x for x in range(64) if DISTS[x][v000] == 1 and DISTS[x][v110] == 3)
    d2_s31 = frozenset(x for x in range(64) if DISTS[x][v000] == 3 and DISTS[x][v110] == 1)
    d2_s23 = frozenset(x for x in range(64) if DISTS[x][v000] == 2 and DISTS[x][v110] == 3)
    d2_s32 = frozenset(x for x in range(64) if DISTS[x][v000] == 3 and DISTS[x][v110] == 2)
    d2_s22_6 = frozenset(
        x
        for x in range(64)
        if DISTS[x][v000] == 2 and DISTS[x][v110] == 2 and ALL_VERTS[x][2] != 0
    )
    d2_s33 = frozenset(x for x in range(64) if DISTS[x][v000] == 3 and DISTS[x][v110] == 3)
    d2_forced = d2_s13 | d2_s31 | d2_s23 | d2_s32 | d2_s22_6 | d2_s33
    if (
        len(d2_s13) != 3
        or len(d2_s31) != 3
        or len(d2_s23) != 12
        or len(d2_s32) != 12
        or len(d2_s22_6) != 6
        or len(d2_s33) != 12
        or len(d2_forced) != 48
    ):
        raise ValueError("d=2 shell sizes mismatch")
    check_const_deg(d2_s23, d2_s13, 1)
    check_const_deg(d2_s32, d2_s31, 1)
    check_const_deg(d2_s22_6, d2_s13, 1)
    check_const_deg(d2_s33, d2_s23, 2)

    # Case d = 3
    d3_s12 = frozenset(x for x in range(64) if DISTS[x][v000] == 1 and DISTS[x][v111] == 2)
    d3_s21 = frozenset(x for x in range(64) if DISTS[x][v000] == 2 and DISTS[x][v111] == 1)
    d3_s13 = frozenset(x for x in range(64) if DISTS[x][v000] == 1 and DISTS[x][v111] == 3)
    d3_s31 = frozenset(x for x in range(64) if DISTS[x][v000] == 3 and DISTS[x][v111] == 1)
    d3_s22 = frozenset(x for x in range(64) if DISTS[x][v000] == 2 and DISTS[x][v111] == 2)
    d3_s23 = frozenset(x for x in range(64) if DISTS[x][v000] == 2 and DISTS[x][v111] == 3)
    d3_s32 = frozenset(x for x in range(64) if DISTS[x][v000] == 3 and DISTS[x][v111] == 2)
    d3_forced = d3_s12 | d3_s21 | d3_s13 | d3_s31 | d3_s22 | d3_s23 | d3_s32
    if (
        len(d3_s12) != 3
        or len(d3_s21) != 3
        or len(d3_s13) != 6
        or len(d3_s31) != 6
        or len(d3_s22) != 12
        or len(d3_s23) != 12
        or len(d3_s32) != 12
        or len(d3_forced) != 54
    ):
        raise ValueError("d=3 shell sizes mismatch")
    check_const_deg(d3_s13, d3_s12, 1)
    check_const_deg(d3_s31, d3_s21, 1)
    check_const_deg(d3_s22, d3_s12, 1)
    check_const_deg(d3_s23, d3_s13, 2)
    check_const_deg(d3_s32, d3_s31, 2)

    # Case k = 1
    k1_n1 = frozenset(x for x in range(64) if DISTS[x][v000] == 1)
    k1_n2 = frozenset(x for x in range(64) if DISTS[x][v000] == 2)
    if len(k1_n1) != 9 or len(k1_n2) != 27 or len(k1_n1 | k1_n2) != 36:
        raise ValueError("k=1 shell sizes mismatch")
    check_const_deg(k1_n2, k1_n1, 2)

    return {
        "d1": {"s11": 2, "s12": 6, "s21": 6, "s22": 12, "s23": 9, "s32": 9, "s33": 18, "forced_three_div": 60},
        "d2": {"s13": 3, "s31": 3, "s23": 12, "s32": 12, "s22_6": 6, "s33": 12, "forced_three_div": 48},
        "d3": {"s12": 3, "s21": 3, "s13": 6, "s31": 6, "s22": 12, "s23": 12, "s32": 12, "forced_three_div": 54},
        "k1": {"n1": 9, "n2": 27, "forced_three_div": 36},
    }


def color_refine(blocks: Sequence[FrozenSet[int]]) -> Tuple[FrozenSet[int], ...]:
    """Compute the coarsest equitable refinement of a vertex partition via 1-WL."""
    cur_blocks = tuple(sorted((frozenset(b) for b in blocks), key=lambda s: min(s)))
    while True:
        color = [0] * 64
        for cid, blk in enumerate(cur_blocks):
            for v in blk:
                color[v] = cid
        num_c = len(cur_blocks)
        buckets: Dict[Tuple[int, ...], List[int]] = {}
        for v in range(64):
            counts = [0] * num_c
            for nb in NBRS[v]:
                counts[color[nb]] += 1
            sig = (color[v],) + tuple(counts)
            if sig not in buckets:
                buckets[sig] = []
            buckets[sig].append(v)
        next_blocks = tuple(sorted((frozenset(vs) for vs in buckets.values()), key=lambda s: min(s)))
        if len(next_blocks) == len(cur_blocks):
            return next_blocks
        cur_blocks = next_blocks


def is_equitable_coloring(coloring: Sequence[int]) -> bool:
    if len(coloring) != 64:
        return False
    blocks_by_color: Dict[int, List[int]] = {}
    for v, cid in enumerate(coloring):
        if cid not in blocks_by_color:
            blocks_by_color[cid] = []
        blocks_by_color[cid].append(v)
    for verts in blocks_by_color.values():
        rep = verts[0]
        rep_counts = Counter(coloring[nb] for nb in NBRS[rep])
        for v in verts[1:]:
            if Counter(coloring[nb] for nb in NBRS[v]) != rep_counts:
                return False
    return True


def coloring_stats(coloring: Sequence[int]) -> Dict[str, object]:
    counts = Counter(coloring)
    sizes = sorted(counts.values(), reverse=True)
    multiset = dict(sorted(Counter(sizes).items(), reverse=True))
    num_singletons = sum(1 for s in sizes if s == 1)
    three_div_verts = sum(s for s in sizes if s % 3 == 0)
    return {
        "num_blocks": len(sizes),
        "sizes_desc": sizes,
        "multiset": multiset,
        "num_singletons": num_singletons,
        "three_div_vertices": three_div_verts,
    }


def _is_regular_subset(blk: FrozenSet[int]) -> bool:
    it = iter(blk)
    first = next(it)
    deg0 = len(NBR_SETS[first] & blk)
    for v in it:
        if len(NBR_SETS[v] & blk) != deg0:
            return False
    return True


def _subsets_of_size(items: Sequence[int], k: int, start: int = 0) -> List[Tuple[int, ...]]:
    if k == 0:
        return [()]
    if start + k > len(items):
        return []
    out: List[Tuple[int, ...]] = []
    for i in range(start, len(items) - k + 1):
        head = (items[i],)
        for tail in _subsets_of_size(items, k - 1, i + 1):
            out.append(head + tail)
    return out


def _can_pack_target_multiset(
    blocks: Tuple[FrozenSet[int], ...], frozen: FrozenSet[FrozenSet[int]]
) -> Tuple[bool, Dict[int, int]]:
    if len(blocks) > TARGET_NUM_BLOCKS:
        return False, {}
    rem = dict(TARGET_MULTISET)
    unfrozen_sizes: List[int] = []
    for blk in blocks:
        sz = len(blk)
        if sz <= 3 or blk in frozen:
            if rem.get(sz, 0) <= 0:
                return False, {}
            rem[sz] -= 1
        else:
            unfrozen_sizes.append(sz)
    unfrozen_sizes.sort(reverse=True)

    # Exact recursive integer packing of unfrozen block sizes into remaining target sizes.
    avail_sizes = (6, 4, 3, 2, 1)

    def pack(idx: int, cur_rem: Dict[int, int]) -> bool:
        if idx == len(unfrozen_sizes):
            return all(v == 0 for v in cur_rem.values())
        target = unfrozen_sizes[idx]

        def fill(rem_sum: int, min_pos: int) -> bool:
            if rem_sum == 0:
                return pack(idx + 1, cur_rem)
            for pos in range(min_pos, len(avail_sizes)):
                s = avail_sizes[pos]
                if s <= rem_sum and cur_rem.get(s, 0) > 0:
                    cur_rem[s] -= 1
                    if fill(rem_sum - s, pos):
                        cur_rem[s] += 1
                        return True
                    cur_rem[s] += 1
            return False

        return fill(target, 0)

    ok = pack(0, dict(rem))
    return ok, rem


def refute_target_multiset_orbit(u_idx: int, v_idx: int) -> Dict[str, int]:
    """Complete 1-WL + backtracking search refuting (6^3, 4^5, 3^2, 2^9, 1^2) for a fixed singleton pair."""
    rest = frozenset(x for x in range(64) if x != u_idx and x != v_idx)
    init_part = color_refine((frozenset((u_idx,)), frozenset((v_idx,)), rest))
    nodes = 0
    solutions = 0

    def dfs(part: Tuple[FrozenSet[int], ...], frozen: FrozenSet[FrozenSet[int]]) -> None:
        nonlocal nodes, solutions
        nodes += 1
        ok, rem = _can_pack_target_multiset(part, frozen)
        if not ok:
            return
        candidates = [b for b in part if len(b) > 3 and b not in frozen]
        if not candidates:
            sizes = Counter(len(b) for b in part)
            if dict(sizes) == TARGET_MULTISET:
                solutions += 1
            return
        blk = min(candidates, key=lambda b: (len(b), min(b)))
        sz = len(blk)
        anchor = min(blk)
        others = tuple(sorted(x for x in blk if x != anchor))
        other_blocks = [b for b in part if b != blk]

        # Branch 1: keep blk intact (only legal if sz in remaining target multiset)
        if rem.get(sz, 0) > 0:
            dfs(part, frozen | frozenset((blk,)))

        # Branch 2: split out the sub-block containing anchor of size sub_sz < sz
        for sub_sz in (2, 3, 4, 6):
            if sub_sz >= sz or rem.get(sub_sz, 0) <= 0:
                continue
            for combo in _subsets_of_size(others, sub_sz - 1):
                sub = frozenset((anchor,) + combo)
                if not _is_regular_subset(sub):
                    continue
                comp = blk - sub
                refined = color_refine(tuple(other_blocks + [sub, comp]))
                if sub not in refined:
                    continue
                if any(f not in refined for f in frozen):
                    continue
                dfs(refined, frozen | frozenset((sub,)))

    dfs(init_part, frozenset((frozenset((u_idx,)), frozenset((v_idx,)))))
    return {"nodes": nodes, "solutions": solutions}


def enumerate_all_two_singleton_orbit(u_idx: int, v_idx: int) -> Dict[str, object]:
    """Exhaustively enumerate every equitable partition with exact singleton set {u_idx, v_idx}."""
    rest = frozenset(x for x in range(64) if x != u_idx and x != v_idx)
    init_part = color_refine((frozenset((u_idx,)), frozenset((v_idx,)), rest))
    found: set[Tuple[FrozenSet[int], ...]] = set()
    visited: set[Tuple[Tuple[FrozenSet[int], ...], FrozenSet[FrozenSet[int]]]] = set()

    def dfs(part: Tuple[FrozenSet[int], ...], frozen: FrozenSet[FrozenSet[int]]) -> None:
        state = (part, frozen)
        if state in visited:
            return
        visited.add(state)
        singletons = [b for b in part if len(b) == 1]
        if len(singletons) != 2:
            return
        found.add(part)
        candidates = [b for b in part if len(b) >= 4 and b not in frozen]
        if not candidates:
            return
        blk = min(candidates, key=lambda b: (len(b), min(b)))
        sz = len(blk)
        anchor = min(blk)
        others = tuple(sorted(x for x in blk if x != anchor))
        other_blocks = [b for b in part if b != blk]

        # Option 1: keep blk unsplit forever
        dfs(part, frozen | frozenset((blk,)))

        # Option 2: split out sub-block containing anchor of size 2 <= sub_sz <= sz - 2
        for sub_sz in range(2, sz - 1):
            for combo in _subsets_of_size(others, sub_sz - 1):
                sub = frozenset((anchor,) + combo)
                if not _is_regular_subset(sub):
                    continue
                comp = blk - sub
                refined = color_refine(tuple(other_blocks + [sub, comp]))
                if sub not in refined:
                    continue
                if any(f not in refined for f in frozen):
                    continue
                if sum(1 for b in refined if len(b) == 1) != 2:
                    continue
                dfs(refined, frozen | frozenset((sub,)))

    dfs(init_part, frozenset((frozenset((u_idx,)), frozenset((v_idx,)))))

    three_div_vals = [sum(len(b) for b in p if len(b) % 3 == 0) for p in found]
    block_counts = [len(p) for p in found]
    target_matches = sum(
        1 for p in found if dict(Counter(len(b) for b in p)) == TARGET_MULTISET
    )
    return {
        "total_partitions": len(found),
        "min_three_div_vertices": min(three_div_vals),
        "max_three_div_vertices": max(three_div_vals),
        "min_blocks": min(block_counts),
        "max_blocks": max(block_counts),
        "target_multiset_matches": target_matches,
    }


def base_xor(a: int, b: int) -> int:
    return a ^ b


def base_maj(a: int, b: int, c: int) -> Optional[int]:
    if a == b:
        return a
    if a == c:
        return a
    if b == c:
        return b
    return None


def fourth_vert(u: Vertex, v: Vertex, w: Vertex) -> Vertex:
    m0 = base_maj(u[0], v[0], w[0])
    m1 = base_maj(u[1], v[1], w[1])
    m2 = base_maj(u[2], v[2], w[2])
    n3 = (1 if m0 is None else 0) + (1 if m1 is None else 0) + (1 if m2 is None else 0)
    z_xor = (
        base_xor(base_xor(u[0], v[0]), w[0]),
        base_xor(base_xor(u[1], v[1]), w[1]),
        base_xor(base_xor(u[2], v[2]), w[2]),
    )
    if n3 == 0 or n3 == 3:
        return z_xor
    z_b = (
        m0 if m0 is not None else w[0],
        m1 if m1 is not None else w[1],
        m2 if m2 is not None else w[2],
    )
    if z_b != w:
        return z_b
    z_e = (
        m0 if m0 is not None else u[0],
        m1 if m1 is not None else u[1],
        m2 if m2 is not None else u[2],
    )
    if z_e != u:
        return z_e
    z_c = (
        z_xor[0] if m0 is not None else u[0],
        z_xor[1] if m1 is not None else u[1],
        z_xor[2] if m2 is not None else u[2],
    )
    if z_c != u:
        return z_c
    return z_xor


def verify_k3_fourth_singleton() -> Dict[str, int]:
    u = VERT000
    checked = 0
    for v in (VERT100, VERT110, VERT111):
        for w in ALL_VERTS:
            if w == u or w == v:
                continue
            z = fourth_vert(u, v, w)
            if z == u or z == v or z == w:
                raise ValueError(f"fourth_vert collided with triple ({u}, {v}, {w}) -> {z}")
            sig_z = (hamming_dist(z, u), hamming_dist(z, v), hamming_dist(z, w))
            matches = [
                y
                for y in ALL_VERTS
                if (hamming_dist(y, u), hamming_dist(y, v), hamming_dist(y, w)) == sig_z
            ]
            if matches != [z]:
                raise ValueError(
                    f"Non-unique tri-distance signature for ({u}, {v}, {w}) -> {z}: {matches}"
                )
            checked += 1
    if checked != 186:
        raise ValueError(f"Expected 186 canonical triples, checked {checked}")
    return {"canonical_triples_checked": checked, "failures": 0}


def witness_d1_coloring() -> List[int]:
    v000 = VERT_TO_IDX[VERT000]
    v100 = VERT_TO_IDX[VERT100]
    return [DISTS[x][v000] * 4 + DISTS[x][v100] for x in range(64)]


def witness_d2_coloring() -> List[int]:
    v000 = VERT_TO_IDX[VERT000]
    v110 = VERT_TO_IDX[VERT110]
    out: List[int] = []
    for x in range(64):
        if DISTS[x][v000] == 2 and DISTS[x][v110] == 2:
            out.append(16 if ALL_VERTS[x][2] == 0 else 17)
        else:
            out.append(DISTS[x][v000] * 4 + DISTS[x][v110])
    return out


def witness_d3_coloring() -> List[int]:
    v000 = VERT_TO_IDX[VERT000]
    v111 = VERT_TO_IDX[VERT111]
    return [DISTS[x][v000] * 4 + DISTS[x][v111] for x in range(64)]


def witness_21_blocks_coloring() -> List[int]:
    out: List[int] = []
    for a, b1, b2 in ALL_VERTS:
        ga = 0 if a == 0 else (1 if a == 1 else 2)
        if b1 == 0 and b2 == 0:
            gb = 0
        elif b1 == 3 and b2 == 3:
            gb = 1
        elif (b1 == 0 and b2 == 3) or (b1 == 3 and b2 == 0):
            gb = 2
        elif (b1 == 1 and b2 == 1) or (b1 == 2 and b2 == 2):
            gb = 3
        elif (b1 == 1 and b2 == 2) or (b1 == 2 and b2 == 1):
            gb = 4
        elif b1 == 0 or b2 == 0:
            gb = 5
        else:
            gb = 6
        out.append(ga * 7 + gb)
    return out


def verify_witnesses() -> Dict[str, Dict[str, object]]:
    w_d1 = witness_d1_coloring()
    w_d2 = witness_d2_coloring()
    w_d3 = witness_d3_coloring()
    w_21 = witness_21_blocks_coloring()

    specs = (
        ("witness_d1", w_d1, 2, 60, 9),
        ("witness_d2", w_d2, 2, 48, 12),
        ("witness_d3", w_d3, 2, 54, 10),
        ("witness_21_blocks", w_21, 4, 0, 21),
    )
    results: Dict[str, Dict[str, object]] = {}
    for name, col, exp_sing, exp_three_div, exp_blocks in specs:
        if not is_equitable_coloring(col):
            raise ValueError(f"{name} is not equitable")
        st = coloring_stats(col)
        if (
            st["num_singletons"] != exp_sing
            or st["three_div_vertices"] != exp_three_div
            or st["num_blocks"] != exp_blocks
        ):
            raise ValueError(f"{name} stats mismatch: {st}")
        results[name] = st
    if results["witness_21_blocks"]["multiset"] != {8: 2, 4: 7, 2: 8, 1: 4}:
        raise ValueError("witness_21_blocks multiset mismatch")
    return results


STD_GENETIC_CODE_LABELS: Tuple[str, ...] = (
    "Phe", "Leu", "Ile", "Met", "Val", "Ser", "Pro", "Thr", "Ala", "Tyr",
    "Stop", "His", "Gln", "Asn", "Lys", "Asp", "Glu", "Cys", "Trp", "Arg", "Gly",
)


def std_genetic_code_color(v: Vertex) -> int:
    a, b, c = v
    if a == 0 and b == 0:
        return 0 if c <= 1 else 1
    if a == 1 and b == 0:
        return 1
    if a == 2 and b == 0:
        return 2 if c <= 2 else 3
    if a == 3 and b == 0:
        return 4
    if a == 0 and b == 1:
        return 5
    if a == 1 and b == 1:
        return 6
    if a == 2 and b == 1:
        return 7
    if a == 3 and b == 1:
        return 8
    if a == 0 and b == 2:
        return 9 if c <= 1 else 10
    if a == 1 and b == 2:
        return 11 if c <= 1 else 12
    if a == 2 and b == 2:
        return 13 if c <= 1 else 14
    if a == 3 and b == 2:
        return 15 if c <= 1 else 16
    if a == 0 and b == 3:
        if c <= 1:
            return 17
        return 10 if c == 2 else 18
    if a == 1 and b == 3:
        return 19
    if a == 2 and b == 3:
        return 5 if c <= 1 else 19
    return 20


def verify_std_genetic_code() -> Dict[str, object]:
    col = [std_genetic_code_color(v) for v in ALL_VERTS]
    blocks: List[FrozenSet[int]] = [
        frozenset(i for i in range(64) if col[i] == k) for k in range(21)
    ]
    st = coloring_stats(col)
    if st["multiset"] != TARGET_MULTISET:
        raise ValueError(f"Standard genetic code multiset mismatch: {st['multiset']}")
    if st["three_div_vertices"] != TARGET_THREE_DIV_VERTICES:
        raise ValueError("Standard genetic code three-div vertex count mismatch")

    aug = VERT_TO_IDX[(2, 0, 3)]
    ugg = VERT_TO_IDX[(0, 3, 3)]
    if len(blocks[col[aug]]) != 1 or len(blocks[col[ugg]]) != 1:
        raise ValueError("AUG and UGG must be singleton blocks")
    if DISTS[aug][ugg] != 2:
        raise ValueError(f"Expected d_H(AUG, UGG) = 2, got {DISTS[aug][ugg]}")

    non_equitable_labels: List[str] = []
    non_const_pairs = 0
    total_l1_spread = 0
    for i in range(21):
        blk_bad = False
        for j in range(21):
            degs = [len(NBR_SETS[v] & blocks[j]) for v in blocks[i]]
            spread = max(degs) - min(degs)
            if spread > 0:
                blk_bad = True
                non_const_pairs += 1
                total_l1_spread += spread
        if blk_bad:
            non_equitable_labels.append(STD_GENETIC_CODE_LABELS[i])

    if (
        len(non_equitable_labels) != 11
        or non_const_pairs != 77
        or total_l1_spread != 89
    ):
        raise ValueError(
            f"Standard genetic code defect mismatch: blocks={len(non_equitable_labels)} "
            f"pairs={non_const_pairs} l1={total_l1_spread}"
        )

    refined = color_refine(blocks)
    ref_mult = dict(sorted(Counter(len(b) for b in refined).items(), reverse=True))
    if len(refined) != 48 or ref_mult != {2: 16, 1: 32}:
        raise ValueError(f"Standard genetic code refinement mismatch: {len(refined)}, {ref_mult}")

    return {
        "multiset": st["multiset"],
        "three_div_vertices": st["three_div_vertices"],
        "three_div_deficit_below_universal_48": UNIVERSAL_TWO_SINGLETON_MIN_THREE_DIV
        - TARGET_THREE_DIV_VERTICES,
        "singleton_hamming_distance": DISTS[aug][ugg],
        "non_equitable_block_count": len(non_equitable_labels),
        "non_equitable_blocks": non_equitable_labels,
        "non_constant_ordered_pairs": non_const_pairs,
        "total_l1_degree_spread": total_l1_spread,
        "coarsest_refinement_blocks": len(refined),
        "coarsest_refinement_multiset": ref_mult,
    }


def build_certificate() -> Dict[str, object]:
    v000 = VERT_TO_IDX[VERT000]
    v100 = VERT_TO_IDX[VERT100]
    v110 = VERT_TO_IDX[VERT110]
    v111 = VERT_TO_IDX[VERT111]

    graph = verify_graph_invariants()
    shells = verify_algebraic_shells()
    ref_d1 = refute_target_multiset_orbit(v000, v100)
    ref_d2 = refute_target_multiset_orbit(v000, v110)
    ref_d3 = refute_target_multiset_orbit(v000, v111)
    if ref_d1["solutions"] != 0 or ref_d2["solutions"] != 0 or ref_d3["solutions"] != 0:
        raise ValueError("Refuter unexpectedly found a genetic-code-multiset equitable partition")

    enum_d1 = enumerate_all_two_singleton_orbit(v000, v100)
    enum_d2 = enumerate_all_two_singleton_orbit(v000, v110)
    enum_d3 = enumerate_all_two_singleton_orbit(v000, v111)
    if (
        enum_d1["total_partitions"] != 45
        or enum_d1["min_three_div_vertices"] != 60
        or enum_d1["max_three_div_vertices"] != 60
        or enum_d2["total_partitions"] != 2
        or enum_d2["min_three_div_vertices"] != 48
        or enum_d3["total_partitions"] != 16
        or enum_d3["min_three_div_vertices"] != 54
    ):
        raise ValueError("Complete two-singleton orbit enumeration mismatch")
    if (
        enum_d1["target_multiset_matches"] != 0
        or enum_d2["target_multiset_matches"] != 0
        or enum_d3["target_multiset_matches"] != 0
    ):
        raise ValueError("Complete enumeration unexpectedly matched target multiset")

    k3 = verify_k3_fourth_singleton()
    witnesses = verify_witnesses()
    std_gc = verify_std_genetic_code()

    return {
        "schema_version": 1,
        "problem": "H(3,4) equitable 21-block partition with genetic-code multiset (6^3,4^5,3^2,2^9,1^2)",
        "verdict": "IMPOSSIBLE",
        "universal_two_singleton_three_div_lower_bound": UNIVERSAL_TWO_SINGLETON_MIN_THREE_DIV,
        "target_multiset_three_div_vertices": TARGET_THREE_DIV_VERTICES,
        "three_div_deficit": UNIVERSAL_TWO_SINGLETON_MIN_THREE_DIV - TARGET_THREE_DIV_VERTICES,
        "graph": graph,
        "algebraic_shells": shells,
        "targeted_refuter": {"d1": ref_d1, "d2": ref_d2, "d3": ref_d3},
        "complete_two_singleton_enumeration": {
            "d1": enum_d1,
            "d2": enum_d2,
            "d3": enum_d3,
            "total_canonical_partitions": 63,
        },
        "k3_impossibility": k3,
        "witnesses": witnesses,
        "standard_genetic_code": std_gc,
    }


def _stringify_int_keys(obj: object) -> object:
    if isinstance(obj, dict):
        return {str(k): _stringify_int_keys(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_stringify_int_keys(v) for v in obj]
    return obj


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact integer verifier for H(3,4) 21-block equitable partition impossibility."
    )
    parser.add_argument("--check", action="store_true", help="Verify certificate.json against live recomputation.")
    parser.add_argument("--write-cert", action="store_true", help="Write deterministic certificate.json.")
    parser.add_argument("--json", action="store_true", help="Print canonical certificate JSON to stdout.")
    args = parser.parse_args(argv)

    cert = _stringify_int_keys(build_certificate())
    cert_text = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")

    if args.write_cert:
        with open(cert_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(cert_text)

    if args.check:
        if not os.path.exists(cert_path):
            raise FileNotFoundError("certificate.json does not exist; run with --write-cert first")
        with open(cert_path, "r", encoding="utf-8") as fh:
            existing = fh.read()
        if existing != cert_text:
            raise ValueError("certificate.json does not match live exact recomputation")

    if args.json:
        sys.stdout.write(cert_text)
    elif not args.write_cert:
        sys.stdout.write(
            "PASS hamming_h34_equitable_verify: IMPOSSIBLE "
            "(universal_min_3div=48 vs target=24; enum=45+2+16=63; k3=186/186; std_gc=11/77/89/48)\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
