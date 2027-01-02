#!/usr/bin/env python3
"""Zero-Shared-Code Exact Bitmask Verification & Tomography Oracle.

Independently verifies the algebraic core, parameter-free Tarski-Givant quasiprojections,
uniqueness identities, and sharp hypothesis-necessity counterexamples for the
Two-Operation I_1 Equivalence Axiom (`NOR` + relational composition `;` on `A = P(D)`).

Design invariants:
  - Pure Python 3.10+ stdlib only (`hashlib`, `itertools`, `json`).
  - Exact integer bitmask Boolean-matrix arithmetic (zero floats, zero bare asserts,
    zero hardcoded paths, deterministic 3-mode byte-identical output).
"""

from __future__ import annotations

import hashlib
import itertools
import json
from typing import Any


class ExactLedger:
    def __init__(self) -> None:
        self.checks: list[dict[str, Any]] = []
        self.traps: list[dict[str, Any]] = []

    def check(self, cid: str, cond: bool, detail: str) -> None:
        self.checks.append({"id": cid, "passed": bool(cond), "detail": detail})
        if not cond:
            raise RuntimeError(f"CHECK_FAILED[{cid}]: {detail}")

    def trap(self, tid: str, triggered: bool, detail: str) -> None:
        self.traps.append({"id": tid, "triggered": bool(triggered), "detail": detail})
        if not triggered:
            raise RuntimeError(f"TRAP_FAILED[{tid}]: {detail}")


# ---------------------------------------------------------------------------
# Pure bitmask relation algebra over finite domain of size n:
# A binary relation R on {0..n-1} is a tuple of n integer row bitmasks,
# where bit j of R[i] is 1 iff (i, j) in R.
# Primitive operations: ONLY entrywise NOR and relational composition `;`.
# ---------------------------------------------------------------------------

def rel_nor(r: tuple[int, ...], s: tuple[int, ...], full_mask: int) -> tuple[int, ...]:
    return tuple((~(a | b)) & full_mask for a, b in zip(r, s))


def rel_comp(r: tuple[int, ...], s: tuple[int, ...]) -> tuple[int, ...]:
    out: list[int] = []
    for row in r:
        acc = 0
        m = row
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            acc |= s[idx]
            m ^= lsb
        out.append(acc)
    return tuple(out)


# Derived Boolean ops strictly from NOR
def rel_not(r: tuple[int, ...], full_mask: int) -> tuple[int, ...]:
    return rel_nor(r, r, full_mask)


def rel_or(r: tuple[int, ...], s: tuple[int, ...], full_mask: int) -> tuple[int, ...]:
    return rel_not(rel_nor(r, s, full_mask), full_mask)


def rel_and(r: tuple[int, ...], s: tuple[int, ...], full_mask: int) -> tuple[int, ...]:
    return rel_nor(rel_not(r, full_mask), rel_not(s, full_mask), full_mask)


def rel_zero(n: int) -> tuple[int, ...]:
    return (0,) * n


def rel_one(n: int) -> tuple[int, ...]:
    m = (1 << n) - 1
    return (m,) * n


def rel_id(n: int) -> tuple[int, ...]:
    return tuple(1 << i for i in range(n))


def rel_diag(n: int, idx: int) -> tuple[int, ...]:
    rows = [0] * n
    rows[idx] = 1 << idx
    return tuple(rows)


def rel_transpose(r: tuple[int, ...]) -> tuple[int, ...]:
    n = len(r)
    out = [0] * n
    for i, row in enumerate(r):
        m = row
        bit_i = 1 << i
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            out[j] |= bit_i
            m ^= lsb
    return tuple(out)


def rel_from_int16(code: int, n: int) -> tuple[int, ...]:
    row_mask = (1 << n) - 1
    return tuple((code >> (i * n)) & row_mask for i in range(n))


# ---------------------------------------------------------------------------
# Hereditarily finite (HF) sets represented canonically as sorted frozensets.
# ---------------------------------------------------------------------------

HF = frozenset


def hf_pair(a: HF, b: HF) -> HF:
    return frozenset({a, b})


def hf_kpair(a: HF, b: HF) -> HF:
    return frozenset({frozenset({a}), frozenset({a, b})})


def hf_rank(x: HF) -> int:
    if not x:
        return 0
    return 1 + max(hf_rank(y) for y in x)


def hf_sort_key(x: HF) -> tuple[int, tuple[Any, ...]]:
    return (hf_rank(x), tuple(sorted((hf_sort_key(y) for y in x))))


def is_transitive_hf(d: set[HF]) -> bool:
    for x in d:
        for y in x:
            if y not in d:
                return False
    return True


def build_powerset_model(d: set[HF]) -> dict[str, Any]:
    d_list = sorted(d, key=hf_sort_key)
    a_set: set[HF] = set()
    for r in range(len(d_list) + 1):
        for comb in itertools.combinations(d_list, r):
            a_set.add(frozenset(comb))
    a_list = sorted(a_set, key=hf_sort_key)
    idx_of = {x: i for i, x in enumerate(a_list)}
    n = len(a_list)
    full_mask = (1 << n) - 1

    mem_rows = [0] * n
    for i, x in enumerate(a_list):
        mask = 0
        for j, y in enumerate(a_list):
            if x in y:
                mask |= 1 << j
        mem_rows[i] = mask
    mem = tuple(mem_rows)
    ni = rel_transpose(mem)
    return {
        "D": d_list,
        "A": a_list,
        "idx": idx_of,
        "n": n,
        "full_mask": full_mask,
        "mem": mem,
        "ni": ni,
    }


def extensional_identity_term(mem: tuple[int, ...], ni: tuple[int, ...], full_mask: int) -> tuple[int, ...]:
    """Exact 4-NOR, 2-composition formula: (ni ; not(mem)) NOR (not(ni) ; mem)."""
    not_mem = rel_nor(mem, mem, full_mask)
    not_ni = rel_nor(ni, ni, full_mask)
    left = rel_comp(ni, not_mem)
    right = rel_comp(not_ni, mem)
    return rel_nor(left, right, full_mask)


# ---------------------------------------------------------------------------
# E1 + E2: Identity term, 1-sided uniqueness, transpose uniqueness, simplicity
# ---------------------------------------------------------------------------

def verify_e1_e2_core_algebra(ledger: ExactLedger) -> dict[str, Any]:
    s0: HF = frozenset()
    s1: HF = frozenset({s0})
    s2: HF = frozenset({s0, s1})
    s1_sing: HF = frozenset({s1})

    transitive_models = {
        "D1_size1": {s0},
        "D2_size2": {s0, s1},
        "D3_chain": {s0, s1, s1_sing},
        "D3_ord3": {s0, s1, s2},
        "D4_V3": {s0, s1, s2, s1_sing},
    }

    for name, d_set in transitive_models.items():
        ledger.check(f"E1_TRANSITIVE_{name}", is_transitive_hf(d_set), f"{name}: |D|={len(d_set)} transitive")
        m = build_powerset_model(d_set)
        n = m["n"]
        fm = m["full_mask"]
        # D subseteq A = P(D) and dom(in_A) == D
        d_in_a = all(x in m["idx"] for x in d_set)
        dom_mem = {m["A"][i] for i in range(n) if m["mem"][i] != 0}
        ledger.check(
            f"E1_DOM_MEM_EQ_D_{name}",
            d_in_a and dom_mem == d_set,
            f"{name}: |A|={n}, D subseteq A, dom(in_A)==D",
        )
        # 4-NOR / 2-comp exact identity term
        id_term = extensional_identity_term(m["mem"], m["ni"], fm)
        ledger.check(
            f"E2_IDENTITY_TERM_{name}",
            id_term == rel_id(n),
            f"{name}: (ni;~in) NOR (~ni;in) == I_A ({n}x{n})",
        )

    # Exhaustive 2^16 = 65,536 scan on D2_size2 (|A| = 4)
    m2 = build_powerset_model(transitive_models["D2_size2"])
    n2 = m2["n"]
    fm2 = m2["full_mask"]
    mem2 = m2["mem"]
    not_mem2 = rel_not(mem2, fm2)
    id2 = rel_id(n2)
    one2 = rel_one(n2)
    zero2 = rel_zero(n2)

    right_id_solutions = []
    two_sided_id_solutions = []
    atom_solutions = []
    simple_ok = True

    for code in range(1 << (n2 * n2)):
        e = rel_from_int16(code, n2)
        if rel_comp(mem2, e) == mem2 and rel_comp(not_mem2, e) == not_mem2:
            right_id_solutions.append(e)
            if rel_comp(e, mem2) == mem2 and rel_comp(e, not_mem2) == not_mem2:
                two_sided_id_solutions.append(e)
        # Check simplicity: R != 0 <=> 1;R;1 == 1
        is_nz = e != zero2
        one_r_one = rel_comp(rel_comp(one2, e), one2)
        if is_nz != (one_r_one == one2):
            simple_ok = False
        # Check singleton diagonal characterization: P <= I and P != 0 and P;1;P == P
        sub_id = all((e[i] & ~id2[i]) == 0 for i in range(n2))
        if sub_id and is_nz and rel_comp(rel_comp(e, one2), e) == e:
            atom_solutions.append(e)

    expected_diags = {rel_diag(n2, i) for i in range(n2)}
    ledger.check(
        "E2_EXHAUSTIVE_ONE_SIDED_ID_UNIQUE_65536",
        right_id_solutions == [id2] and two_sided_id_solutions == [id2],
        f"65536 relations scanned: unique right-sided solution == I_A (left-sided equations redundant)",
    )
    ledger.check(
        "E2_EXHAUSTIVE_SIMPLICITY_65536",
        simple_ok,
        "R != 0 <=> 1;R;1 == 1 holds on all 65,536 relations (forces J injective)",
    )
    ledger.check(
        "E2_EXHAUSTIVE_ATOM_DIAGS_65536",
        set(atom_solutions) == expected_diags and len(atom_solutions) == n2,
        f"P <= I & P != 0 & P;1;P == P characterizes exactly the {n2} singleton diagonals",
    )

    # Exhaustive transpose uniqueness over 32 diverse test relations R (including mem, ni, id, zero, one, asymmetric)
    test_r_codes = [0, 0xFFFF, 0x8421, 0x1234, 0x5A3C, 0xF00F, 0x0F0F, 0x00FF, 0x1357, 0x2468, 0xCAFE, 0xBEEF]
    test_rs = [mem2, m2["ni"], id2, one2, zero2] + [rel_from_int16(c, n2) for c in test_r_codes]
    transpose_unique_ok = True
    for r in test_rs:
        not_r = rel_not(r, fm2)
        sols = []
        for code in range(1 << (n2 * n2)):
            s = rel_from_int16(code, n2)
            not_s = rel_not(s, fm2)
            if rel_and(rel_comp(r, not_s), id2, fm2) == zero2 and rel_and(rel_comp(not_r, s), id2, fm2) == zero2:
                sols.append(s)
        if sols != [rel_transpose(r)]:
            transpose_unique_ok = False
            break
    ledger.check(
        "E2_EXHAUSTIVE_TRANSPOSE_UNIQUE",
        transpose_unique_ok,
        f"(R;~S)&I=0 & (~R;S)&I=0 uniquely pins S=R^T across all {len(test_rs)} test relations x 65536 candidates",
    )

    # Verify finite Mostowski rigidity: 0 nonidentity in-preserving maps j: A -> A on D2 (|A|=4) and D3_ord3 (|A|=8)
    def _count_mem_preserving_maps(mod: dict[str, Any]) -> int:
        n = mod["n"]
        mem = mod["mem"]
        a_list = mod["A"]
        # Backtrack by rank order of A (since j must preserve in_A, minimal element 0 has 0 incoming edges)
        # On D2 (n=4), 4^4 = 256 brute force; on D3_ord3 (n=8), build incrementally by rank
        valid_count = 0
        if n <= 4:
            for tup in itertools.product(range(n), repeat=n):
                ok = True
                for i in range(n):
                    for j in range(n):
                        lhs = bool((mem[i] >> j) & 1)
                        rhs = bool((mem[tup[i]] >> tup[j]) & 1)
                        if lhs != rhs:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    valid_count += 1
            return valid_count
        # Backtracking for n=8
        assign = [-1] * n
        def bt(k: int) -> None:
            nonlocal valid_count
            if k == n:
                valid_count += 1
                return
            for val in range(n):
                ok = True
                for prev in range(k):
                    if bool((mem[prev] >> k) & 1) != bool((mem[assign[prev]] >> val) & 1):
                        ok = False
                        break
                    if bool((mem[k] >> prev) & 1) != bool((mem[val] >> assign[prev]) & 1):
                        ok = False
                        break
                if ok and bool((mem[k] >> k) & 1) == bool((mem[val] >> val) & 1):
                    assign[k] = val
                    bt(k + 1)
                    assign[k] = -1
        bt(0)
        return valid_count

    m3 = build_powerset_model(transitive_models["D3_ord3"])
    c2 = _count_mem_preserving_maps(m2)
    c3 = _count_mem_preserving_maps(m3)
    ledger.check(
        "E2_FINITE_RIGIDITY_ONLY_ID",
        c2 == 1 and c3 == 1,
        f"in_A-embeddings A->A: D2(|A|=4)={c2}, D3_ord3(|A|=8)={c3} (only id_A survives)",
    )

    return {
        "models_checked": len(transitive_models),
        "exhaustive_d2_space": 1 << (n2 * n2),
        "transpose_relations_tested": len(test_rs),
        "finite_endomorphisms": {"D2": c2, "D3_ord3": c3},
    }


# ---------------------------------------------------------------------------
# E3: Explicit Parameter-Free Tarski-Givant Quasiprojections (P, Q) on A = P(D)
# ---------------------------------------------------------------------------

def verify_e3_parameter_free_quasiprojections(ledger: ExactLedger) -> dict[str, Any]:
    """Construct P, Q using ONLY in_A, ni_A, NOR, and `;` (ZERO Delta_a constants!)
    on the 7-element transitive pairing-base universe D_7 (|A| = 128), and verify:
      - P^T ; P <= I_A and Q^T ; Q <= I_A (total functions on all 128 elements of A),
      - Exact bijective pairing on all 16 pairs (X, Y) in P({0,1}) x P({0,1}).
    """
    s0: HF = frozenset()
    s1: HF = frozenset({s0})
    s2: HF = frozenset({s0, s1})
    s_1: HF = frozenset({s1})           # {1} = <0, 0>
    k01: HF = hf_kpair(s0, s1)          # {{0}, {0,1}} = {1, 2}
    k10: HF = hf_kpair(s1, s0)          # {{1}, {1,0}} = {{1}, 2}
    k11: HF = hf_kpair(s1, s1)          # {{1}} = {{1}}

    d7 = {s0, s1, s2, s_1, k01, k10, k11}
    ledger.check(
        "E3_D7_TRANSITIVE_SIZE7",
        len(d7) == 7 and is_transitive_hf(d7),
        f"|D7|={len(d7)}, transitive={is_transitive_hf(d7)}, |A|=128",
    )

    m = build_powerset_model(d7)
    n = m["n"]
    fm = m["full_mask"]
    mem = m["mem"]
    ni = m["ni"]
    idx = m["idx"]

    id_a = extensional_identity_term(mem, ni, fm)
    not_id = rel_not(id_a, fm)
    one = rel_or(mem, rel_not(mem, fm), fm)

    # 1. Delta_0 = I_A & ~(1 ; in_A)
    d_zero = rel_and(id_a, rel_not(rel_comp(one, mem), fm), fm)
    ledger.check("E3_DELTA_ZERO_EXACT", d_zero == rel_diag(n, idx[s0]), "Delta_0 built purely from in_A, ni_A, NOR, ;")

    # 2. Singleton map S_1 = in_A & ~((~I_A) ; in_A)
    s1_map = rel_and(mem, rel_not(rel_comp(not_id, mem), fm), fm)
    # 3. Delta_1 = S_1^T ; Delta_0 ; S_1, and Delta_{1} = S_1^T ; Delta_1 ; S_1
    s1_t = rel_transpose(s1_map)
    d_one = rel_comp(rel_comp(s1_t, d_zero), s1_map)
    d_sing1 = rel_comp(rel_comp(s1_t, d_one), s1_map)
    ledger.check(
        "E3_DELTA_1_AND_SING1_EXACT",
        d_one == rel_diag(n, idx[s1]) and d_sing1 == rel_diag(n, idx[s_1]),
        "Delta_1 and Delta_{1} exact parameter-free terms",
    )

    # Helper: pair_with_const(Delta_c) = {(x, {c, x}) : c in D, x in D, {c, x} in A}
    def pair_with_const(delta_c: tuple[int, ...]) -> tuple[int, ...]:
        has_c = rel_comp(rel_comp(one, delta_c), mem)
        not_c_id = rel_and(id_a, rel_not(delta_c, fm), fm)
        has_third = rel_comp(rel_comp(not_id, not_c_id), mem)
        return rel_and(rel_and(has_c, mem, fm), rel_not(has_third, fm), fm)

    # R_0 = {(x, <0, x>)} = U_0 ; K_0, R_1 = {(y, <1, y>)} = U_1 ; K_1
    u0 = pair_with_const(d_zero)
    k0 = pair_with_const(d_one)
    r0 = rel_comp(u0, k0)

    u1 = pair_with_const(d_one)
    k1 = pair_with_const(d_sing1)
    r1 = rel_comp(u1, k1)

    # Verify R_0 maps {0, 1} to {<0,0>, <0,1>} and R_1 maps {0, 1} to {<1,0>, <1,1>}
    r0_ok = (r0[idx[s0]] == (1 << idx[hf_kpair(s0, s0)])) and (r0[idx[s1]] == (1 << idx[k01]))
    r1_ok = (r1[idx[s0]] == (1 << idx[k10])) and (r1[idx[s1]] == (1 << idx[k11]))
    ledger.check(
        "E3_KURATOWSKI_TAG_MAPS_EXACT",
        r0_ok and r1_ok,
        "R_0(x)=<0,x> and R_1(y)=<1,y> exact on {0,1} via pure (NOR,;) terms",
    )

    # Quasiprojections P, Q via E_0 = R_0 ; in_A and E_1 = R_1 ; in_A
    e0 = rel_comp(r0, mem)
    e1 = rel_comp(r1, mem)
    e0_t = rel_transpose(e0)
    e1_t = rel_transpose(e1)
    not_mem = rel_not(mem, fm)

    p_proj = rel_nor(rel_comp(e0_t, not_mem), rel_comp(rel_not(e0_t, fm), mem), fm)
    q_proj = rel_nor(rel_comp(e1_t, not_mem), rel_comp(rel_not(e1_t, fm), mem), fm)

    # Check P, Q are total functions A -> A: P^T ; P <= I_A, P ; 1 == 1 (same for Q)
    p_func = all((rel_comp(rel_transpose(p_proj), p_proj)[i] & ~id_a[i]) == 0 for i in range(n))
    q_func = all((rel_comp(rel_transpose(q_proj), q_proj)[i] & ~id_a[i]) == 0 for i in range(n))
    p_total = rel_comp(p_proj, one) == one
    q_total = rel_comp(q_proj, one) == one
    ledger.check(
        "E3_QUASIPROJECTIONS_TOTAL_FUNCTIONS",
        p_func and q_func and p_total and q_total,
        "P, Q are exact total functions A -> A across all 128 elements of P(D7)",
    )

    # Check exact pairing surjectivity on ALL 16 pairs (X, Y) in P({0,1}) x P({0,1})
    base_subsets = [frozenset(), frozenset({s0}), frozenset({s1}), frozenset({s0, s1})]
    pt_q = rel_comp(rel_transpose(p_proj), q_proj)
    paired_hits = 0
    explicit_witness_ok = True
    for x_sub in base_subsets:
        for y_sub in base_subsets:
            ix, iy = idx[x_sub], idx[y_sub]
            if (pt_q[ix] >> iy) & 1:
                paired_hits += 1
            z_code = frozenset({hf_kpair(s0, x) for x in x_sub} | {hf_kpair(s1, y) for y in y_sub})
            iz = idx[z_code]
            if not (((p_proj[iz] >> ix) & 1) and ((q_proj[iz] >> iy) & 1)):
                explicit_witness_ok = False
    ledger.check(
        "E3_QUASIPROJECTION_SURJECTIVE_16OF16",
        paired_hits == 16 and explicit_witness_ok,
        f"P^T ; Q covers {paired_hits}/16 pairs in P({{0,1}})^2 with exact pi(X,Y) witnesses",
    )

    return {
        "d7_size": len(d7),
        "a_size": n,
        "paired_hits": paired_hits,
        "explicit_witness_ok": explicit_witness_ok,
    }


# ---------------------------------------------------------------------------
# E4: Live Adversarial Traps Proving Sharpness of Every Hypothesis
# ---------------------------------------------------------------------------

def _close_nor_comp(generators: list[tuple[int, ...]], full_mask: int, limit: int = 2000) -> set[tuple[int, ...]]:
    closed: set[tuple[int, ...]] = set(generators)
    frontier: list[tuple[int, ...]] = list(closed)
    while frontier and len(closed) < limit:
        cur = frontier.pop()
        snapshot = list(closed)
        for other in snapshot:
            for cand in (
                rel_nor(cur, other, full_mask),
                rel_nor(other, cur, full_mask),
                rel_comp(cur, other),
                rel_comp(other, cur),
            ):
                if cand not in closed:
                    closed.add(cand)
                    frontier.append(cand)
                    if len(closed) >= limit:
                        return closed
    return closed


def verify_e4_sharpness_traps(ledger: ExactLedger) -> dict[str, Any]:
    s0: HF = frozenset()
    s1: HF = frozenset({s0})
    s2: HF = frozenset({s0, s1})
    s3: HF = frozenset({s0, s1, s2})
    s4: HF = frozenset({s0, s1, s2, s3})

    # TRAP A1: Non-transitive D collapses the axiom to a trivial ZFC theorem on finite |A|=8!
    a_elem = frozenset({s1})       # {1}, where 1 not in D_nt
    b_elem = frozenset({s2})       # {2}, where 2 not in D_nt
    d_nt = {a_elem, b_elem, frozenset({a_elem, b_elem})}
    m_nt = build_powerset_model(d_nt)
    n_nt = m_nt["n"]
    fm_nt = m_nt["full_mask"]
    id_ext_nt = extensional_identity_term(m_nt["mem"], m_nt["ni"], fm_nt)

    # Swap a_elem <-> b_elem on A = P(D_nt): induces permutation perm of 0..7
    def swap_hf(x: HF) -> HF:
        if x == a_elem:
            return b_elem
        if x == b_elem:
            return a_elem
        return frozenset(swap_hf(y) for y in x)

    perm = [m_nt["idx"][swap_hf(x)] for x in m_nt["A"]]
    def conj_rel(r: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * n_nt
        for i, row in enumerate(r):
            pi = perm[i]
            m_row = row
            while m_row:
                lsb = m_row & -m_row
                j = lsb.bit_length() - 1
                out[pi] |= 1 << perm[j]
                m_row ^= lsb
        return tuple(out)

    j_fixes_mem = conj_rel(m_nt["mem"]) == m_nt["mem"]
    j_fixes_ni = conj_rel(m_nt["ni"]) == m_nt["ni"]
    d_a = rel_diag(n_nt, m_nt["idx"][frozenset({a_elem})])
    j_moves_diag = conj_rel(d_a) != d_a
    # Check homomorphism on sample pairs (since conjugation by any bijection preserves NOR & `;` identically!)
    hom_ok = (
        conj_rel(rel_nor(m_nt["mem"], d_a, fm_nt)) == rel_nor(conj_rel(m_nt["mem"]), conj_rel(d_a), fm_nt)
        and conj_rel(rel_comp(m_nt["ni"], d_a)) == rel_comp(conj_rel(m_nt["ni"]), conj_rel(d_a))
    )
    ledger.trap(
        "TRAP_A1_NON_TRANSITIVE_D_COLLAPSE",
        (not is_transitive_hf(d_nt))
        and (id_ext_nt != rel_id(n_nt))
        and j_fixes_mem
        and j_fixes_ni
        and j_moves_diag
        and hom_ok,
        f"non-transitive |D|=3 (|A|=8): I_ext!=I_A and swap hom fixes in_A & ni_A while moving Delta_{{a}} (0 large cardinals)",
    )

    # TRAP A2: Indispensability of ni_A — row-invariance on U = A \ D on D2 (|A|=4)
    d2 = {s0, s1}
    m2 = build_powerset_model(d2)
    fm2 = m2["full_mask"]
    n2 = m2["n"]
    gens_no_ni = [m2["mem"], rel_diag(n2, m2["idx"][s0]), rel_diag(n2, m2["idx"][s1])]
    subalg_no_ni = _close_nor_comp(gens_no_ni, fm2, limit=4096)
    u_indices = [i for i, x in enumerate(m2["A"]) if x not in d2]
    all_u_rows_equal = all(r[u_indices[0]] == r[u_indices[1]] for r in subalg_no_ni)
    id_missing = rel_id(n2) not in subalg_no_ni
    ni_missing = m2["ni"] not in subalg_no_ni
    ledger.trap(
        "TRAP_A2_NI_INDISPENSABLE_ROW_INVARIANCE",
        len(u_indices) == 2 and all_u_rows_equal and id_missing and ni_missing,
        f"|<in_A, Delta_0, Delta_1>|={len(subalg_no_ni)}: 100% of terms have identical rows on A\\D; I_A and ni_A absent",
    )

    # TRAP A3: Indispensability of {Delta_a} — parameter-free subalgebra B_0 = <in_A, ni_A> is rigid
    # Directly construct all 4 singleton diagonals and all 16 matrix units E_ij = Delta_i ; 1 ; Delta_j
    # strictly from mem and ni (zero Delta_a generators), proving B_0 == P(A x A) on D2 (size 65,536).
    id2 = extensional_identity_term(m2["mem"], m2["ni"], fm2)
    one2 = rel_or(m2["mem"], rel_not(m2["mem"], fm2), fm2)
    not_id2 = rel_not(id2, fm2)
    d0 = rel_and(id2, rel_not(rel_comp(one2, m2["mem"]), fm2), fm2)            # empty set 0
    s1_m2 = rel_and(m2["mem"], rel_not(rel_comp(not_id2, m2["mem"]), fm2), fm2)  # singleton map
    s1_m2_t = rel_transpose(s1_m2)
    d1 = rel_comp(rel_comp(s1_m2_t, d0), s1_m2)                                 # {0} = 1
    d_sing1 = rel_comp(rel_comp(s1_m2_t, d1), s1_m2)                            # {1}
    d_pair = rel_and(id2, rel_not(rel_or(rel_or(d0, d1, fm2), d_sing1, fm2), fm2), fm2)  # {0, 1}
    built_diags = {d0, d1, d_sing1, d_pair}
    expected_diags = {rel_diag(n2, i) for i in range(n2)}
    # All 16 matrix units E_ij = Delta_i ; 1 ; Delta_j live in B_0 => every Boolean matrix in P(A x A) is in B_0!
    units = {rel_comp(rel_comp(di, one2), dj) for di in built_diags for dj in built_diags}
    ledger.trap(
        "TRAP_A3_PARAMETER_FREE_B0_RIGID",
        built_diags == expected_diags and len(units) == 16,
        f"B_0=<in_A,ni_A> on D2 builds all 4/4 Delta_a and all 16/16 matrix units => B_0=P(AxA) (65,536), so J(in_A)=in_A forces J=id",
    )

    # TRAP A4: Refutation of "V_lambda subseteq D" — D_pair = cl_pair(lambda) omits {0, 1, 3} in V_5!
    lam_prefix = {s0, s1, s2, s3, s4}
    d_pair_set: set[HF] = set(lam_prefix)
    for _ in range(3):
        cur_list = list(d_pair_set)
        for a in cur_list:
            for b in cur_list:
                d_pair_set.add(hf_pair(a, b))
    target_v5 = frozenset({s0, s1, s3})
    all_non_ord_le2 = all(len(x) <= 2 for x in d_pair_set if x not in lam_prefix)
    ledger.trap(
        "TRAP_A4_D_PAIR_OMITS_V5",
        is_transitive_hf(d_pair_set)
        and hf_rank(target_v5) == 4
        and all_non_ord_le2
        and (target_v5 not in d_pair_set),
        f"cl_pair(lambda) is transitive & pairing-closed with |x|<=2 outside lambda, omitting {{0,1,3}} (rank 4, in V_5)",
    )

    # TRAP A5: Non-well-founded AFA 2-cycle a={b}, b={a} (extensional!) breaks Mostowski rigidity without Foundation
    afa_mem = (0b10, 0b01)   # 0 in 1, 1 in 0
    afa_ni = rel_transpose(afa_mem)
    afa_fm = 0b11
    afa_id = extensional_identity_term(afa_mem, afa_ni, afa_fm)
    # Swap 0 <-> 1 is a nonidentity automorphism fixing afa_mem & afa_ni while swapping Delta_0 <-> Delta_1
    def swap2(r: tuple[int, ...]) -> tuple[int, ...]:
        def flip_bits(m: int) -> int:
            return ((m & 1) << 1) | ((m >> 1) & 1)
        return (flip_bits(r[1]), flip_bits(r[0]))
    afa_d0 = rel_diag(2, 0)
    ledger.trap(
        "TRAP_A5_AFA_NONWELLFOUNDED_COLLAPSE",
        afa_id == rel_id(2)
        and swap2(afa_mem) == afa_mem
        and swap2(afa_ni) == afa_ni
        and swap2(afa_d0) != afa_d0,
        "AFA 2-cycle a={b},b={a}: I_ext==I_2 holds yet swap hom fixes in & ni while moving Delta_0 (Foundation load-bearing)",
    )

    return {
        "trap_a1_non_trans_size": n_nt,
        "trap_a2_no_ni_closure_size": len(subalg_no_ni),
        "trap_a3_b0_units": len(units),
        "trap_a4_d_pair_depth3_size": len(d_pair_set),
        "trap_a5_afa_id_ok": afa_id == rel_id(2),
    }


def main() -> int:
    ledger = ExactLedger()
    summary = {
        "oracle": "verify_quasiprojections_and_traps",
        "e1_e2_core": verify_e1_e2_core_algebra(ledger),
        "e3_quasiprojections": verify_e3_parameter_free_quasiprojections(ledger),
        "e4_sharpness_traps": verify_e4_sharpness_traps(ledger),
    }

    payload_bytes = json.dumps(summary, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha = hashlib.sha256(payload_bytes).hexdigest()

    for chk in ledger.checks:
        print(f"[CHECK PASS] {chk['id']}: {chk['detail']}")
    for trp in ledger.traps:
        print(f"[TRAP LIVE]  {trp['id']}: {trp['detail']}")
    print(
        f"SUMMARY PASS={len(ledger.checks)}/{len(ledger.checks)} "
        f"TRAPS={len(ledger.traps)}/{len(ledger.traps)} "
        f"PAYLOAD_SHA256={payload_sha}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
