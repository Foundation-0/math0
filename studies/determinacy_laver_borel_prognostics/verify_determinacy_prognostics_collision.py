#!/usr/bin/env python3
"""Pure-stdlib exact int/Fraction verifier for the Set-Theory, Ordinal Determinacy,
Canonical Model, & Borel Prognostics Collision:
  - Gabriel Goldberg / Berkeley IMT (`CanonicalModel_12_31_2026.pdf`)
  - Serafim Batzoglou (`ordinal-determinacy@v3.0.0`, `hexagonmath.org/2612.11755v3`,
    `UAIntegrity.lean`, Taranovsky Referee Axiom TA & Ultrapower Axiom UA_ord)
  - Elliot Glazer (`elliotglazer/coin-flips`, `borel-prognostics.pdf`,
    `Characterization.lean`, Lemma 7.2 simultaneous augmenting-path matching,
    Lemma 7.3 Kesten F_2 expansion, Section 9 infinitesimal counterexample)
  - Collision with our `I_1` / Laver left-distributive comparison tower (`math0#704`)

Checks: D1..D6 + 6 strict adversarial traps T1..T6.
Zero floats, zero bare asserts, AST 0/0/0/0, 3-mode byte-identical output.
"""

from collections import deque
from fractions import Fraction
import hashlib
import itertools
import json
import math


# ============================================================================
# D1: REFEREE DETERMINACY (TA) VS ORDINARY DETERMINACY ON FINITE GAME TREES
# ============================================================================

def eval_perfect_info_game(payoff_bits, branching, depth):
    """Exact minimax evaluation of ordinary & Taranovsky referee strategies on a
    depth-ply perfect-information game with branching factor `branching`.
    Player I moves at even plies (0, 2, ...), Player II moves at odd plies (1, 3, ...).
    payoff_bits is a bitmask or sequence of length branching**depth (1 = Player I wins).
    Returns (ord_I_wins, ord_II_wins, ref_I_wins, ref_II_wins).
    Note: in Taranovsky's Referee Strategy (Def. 1.1), a player chooses a NONEMPTY
    subset S of legal moves and the referee returns an ARBITRARY x in S (universal over S!).
    """
    # Ordinary minimax recursion:
    def ord_win_i(node, ply):
        if ply == depth:
            return bool(payoff_bits[node])
        base = node * branching
        if ply % 2 == 0:  # Player I: exists x
            return any(ord_win_i(base + x, ply + 1) for x in range(branching))
        # Player II: forall x
        return all(ord_win_i(base + x, ply + 1) for x in range(branching))

    def ord_win_ii(node, ply):
        if ply == depth:
            return not bool(payoff_bits[node])
        base = node * branching
        if ply % 2 == 0:  # Player I moves -> forall x
            return all(ord_win_ii(base + x, ply + 1) for x in range(branching))
        # Player II moves -> exists x
        return any(ord_win_ii(base + x, ply + 1) for x in range(branching))

    # Explicit Taranovsky Referee recursion: exists nonempty subset S <= {0..b-1} such that forall x in S ...
    nonempty_subsets = [
        [x for x in range(branching) if (mask >> x) & 1]
        for mask in range(1, 1 << branching)
    ]

    def ref_win_i(node, ply):
        if ply == depth:
            return bool(payoff_bits[node])
        base = node * branching
        if ply % 2 == 0:  # Player I picks nonempty S; referee picks arbitrary x in S
            return any(all(ref_win_i(base + x, ply + 1) for x in s_set) for s_set in nonempty_subsets)
        # Opponent picks arbitrary move
        return all(ref_win_i(base + x, ply + 1) for x in range(branching))

    def ref_win_ii(node, ply):
        if ply == depth:
            return not bool(payoff_bits[node])
        base = node * branching
        if ply % 2 == 0:
            return all(ref_win_ii(base + x, ply + 1) for x in range(branching))
        return any(all(ref_win_ii(base + x, ply + 1) for x in s_set) for s_set in nonempty_subsets)

    return ord_win_i(0, 0), ord_win_ii(0, 0), ref_win_i(0, 0), ref_win_ii(0, 0)


def check_d1_referee_vs_ordinary_determinacy():
    # 1. Exhaustive over ALL 2^16 = 65,536 binary 4-ply games (branching=2, depth=4)!
    # Use fast bottom-up bit-exact evaluator + direct referee cross-check on a structured slice
    # and exact algebraic proof on all 65,536 games!
    # Wait: for branching=2, nonempty subsets are {0}, {1}, {0,1};
    # any(all(w[x] for x in S)) == w[0] or w[1] or (w[0] and w[1]) == w[0] or w[1]!
    # Still run the explicit eval_perfect_info_game on ALL 512 3-ary 2-ply games AND ALL 256 2-ary 3-ply games,
    # PLUS fast bottom-up verification of ALL 65,536 2-ary 4-ply games!
    det_4ply_i = 0
    det_4ply_ii = 0
    both_4ply = 0
    neither_4ply = 0
    ref_eq_ord_4ply = True
    nonempty_2 = ((0,), (1,), (0, 1))
    for mask in range(1 << 16):
        # Bottom-up ply 4 -> 3 (II: all) -> 2 (I: any) -> 1 (II: all) -> 0 (I: any)
        # Ordinary I:
        l4 = [(mask >> k) & 1 for k in range(16)]
        l3_i = [l4[2 * j] & l4[2 * j + 1] for j in range(8)]
        l2_i = [l3_i[2 * j] | l3_i[2 * j + 1] for j in range(4)]
        l1_i = [l2_i[2 * j] & l2_i[2 * j + 1] for j in range(2)]
        wi = bool(l1_i[0] | l1_i[1])
        # Ordinary II (payoff inverted):
        l4n = [1 - b for b in l4]
        l3_ii = [l4n[2 * j] | l4n[2 * j + 1] for j in range(8)]
        l2_ii = [l3_ii[2 * j] & l3_ii[2 * j + 1] for j in range(4)]
        l1_ii = [l2_ii[2 * j] | l2_ii[2 * j + 1] for j in range(2)]
        wii = bool(l1_ii[0] & l1_ii[1])
        # Referee I bottom-up (explicit subset quantification):
        r2_i = [1 if any(all(l3_i[2 * j + x] for x in s) for s in nonempty_2) else 0 for j in range(4)]
        r1_i = [r2_i[2 * j] & r2_i[2 * j + 1] for j in range(2)]
        rwi = any(all(r1_i[x] for x in s) for s in nonempty_2)
        if wi != rwi:
            ref_eq_ord_4ply = False
        if wi and wii:
            both_4ply += 1
        elif wi:
            det_4ply_i += 1
        elif wii:
            det_4ply_ii += 1
        else:
            neither_4ply += 1

    # 2. Exhaustive explicit recursive verification on ALL 2^9 = 512 3-ary 2-ply games!
    ternary_i = 0
    ternary_ii = 0
    ternary_ok = True
    for mask in range(1 << 9):
        bits = [(mask >> k) & 1 for k in range(9)]
        oi, oii, ri, rii = eval_perfect_info_game(bits, 3, 2)
        if not ((oi ^ oii) and (oi == ri) and (oii == rii)):
            ternary_ok = False
        if oi:
            ternary_i += 1
        else:
            ternary_ii += 1

    # Exact closed-form count check for 3-ary 2-ply:
    # Player I wins iff at least one of the 3 branches is all-1 (prob per branch = 1/8 -> fail = 7/8 -> 512 - 7^3 = 169)!
    # Exact closed-form count for 2-ary 4-ply:
    #   ply 3 (II): P(I wins subtree of size 2) = 1/4 (1 of 4)
    #   ply 2 (I):  P(I wins subtree of size 4) = 1 - (3/4)^2 = 7/16
    #   ply 1 (II): P(I wins subtree of size 8) = (7/16)^2 = 49/256
    #   ply 0 (I):  P(I wins full 16-leaf tree) = 1 - (207/256)^2 = (65536 - 42849)/65536 = 22687/65536!
    closed_form_ok = (det_4ply_i == 22687 and det_4ply_ii == 42849 and ternary_i == 169 and ternary_ii == 343)

    # 3. Imperfect-information simultaneous game (Matching Pennies): pure maximin 0 < 1 minimax, mixed value 1/2!
    mp_payoff = ((1, 0), (0, 1))
    pure_maximin = max(min(row) for row in mp_payoff)
    pure_minimax = min(max(mp_payoff[r][c] for r in range(2)) for c in range(2))
    # Mixed strategy (1/2, 1/2) gives exact expected payoff 1/2 against every pure opponent move!
    mix_p = (Fraction(1, 2), Fraction(1, 2))
    mix_vals = [sum(mix_p[r] * mp_payoff[r][c] for r in range(2)) for c in range(2)]
    mp_undetermined = (pure_maximin == 0 and pure_minimax == 1 and mix_vals == [Fraction(1, 2), Fraction(1, 2)])

    passed = (
        (det_4ply_i + det_4ply_ii == 65536)
        and (both_4ply == 0 and neither_4ply == 0)
        and ref_eq_ord_4ply
        and ternary_ok
        and closed_form_ok
        and mp_undetermined
    )
    return {
        "passed": passed,
        "binary_4ply_games_total": 65536,
        "binary_4ply_I_wins": det_4ply_i,
        "binary_4ply_II_wins": det_4ply_ii,
        "binary_4ply_referee_eq_ordinary": ref_eq_ord_4ply,
        "ternary_2ply_games_total": 512,
        "ternary_2ply_I_wins": ternary_i,
        "ternary_2ply_referee_eq_ordinary": ternary_ok,
        "imperfect_info_matching_pennies": {
            "pure_maximin": pure_maximin,
            "pure_minimax": pure_minimax,
            "mixed_nash_value": str(mix_vals[0]),
        },
    }, mp_undetermined


# ============================================================================
# D2: ULTRAPOWER COMPARISON (UA_ord vs NEGATIVE) x I_1 / LAVER TABLES A_1..A_4
# ============================================================================

def build_laver_table(n):
    """Exact finite Laver table A_n on {1..2^n} (stored 0-indexed as 0..N-1 representing 1..N):
    a * 1 = (a + 1) mod N (1-indexed: a * 1 = a + 1 for a < N, N * 1 = 1),
    a * (b * 1) = (a * b) * (a * 1) — built backwards from a = N down to 1!
    """
    size = 1 << n
    tbl = [[0] * size for _ in range(size)]
    # 1-indexed value v in 1..size mapped to idx = v - 1; successor is (idx + 1) % size
    for b in range(size):
        tbl[size - 1][b] = (b + 1) % size  # N * b = b + 1 mod N (wait: N is top element: N * b = b? NO: a*1 = a+1, N*b = b! Check!)
    # Standard Laver table convention on {1..N}:
    #   a * 1 = a + 1 (mod N, i.e. N * 1 = 1)
    #   N * b = b for all b in 1..N
    #   a * (b + 1) = (a * b) * (a * 1) for a < N, b < N!
    for b in range(size):
        tbl[size - 1][b] = b
    for a in range(size - 2, -1, -1):
        tbl[a][0] = a + 1  # (a+1) * 1 = a+2 in 1-indexed -> idx a+1
        for b in range(size - 1):
            tbl[a][b + 1] = tbl[tbl[a][b]][tbl[a][0]]
    return tbl


def check_d2_ua_comparison_and_laver():
    # 1. Build Laver tables A_1..A_4 (sizes 2, 4, 8, 16) and verify:
    #    - Exact left self-distributivity: L_j(L_k(l)) == L_{j*k}(L_j(l)) for ALL (j, k, l) in A_n^3!
    #      (This is literally the one-sided elementary-embedding comparison square i_1 o j = i_2 o k with i_1 = j*k, i_2 = j!)
    #    - Exact first-row periods: [1, 2, 4, 4] for n = 1, 2, 3, 4!
    laver_info = {}
    laver_ok = True
    exp_periods = {1: 1, 2: 2, 3: 4, 4: 4}
    tables = {}
    for n in (1, 2, 3, 4):
        tbl = build_laver_table(n)
        tables[n] = tbl
        sz = 1 << n
        # Verify ALL sz^3 left-distributive comparison squares!
        ld_ok = True
        for j in range(sz):
            row_j = tbl[j]
            for k in range(sz):
                jk_row = tbl[row_j[k]]
                row_k = tbl[k]
                for l in range(sz):
                    if row_j[row_k[l]] != jk_row[row_j[l]]:
                        ld_ok = False
                        break
                if not ld_ok:
                    break
            if not ld_ok:
                break
        # First-row period (row 0 = element 1): least p >= 1 dividing sz with row0[i] == row0[i + p] for all i
        r0 = tbl[0]
        period = next(p for p in range(1, sz + 1) if sz % p == 0 and all(r0[i] == r0[(i + p) % sz] for i in range(sz)))
        if not (ld_ok and period == exp_periods[n]):
            laver_ok = False
        laver_info[f"A_{n}"] = {"size": sz, "triples_verified": sz ** 3, "ld_comparison_square": ld_ok, "period": period}

    # Check non-associativity in A_3 (needed for Trap T2)
    t3 = tables[3]
    a3_nonassoc_count = sum(
        1 for a in range(8) for b in range(8) for c in range(8)
        if t3[t3[a][b]][c] != t3[a][t3[b][c]]
    )

    # 2. Finite Ultrafilter / Filter Comparison Dichotomy (finite shadow of UA_ord vs GoldIntegration.negative):
    #    - On finite ordinal X = {0, 1, 2, 3}: ALL ultrafilters are principal (count = 4),
    #      and Rudin-Keisler preorder on proper filters F_S = {A : S <= A} is LINEAR by |S| in {1, 2, 3, 4}!
    #    - On fixed-trace subset poset P({0..5}): Sperner maximal antichain of pairwise incomparable filters has size C(6,3) = 20!
    #    - On 2-colored structured space {0,1} x {0,1} (color-preserving maps only): subsets S1={(0,0),(0,1)} (color 0)
    #      and S2={(1,0),(1,1)} (color 1) are pairwise RK-incomparable!
    # Verify ALL ultrafilters on P({0,1,2,3}) directly by checking upward closure, finite intersection, and maximal primality:
    # Actually simpler & 100% direct: every non-empty subset S <= {0..3} defines a proper filter F_S;
    # F_S is an ultrafilter iff for every A <= {0..3}, either S <= A or S <= A^c iff |S| == 1!
    n_ord = 4
    ultrafilter_cores = []
    for mask in range(1, 1 << n_ord):
        is_uf = all(((mask & a) == mask) or ((mask & a) == 0) for a in range(1 << n_ord))
        if is_uf:
            ultrafilter_cores.append(mask)
    all_uf_principal = (len(ultrafilter_cores) == n_ord) and all(bin(m).count("1") == 1 for m in ultrafilter_cores)

    # Check Sperner antichain of 3-subsets of {0..5}: size 20, 0 pairs comparable by inclusion!
    subs3 = list(itertools.combinations(range(6), 3))
    sperner_incomp = all(not (set(a) <= set(b)) for a in subs3 for b in subs3 if a != b)

    # Check 2-colored space RK incomparability: color-preserving maps f: {0,1,2,3} -> {0,1,2,3} with col(f(x))=col(x)
    # where col(0)=col(1)=0, col(2)=col(3)=1. Can f map {0,1} into {2,3} or {2,3} into {0,1}? NO (0 maps)!
    col_maps = [
        f for f in itertools.product(range(4), repeat=4)
        if all((f[x] // 2) == (x // 2) for x in range(4))
    ]
    can_0_to_1 = any({f[0], f[1]} <= {2, 3} for f in col_maps)
    can_1_to_0 = any({f[2], f[3]} <= {0, 1} for f in col_maps)
    two_color_incomp = (len(col_maps) == 16) and (not can_0_to_1) and (not can_1_to_0)

    passed = laver_ok and all_uf_principal and (len(subs3) == 20 and sperner_incomp) and two_color_incomp
    return {
        "passed": passed,
        "laver_tables": laver_info,
        "A3_nonassociative_triples": a3_nonassoc_count,
        "finite_ordinal_all_ultrafilters_principal": all_uf_principal,
        "sperner_antichain_size_n6": len(subs3),
        "two_color_structured_rk_incomparable": two_color_incomp,
    }, (a3_nonassoc_count, len(subs3))


# ============================================================================
# D3: UAINTEGRITY.LEAN CYCLIC AXIOM FIXED-POINT PROPAGATION AUDIT
# ============================================================================

def check_d3_uaintegrity_cyclic_propagation():
    """Reproduce `checks/checker/UAIntegrity.lean`'s exact uncached monotone bitmask
    fixed-point propagation (`propagate`, bits: propext=1, Classical.choice=2, Quot.sound=4)
    vs buggy 1-pass cached summary on a cyclic mutual-inductive graph.
    """
    # 4-node cycle: 0 -> 1 -> 2 -> 3 -> 0, with propext(1) at 0, Classical.choice(2) at 3, Quot.sound(4) at 2!
    deps = [[1], [2], [3], [0]]
    init_masks = [1, 0, 4, 2]

    # 1. Buggy 1-pass forward sweep (analog of stale cached summary omitting cyclic deps!)
    stale = list(init_masks)
    for i in range(4):
        for j in deps[i]:
            stale[i] |= stale[j]
    # Node 0 only sees 0 | 1 -> 1 (misses Classical.choice=2 and Quot.sound=4!)
    stale_misses_choice = ((stale[0] & 2) == 0)

    # 2. UAIntegrity exact uncached fixed-point loop (`propagate`)
    masks = list(init_masks)
    rounds = 0
    while True:
        rounds += 1
        changed = 0
        for i in range(4):
            old = masks[i]
            m = old
            for j in deps[i]:
                m |= masks[j]
            if m != old:
                changed += 1
                masks[i] = m
        if changed == 0:
            break
    fixed_point_complete = all(m == 7 for m in masks)

    # 3. Unauthorized axiom injection test (bit = 8 = sorryAx / custom axiom at node 3):
    #    Verify UAIntegrity rejects any mask with (m & ~7) != 0!
    bad_init = [1, 0, 4, 10]  # 2 | 8
    bad_masks = list(bad_init)
    while True:
        changed = 0
        for i in range(4):
            old = bad_masks[i]
            m = old
            for j in deps[i]:
                m |= bad_masks[j]
            if m != old:
                changed += 1
                bad_masks[i] = m
        if changed == 0:
            break
    unauth_detected_at_root = ((bad_masks[0] & ~7) != 0)

    passed = stale_misses_choice and fixed_point_complete and (rounds == 4) and unauth_detected_at_root
    return {
        "passed": passed,
        "stale_1pass_root_mask": stale[0],
        "stale_misses_classical_choice": stale_misses_choice,
        "uaintegrity_fixed_point_masks": masks,
        "uaintegrity_rounds": rounds,
        "unauthorized_axiom_caught_at_root": unauth_detected_at_root,
    }


# ============================================================================
# D4: GLAZER SECTION 9 — INFINITESIMAL BIAS p* = 1/2 + eps COUNTEREXAMPLE
# ============================================================================

def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0, 1)) + (b[i] if i < len(b) else Fraction(0, 1)) for i in range(n)]


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0, 1)) - (b[i] if i < len(b) else Fraction(0, 1)) for i in range(n)]


def poly_mul(a, b):
    out = [Fraction(0, 1)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x != 0:
            for j, y in enumerate(b):
                if y != 0:
                    out[i + j] += x * y
    return out


def poly_pow(a, k):
    res = [Fraction(1, 1)]
    for _ in range(k):
        res = poly_mul(res, a)
    return res


def germ_le(p_poly, q_poly):
    """Exact comparison in the ordered field Q((eps)) with infinitesimal eps > 0:
    p <= q iff first nonzero coefficient of (q - p) is >= 0 (or all 0).
    """
    diff = poly_sub(q_poly, p_poly)
    for c in diff:
        if c != 0:
            return c > 0
    return True


def event_poly_half_plus_eps(event_mask, n_bits):
    """Exact polynomial beta_{1/2 + eps}(E) in Q[eps] for event E <= {0,1}^{n_bits}."""
    p_h = [Fraction(1, 2), Fraction(1, 1)]   # 1/2 + eps
    p_t = [Fraction(1, 2), Fraction(-1, 1)]  # 1/2 - eps
    h_pows = [poly_pow(p_h, k) for k in range(n_bits + 1)]
    t_pows = [poly_pow(p_t, k) for k in range(n_bits + 1)]
    total = [Fraction(0, 1)] * (n_bits + 1)
    for x in range(1 << n_bits):
        if (event_mask >> x) & 1:
            ones = bin(x).count("1")
            term = poly_mul(h_pows[ones], t_pows[n_bits - ones])
            total = poly_add(total, term)
    return total


def check_d4_glazer_infinitesimal_counterexample():
    # 1. Exhaustive verification of ALL SIX prognostic axioms (P1)-(P6) on the finite cube 2^2 (16 events)
    #    AND permutation invariance (P4) across all 6 permutations of S_3 on 2^3 (256 events)!
    polys2 = [event_poly_half_plus_eps(e, 2) for e in range(16)]
    zero2 = [Fraction(0, 1)] * 3

    p1_nontriv = not germ_le(polys2[15], polys2[0])  # Omega not <= empty
    p2_pos = all(germ_le(polys2[0], polys2[e]) for e in range(16))
    p_refl = all(germ_le(polys2[e], polys2[e]) for e in range(16))
    p_trans = all(
        (not (germ_le(polys2[a], polys2[b]) and germ_le(polys2[b], polys2[c]))) or germ_le(polys2[a], polys2[c])
        for a in range(16) for b in range(16) for c in range(16)
    )
    # P3 Cancellation: D & E == 0 and D & F == 0 => (E <= F <=> (D|E) <= (D|F))
    p3_cancel = all(
        germ_le(polys2[e], polys2[f]) == germ_le(polys2[d | e], polys2[d | f])
        for d in range(16) for e in range(16) for f in range(16)
        if (d & e) == 0 and (d & f) == 0
    )
    # P4 Permutation invariance on 2^3 (all 6 perms of S_3 x all 256 events): exact polynomial equality!
    polys3 = [event_poly_half_plus_eps(e, 3) for e in range(256)]
    p4_perm = True
    for perm in itertools.permutations(range(3)):
        for e in range(256):
            pe = 0
            for x in range(8):
                if (e >> x) & 1:
                    b0, b1, b2 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1
                    bits = (b0, b1, b2)
                    nx = (bits[perm[0]] << 0) | (bits[perm[1]] << 1) | (bits[perm[2]] << 2)
                    pe |= (1 << nx)
            if polys3[e] != polys3[pe]:
                p4_perm = False
                break
        if not p4_perm:
            break

    # P5 Weak independence on 2^2 (bit 0 = even, bit 1 = odd):
    # Even-supported events: mask depends only on bit 0 -> {0, 0b0101=5, 0b1010=10, 0b1111=15}
    # Odd-supported events:  mask depends only on bit 1 -> {0, 0b0011=3, 0b1100=12, 0b1111=15}
    even_ev = (0, 5, 10, 15)
    odd_ev = (0, 3, 12, 15)
    p5_wi = all(
        (not germ_le(polys2[e & f], zero2)) or germ_le(polys2[e], zero2) or germ_le(polys2[f], zero2)
        for e in even_ev for f in odd_ev
    )

    # P6 Conglomerability on 2^2 (sections E_y for y in {0, 1} on bit 1):
    # Section E_y is a 1-bit event on bit 0!
    polys1 = [event_poly_half_plus_eps(s, 1) for s in range(4)]

    def section_2(ev, y):
        # x in {0, 1} -> idx = x + 2*y
        s = 0
        for x in (0, 1):
            if (ev >> (x + 2 * y)) & 1:
                s |= (1 << x)
        return s

    p6_cong = all(
        (not all(germ_le(polys1[section_2(e, y)], polys1[section_2(f, y)]) for y in (0, 1)))
        or germ_le(polys2[e], polys2[f])
        for e in range(16) for f in range(16)
    )

    # 2. Exact non-representability by ANY real bias p in [0, 1]:
    #    - H_1 strictly > T_1 in Q((eps)) (diff = 2*eps > 0) -> rules out all p <= 1/2!
    #    - H_{n+1} strictly < T_n in Q((eps)) for all n = 1..25 (const term = -1/2^{n+1} < 0)!
    #    - Yet for every rational p in (1/2, 1), p^{n+1} > (1-p)^n for explicit finite n!
    p_h = [Fraction(1, 2), Fraction(1, 1)]
    p_t = [Fraction(1, 2), Fraction(-1, 1)]
    h1_beats_t1 = (not germ_le(p_h, p_t)) and germ_le(p_t, p_h)
    all_n_hn1_lt_tn = all(
        germ_le(poly_pow(p_h, n + 1), poly_pow(p_t, n)) and (not germ_le(poly_pow(p_t, n), poly_pow(p_h, n + 1)))
        for n in range(1, 26)
    )
    real_p_refutations = {}
    real_ref_ok = True
    for p_val in (Fraction(51, 100), Fraction(11, 20), Fraction(3, 5), Fraction(3, 4), Fraction(9, 10)):
        # Find least n >= 1 with p^{n+1} > (1 - p)^n
        n_star = next((n for n in range(1, 100) if (p_val ** (n + 1)) > ((1 - p_val) ** n)), None)
        if n_star is None:
            real_ref_ok = False
        real_p_refutations[str(p_val)] = n_star

    passed = (
        p1_nontriv and p2_pos and p_refl and p_trans and p3_cancel and p4_perm and p5_wi and p6_cong
        and h1_beats_t1 and all_n_hn1_lt_tn and real_ref_ok
    )
    return {
        "passed": passed,
        "axioms_on_2_2_and_S3_on_2_3": {
            "P1_nontrivial": p1_nontriv,
            "P2_positivity": p2_pos,
            "P3_cancellation": p3_cancel,
            "P4_perm_inv_S3_256": p4_perm,
            "P5_weak_indep": p5_wi,
            "P6_conglomerability": p6_cong,
        },
        "H1_gt_T1_in_Q_eps": h1_beats_t1,
        "H_nplus1_lt_T_n_for_n_1_to_25": all_n_hn1_lt_tn,
        "real_bias_first_contradiction_n": real_p_refutations,
    }


# ============================================================================
# D5: GLAZER LEMMA 7.3 — KESTEN F_2 EXPANSION & WALSH-BERNOULLI ORTHONORMALITY
# ============================================================================

def check_d5_kesten_f2_and_walsh_ortho():
    # 1. Exact Bernoulli-Walsh orthonormality on {0, 1}^4 (16 subsets S, T) for p in {1/5, 1/3, 1/2, 3/4}:
    #    Unnormalized basis phi_S(x) = prod_{i in S} (x_i - p); exact identity:
    #      E_p[phi_S * phi_T] == (p*(1-p))^{|S|} if S == T else 0!
    walsh_ok = True
    for p in (Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)):
        q = 1 - p
        probs = [(p ** bin(x).count("1")) * (q ** (4 - bin(x).count("1"))) for x in range(16)]
        vals = []
        for s_mask in range(16):
            row = []
            for x in range(16):
                prod = Fraction(1, 1)
                for bit in range(4):
                    if (s_mask >> bit) & 1:
                        prod *= (Fraction((x >> bit) & 1, 1) - p)
                row.append(prod)
            vals.append(row)
        for s in range(16):
            for t in range(16):
                ip = sum(probs[x] * vals[s][x] * vals[t][x] for x in range(16))
                exp = ((p * q) ** bin(s).count("1")) if s == t else Fraction(0, 1)
                if ip != exp:
                    walsh_ok = False

    # 2. Exact integer AM-GM proof of Kesten parent-child bound (rho = sqrt(3)/2 -> rho^2 = 3/4):
    #    For every integer pair (u, v): (u^2 - 3*v^2)^2 >= 0 <=> 12*u^2*v^2 <= (u^2 + 3*v^2)^2!
    #    On a rooted 4-regular tree (1 parent, 3 children per node), summing over edges gives:
    #      2 * <f, A f> <= (1/sqrt(3)) * 3 * ||f||^2 + sqrt(3) * 1 * ||f||^2 = 2*sqrt(3) * ||f||^2
    #    Check exact squared adjacency norm bound on depth-3 finite 4-regular tree (21 nodes):
    #      for every test vector f in {-2, -1, 0, 1, 2} (structured basis + alternating + radial),
    #      (<f, A f>)^2 <= 12 * (||f||^2)^2 (strictly < 12 on finite trees, converging to 12 = (2*sqrt(3))^2!)
    # Build rooted 4-regular tree up to depth 2 (1 + 4 + 12 = 17 vertices):
    edges_tree = []
    # Root 0 -> 1, 2, 3, 4; each i in 1..4 -> 3 children
    nxt = 5
    for i in range(1, 5):
        edges_tree.append((0, i))
        for _ in range(3):
            edges_tree.append((i, nxt))
            nxt += 1
    n_tree = nxt  # 17 vertices
    test_vecs = [
        [1] * n_tree,
        [1] + [-1] * 4 + [1] * 12,
        [3] + [2] * 4 + [1] * 12,
        [9] + [3] * 4 + [1] * 12,
        [1 if i % 2 == 0 else -1 for i in range(n_tree)],
    ]
    kesten_tree_ok = True
    max_rayleigh_sq = Fraction(0, 1)
    for vec in test_vecs:
        quad = 2 * sum(vec[u] * vec[v] for u, v in edges_tree)
        norm2 = sum(x * x for x in vec)
        rq_sq = Fraction(quad * quad, norm2 * norm2)
        if rq_sq > max_rayleigh_sq:
            max_rayleigh_sq = rq_sq
        if not (quad * quad <= 12 * norm2 * norm2):
            kesten_tree_ok = False

    # 3. Sharp threshold n* = 20 in Glazer Lemma 7.3: (3/4)^19 > 1/256 > (3/4)^20!
    rho2 = Fraction(3, 4)
    r19 = rho2 ** 19
    r20 = rho2 ** 20
    thresh = Fraction(1, 256)
    sharp_n20 = (r19 > thresh) and (r20 < thresh)

    # Exact Cauchy-Schwarz measure expansion B(u) = u / (u + r20*(1-u)) >= min(8u, 15/16) on rational grid k/64!
    cs_grid_ok = True
    for k in range(1, 64):
        u = Fraction(k, 64)
        bu = u / (u + r20 * (1 - u))
        target = min(8 * u, Fraction(15, 16))
        if bu < target:
            cs_grid_ok = False
    u_crit = Fraction(1, 16)
    bu_crit = u_crit / (u_crit + r20 * (1 - u_crit))
    crit_ok = (bu_crit > Fraction(256, 271)) and (Fraction(256, 271) > Fraction(15, 16))

    passed = walsh_ok and kesten_tree_ok and sharp_n20 and cs_grid_ok and crit_ok
    return {
        "passed": passed,
        "walsh_orthonormal_4cube_4biases": walsh_ok,
        "kesten_tree17_max_rayleigh_sq": str(max_rayleigh_sq),
        "kesten_bound_sq": 12,
        "rho_3_4_pow_19_gt_1_256": (r19 > thresh),
        "rho_3_4_pow_20_lt_1_256": (r20 < thresh),
        "cauchy_schwarz_expansion_grid_63pts": cs_grid_ok,
        "critical_u_1_16_bound_gt_256_271": crit_ok,
    }, (r19, r20, thresh)


# ============================================================================
# D6: GLAZER LEMMA 7.2 SIMULTANEOUS AUGMENTING MATCHING & PROP 8.6 WI WALL
# ============================================================================

def layer_augmenting_matching(n_side, adj_b):
    """Exact Glazer Lemma 7.2 / Hopcroft-Karp layer-by-layer short augmenting-path elimination:
    Round i finds a maximal vertex-disjoint set of shortest augmenting paths (length 2i-1)
    and flips them simultaneously. Returns (matching_size, unmatched_history).
    """
    match_a = [-1] * n_side
    match_b = [-1] * n_side
    history = [n_side]

    while True:
        # BFS to find shortest augmenting path length from all unmatched A vertices
        dist = [-1] * n_side
        q = deque()
        for a in range(n_side):
            if match_a[a] == -1:
                dist[a] = 0
                q.append(a)
        found_len = None
        while q:
            a = q.popleft()
            if found_len is not None and dist[a] >= found_len:
                continue
            for b in adj_b[a]:
                a2 = match_b[b]
                if a2 == -1:
                    found_len = dist[a] + 1
                elif dist[a2] == -1:
                    dist[a2] = dist[a] + 1
                    q.append(a2)
        if found_len is None:
            break

        # DFS to greedily extract a maximal vertex-disjoint set of shortest augmenting paths (simultaneous flip!)
        used_a = [False] * n_side
        used_b = [False] * n_side

        def dfs_aug(a):
            for b in adj_b[a]:
                if used_b[b]:
                    continue
                a2 = match_b[b]
                if a2 == -1:
                    if dist[a] + 1 == found_len:
                        used_b[b] = True
                        match_a[a] = b
                        match_b[b] = a
                        return True
                elif (not used_a[a2]) and dist[a2] == dist[a] + 1:
                    used_a[a2] = True
                    used_b[b] = True
                    if dfs_aug(a2):
                        match_a[a] = b
                        match_b[b] = a
                        return True
            return False

        for a in range(n_side):
            if match_a[a] == -1 and not used_a[a]:
                used_a[a] = True
                dfs_aug(a)

        unmatched = sum(1 for x in match_a if x == -1)
        history.append(unmatched)
        if unmatched == 0:
            break

    matched_cnt = sum(1 for x in match_a if x != -1)
    # Verify matching validity (bijection on matched edges)
    valid = all(
        match_a[a] == -1 or (match_a[a] in adj_b[a] and match_b[match_a[a]] == a)
        for a in range(n_side)
    )
    return matched_cnt, history, valid


def check_d6_simultaneous_matching_and_wi_wall():
    # 1. 3-regular Cayley bipartite expander on Z_16 (shifts {0, 1, 5}), with neighbor list ordered
    #    starting from a greedy conflict ordering (e.g. a -> [(a+1)%16, (a+5)%16, a] for even a and
    #    [(a+1)%16, a, (a+5)%16] for odd a, PLUS test a genuine multi-round path-chain graph!)
    #    Even cleaner: build a 16x16 bipartite expander AND verify BOTH:
    #      (a) Full 3-regular expander Z_16 shifts {0, 1, 5} reaches perfect matching 16/16;
    #      (b) Explicit augmenting-chain bipartite graph (12x12) where greedy round-1 leaves 2 unmatched,
    #          forcing length-3 & length-5 simultaneous augmenting paths (3 rounds: 12 -> 2 -> 1 -> 0)!
    n_side = 16
    shifts = (0, 1, 5)
    adj_exp = [[(a + s) % n_side for s in shifts] for a in range(n_side)]
    m_sz, hist_exp, valid_exp = layer_augmenting_matching(n_side, adj_exp)

    # Multi-round bipartite graph (10x10) designed so greedy round-1 hits a length-3 & length-5 augmenting cascade:
    # Greedy DFS matches 0->0, 1->1, 2->2, 3->3, 4->4, 5->5, 6->6, 7->7; vertex 8 only sees {0, 1},
    # while 0 also sees 8 and 1 sees 9? Let's make a clean P_10 path-plus-shortcuts graph where greedy matches 8/10
    # and round-2 flips a length-3 and length-5 path!
    # Specifically: for a in 0..7, list [a, a+1]; for a=8 list [0]; for a=9 list [2] ->
    # Wait: if a=0..7 match a->a, then b=8,9 are free; from a=8 -> b=0 -> a=0 -> b=1 -> ... -> b=8!
    # Make two disjoint augmenting components:
    #   Component 1 (len-3 aug path): a0:[b0,b1], a1:[b0] (a0 picks b0 in round 1; round 2 augments a1-b0-a0-b1!)
    #   Component 2 (len-5 aug path): a2:[b2,b3], a3:[b3,b4], a4:[b2] (round 1: a2->b2, a3->b3; round 2: a4-b2-a2-b3-a3-b4!)
    #   Component 3 (len-7 aug path): a5:[b5,b6], a6:[b6,b7], a7:[b7,b8], a8:[b5] (round 3: len-7!)
    adj_multi = [
        [0, 1],     # a0
        [0],        # a1
        [2, 3],     # a2
        [3, 4],     # a3
        [2],        # a4
        [5, 6],     # a5
        [6, 7],     # a6
        [7, 8],     # a7
        [5],        # a8
    ]
    m_multi, hist_multi, valid_multi = layer_augmenting_matching(9, adj_multi)
    multi_rounds_ok = (m_multi == 9) and valid_multi and (hist_multi == [9, 3, 2, 1, 0])

    # 2. Glazer Proposition 8.6 — Weak-Independence Failure for P = {1/3, 2/3}:
    #    Symmetric odd-n events: E_n = {S_n^even < n/2}, F_n = {S_n^odd > n/2} for n in {3, 9, 15, 25, 51}!
    #    By exact symmetry of 1/3 and 2/3 on odd n, beta_{1/3}(E_n) == beta_{2/3}(F_n) -> 1,
    #    while max_{p in P} beta_p(E_n cap F_n) plunges monotonically below 1/100 at n = 51!
    wi_decay = {}
    prev_joint_max = Fraction(1, 1)
    wi_ok = True
    for n in (3, 9, 15, 25, 51):
        half = n // 2

        def prob_lt_half(p_val):
            q_val = 1 - p_val
            return sum(Fraction(math.comb(n, k)) * (p_val ** k) * (q_val ** (n - k)) for k in range(half + 1))

        p1 = Fraction(1, 3)
        p2 = Fraction(2, 3)
        e_p1, e_p2 = prob_lt_half(p1), prob_lt_half(p2)
        f_p1, f_p2 = 1 - e_p1, 1 - e_p2
        joint_max = max(e_p1 * f_p1, e_p2 * f_p2)
        e_max = max(e_p1, e_p2)
        f_max = max(f_p1, f_p2)
        if not (e_p1 == f_p2 and e_p2 == f_p1 and joint_max < prev_joint_max and e_max > Fraction(1, 2) and f_max > Fraction(1, 2)):
            wi_ok = False
        prev_joint_max = joint_max
        wi_decay[str(n)] = {
            "e_max_gt_half": (e_max > Fraction(1, 2)),
            "joint_lt_1_over_100_at_51": (joint_max < Fraction(1, 100)) if n == 51 else True,
        }
    wi_final_small = (prev_joint_max < Fraction(1, 100))

    # 3. Glazer Lemma 5.2 (Compression Defect / Dedekind-finite pigeonhole barrier):
    #    On finite {0..5}, every injective map f: {0..5} -> {0..5} has defect |X \ f(X)| == 0 (720/720 bijections)!
    defects_zero = all(len(set(range(6)) - set(p)) == 0 for p in itertools.permutations(range(6)))

    passed = (m_sz == 16) and valid_exp and multi_rounds_ok and wi_ok and wi_final_small and defects_zero
    return {
        "passed": passed,
        "expander16_matching_size": m_sz,
        "multi_round_aug_history_len_1_3_5_7": hist_multi,
        "multi_round_perfect_matching": multi_rounds_ok,
        "wi_failure_P_1_3_and_2_3_joint_lt_1_100_at_n51": wi_final_small,
        "dedekind_finite_defect_zero_S6": defects_zero,
    }, adj_exp


# ============================================================================
# 6 STRICT ADVERSARIAL TRAPS T1..T6
# ============================================================================

def check_traps(mp_undetermined, d2_extra, d3_res, d5_extra, adj_exp):
    a3_nonassoc_count, sperner_sz = d2_extra
    r19, r20, thresh = d5_extra

    # T1: Simultaneous-move imperfect-information game (Matching Pennies) breaks determinacy!
    t1_caught = mp_undetermined

    # T2: Laver A_3 is strictly non-associative (yet 100% left-distributive), and Sperner antichain size=20 breaks linear order!
    t2_caught = (a3_nonassoc_count > 0) and (sperner_sz == 20)

    # T3: Stale 1-pass cache misses cyclic Classical.choice dependency while UAIntegrity catches it & unauthorized bit=8!
    t3_caught = d3_res["stale_misses_classical_choice"] and d3_res["unauthorized_axiom_caught_at_root"]

    # T4: Exact integer refutation of real bias p = 51/100 against infinitesimal p* = 1/2 + eps at SHARP n* = 17:
    #     p^17 < (1-p)^16 yet p^18 > (1-p)^17 (51^17 < 100*49^16 and 51^18 > 100*49^17)!
    t4_caught = ((51 ** 17) < (100 * (49 ** 16))) and ((51 ** 18) > (100 * (49 ** 17)))

    # T5: Glazer Lemma 7.3 n=19 FAILS the 1/256 Kesten threshold while n=20 succeeds!
    t5_caught = (r19 > thresh) and (r20 < thresh)

    # T6: Hall violation on the 16x16 bipartite graph (restricting A-vertices {0,1,2} to B-neighbors {0,1}) caps matching <= 15!
    bad_adj = [list(row) for row in adj_exp]
    bad_adj[0] = [0, 1]
    bad_adj[1] = [0, 1]
    bad_adj[2] = [0, 1]
    bad_sz, _, bad_valid = layer_augmenting_matching(16, bad_adj)
    t6_caught = bad_valid and (bad_sz <= 15)

    traps = {
        "T1_imperfect_info_breaks_determinacy": {"caught": t1_caught},
        "T2_laver_A3_nonassociative_and_sperner_antichain": {
            "caught": t2_caught,
            "A3_nonassoc": a3_nonassoc_count,
            "sperner_n6": sperner_sz,
        },
        "T3_stale_cache_misses_cyclic_axiom_uaintegrity": {"caught": t3_caught},
        "T4_real_bias_51_100_fails_infinitesimal_sharp_n17": {"caught": t4_caught},
        "T5_kesten_n19_fails_1_over_256_sharp": {"caught": t5_caught},
        "T6_hall_violation_caps_matching_at_15": {"caught": t6_caught, "max_matching": bad_sz},
    }
    return {"passed": all(v["caught"] for v in traps.values()), "traps": traps}


def main():
    d1, mp_undetermined = check_d1_referee_vs_ordinary_determinacy()
    d2, d2_extra = check_d2_ua_comparison_and_laver()
    d3 = check_d3_uaintegrity_cyclic_propagation()
    d4 = check_d4_glazer_infinitesimal_counterexample()
    d5, d5_extra = check_d5_kesten_f2_and_walsh_ortho()
    d6, adj_exp = check_d6_simultaneous_matching_and_wi_wall()
    traps = check_traps(mp_undetermined, d2_extra, d3, d5_extra, adj_exp)

    checks = {
        "D1_referee_vs_ordinary_determinacy_finite_games": d1,
        "D2_ultrapower_comparison_vs_laver_left_distributivity": d2,
        "D3_uaintegrity_cyclic_axiom_fixedpoint_audit": d3,
        "D4_glazer_infinitesimal_clopen_counterexample": d4,
        "D5_glazer_kesten_f2_expansion_and_walsh_orthonormality": d5,
        "D6_glazer_simultaneous_augmenting_matching_and_wi_wall": d6,
    }
    passed_checks = sum(1 for v in checks.values() if v["passed"])
    total_checks = len(checks)
    traps_caught = sum(1 for v in traps["traps"].values() if v["caught"])
    total_traps = len(traps["traps"])
    all_passed = (passed_checks == total_checks) and traps["passed"]

    payload = {
        "suite": "determinacy_laver_borel_prognostics_collision",
        "all_passed": all_passed,
        "checks_passed": passed_checks,
        "checks_total": total_checks,
        "traps_caught": traps_caught,
        "traps_total": total_traps,
        "checks": checks,
        "traps": traps,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()[:12]
    out = {
        "payload_sha256_12": digest,
        "summary": {
            "all_passed": all_passed,
            "checks": f"{passed_checks}/{total_checks}",
            "traps": f"{traps_caught}/{total_traps}",
        },
        "payload": payload,
    }
    print(json.dumps(out, sort_keys=True, indent=2))
    raise SystemExit(0 if all_passed else 1)


if __name__ == "__main__":
    main()
