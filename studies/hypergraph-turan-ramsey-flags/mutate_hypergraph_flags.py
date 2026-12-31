#!/usr/bin/env python3
"""Mutation suite for verify_hypergraph_flags.py (pure stdlib, no asserts).

Every certificate in certificates/ must first pass unmodified.  Then a large
catalogue of semantic, Gram-indefinite, flag-table, bound, construction,
claim, schema and raw-JSON mutations is applied; each mutant must be
rejected with a CertError ("killed").  Any mutant that passes is a survivor,
any other exception is a crash.  Exit status 0 iff baseline passes, there
are no survivors and no crashes.  Output is deterministic JSON.

    python3 -I -B mutate_hypergraph_flags.py
"""

import copy
import hashlib
import importlib.util
import itertools
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
PER_KIND = 3


def load_verifier():
    spec = importlib.util.spec_from_file_location(
        "verify_hypergraph_flags", os.path.join(HERE, "verify_hypergraph_flags.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


V = load_verifier()


def dump(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode("utf-8")


def frac(s):
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s))


def rs(v):
    return V.rat_str(v)


# ---------------------------------------------------------------------------
# Mutation catalogue.  Each entry: (name, applies(cert)->bool, mutate(cert)->bytes)
# Mutators receive a deep copy and return raw bytes.
# ---------------------------------------------------------------------------

def big_block(c):
    """Index of the largest Gram block."""
    sizes = [len(b["flags"]) for b in c["blocks"]]
    return sizes.index(max(sizes))


def multi_ext_block(c):
    """Index of a block whose flags have >= 2 unlabelled vertices, or None."""
    for i, b in enumerate(c["blocks"]):
        if b["flag_vertices"] - b["type"]["vertices"] >= 2 and len(b["flags"]) >= 2:
            return i
    return None


def m_bound_minus_minslack(c):
    s = frac(c["claims"]["min_slack"])
    b = frac(c["bound"])
    eps = Fraction(1, 10 ** 40)
    c["bound"] = rs(b - s - eps if c["sense"] == "max" else b + s + eps)
    return dump(c)


def m_bound_minus_tiny(c):
    b = frac(c["bound"])
    eps = Fraction(1, 10 ** 30)
    c["bound"] = rs(b - eps if c["sense"] == "max" else b + eps)
    return dump(c)


def m_bound_plus(c):
    b = frac(c["bound"])
    eps = Fraction(1, 10 ** 9)
    c["bound"] = rs(b + eps if c["sense"] == "max" else b - eps)
    return dump(c)


def m_bound_to_construction(c):
    c["bound"] = c["construction"]["claimed_density"]
    return dump(c)


def m_bound_beyond_construction(c):
    d = frac(c["construction"]["claimed_density"])
    eps = Fraction(1, 10 ** 12)
    c["bound"] = rs(d - eps if c["sense"] == "max" else d + eps)
    c["claims"]["min_slack"] = "0"
    return dump(c)


def m_bound_nonlowest(c):
    b = frac(c["bound"])
    c["bound"] = "%d/%d" % (2 * b.numerator, 2 * b.denominator)
    return dump(c)


def m_bound_plus_sign(c):
    c["bound"] = "+" + c["bound"]
    return dump(c)


def m_bound_float(c):
    raw = dump(c).decode()
    raw = raw.replace('"bound":"%s"' % c["bound"], '"bound":0.5', 1)
    return raw.encode()


def m_bound_int_json(c):
    c["bound"] = 1
    return dump(c)


def m_bound_decimal_string(c):
    c["bound"] = "0.5"
    return dump(c)


def m_sense_flip(c):
    c["sense"] = "min" if c["sense"] == "max" else "max"
    return dump(c)


def m_q_diag_negative(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"][0][0] = -abs(b["Q"]["upper"][0][0]) - 1
    return dump(c)


def m_q_offdiag_huge(c):
    b = c["blocks"][big_block(c)]
    if len(b["Q"]["upper"][0]) < 2:
        b["Q"]["upper"][0][0] = -1
    else:
        x = b["Q"]["upper"]
        x[0][1] += 10 ** 6 * (abs(x[0][0]) + abs(x[1][0]) + 1)
    return dump(c)


def m_q_negate(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"] = [[-x for x in row] for row in b["Q"]["upper"]]
    return dump(c)


def m_q_zero_block(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"] = [[0 for x in row] for row in b["Q"]["upper"]]
    b["Q"]["denominator"] = 1
    return dump(c)


def m_q_diag_bump(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"][-1][0] += 1
    return dump(c)


def m_q_den_plus(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["denominator"] += 1
    return dump(c)


def m_q_den_double(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["denominator"] *= 2
    b["Q"]["upper"] = [[2 * x for x in row] for row in b["Q"]["upper"]]
    return dump(c)


def m_q_den_zero(c):
    c["blocks"][0]["Q"]["denominator"] = 0
    return dump(c)


def m_q_row_short(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"][0] = b["Q"]["upper"][0][:-1]
    return dump(c)


def m_q_row_missing(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"] = b["Q"]["upper"][:-1]
    return dump(c)


def m_q_entry_string(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"][0][0] = str(b["Q"]["upper"][0][0])
    return dump(c)


def m_q_entry_bool(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"][-1][0] = True
    return dump(c)


def m_q_entry_float(c):
    b = c["blocks"][big_block(c)]
    b["Q"]["upper"][-1][0] = "@@F@@"
    return dump(c).replace(b'"@@F@@"', b"1.0")


def m_q_rank1_indefinite(c):
    """Subtract a large multiple of e_0 e_last^T + e_last e_0^T."""
    b = c["blocks"][big_block(c)]
    up = b["Q"]["upper"]
    s = len(up)
    if s < 2:
        up[0][0] = -1
    else:
        up[0][s - 1] -= 10 ** 4 * (abs(up[0][0]) + abs(up[s - 1][0]) + 1)
    return dump(c)


def m_q_swap_rows(c):
    """Permute the Gram matrix by swapping two indices (flags kept)."""
    b = c["blocks"][big_block(c)]
    up = b["Q"]["upper"]
    s = len(up)
    full = [[0] * s for _ in range(s)]
    for i in range(s):
        for t, x in enumerate(up[i]):
            full[i][i + t] = x
            full[i + t][i] = x
    i0, i1 = 0, s - 1
    if s < 2:
        up[0][0] += 1
        return dump(c)
    # find a pair with different diagonals so the permutation matters
    for j in range(1, s):
        if full[j][j] != full[0][0]:
            i1 = j
            break
    perm = list(range(s))
    perm[i0], perm[i1] = perm[i1], perm[i0]
    newf = [[full[perm[i]][perm[j]] for j in range(s)] for i in range(s)]
    b["Q"]["upper"] = [newf[i][i:] for i in range(s)]
    return dump(c)


def m_q_scale_all(c):
    for b in c["blocks"]:
        b["Q"]["denominator"] = b["Q"]["denominator"] * 3
    return dump(c)


def full_gram(b):
    up = b["Q"]["upper"]
    s = len(up)
    full = [[0] * s for _ in range(s)]
    for i in range(s):
        for t, x in enumerate(up[i]):
            full[i][i + t] = x
            full[i + t][i] = x
    return full


def m_flag_swap(c):
    """Swap two flags (Gram kept) for a pair under which Q is NOT invariant."""
    b = c["blocks"][big_block(c)]
    full = full_gram(b)
    s = len(full)
    for i in range(s):
        for j in range(i + 1, s):
            perm = list(range(s))
            perm[i], perm[j] = j, i
            if any(full[perm[a]][perm[bb]] != full[a][bb] for a in range(s) for bb in range(s)):
                f = b["flags"]
                f[i], f[j] = f[j], f[i]
                return dump(c)
    return None


def m_flag_duplicate(c):
    b = c["blocks"][big_block(c)]
    b["flags"][-1] = copy.deepcopy(b["flags"][0])
    return dump(c)


def m_flag_drop(c):
    b = c["blocks"][big_block(c)]
    b["flags"] = b["flags"][:-1]
    return dump(c)


def m_flag_drop_type_edge(c):
    for b in c["blocks"]:
        if b["type"]["edges"]:
            e = b["type"]["edges"][0]
            b["flags"][0] = [x for x in b["flags"][0] if x != e]
            return dump(c)
    return None


def m_flag_add_type_edge(c):
    r = c["uniformity"]
    for b in c["blocks"]:
        k = b["type"]["vertices"]
        if k >= r:
            have = set(tuple(e) for e in b["type"]["edges"])
            for e in itertools.combinations(range(k), r):
                if e not in have:
                    fl = set(tuple(x) for x in b["flags"][0]) | {e}
                    b["flags"][0] = [list(x) for x in sorted(fl, key=lambda s: tuple(reversed(s)))]
                    return dump(c)
    return None


def m_flag_complete(c):
    """Flag replaced by the complete extension (inadmissible when H is forbidden)."""
    r = c["uniformity"]
    b = c["blocks"][big_block(c)]
    m = b["flag_vertices"]
    k = b["type"]["vertices"]
    te = set(tuple(e) for e in b["type"]["edges"])
    edges = [e for e in itertools.combinations(range(m), r) if not all(x < k for x in e) or e in te]
    b["flags"][0] = [list(e) for e in sorted(edges, key=lambda s: tuple(reversed(s)))]
    return dump(c)


def m_flag_noncanonical(c):
    """Swap the two unlabelled vertices of a flag whose form then changes."""
    bi = multi_ext_block(c)
    if bi is None:
        return None
    b = c["blocks"][bi]
    m = b["flag_vertices"]
    for fi, fl in enumerate(b["flags"]):
        sw = {m - 1: m - 2, m - 2: m - 1}
        new = sorted((tuple(sorted(sw.get(x, x) for x in e)) for e in fl), key=lambda s: tuple(reversed(s)))
        if [list(e) for e in new] != fl:
            b["flags"][fi] = [list(e) for e in new]
            return dump(c)
    return None


def m_flag_unsorted_edges(c):
    b = c["blocks"][big_block(c)]
    for fi, fl in enumerate(b["flags"]):
        if len(fl) >= 2:
            b["flags"][fi] = list(reversed(fl))
            return dump(c)
    return None


def m_flag_vertex_oob(c):
    b = c["blocks"][big_block(c)]
    m = b["flag_vertices"]
    r = c["uniformity"]
    b["flags"][0] = b["flags"][0] + [list(range(m - r + 1, m + 1))]
    return dump(c)


def m_type_add_edge(c):
    r = c["uniformity"]
    for b in c["blocks"]:
        k = b["type"]["vertices"]
        have = set(tuple(e) for e in b["type"]["edges"])
        for e in itertools.combinations(range(k), r):
            if e not in have:
                te = sorted(have | {e}, key=lambda s: tuple(reversed(s)))
                b["type"]["edges"] = [list(x) for x in te]
                return dump(c)
    return None


def m_type_vertices(c):
    b = c["blocks"][big_block(c)]
    b["type"]["vertices"] += 1
    return dump(c)


def m_flag_vertices(c):
    b = c["blocks"][big_block(c)]
    b["flag_vertices"] += 1
    return dump(c)


def m_block_remove(c):
    c["blocks"] = [b for i, b in enumerate(c["blocks"]) if i != big_block(c)]
    return dump(c)


def m_block_duplicate(c):
    c["blocks"].append(copy.deepcopy(c["blocks"][big_block(c)]))
    return dump(c)


def m_blocks_empty(c):
    c["blocks"] = []
    return dump(c)


def m_obj_weight(c):
    t = c["objective"][0]
    t["weight"] = rs(frac(t["weight"]) * 2)
    return dump(c)


def m_obj_weight_zero(c):
    c["objective"][0]["weight"] = "0"
    return dump(c)


def m_obj_graph_drop_edge(c):
    g = c["objective"][0]["graph"]
    if not g["edges"]:
        return None
    g["edges"] = g["edges"][:-1]
    if not g["edges"] and g["vertices"] == c["uniformity"]:
        g["vertices"] += 1
    return dump(c)


def m_obj_add_term(c):
    r = c["uniformity"]
    c["objective"].append({"graph": {"vertices": r, "edges": []}, "weight": "1/1000"})
    return dump(c)


def m_obj_empty(c):
    c["objective"] = []
    return dump(c)


def m_forbidden_remove(c):
    if not c["forbidden"]:
        return None
    c["forbidden"] = c["forbidden"][1:]
    return dump(c)


def m_forbidden_add(c):
    r = c["uniformity"]
    # a configuration present in every certified theory (changes the model set)
    if r == 2:
        g = {"vertices": 3, "edges": [[0, 1], [1, 2]]}
    else:
        g = {"vertices": 4, "edges": [[0, 1, 2], [0, 1, 3]]}
    c["forbidden"] = c["forbidden"] + [g]
    return dump(c)


def m_n_minus(c):
    c["n"] -= 1
    return dump(c)


def m_n_plus(c):
    c["n"] += 1
    return dump(c)


def m_n_bool(c):
    c["n"] = True
    return dump(c)


def m_uniformity(c):
    c["uniformity"] = 5 - c["uniformity"]
    return dump(c)


def m_claim_models(c):
    c["claims"]["models"] += 1
    return dump(c)


def m_claim_labelled(c):
    c["claims"]["labelled_models"] -= 1
    return dump(c)


def m_claim_tight(c):
    c["claims"]["tight_models"] += 1
    return dump(c)


def m_claim_minslack(c):
    c["claims"]["min_slack"] = rs(frac(c["claims"]["min_slack"]) + Fraction(1, 10 ** 20))
    return dump(c)


def m_claim_ranks(c):
    rk = c["claims"]["psd_ranks"]
    a, b = rk[0].split("/")
    rk[0] = "%d/%s" % (int(a) - 1 if int(a) > 0 else 1, b)
    return dump(c)


def m_claim_digest(c):
    d = c["claims"]["slack_digest"]
    c["claims"]["slack_digest"] = ("0" if d[0] != "0" else "1") + d[1:]
    return dump(c)


def m_claim_models_string(c):
    c["claims"]["models"] = str(c["claims"]["models"])
    return dump(c)


def m_cons_weight_shift(c):
    w = c["construction"]["weights"]
    if len(w) < 2:
        return None
    d = Fraction(1, 1000)
    a, b = frac(w[0]), frac(w[1])
    if a < d:
        return None
    w[0], w[1] = rs(a - d), rs(b + d)
    return dump(c)


def m_cons_weight_sum(c):
    w = c["construction"]["weights"]
    w[0] = rs(frac(w[0]) + Fraction(1, 7))
    return dump(c)


def m_cons_weight_negative(c):
    w = c["construction"]["weights"]
    if len(w) < 2:
        return None
    a, b = frac(w[0]), frac(w[1])
    w[0], w[1] = rs(-a), rs(b + 2 * a)
    return dump(c)


def m_cons_claimed(c):
    cd = frac(c["construction"]["claimed_density"])
    c["construction"]["claimed_density"] = rs(cd + Fraction(1, 10 ** 15))
    return dump(c)


def m_cons_drop_edge(c):
    pe = c["construction"]["pattern_edges"]
    c["construction"]["pattern_edges"] = pe[1:]
    return dump(c)


def m_cons_add_loop_edge(c):
    """Make part 0 a clique part (introduces forbidden copies or changes density)."""
    r = c["uniformity"]
    pe = [tuple(e) for e in c["construction"]["pattern_edges"]]
    loop = tuple([0] * r)
    if loop in pe:
        return None
    c["construction"]["recursive_parts"] = [p for p in c["construction"]["recursive_parts"] if p != 0]
    pe = sorted(set(pe) | {loop})
    c["construction"]["pattern_edges"] = [list(e) for e in pe]
    return dump(c)


def m_cons_complete_pattern(c):
    """Replace the pattern by the complete pattern (contains everything)."""
    r = c["uniformity"]
    P = c["construction"]["parts"]
    if P > 8:
        return None
    pe = [list(e) for e in itertools.combinations_with_replacement(range(P), r)]
    c["construction"]["pattern_edges"] = pe
    c["construction"]["recursive_parts"] = []
    return dump(c)


def m_cons_recursive_toggle(c):
    cons = c["construction"]
    r = c["uniformity"]
    if cons["recursive_parts"]:
        cons["recursive_parts"] = cons["recursive_parts"][1:]
    else:
        loops = set(tuple(e) for e in cons["pattern_edges"] if len(set(e)) == 1)
        cand = [p for p in range(cons["parts"]) if tuple([p] * r) not in loops]
        if not cand:
            return None
        cons["recursive_parts"] = [cand[0]]
    return dump(c)


def m_cons_parts_mismatch(c):
    c["construction"]["parts"] += 1
    return dump(c)


def m_cons_unsorted_edge(c):
    pe = c["construction"]["pattern_edges"]
    for i, e in enumerate(pe):
        if len(set(e)) > 1:
            pe[i] = list(reversed(e))
            return dump(c)
    return None


def m_cons_kind(c):
    c["construction"]["kind"] = "random"
    return dump(c)


def m_schema_tag(c):
    c["schema"] = "hypergraph-flag-cert/0"
    return dump(c)


def m_novelty_tag(c):
    c["novelty"] = "N2"
    return dump(c)


def m_extra_key(c):
    c["extra"] = 1
    return dump(c)


def m_missing_key(c):
    del c["claims"]
    return dump(c)


def m_block_extra_key(c):
    c["blocks"][0]["note"] = ""
    return dump(c)


def m_id_bad(c):
    c["id"] = "bad id/../x"
    return dump(c)


def m_obj_edge_unsorted(c):
    g = c["objective"][0]["graph"]
    if not g["edges"]:
        return None
    g["edges"][0] = list(reversed(g["edges"][0]))
    return dump(c)


def m_obj_edge_repeat(c):
    g = c["objective"][0]["graph"]
    if not g["edges"]:
        return None
    g["edges"] = g["edges"] + [g["edges"][-1]]
    return dump(c)


def m_forbidden_edge_oob(c):
    if not c["forbidden"]:
        return None
    g = c["forbidden"][0]
    g["edges"] = g["edges"] + [[g["vertices"] - 1, g["vertices"]] if c["uniformity"] == 2
                               else [g["vertices"] - 2, g["vertices"] - 1, g["vertices"]]]
    return dump(c)


def raw_dup_key(c):
    raw = dump(c).decode()
    return raw.replace('{"blocks"', '{"n":%d,"blocks"' % c["n"], 1).encode()


def raw_nan(c):
    raw = dump(c).decode()
    return raw.replace('"n":%d' % c["n"], '"n":NaN', 1).encode()


def raw_bom(c):
    return b"\xef\xbb\xbf" + dump(c)


def raw_bad_utf8(c):
    return dump(c).replace(b'"title":"', b'"title":"\xff', 1)


def raw_trailing(c):
    return dump(c) + b"{}"


def raw_truncated(c):
    d = dump(c)
    return d[: len(d) // 2]


def raw_top_list(c):
    return b"[" + dump(c) + b"]"


def raw_exponent(c):
    raw = dump(c).decode()
    return raw.replace('"n":%d' % c["n"], '"n":6e0', 1).encode()


def has_forbidden(c):
    return bool(c["forbidden"])


def always(c):
    return True


def nonsharp(c):
    return frac(c["claims"]["min_slack"]) > 0


CATALOGUE = [
    ("bound_minus_minslack", always, m_bound_minus_minslack),
    ("bound_minus_tiny", always, m_bound_minus_tiny),
    ("bound_plus", always, m_bound_plus),
    ("bound_to_construction", nonsharp, m_bound_to_construction),
    ("bound_beyond_construction", always, m_bound_beyond_construction),
    ("bound_nonlowest", always, m_bound_nonlowest),
    ("bound_plus_sign", always, m_bound_plus_sign),
    ("bound_float_json", always, m_bound_float),
    ("bound_int_json", always, m_bound_int_json),
    ("bound_decimal_string", always, m_bound_decimal_string),
    ("sense_flip", always, m_sense_flip),
    ("gram_diag_negative", always, m_q_diag_negative),
    ("gram_offdiag_huge", always, m_q_offdiag_huge),
    ("gram_negate", always, m_q_negate),
    ("gram_zero_block", always, m_q_zero_block),
    ("gram_diag_bump", always, m_q_diag_bump),
    ("gram_den_plus", always, m_q_den_plus),
    ("gram_den_double_nonlowest", always, m_q_den_double),
    ("gram_den_zero", always, m_q_den_zero),
    ("gram_row_short", always, m_q_row_short),
    ("gram_row_missing", always, m_q_row_missing),
    ("gram_entry_string", always, m_q_entry_string),
    ("gram_entry_bool", always, m_q_entry_bool),
    ("gram_entry_float", always, m_q_entry_float),
    ("gram_rank1_indefinite", always, m_q_rank1_indefinite),
    ("gram_permuted", always, m_q_swap_rows),
    ("gram_scale_all", always, m_q_scale_all),
    ("flag_swap", always, m_flag_swap),
    ("flag_duplicate", always, m_flag_duplicate),
    ("flag_drop", always, m_flag_drop),
    ("flag_drop_type_edge", always, m_flag_drop_type_edge),
    ("flag_add_type_edge", always, m_flag_add_type_edge),
    ("flag_complete_extension", always, m_flag_complete),
    ("flag_noncanonical", always, m_flag_noncanonical),
    ("flag_unsorted_edges", always, m_flag_unsorted_edges),
    ("flag_vertex_out_of_range", always, m_flag_vertex_oob),
    ("type_add_edge", always, m_type_add_edge),
    ("type_vertices", always, m_type_vertices),
    ("flag_vertices", always, m_flag_vertices),
    ("block_remove", always, m_block_remove),
    ("block_duplicate", always, m_block_duplicate),
    ("blocks_empty", always, m_blocks_empty),
    ("objective_weight", always, m_obj_weight),
    ("objective_weight_zero", always, m_obj_weight_zero),
    ("objective_drop_edge", always, m_obj_graph_drop_edge),
    ("objective_add_term", always, m_obj_add_term),
    ("objective_empty", always, m_obj_empty),
    ("objective_edge_unsorted", always, m_obj_edge_unsorted),
    ("objective_edge_repeat", always, m_obj_edge_repeat),
    ("forbidden_remove", has_forbidden, m_forbidden_remove),
    ("forbidden_add", always, m_forbidden_add),
    ("forbidden_edge_oob", has_forbidden, m_forbidden_edge_oob),
    ("n_minus", always, m_n_minus),
    ("n_plus", always, m_n_plus),
    ("n_bool", always, m_n_bool),
    ("uniformity_swap", always, m_uniformity),
    ("claim_models", always, m_claim_models),
    ("claim_labelled", always, m_claim_labelled),
    ("claim_tight", always, m_claim_tight),
    ("claim_min_slack", always, m_claim_minslack),
    ("claim_ranks", always, m_claim_ranks),
    ("claim_digest", always, m_claim_digest),
    ("claim_models_string", always, m_claim_models_string),
    ("construction_weight_shift", always, m_cons_weight_shift),
    ("construction_weight_sum", always, m_cons_weight_sum),
    ("construction_weight_negative", always, m_cons_weight_negative),
    ("construction_claimed_density", always, m_cons_claimed),
    ("construction_drop_edge", always, m_cons_drop_edge),
    ("construction_add_clique_part", always, m_cons_add_loop_edge),
    ("construction_complete_pattern", always, m_cons_complete_pattern),
    ("construction_recursive_toggle", always, m_cons_recursive_toggle),
    ("construction_parts_mismatch", always, m_cons_parts_mismatch),
    ("construction_unsorted_edge", always, m_cons_unsorted_edge),
    ("construction_kind", always, m_cons_kind),
    ("schema_tag", always, m_schema_tag),
    ("novelty_tag", always, m_novelty_tag),
    ("extra_key", always, m_extra_key),
    ("missing_key", always, m_missing_key),
    ("block_extra_key", always, m_block_extra_key),
    ("id_bad", always, m_id_bad),
    ("raw_duplicate_key", always, raw_dup_key),
    ("raw_nan", always, raw_nan),
    ("raw_bom", always, raw_bom),
    ("raw_bad_utf8", always, raw_bad_utf8),
    ("raw_trailing_garbage", always, raw_trailing),
    ("raw_truncated", always, raw_truncated),
    ("raw_top_level_list", always, raw_top_list),
    ("raw_exponent_number", always, raw_exponent),
]


def check(raw):
    """Return 'pass', 'killed:<msg>' or 'crash:<type>'."""
    try:
        cert = V.load_json_strict(raw)
        V.verify_cert(cert)
        return "pass"
    except V.CertError as exc:
        return "killed:" + str(exc)[:120]
    except Exception as exc:  # crash = verifier robustness defect
        return "crash:" + type(exc).__name__


def main():
    cdir = os.path.join(HERE, "certificates")
    names = sorted(f for f in os.listdir(cdir) if f.endswith(".json"))
    certs = {}
    baseline = {}
    for nm in names:
        with open(os.path.join(cdir, nm), "rb") as fh:
            raw = fh.read()
        certs[nm] = raw
        baseline[nm] = check(raw)
    base_ok = all(v == "pass" for v in baseline.values())
    results = []
    parsed = {nm: V.load_json_strict(certs[nm]) for nm in names}
    for ki, (mname, applies, fn) in enumerate(CATALOGUE):
        cands = [nm for nm in names if applies(parsed[nm])]
        if not cands:
            continue
        # deterministic rotation: each kind hits PER_KIND different certificates
        picks = []
        j = 0
        while len(picks) < min(PER_KIND, len(cands)) and j < 4 * len(cands):
            nm = cands[(ki * 7 + j * 5) % len(cands)]
            if nm not in picks:
                picks.append(nm)
            j += 1
        for nm in picks:
            raw = fn(copy.deepcopy(parsed[nm]))
            if raw is None or raw == certs[nm]:
                continue
            verdict = check(raw)
            results.append({"mutation": mname, "certificate": nm,
                            "mutant_sha256": hashlib.sha256(raw).hexdigest(),
                            "verdict": verdict.split(":")[0],
                            "reason": verdict.partition(":")[2]})
    killed = sum(1 for r in results if r["verdict"] == "killed")
    survivors = [r for r in results if r["verdict"] == "pass"]
    crashes = [r for r in results if r["verdict"] == "crash"]
    kinds = sorted(set(r["mutation"] for r in results))
    per_kind = {}
    for r in results:
        d = per_kind.setdefault(r["mutation"], {"applied": 0, "killed": 0})
        d["applied"] += 1
        d["killed"] += r["verdict"] == "killed"
    report = {
        "suite": "mutate_hypergraph_flags.py",
        "baseline": baseline, "baseline_all_pass": base_ok,
        "mutation_kinds": len(kinds), "mutants": len(results), "killed": killed,
        "survivors": len(survivors), "crashes": len(crashes),
        "kill_rate": "%d/%d" % (killed, len(results)),
        "per_kind": per_kind,
        "survivor_list": survivors, "crash_list": crashes,
        "mutants_detail": results,
    }
    sys.stdout.write(json.dumps(report, indent=1, sort_keys=True) + "\n")
    ok = base_ok and not survivors and not crashes and len(results) >= 120 and len(kinds) >= 60
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
