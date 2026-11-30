#!/usr/bin/env python3
"""Independent zero-shared-code exact Z/Q verifier & Lean 4.36.0 auditor.

Strict invariants:
- Pure Python 3 standard library only (zero third-party imports).
- Exact integer (`int`) and rational (`fractions.Fraction`) arithmetic only:
  0 AST float constants, 0 AST Div (/), 0 AST Pow (**), 0 bare `assert` statements.
- Verifies conjectures_heritage_spec.json SHA-256 & strict JSON schema, Lean 4.36.0
  pure-Init zero-axiom proofs (static cross-bind + 21/21 axiom audit + `--live-lean`),
  Sidon/Singer/C1a/OQP #23, discrete matrix/cycle/Heisenberg/rank-two cores,
  ISMI/OpenITI classical heritage identities, and 20 negative controls.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter, deque
from fractions import Fraction
import hashlib
import hmac
from itertools import combinations, product
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from typing import Any, Callable


SPEC_FILENAME = "conjectures_heritage_spec.json"
CERT_FILENAME = "conjectures_heritage_certificate.json"
REPORT_FILENAME = "REPORT.md"
SCHEMA_SPEC = "math0.sidon_gramian_heritage.spec.v1"
SCHEMA_CERT = "math0.sidon_gramian_heritage.v1"
EXECUTION_MODE = "cpu_only_pure_q_and_pure_init_lean436"
ORACLE_CLASS = "exact"
PINNED_SPEC_SHA256 = "49d7ea6a42e345de3aef2bba2fba0b0b12a8fcdb69e141093aed8955eb1e8d57"

EXPECTED_NEGATIVE_CONTROLS = 20
EXPECTED_LEAN_THEOREMS = 21
EXPECTED_KILL_GATE_KEYS = (
    "sidon_singer_c1a_oqp_verified",
    "luminabench_plus4_witnesses_verified",
    "ismi_openiti_heritage_verified",
    "lean_zero_axioms_21_of_21",
    "pure_q_ast_and_negative_controls_pass",
)
EXPECTED_THEOREM_NAMES = (
    "sidon_difference_counting_bound_universal",
    "singer_q2_mod7_exact_sidon",
    "singer_q3_mod13_exact_sidon",
    "singer_q4_mod21_exact_sidon",
    "non_sidon_collision_and_erdos_turan_sharpness",
    "c1a_autoconv_sum_and_step_bound",
    "oqp23_welch_etf_d2_sic_gramian_exact",
    "unit_diameter_elim_budget_universal",
    "unit_diameter_n36_vs_a136184_counterexample",
    "consecutive_cycle_step_and_formula_bounds",
    "consecutive_cycle_0_to_j_path_universal",
    "heisenberg_group_assoc_and_word_sandwich",
    "heisenberg_pair_variance_cleared_universal",
    "rank_two_sharp_lower_bound_universal",
    "rank_two_q5_extension_witness",
    "al_karaji_sum_cubes_eq_sum_sq",
    "al_karaji_sum_cubes_cleared_universal",
    "al_samawal_laurent_monomial_index_law",
    "al_samawal_laurent_table_mul_exact",
    "ibn_al_haytham_cube_to_fourth_identity",
    "ibn_al_haytham_sum_fourth_powers_universal",
)

FORBIDDEN_LEAN_AXIOMS = (
    "Classical.choice",
    "propext",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
)

BANNED_IMPORTS = frozenset({
    "numpy",
    "scipy",
    "sympy",
    "torch",
    "cuda",
    "cupy",
    "jax",
    "tensorflow",
    "mpmath",
    "math",
    "cmath",
    "decimal",
    "statistics",
    "operator",
    "importlib",
    "builtins",
})

BANNED_AST_NAMES = frozenset({
    "float",
    "complex",
    "pow",
    "round",
    "eval",
    "exec",
    "compile",
    "__import__",
    "__builtins__",
    "builtins",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "importlib",
    "operator",
    "math",
    "cmath",
    "decimal",
    "statistics",
})

BANNED_AST_ATTRS = frozenset({
    "float",
    "complex",
    "truediv",
    "itruediv",
    "rtruediv",
    "__truediv__",
    "__itruediv__",
    "__rtruediv__",
    "__pow__",
    "__ipow__",
    "__rpow__",
    "from_float",
    "from_decimal",
    "__import__",
    "__builtins__",
    "__globals__",
})

FORBIDDEN_LAKEFILE_OPTS = (
    "moreLeanArgs",
    "weakLeanArgs",
    "moreGlobalServerArgs",
    "moreLeancArgs",
    "moreLinkArgs",
    "precompileModules",
    "moreServerOptions",
)

UNIX_HOME_RE = re.compile(chr(47) + "ho" + "me" + chr(47) + r"[A-Za-z0-9._-]+/")
BANNED_LEAN_TOKEN_RE = re.compile(
    r"(?:@\[extern\b|\b(?:sorry|admit|axiom|omega|native_decide|bv_decide|simp|ac_rfl|implemented_by|set_option|Classical\.choice|propext|Quot\.sound|sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler|unsafe|opaque|partial)\b)"
)
INT_DEC_RE = re.compile(r"^[+-]?[0-9]+$")

# 1,319-point step-function weights quantized by 10^6 (no floats in AST).
C1A_AV2_WEIGHTS_1319_CSV = "668421,470421,612648,614668,609860,596530,537054,546412,562439,574396,558228,583121,578475,581056,544077,542103,527309,490151,507224,441521,408666,323564,335960,202409,48642,1,1,0,1,2983,12976,23791,9904,21514,25154,6458,1,1,1,0,1,4,13089,5038,13835,31288,46799,40147,20973,2422,6103,31661,138295,117948,144451,139916,103048,76351,89436,49921,67977,46793,103023,159724,165874,228881,265430,304147,311389,320847,366060,375456,394365,421441,435052,434408,446621,369963,451150,407416,439266,457279,478292,506369,537142,486153,420347,371220,392232,290485,308597,298459,249057,246768,160997,219700,271728,237016,208827,199093,183777,162264,113832,153211,138418,138393,131931,95068,26591,71115,52637,42090,51782,32522,32788,21273,34303,30993,84171,150922,121684,210612,3,150527,166962,196356,184031,180384,184273,179550,221693,238330,251190,281908,307848,320917,315545,332480,360290,403167,386698,340775,365359,413654,288863,332489,415937,424204,427268,473631,481622,468374,454184,465846,469249,463736,416637,452481,407556,390891,411643,406691,429757,406187,389016,365846,343798,292813,256138,174081,171815,182431,230025,192335,162408,170646,181023,154750,130520,146289,160467,173730,174659,167584,155390,149157,133113,124093,66006,77019,125855,144135,165437,146282,133217,173325,179950,178134,215990,237208,258083,280819,283519,294388,324850,335344,352917,388504,443023,445601,458039,489438,486238,506646,537089,528648,508005,523803,508277,548567,537049,491911,489783,470929,473870,495156,474113,454849,450767,469080,443669,381379,336132,340118,321509,306070,272969,267313,245347,210080,191678,140739,168997,160623,144248,124140,118415,129216,128203,110177,90856,96294,85488,63490,39453,19318,14415,22079,43314,85177,60287,108717,136035,197920,191694,191598,126398,187156,227482,231345,213568,200052,168422,143969,128178,153966,175258,202945,245158,265877,295380,327501,376104,380481,373393,429957,377887,509124,3971,299564,257377,288492,340313,391975,457496,513508,503930,569685,596753,604496,599726,550289,500046,462575,407212,391351,334852,333964,237344,218494,137342,166914,222225,168749,195971,192809,220427,165665,107054,92231,65359,36127,13575,38222,74507,61588,82541,114619,121792,170987,227017,311351,313032,406780,446272,383722,440524,383388,348197,347962,241565,329085,270800,265747,249951,289396,309836,316314,291121,299482,283201,286584,266740,209284,163067,105469,88808,97729,169253,243601,310886,374986,408565,435600,490146,510873,576267,614746,606056,639417,630998,555542,479220,449647,431721,389373,335828,397572,452707,505887,531223,465279,402786,208473,29656,3799,1,1,0,1,1,1,1,1,151,137895,337815,285047,388329,448803,428600,431925,423036,466489,465545,461176,436996,398634,341109,384977,294358,344916,336086,324619,306199,300908,325098,319946,339045,332866,311392,322126,307357,291685,268566,240881,302902,275302,299519,254501,231130,140923,128580,100517,68706,15,145559,197667,241094,219617,154226,166368,137601,128807,148380,160244,283780,268827,217546,257803,283025,483213,556667,540464,124393,652877,595537,733489,623894,508986,514664,527694,465515,490050,447149,447578,414435,484075,472144,425291,390088,400769,369077,424183,421215,403827,353746,301753,246018,244852,338307,332638,236365,184065,136913,172550,190216,181794,149966,120477,105102,44882,55064,44277,29533,33381,58,103,3445,7413,55187,41835,36413,97398,97758,109019,90807,35839,25812,8473,43977,46914,37499,20927,46,54227,40780,2,0,0,0,0,0,0,0,0,0,0,0,0,12631,157445,2,151064,119728,50005,802,4903,5,1420,1,36595,16352,80919,1,0,1,15649,278065,168484,45840,0,4196,79,125549,135933,52406,392,0,0,0,0,0,0,0,0,0,0,0,45208,13753,0,0,1,120724,146080,1428691,28859,2374,826,0,2,20891,97628,18188,63375,71654,39196,53054,2,4093,55210,57316,5,0,0,0,3,423230,359041,235386,366295,296984,146452,34069,38508,141889,101735,1,0,22425,1,36949,38318,3,54826,98999,120587,117546,167894,189032,2,27,10274,22488,175177,125243,213194,343105,2,1,21858,66589,1,1,1512,20915,1,66984,8233,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23343,132098,190311,58965,25867,191528,418294,341420,362173,269813,33963,22565,1,1,111874,24283,0,837,7176,17731,21394,0,0,0,0,0,0,0,0,933,0,0,0,0,0,0,1,36272,16,93,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,1,1,0,1,1,156388,204132,138035,147020,218495,336325,460521,422694,594662,5,314811,113408,52249,32629,162074,318435,238429,278209,216473,344309,319225,360162,363626,430642,493766,531887,526897,470154,458102,380244,206489,22,209452,543311,785912,519723,347541,227171,367194,547982,443255,511195,525330,571449,487438,460458,623267,685795,642852,612981,446645,449630,450505,722465,543871,458457,435911,413548,601591,687904,513448,483800,470636,446450,373499,427640,392520,352146,274084,253985,377243,357156,316693,272749,387207,330352,349014,331921,274552,132825,138725,105385,5386,1,16706,10125,116995,1,8,45290,1708,7895,23292,40449,205200,322891,378438,354581,281684,166667,242566,195868,131924,88331,1,37,278390,333403,327507,319994,250063,48906,82443,154754,250223,295296,250444,145025,157324,264336,196726,108251,72490,84631,44126,51673,98482,32048,0,0,10,911577,5,0,0,1,0,0,0,0,0,0,0,186,8431,67791,197685,95178,30149,1403,207835,213726,647311,1013626,719816,482912,583053,281018,46799,3374,73219,222773,2565,12301,33080,75375,93,14310,7659,78378,115324,157441,42025,25203,2,250409,3,183390,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,137819,66017,157993,223588,2,48764,124495,97761,82090,194953,103393,131515,171854,149738,207183,148441,38760,49025,111074,18012,4,11265,16,0,1164,20303,102452,107372,17992,24131,88127,72938,78596,78,1,132235,295704,200287,74477,3,417742,411012,258936,58735,184,0,1,106966,149795,157360,387510,209642,47391,262297,13964,2253,93966,72806,64722,76168,455,1347,343,4600,0,1,47926,78991,119395,122764,103592,1,21424,273340,727470,909368,467438,138549,279036,96517,69562,124041,208643,359770,99029,73833,1,28613,42991,19260,41864,28450,10038,0,0,0,9,1568846,39,131858,3075,21436,0,0,0,46556,3,60596,148323,94199,161320,181586,281749,296123,210597,147368,54045,58560,78848,59097,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,148525,5189,65799,1,1238,91,186730,888560,857480,236827,31627,1025602,728951,398525,45375,0,3,599154,1027774,1043588,1075049,1114420,843122,1002242,947781,616541,466930,566411,546331,407908,496687,445757,423126,273323,140520,234085,496397,733672,605460,328426,597477,737516,894771,1438546,1538690,1448049,1377923,584155,115766,647777,206266,257398,101480,1001,168197,1,149992,85974,68542,31,365827,1312942,1166774,387676,168894,41742,242850,2961183,5922347"
C1A_AV2_EXPECTED_LEN = 1319
C1A_AV2_EXPECTED_SUM = 248101910
C1A_AV2_EXPECTED_MAX_CONV = 35074521557714
C1A_AV2_EXPECTED_Q = Fraction(23131646967312383, 15388639436412025)


class ExactVerificationError(ValueError):
    """Fail-closed domain error carrying a structured diagnostic code."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(condition: bool, code: str, detail: str) -> None:
    if not condition:
        raise ExactVerificationError(code, detail)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def require_strict_int(val: Any, code: str, detail: str) -> int:
    require_ok(type(val) is int, code, detail)
    return val


def require_strict_int_list(val: Any, code: str, detail: str) -> list[int]:
    require_ok(type(val) is list and all(type(item) is int for item in val), code, detail)
    return val


def strict_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_eq(x, y) for x, y in zip(a, b))
    return a == b


def int_pow(base: int, exp: int) -> int:
    require_strict_int(base, "BAD_INT_TYPE", f"int_pow base must be strict int, got {type(base).__name__}")
    require_strict_int(exp, "BAD_INT_TYPE", f"int_pow exp must be strict int, got {type(exp).__name__}")
    require_ok(exp >= 0, "NEG_EXPONENT", f"integer exponent must be >= 0, got {exp}")
    res = 1
    cur = base
    e = exp
    for _ in range(exp.bit_length()):
        if e & 1:
            res = res * cur
        cur = cur * cur
        e = e >> 1
    return res


def q_pow(base: Fraction, exp: int) -> Fraction:
    require_ok(isinstance(base, Fraction), "BAD_Q_TYPE", "q_pow base must be Fraction")
    require_strict_int(exp, "BAD_INT_TYPE", f"q_pow exp must be strict int, got {type(exp).__name__}")
    return Fraction(int_pow(base.numerator, exp), int_pow(base.denominator, exp))


def q_div(num_q: Fraction, den_q: Fraction) -> Fraction:
    require_ok(isinstance(num_q, Fraction) and isinstance(den_q, Fraction), "BAD_Q_TYPE", "q_div requires Fraction operands")
    require_ok(den_q != 0, "ZERO_DIVISOR", "rational divisor must be nonzero")
    return num_q * Fraction(den_q.denominator, den_q.numerator)


def parse_fraction_str(raw: str) -> Fraction:
    require_ok(type(raw) is str, "BAD_Q_TYPE", "rational literal must be str")
    s = raw.strip()
    if "/" in s:
        parts = s.split("/")
        require_ok(len(parts) == 2, "BAD_Q_SYNTAX", f"malformed fraction {raw!r}")
        num_s, den_s = parts[0].strip(), parts[1].strip()
        require_ok(bool(INT_DEC_RE.match(num_s)) and bool(INT_DEC_RE.match(den_s)), "BAD_Q_SYNTAX", f"non-integer parts in {raw!r}")
        den = int(den_s)
        require_ok(den > 0, "BAD_Q_DENOM", f"fraction denominator must be positive, got {den}")
        return Fraction(int(num_s), den)
    require_ok(bool(INT_DEC_RE.match(s)), "BAD_Q_SYNTAX", f"non-integer literal {raw!r}")
    return Fraction(int(s), 1)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    require_ok(path.is_file(), "MISSING_FILE", f"missing file: {path.name}")
    return sha256_bytes(path.read_bytes())


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n"


def loads_strict_json(raw: str) -> Any:
    require_ok(type(raw) is str, "BAD_JSON_TYPE", "JSON payload must be str")

    def reject_float(tok: str) -> Any:
        raise ExactVerificationError("JSON_FLOAT_FORBIDDEN", f"JSON float token forbidden: {tok!r}")

    def reject_const(tok: str) -> Any:
        raise ExactVerificationError("JSON_FLOAT_FORBIDDEN", f"JSON non-finite constant forbidden: {tok!r}")

    def check_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "JSON_DUP_KEY", f"duplicate JSON key: {k!r}")
            out[k] = v
        return out

    return json.loads(
        raw,
        parse_float=reject_float,
        parse_constant=reject_const,
        object_pairs_hook=check_pairs,
    )


def scan_python_ast_hygiene(script_path: Path, source_override: str | None = None) -> dict[str, int]:
    src = script_path.read_bytes().decode("utf-8") if source_override is None else source_override
    require_ok("\r\n" not in src, "CRLF_LINE_ENDING", "CRLF line endings forbidden")
    tree = ast.parse(src, filename=script_path.name)

    float_nodes = 0
    div_nodes = 0
    pow_nodes = 0
    assert_nodes = 0
    banned_imports = 0

    fraction_names: set[str] = {"Fraction"}
    fractions_mod_names: set[str] = {"fractions"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "fractions":
                    fractions_mod_names.add(alias.asname or alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module == "fractions":
            for alias in node.names:
                if alias.name == "Fraction":
                    fraction_names.add(alias.asname or alias.name)
                elif alias.name == "*":
                    banned_imports += 1

    # Propagate simple variable aliases of Fraction / fractions.Fraction
    changed = True
    while changed:
        changed = False
        for node in ast.walk(tree):
            if isinstance(node, ast.Assign):
                is_frac_val = (
                    (isinstance(node.value, ast.Name) and node.value.id in fraction_names)
                    or (
                        isinstance(node.value, ast.Attribute)
                        and node.value.attr == "Fraction"
                        and isinstance(node.value.value, ast.Name)
                        and node.value.value.id in fractions_mod_names
                    )
                )
                if is_frac_val:
                    for tgt in node.targets:
                        if isinstance(tgt, ast.Name) and tgt.id not in fraction_names:
                            fraction_names.add(tgt.id)
                            changed = True

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            val = node.value
            if val is not None and val is not Ellipsis and not isinstance(val, (bool, int, str, bytes)):
                float_nodes += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_nodes += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            pow_nodes += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            div_nodes += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Pow):
            pow_nodes += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_IMPORTS:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module is not None:
            if node.module.split(".")[0] in BANNED_IMPORTS:
                banned_imports += 1
        elif isinstance(node, ast.Name) and node.id in BANNED_AST_NAMES:
            if node.id == "pow":
                pow_nodes += 1
            elif node.id == "operator":
                div_nodes += 1
            elif node.id in {"float", "complex", "round"}:
                float_nodes += 1
            else:
                banned_imports += 1
        elif isinstance(node, ast.Attribute) and node.attr in BANNED_AST_ATTRS:
            if node.attr in {"__pow__", "__ipow__", "__rpow__"}:
                pow_nodes += 1
            elif node.attr in {"truediv", "itruediv", "rtruediv", "__truediv__", "__itruediv__", "__rtruediv__"}:
                div_nodes += 1
            elif node.attr in {"__import__", "__builtins__", "__globals__"}:
                banned_imports += 1
            else:
                float_nodes += 1
        elif isinstance(node, ast.Call):
            is_frac_call = (
                (isinstance(node.func, ast.Name) and node.func.id in fraction_names)
                or (isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction")
            )
            if is_frac_call:
                if len(node.args) != 2 or len(node.keywords) != 0:
                    float_nodes += 1
                else:
                    for arg in node.args:
                        if isinstance(arg, ast.Starred):
                            float_nodes += 1
                        elif isinstance(arg, ast.Constant) and not is_strict_int(arg.value):
                            float_nodes += 1

    unix_home_leaks = len(UNIX_HOME_RE.findall(src))
    counts = {
        "float_nodes": float_nodes,
        "div_nodes": div_nodes,
        "pow_nodes": pow_nodes,
        "assert_nodes": assert_nodes,
        "banned_imports": banned_imports,
        "unix_home_leaks": unix_home_leaks,
    }
    require_ok(
        all(val == 0 for val in counts.values()),
        "AST_HYGIENE_FAIL",
        f"AST/hygiene violation: {counts}",
    )
    return counts


def validate_spec_schema(data: dict[str, Any]) -> None:
    require_ok(isinstance(data, dict), "SPEC_TYPE_MISMATCH", "Spec must be a JSON object")
    require_ok(data.get("schema") == SCHEMA_SPEC, "SPEC_SCHEMA_MISMATCH", f"bad schema {data.get('schema')}")
    require_ok(data.get("execution_mode") == EXECUTION_MODE, "SPEC_EXEC_MODE_MISMATCH", f"bad execution_mode {data.get('execution_mode')}")
    require_ok(data.get("oracle_class") == ORACLE_CLASS, "SPEC_ORACLE_MISMATCH", "oracle_class must be exact")
    require_ok(type(data.get("title")) is str and len(data["title"]) > 0, "SPEC_TITLE_MISMATCH", "title must be non-empty str")
    require_ok(
        is_strict_int(data.get("expected_negative_controls")) and data.get("expected_negative_controls") == EXPECTED_NEGATIVE_CONTROLS,
        "SPEC_NEG_CTRL_MISMATCH",
        "expected_negative_controls mismatch",
    )

    kg = data.get("kill_gates")
    require_ok(
        isinstance(kg, dict)
        and set(kg.keys()) == set(EXPECTED_KILL_GATE_KEYS)
        and all(type(v) is str and len(v) > 0 for v in kg.values()),
        "SPEC_KILL_GATES_MISMATCH",
        "Spec kill_gates keys/descriptions mismatch",
    )

    lean_spec = data.get("lean_spec")
    require_ok(isinstance(lean_spec, dict), "SPEC_LEAN_SPEC", "lean_spec must be object")
    require_ok(
        is_strict_int(lean_spec.get("expected_theorem_count"))
        and lean_spec.get("expected_theorem_count") == EXPECTED_LEAN_THEOREMS,
        "SPEC_LEAN_COUNT",
        "theorem count mismatch",
    )
    require_ok(lean_spec.get("allow_packages") == [], "SPEC_ALLOW_PKGS", "allow_packages must be empty")
    require_ok(lean_spec.get("module") == "ConjecturesAndHeritage", "SPEC_LEAN_MODULE", "lean_spec.module mismatch")
    require_ok(lean_spec.get("verify_module") == "VerifyAxioms", "SPEC_VERIFY_MODULE", "lean_spec.verify_module mismatch")
    require_ok(lean_spec.get("toolchain") == "leanprover/lean4:v4.36.0", "SPEC_TOOLCHAIN", "lean_spec.toolchain mismatch")
    forb_ax = lean_spec.get("forbidden_axioms")
    require_ok(
        isinstance(forb_ax, list)
        and all(type(ax) is str for ax in forb_ax)
        and set(forb_ax) == set(FORBIDDEN_LEAN_AXIOMS),
        "SPEC_FORBIDDEN_AXIOMS",
        "lean_spec.forbidden_axioms mismatch",
    )

    s1 = data.get("sidon_and_c1a")
    require_ok(isinstance(s1, dict), "SPEC_S1_TYPE", "sidon_and_c1a must be object")
    require_strict_int_list(s1.get("singer_moduli_q"), "SPEC_S1_Q", "singer_moduli_q must be int list")
    require_ok(isinstance(s1.get("singer_sets"), dict), "SPEC_S1_SETS", "singer_sets must be object")
    for k_q, v_set in s1["singer_sets"].items():
        require_ok(type(k_q) is str, "SPEC_S1_KEY", "singer_sets key must be str")
        require_strict_int_list(v_set, "SPEC_S1_VAL", "singer_sets values must be int lists")
    require_strict_int_list(s1.get("erdos_n11_sidon"), "SPEC_S1_ERDOS", "erdos_n11_sidon must be int list")
    require_strict_int_list(s1.get("c1a_compact_weights_24"), "SPEC_S1_C1A24", "c1a_compact_weights_24 must be int list")
    require_strict_int(s1.get("oqp23_d"), "SPEC_S1_OQP", "oqp23_d must be strict int")

    s2 = data.get("luminabench_plus4")
    require_ok(isinstance(s2, dict), "SPEC_S2_TYPE", "luminabench_plus4 must be object")
    for int_k in (
        "unit_diameter_n36", "unit_diameter_bound36", "liedahl_a136184_36",
        "consecutive_cycle_max_n", "consecutive_cycle_sample_n", "consecutive_cycle_sample_k",
        "consecutive_cycle_sample_diam", "heisenberg_d14_m2_diam", "heisenberg_d14_m2_mode",
        "heisenberg_d7_m4_diam", "heisenberg_d7_m4_mode", "rank_two_q5", "rank_two_threshold_q5",
    ):
        require_strict_int(s2.get(int_k), "SPEC_S2_INT", f"{int_k} must be strict int")
    require_strict_int_list(s2.get("unit_diameter_bfs_small"), "SPEC_S2_BFS", "unit_diameter_bfs_small must be int list")
    require_strict_int_list(s2.get("rank_two_prime_powers"), "SPEC_S2_RANK2", "rank_two_prime_powers must be int list")

    s3 = data.get("ismi_openiti_heritage")
    require_ok(isinstance(s3, dict), "SPEC_S3_TYPE", "ismi_openiti_heritage must be object")
    for int_k in (
        "heritage_test_max_n", "al_karaji_ismi_person", "al_karaji_ismi_text",
        "al_samawal_ismi_person", "al_samawal_ismi_text", "ibn_al_haytham_ismi_person",
        "ibn_al_haytham_denom",
    ):
        require_strict_int(s3.get(int_k), "SPEC_S3_INT", f"{int_k} must be strict int")
    require_ok(type(s3.get("ibn_al_haytham_treatise")) is str and len(s3["ibn_al_haytham_treatise"]) > 0, "SPEC_S3_TREATISE", "ibn_al_haytham_treatise must be non-empty str")


def load_and_verify_spec(study_dir: Path, raw_override: str | None = None) -> tuple[dict[str, Any], str]:
    spec_path = study_dir.joinpath(SPEC_FILENAME)
    if raw_override is None:
        require_ok(spec_path.is_file(), "MISSING_SPEC", f"missing {SPEC_FILENAME}")
        raw = spec_path.read_text(encoding="utf-8")
    else:
        raw = raw_override
    actual_sha = sha256_bytes(raw.encode("utf-8"))
    require_ok(hmac.compare_digest(actual_sha, PINNED_SPEC_SHA256), "SPEC_SHA_MISMATCH", f"Spec SHA mismatch: {actual_sha} != {PINNED_SPEC_SHA256}")
    data = loads_strict_json(raw)
    validate_spec_schema(data)
    return data, actual_sha


# ---------------------------------------------------------------------------
# Pillar 1: formal-conjectures / erdosproblems / OQP #23
# ---------------------------------------------------------------------------

def verify_sidon_counting_bound(k: int, span: int) -> None:
    k = require_strict_int(k, "SIDON_TYPE_BAD", f"Sidon k must be int, got {type(k).__name__}")
    span = require_strict_int(span, "SIDON_TYPE_BAD", f"Sidon span must be int, got {type(span).__name__}")
    require_ok(k >= 0 and span >= 0, "SIDON_NEG", f"Sidon bound args must be non-negative: k={k}, span={span}")
    require_ok(k * (k - 1) <= 2 * span, "SIDON_BOUND_BREACH", f"k(k-1)={k * (k - 1)} > 2*span={2 * span}")


def verify_sidon_int_set(items: list[int], upper_n: int) -> None:
    items = require_strict_int_list(items, "SIDON_TYPE_BAD", "Sidon items must be list[int]")
    upper_n = require_strict_int(upper_n, "SIDON_TYPE_BAD", "Sidon upper_n must be int")
    require_ok(len(items) == len(set(items)), "SIDON_DUP", "Sidon set contains duplicates")
    for x in items:
        require_ok(0 <= x < upper_n, "SIDON_OOB", f"Sidon element {x} out of [0, {upper_n})")
    diffs: set[int] = set()
    for i, a in enumerate(items):
        for j, b in enumerate(items):
            if i != j:
                d = a - b
                require_ok(d not in diffs, "SIDON_COLLISION", f"repeated difference {d}")
                diffs.add(d)
    if items:
        verify_sidon_counting_bound(len(items), max(items) - min(items))


def verify_singer_diff_set(q: int, m: int, d_set: list[int]) -> None:
    q = require_strict_int(q, "SINGER_TYPE_BAD", "Singer q must be int")
    m = require_strict_int(m, "SINGER_TYPE_BAD", "Singer m must be int")
    d_set = require_strict_int_list(d_set, "SINGER_TYPE_BAD", "Singer set must be list[int]")
    require_ok(q >= 2 and m == q * q + q + 1, "SINGER_MOD_BAD", f"bad Singer modulus ({q}, {m})")
    require_ok(len(d_set) == q + 1 and len(set(d_set)) == q + 1, "SINGER_CARD_BAD", f"bad Singer size for q={q}")
    for x in d_set:
        require_ok(0 <= x < m, "SINGER_ELEM_OOB", f"Singer element {x} not in [0, {m})")
    diffs = [(a - b) % m for i, a in enumerate(d_set) for j, b in enumerate(d_set) if i != j]
    counts = Counter(diffs)
    require_ok(set(counts.keys()) == set(range(1, m)), "SINGER_MISSING_RES", f"missing nonzero residues mod {m}")


def verify_erdos_n11_sharpness(n_limit: int) -> None:
    n_limit = require_strict_int(n_limit, "ERDOS_TYPE_BAD", "n_limit must be int")
    require_ok(n_limit >= 1, "ERDOS_LIMIT_BAD", f"bad n_limit {n_limit}")
    has_len5 = False
    for cand in combinations(range(n_limit), 5):
        diffs = {b - a for a, b in combinations(cand, 2)}
        if len(diffs) == 10:
            has_len5 = True
            break
    require_ok(not has_len5, "ERDOS_N11_NOT_SHARP", f"unexpected 5-Sidon set in {{0..{n_limit - 1}}}")


def verify_pillar1_sidon_singer_erdos(study_spec: dict[str, Any]) -> dict[str, Any]:
    sec = study_spec["sidon_and_c1a"]
    verified_q: list[int] = []
    for q in sec["singer_moduli_q"]:
        q_int = require_strict_int(q, "SINGER_TYPE_BAD", "Singer modulus q must be int")
        m = q_int * q_int + q_int + 1
        d_set = sec["singer_sets"][str(q_int)]
        verify_singer_diff_set(q_int, m, d_set)
        verified_q.append(q_int)

    erdos_n11 = require_strict_int_list(sec["erdos_n11_sidon"], "SIDON_TYPE_BAD", "erdos_n11_sidon must be list[int]")
    verify_sidon_int_set(erdos_n11, 12)
    erdos_max = max(erdos_n11)
    require_ok(erdos_max == 11, "ERDOS_N11_SHARP", "erdos_n11_sidon must reach 11")
    verify_erdos_n11_sharpness(erdos_max)

    return {
        "singer_q_verified": verified_q,
        "erdos_n11_sidon": erdos_n11,
        "erdos_turan_gap_sharp_at_n11": True,
    }


def convolve_self_int(weights: list[int]) -> list[int]:
    weights = require_strict_int_list(weights, "C1A_TYPE_BAD", "C1a weights must be list[int]")
    n = len(weights)
    require_ok(n > 0, "C1A_EMPTY", "C1a weights must be non-empty")
    for w in weights:
        require_ok(w >= 0, "C1A_NEGATIVE_WEIGHT", f"C1a negative weight forbidden: {w}")
    conv = [0] * (2 * n - 1)
    for i, wi in enumerate(weights):
        if wi > 0:
            conv[2 * i] += wi * wi
            for j in range(i + 1, n):
                wj = weights[j]
                if wj > 0:
                    conv[i + j] += 2 * wi * wj
    return conv


def eval_c1a_step_q(weights: list[int]) -> tuple[Fraction, int, int]:
    conv = convolve_self_int(weights)
    total = sum(weights)
    require_ok(total > 0, "C1A_ZERO_SUM", "C1a weights must have positive sum")
    mx = max(conv)
    return Fraction(2 * len(weights) * mx, total * total), total, mx


def parse_av2_1319_weights(csv_text: str) -> list[int]:
    tokens = [tok.strip() for tok in csv_text.split(",") if tok.strip()]
    require_ok(len(tokens) == C1A_AV2_EXPECTED_LEN, "C1A_AV2_LEN", f"expected 1319 tokens, got {len(tokens)}")
    out: list[int] = []
    for tok in tokens:
        require_ok(INT_DEC_RE.fullmatch(tok) is not None, "C1A_AV2_TOKEN", f"non-integer AV2 weight {tok!r}")
        out.append(int(tok))
    return out


def verify_c1a_24_slice(w24: list[int], upper24: Fraction) -> tuple[Fraction, int, int]:
    w24 = require_strict_int_list(w24, "C1A_TYPE_BAD", "24-bin weights must be list[int]")
    require_ok(len(w24) == 24, "C1A_24_LEN", "compact weights must have 24 bins")
    q24, s24, mx24 = eval_c1a_step_q(w24)
    require_ok(q24 == Fraction(1112, 675), "C1A_24_VALUE", f"unexpected 24-bin ratio {q24}")
    require_ok(q24 <= upper24, "C1A_UPPER_BREACH", f"{q24} > {upper24}")
    return q24, s24, mx24


def verify_c1a_av2_slice(w1319: list[int], upper_av2: Fraction, lower_pbv: Fraction) -> tuple[Fraction, int, int]:
    w1319 = require_strict_int_list(w1319, "C1A_TYPE_BAD", "1319-bin weights must be list[int]")
    require_ok(len(w1319) == C1A_AV2_EXPECTED_LEN, "C1A_AV2_LEN", f"expected 1319 bins, got {len(w1319)}")
    q1319, s1319, mx1319 = eval_c1a_step_q(w1319)
    require_ok(s1319 == C1A_AV2_EXPECTED_SUM, "C1A_AV2_SUM", f"unexpected AV2 sum {s1319}")
    require_ok(mx1319 == C1A_AV2_EXPECTED_MAX_CONV, "C1A_AV2_CONV", f"unexpected AV2 max conv {mx1319}")
    require_ok(lower_pbv < q1319 and q1319 <= upper_av2, "C1A_AV2_BOUNDS", f"AV2 {q1319} outside ({lower_pbv}, {upper_av2}]")
    return q1319, s1319, mx1319


def verify_c1a_bounds(study_spec: dict[str, Any]) -> dict[str, Any]:
    sec = study_spec["sidon_and_c1a"]
    upper24 = parse_fraction_str(sec["c1a_lean_upper_q"])
    q24, s24, mx24 = verify_c1a_24_slice(sec["c1a_compact_weights_24"], upper24)

    w1319 = parse_av2_1319_weights(C1A_AV2_WEIGHTS_1319_CSV)
    upper_av2 = parse_fraction_str(sec["c1a_av2_upper_q"])
    lower_pbv = parse_fraction_str(sec["c1a_pbv_lower_q"])
    q1319, s1319, mx1319 = verify_c1a_av2_slice(w1319, upper_av2, lower_pbv)

    return {
        "c1a_24bin_sum": s24,
        "c1a_24bin_max_conv": mx24,
        "c1a_24bin_q": f"{q24.numerator}/{q24.denominator}",
        "c1a_24bin_upper_q": f"{upper24.numerator}/{upper24.denominator}",
        "c1a_av2_1319_sum": s1319,
        "c1a_av2_1319_max_conv": mx1319,
        "c1a_av2_1319_q": f"{q1319.numerator}/{q1319.denominator}",
        "c1a_av2_1319_upper_q": f"{upper_av2.numerator}/{upper_av2.denominator}",
        "c1a_pbv_lower_q": f"{lower_pbv.numerator}/{lower_pbv.denominator}",
    }


def check_oqp23_overlap_grid(overlaps: list[list[Fraction]], d: int, welch_q: Fraction) -> Fraction:
    d = require_strict_int(d, "OQP23_DIM_TYPE", "d must be int")
    n = len(overlaps)
    require_ok(n > 0 and all(len(row) == n for row in overlaps), "OQP23_SHAPE", "overlap matrix must be non-empty square")
    for i, row in enumerate(overlaps):
        for j, ov in enumerate(row):
            require_ok(isinstance(ov, Fraction), "OQP23_FRAC", "overlap entry must be Fraction")
            if i == j:
                require_ok(ov == 1, "OQP23_DIAG", f"diagonal overlap != 1: {ov}")
            else:
                require_ok(ov == welch_q, "OQP23_ETF_BREACH", f"off-diagonal overlap {ov} != Welch {welch_q}")
    sum_ov = sum(ov for row in overlaps for ov in row)
    require_ok(sum_ov == q_div(Fraction(n * n, 1), Fraction(d, 1)), "OQP23_FRAME_POTENTIAL", "frame potential mismatch")
    return sum_ov


def check_oqp23_cleared_sum(total_cleared: int, n: int) -> None:
    expected_cleared = n * 36 + n * (n - 1) * 4
    require_ok(total_cleared == expected_cleared, "OQP23_CLEARED_SUM", f"{total_cleared} != {expected_cleared}")


def verify_oqp23_bloch_etf(study_spec: dict[str, Any], bloch_vecs: list[tuple[int, int, int]] | None = None) -> dict[str, Any]:
    sec = study_spec["sidon_and_c1a"]
    d = require_strict_int(sec["oqp23_d"], "OQP23_DIM_TYPE", "oqp23_d must be int")
    require_ok(d == 2, "OQP23_DIM", f"expected d=2, got {d}")
    vecs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)] if bloch_vecs is None else bloch_vecs
    n = len(vecs)
    require_ok(n == d * d, "OQP23_COUNT", f"expected d^2=4 vectors, got {n}")
    welch_q = q_div(Fraction(n - d, 1), Fraction(d * (n - 1), 1))
    expected_offdiag = parse_fraction_str(sec["oqp23_welch_offdiag_q"])
    require_ok(welch_q == expected_offdiag, "OQP23_WELCH_MISMATCH", f"{welch_q} != {expected_offdiag}")

    overlaps: list[list[Fraction]] = []
    total_cleared = 0
    for i, u in enumerate(vecs):
        require_ok(isinstance(u, tuple) and len(u) == 3, "OQP23_VEC_SHAPE", f"bad Bloch vector at {i}")
        ux = require_strict_int(u[0], "OQP23_VEC_TYPE", "Bloch coord must be int")
        uy = require_strict_int(u[1], "OQP23_VEC_TYPE", "Bloch coord must be int")
        uz = require_strict_int(u[2], "OQP23_VEC_TYPE", "Bloch coord must be int")
        nu = ux * ux + uy * uy + uz * uz
        require_ok(nu == 3, "OQP23_NORM", f"Bloch norm^2 != 3 at {i}: {nu}")
        row: list[Fraction] = []
        for v in vecs:
            vx = require_strict_int(v[0], "OQP23_VEC_TYPE", "Bloch coord must be int")
            vy = require_strict_int(v[1], "OQP23_VEC_TYPE", "Bloch coord must be int")
            vz = require_strict_int(v[2], "OQP23_VEC_TYPE", "Bloch coord must be int")
            dot = ux * vx + uy * vy + uz * vz
            row.append(Fraction(3 + dot, 6))
            total_cleared += (3 + dot) * (3 + dot)
        overlaps.append(row)

    sum_ov = check_oqp23_overlap_grid(overlaps, d, welch_q)
    check_oqp23_cleared_sum(total_cleared, n)
    return {
        "oqp23_d": d,
        "oqp23_offdiag_q": f"{welch_q.numerator}/{welch_q.denominator}",
        "oqp23_frame_potential_q": f"{sum_ov.numerator}/{sum_ov.denominator}",
        "oqp23_cleared_sq_sum": total_cleared,
    }


# ---------------------------------------------------------------------------
# Pillar 2: LuminaBench +4 (2026-11-28)
# ---------------------------------------------------------------------------

def unit_group_id(n: int) -> int:
    n = require_strict_int(n, "UNIT_TYPE_BAD", "n must be int")
    require_ok(n >= 1, "UNIT_N_BAD", f"unit group dimension must be >= 1, got {n}")
    acc = 0
    for i in range(n):
        acc |= 1 << (i * n + i)
    return acc


def unit_gen_step(x: int, n: int, idx: int) -> int:
    row = (x >> ((idx + 1) * n)) & ((1 << n) - 1)
    return x ^ (row << (idx * n))


def unit_diameter_bfs(n: int, step_fn: Callable[[int, int, int], int] = unit_gen_step) -> int:
    n = require_strict_int(n, "UNIT_TYPE_BAD", "n must be int")
    ident = unit_group_id(n)
    todo = deque([(ident, 0)])
    seen = {ident}
    max_dist = 0
    while todo:
        x, dist = todo.popleft()
        if dist > max_dist:
            max_dist = dist
        for idx in range(n - 1):
            y = step_fn(x, n, idx)
            if y not in seen:
                seen.add(y)
                todo.append((y, dist + 1))
    require_ok(len(seen) == (1 << (n * (n - 1) // 2)), "UNIT_GROUP_SIZE", f"incomplete group for n={n}")
    return max_dist


def unit_eliminate_rows(rows: list[int]) -> tuple[list[int], list[int]]:
    work = list(require_strict_int_list(rows, "UNIT_TYPE_BAD", "rows must be list[int]"))
    moves: list[int] = []
    n = len(work)
    for j in range(n - 1, 0, -1):
        for i in range(j - 1, -1, -1):
            if ((work[i] >> j) & 1) == 0:
                work[i] ^= work[i + 1]
                moves.append(i)
        for i in range(j):
            work[i] ^= work[i + 1]
            moves.append(i)
    return work, moves


def verify_unit_elim_result(rows: list[int], reduced: list[int], moves: list[int], bound: int) -> None:
    rows = require_strict_int_list(rows, "UNIT_TYPE_BAD", "rows must be list[int]")
    reduced = require_strict_int_list(reduced, "UNIT_TYPE_BAD", "reduced must be list[int]")
    moves = require_strict_int_list(moves, "UNIT_TYPE_BAD", "moves must be list[int]")
    bound = require_strict_int(bound, "UNIT_TYPE_BAD", "bound must be int")
    n = len(rows)
    require_ok(reduced == [1 << i for i in range(n)], "UNIT_REDUCE_MISMATCH", "elimination did not yield identity rows")
    require_ok(len(moves) <= bound, "UNIT_MOVES_EXCEED", f"{len(moves)} > {bound}")
    verify_unit_replay_moves(rows, moves)


def verify_unit_replay_moves(rows: list[int], moves: list[int]) -> None:
    rows = require_strict_int_list(rows, "UNIT_TYPE_BAD", "rows must be list[int]")
    moves = require_strict_int_list(moves, "UNIT_TYPE_BAD", "moves must be list[int]")
    n = len(rows)
    x = sum(row << (n * i) for i, row in enumerate(rows))
    for mv in moves:
        require_ok(0 <= mv < n - 1, "UNIT_MOVE_OOB", f"invalid row move {mv}")
        x = unit_gen_step(x, n, mv)
    require_ok(x == unit_group_id(n), "UNIT_ELIM_FAIL", "move sequence did not reduce to identity")


def poly_mul_int_list(a: list[int], b: list[int]) -> list[int]:
    a = require_strict_int_list(a, "POLY_TYPE_BAD", "polynomial a must be list[int]")
    b = require_strict_int_list(b, "POLY_TYPE_BAD", "polynomial b must be list[int]")
    require_ok(len(a) > 0 and len(b) > 0, "POLY_EMPTY", "polynomials must be non-empty")
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def compute_liedahl_a136184(max_n: int) -> list[int]:
    max_n = require_strict_int(max_n, "LIEDAHL_TYPE_BAD", "max_n must be int")
    require_ok(max_n >= 3, "LIEDAHL_MAX_N", f"max_n must be >= 3, got {max_n}")
    den = [1]
    for fac in [[1, -1], [1, -1], [1, -1], [1, -1], [1, 1], [1, 1], [1, 1, 1]]:
        den = poly_mul_int_list(den, fac)
    num = {1: 1, 2: 1, 4: 1, 7: -1, 9: 1, 10: -1, 11: -1}
    terms: list[int] = []
    for i in range(max_n + 1):
        corr = sum(den[j] * terms[i - j] for j in range(1, min(i, len(den) - 1) + 1))
        terms.append(num.get(i, 0) - corr)
    return terms


def check_liedahl_counterexample(terms: list[int], n36: int, bound36: int, expected_a36: int) -> None:
    terms = require_strict_int_list(terms, "LIEDAHL_TYPE_BAD", "terms must be list[int]")
    n36 = require_strict_int(n36, "LIEDAHL_TYPE_BAD", "n36 must be int")
    bound36 = require_strict_int(bound36, "LIEDAHL_TYPE_BAD", "bound36 must be int")
    expected_a36 = require_strict_int(expected_a36, "LIEDAHL_TYPE_BAD", "expected_a36 must be int")
    require_ok(terms[3] == 4 and terms[n36] == expected_a36, "LIEDAHL_SEQ_MISMATCH", f"A136184({n36})={terms[n36]}")
    require_ok(terms[n36] > bound36, "LIEDAHL_NOT_STRICT_GT", f"{terms[n36]} <= {bound36}")


def verify_unit_diameter_v2(study_spec: dict[str, Any]) -> dict[str, Any]:
    sec = study_spec["luminabench_plus4"]
    small = [unit_diameter_bfs(n) for n in range(2, 7)]
    require_ok(small == sec["unit_diameter_bfs_small"], "UNIT_BFS_MISMATCH", f"BFS 2..6 {small} != {sec['unit_diameter_bfs_small']}")

    n36 = require_strict_int(sec["unit_diameter_n36"], "UNIT_TYPE_BAD", "unit_diameter_n36 must be int")
    bound36 = require_strict_int(sec["unit_diameter_bound36"], "UNIT_TYPE_BAD", "unit_diameter_bound36 must be int")
    require_ok(bound36 == n36 * (n36 - 1), "UNIT_BOUND_MISMATCH", "unit_diameter_bound36 mismatch")

    rng = random.Random(2609)
    max_moves = 0
    for _ in range(64):
        rows = [(1 << i) | (rng.getrandbits(n36 - i - 1) << (i + 1)) for i in range(n36)]
        reduced, moves = unit_eliminate_rows(rows)
        verify_unit_elim_result(rows, reduced, moves, bound36)
        if len(moves) > max_moves:
            max_moves = len(moves)

    terms = compute_liedahl_a136184(n36)
    check_liedahl_counterexample(terms, n36, bound36, sec["liedahl_a136184_36"])

    return {
        "unit_diameter_bfs_2_to_6": small,
        "unit_diameter_n36_replays": 64,
        "unit_diameter_n36_max_moves": max_moves,
        "unit_diameter_bound36": bound36,
        "liedahl_a136184_36": terms[36],
    }


def conj18_diam(n: int, k: int) -> int:
    n = require_strict_int(n, "CONJ18_TYPE_BAD", "n must be int")
    k = require_strict_int(k, "CONJ18_TYPE_BAD", "k must be int")
    require_ok(2 <= k < n, "CONJ18_ARGS", f"require 2 <= k < n, got n={n}, k={k}")
    q = k - 1
    adj = 1 if (k % 2 == 1 and 2 <= n % q <= q // 2) else 0
    return (2 * n + k * (k - 4)) // (2 * q) + 1 - adj


def conj18_graph_bfs(n: int, k: int, start: int) -> dict[int, int]:
    n = require_strict_int(n, "CONJ18_TYPE_BAD", "n must be int")
    k = require_strict_int(k, "CONJ18_TYPE_BAD", "k must be int")
    start = require_strict_int(start, "CONJ18_TYPE_BAD", "start must be int")
    require_ok(2 <= k <= n and 0 <= start < n, "CONJ18_ARGS", f"bad BFS args n={n}, k={k}, start={start}")
    adj = [set() for _ in range(n)]
    for block_start in range(n - k + 1):
        blk = list(range(block_start, block_start + k))
        for left, right in zip(blk, blk[1:] + blk[:1]):
            adj[left].add(right)
            adj[right].add(left)
    dist = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def check_conj18_graph(n: int, k: int, bound: int, bfs_fn: Callable[[int, int, int], dict[int, int]] = conj18_graph_bfs) -> int:
    n = require_strict_int(n, "CONJ18_TYPE_BAD", "n must be int")
    k = require_strict_int(k, "CONJ18_TYPE_BAD", "k must be int")
    bound = require_strict_int(bound, "CONJ18_TYPE_BAD", "bound must be int")
    require_ok(2 <= k < n, "CONJ18_ARGS", f"require 2 <= k < n, got n={n}, k={k}")
    q = k - 1
    central = bfs_fn(n, k, 0)
    require_ok(len(central) == n, "CONJ18_DISCONNECTED", f"disconnected ({n},{k})")
    require_ok(max(central.values()) == bound, "CONJ18_DIAM_MISMATCH", f"({n},{k}) got {max(central.values())} != {bound}")
    for j, length in central.items():
        blocks, rest = divmod(j, q)
        require_ok(length == blocks + min(rest, q + 1 - rest), "CONJ18_DIST0_MISMATCH", f"0->{j} mismatch")
    ordered_pairs = 0
    for src in range(n):
        dists = bfs_fn(n, k, src)
        require_ok(len(dists) == n and max(dists.values()) <= bound, "CONJ18_ALLPAIRS_BREACH", f"src={src} exceeded {bound}")
        ordered_pairs += n
    return ordered_pairs


def verify_consecutive_cycle_v2(study_spec: dict[str, Any]) -> dict[str, Any]:
    sec = study_spec["luminabench_plus4"]
    max_n = require_strict_int(sec["consecutive_cycle_max_n"], "CONJ18_TYPE_BAD", "consecutive_cycle_max_n must be int")
    graphs = 0
    ordered_pairs = 0
    for n in range(3, max_n + 1):
        for k in range(2, n):
            bound = conj18_diam(n, k)
            ordered_pairs += check_conj18_graph(n, k, bound)
            graphs += 1

    sample_diam = conj18_diam(sec["consecutive_cycle_sample_n"], sec["consecutive_cycle_sample_k"])
    require_ok(sample_diam == sec["consecutive_cycle_sample_diam"], "CONJ18_SAMPLE_MISMATCH", "sample diam mismatch")
    return {
        "consecutive_cycle_max_n": max_n,
        "consecutive_cycle_graphs": graphs,
        "consecutive_cycle_ordered_pairs": ordered_pairs,
        "consecutive_cycle_sample_diam": sample_diam,
    }


def heisenberg_predicted_dist(total: int, capacity: int, center: int, modulus: int) -> int:
    total = require_strict_int(total, "HEIS_TYPE_BAD", "total must be int")
    capacity = require_strict_int(capacity, "HEIS_TYPE_BAD", "capacity must be int")
    center = require_strict_int(center, "HEIS_TYPE_BAD", "center must be int")
    modulus = require_strict_int(modulus, "HEIS_TYPE_BAD", "modulus must be int")
    require_ok(modulus >= 1 and total >= 0 and capacity >= 0 and center >= 0, "HEIS_ARGS_BAD", "invalid Heisenberg distance arguments")
    if center <= capacity:
        return total
    return total + (modulus if total > 0 else 2 * modulus)


def heisenberg_cayley_bfs(d: int, modulus: int) -> dict[tuple[int, ...], int]:
    d = require_strict_int(d, "HEIS_TYPE_BAD", "d must be int")
    modulus = require_strict_int(modulus, "HEIS_TYPE_BAD", "modulus must be int")
    require_ok(d >= 1 and modulus >= 2, "HEIS_MOD_BAD", f"require d>=1, M>=2; got d={d}, M={modulus}")
    origin = (0,) * (2 * d + 1)
    dists = {origin: 0}
    queue = deque([origin])
    while queue:
        st = queue.popleft()
        for idx in range(2 * d):
            nxt = list(st)
            nxt[idx] = (st[idx] + 1) % modulus
            if idx >= d:
                nxt[-1] = (st[-1] + st[idx - d]) % modulus
            key = tuple(nxt)
            if key not in dists:
                dists[key] = dists[st] + 1
                queue.append(key)
    return dists


def heisenberg_dp_histogram(d: int, modulus: int) -> Counter[int]:
    """Exact DP distance histogram for H_{2d+1}(Z/MZ); structural equivalence to BFS verified exhaustively for d <= 4."""
    d = require_strict_int(d, "HEIS_TYPE_BAD", "d must be int")
    modulus = require_strict_int(modulus, "HEIS_TYPE_BAD", "modulus must be int")
    require_ok(d >= 1 and modulus >= 2, "HEIS_MOD_BAD", f"require d>=1, M>=2; got d={d}, M={modulus}")
    states: Counter[tuple[int, int]] = Counter({(0, 0): 1})
    for _ in range(d):
        nxt_states: Counter[tuple[int, int]] = Counter()
        for (tot, cap), cnt in states.items():
            for a, b in product(range(modulus), repeat=2):
                nxt_cap = cap + a * b
                if nxt_cap > modulus - 1:
                    nxt_cap = modulus - 1
                nxt_states[(tot + a + b, nxt_cap)] += cnt
        states = nxt_states
    hist: Counter[int] = Counter()
    for (tot, cap), cnt in states.items():
        for z in range(modulus):
            hist[heisenberg_predicted_dist(tot, cap, z, modulus)] += cnt
    return hist


def check_heisenberg_mean_var_match(mean_ab: Fraction, var_ab: Fraction, modulus: int) -> None:
    modulus = require_strict_int(modulus, "HEIS_TYPE_BAD", "modulus must be int")
    require_ok(isinstance(mean_ab, Fraction) and isinstance(var_ab, Fraction), "HEIS_TYPE_BAD", "mean/var must be Fraction")
    require_ok(mean_ab == Fraction(modulus - 1, 1), "HEIS_MEAN_MISMATCH", f"mean {mean_ab} != {modulus - 1}")
    expected_var = Fraction(modulus * modulus - 1, 6)
    require_ok(var_ab == expected_var, "HEIS_VAR_MISMATCH", f"var {var_ab} != {expected_var}")


def verify_heisenberg_pair_variance_q(modulus: int) -> Fraction:
    modulus = require_strict_int(modulus, "HEIS_TYPE_BAD", "modulus must be int")
    require_ok(modulus >= 1, "HEIS_MOD_BAD", "modulus must be >= 1")
    pairs = [(a, b) for a in range(modulus) for b in range(modulus)]
    m2 = modulus * modulus
    mean_ab = Fraction(sum(a + b for a, b in pairs), m2)
    var_ab = q_div(
        sum(q_pow(Fraction(a + b, 1) - mean_ab, 2) for a, b in pairs),
        Fraction(m2, 1),
    )
    check_heisenberg_mean_var_match(mean_ab, var_ab, modulus)
    return var_ab


def check_heisenberg_cayley_group(
    d: int,
    m: int,
    bfs_fn: Callable[[int, int], dict[tuple[int, ...], int]] = heisenberg_cayley_bfs,
    dist_fn: Callable[[int, int, int, int], int] = heisenberg_predicted_dist,
    dp_fn: Callable[[int, int], Counter[int]] = heisenberg_dp_histogram,
) -> int:
    d = require_strict_int(d, "HEIS_TYPE_BAD", "d must be int")
    m = require_strict_int(m, "HEIS_TYPE_BAD", "m must be int")
    require_ok(d >= 1 and m >= 2, "HEIS_MOD_BAD", f"require d>=1, m>=2; got d={d}, m={m}")
    dists = bfs_fn(d, m)
    expected_sz = int_pow(m, 2 * d + 1)
    require_ok(len(dists) == expected_sz, "HEIS_SIZE_MISMATCH", f"d={d}, M={m} size {len(dists)} != {expected_sz}")
    for pt, length in dists.items():
        tot = sum(pt[:-1])
        cap = sum(pt[i] * pt[d + i] for i in range(d))
        pred = dist_fn(tot, cap, pt[-1], m)
        require_ok(length == pred, "HEIS_DIST_FORMULA", f"d={d}, M={m} pt={pt} {length} != {pred}")
    require_ok(Counter(dists.values()) == dp_fn(d, m), "HEIS_DP_MISMATCH", f"DP mismatch d={d}, M={m}")
    return len(dists)


def check_heisenberg_dp_summary(hist: Counter[int], expected_size: int, expected_diam: int, expected_mode: int, label: str) -> tuple[int, int]:
    expected_size = require_strict_int(expected_size, "HEIS_TYPE_BAD", "expected_size must be int")
    expected_diam = require_strict_int(expected_diam, "HEIS_TYPE_BAD", "expected_diam must be int")
    expected_mode = require_strict_int(expected_mode, "HEIS_TYPE_BAD", "expected_mode must be int")
    require_ok(isinstance(hist, Counter) and len(hist) > 0, "HEIS_HIST_EMPTY", f"{label} histogram empty")
    mode = sorted(k for k, v in hist.items() if v == max(hist.values()))
    require_ok(sum(hist.values()) == expected_size, f"{label}_SIZE", f"{label} size mismatch")
    require_ok(max(hist.keys()) == expected_diam, f"{label}_DIAM", f"{label} diam mismatch")
    require_ok(mode == [expected_mode], f"{label}_MODE", f"{label} mode {mode}")
    return max(hist.keys()), mode[0]


def verify_heisenberg_clt(study_spec: dict[str, Any]) -> dict[str, Any]:
    """Verify Heisenberg Cayley BFS==DP for d<=4, exact pair variance, and DP summaries at d=14 (H_29) & d=7 (H_15)."""
    sec = study_spec["luminabench_plus4"]
    checked_groups = 0
    checked_vertices = 0
    for d, max_m in ((1, 8), (2, 4), (3, 3), (4, 2)):
        for m in range(2, max_m + 1):
            checked_vertices += check_heisenberg_cayley_group(d, m)
            checked_groups += 1

    for m in range(2, 13):
        verify_heisenberg_pair_variance_q(m)

    d14_diam, d14_mode = check_heisenberg_dp_summary(
        heisenberg_dp_histogram(14, 2),
        int_pow(2, 29),
        sec["heisenberg_d14_m2_diam"],
        sec["heisenberg_d14_m2_mode"],
        "HEIS_29",
    )
    d7_diam, d7_mode = check_heisenberg_dp_summary(
        heisenberg_dp_histogram(7, 4),
        int_pow(4, 15),
        sec["heisenberg_d7_m4_diam"],
        sec["heisenberg_d7_m4_mode"],
        "HEIS_15",
    )

    return {
        "heisenberg_cayley_groups": checked_groups,
        "heisenberg_cayley_vertices": checked_vertices,
        "heisenberg_cayley_bfs_verified_d_range": [1, 4],
        "heisenberg_d14_m2_diam": d14_diam,
        "heisenberg_d14_m2_mode": d14_mode,
        "heisenberg_d7_m4_diam": d7_diam,
        "heisenberg_d7_m4_mode": d7_mode,
    }


def _validate_rank_two_seq(seq: list[tuple[int, int]]) -> list[tuple[int, int]]:
    require_ok(isinstance(seq, list), "RANK2_TYPE_BAD", "seq must be list[tuple[int, int]]")
    out: list[tuple[int, int]] = []
    for item in seq:
        require_ok(isinstance(item, tuple) and len(item) == 2, "RANK2_VEC_SHAPE", f"bad rank-2 vector {item!r}")
        a = require_strict_int(item[0], "RANK2_TYPE_BAD", "rank-2 coord must be int")
        b = require_strict_int(item[1], "RANK2_TYPE_BAD", "rank-2 coord must be int")
        out.append((a, b))
    return out


def has_lifted_zero_sum_dp(q: int, seq: list[tuple[int, int]]) -> bool:
    q = require_strict_int(q, "RANK2_TYPE_BAD", "q must be int")
    require_ok(q >= 2, "RANK2_Q_BAD", f"require q >= 2, got {q}")
    seq = _validate_rank_two_seq(seq)
    mod = q * q
    mask = (1 << mod) - 1
    rows = [0] * mod
    rows[0] = 1
    for a, b in seq:
        am = a % mod
        bm = b % mod
        old = list(rows)
        for x, bits in enumerate(old):
            if bits:
                rotated = ((bits << bm) | (bits >> (mod - bm))) & mask
                rows[(x + am) % mod] |= rotated
        for x in range(0, mod, q):
            for y in range(0, mod, q):
                if (x > 0 or y > 0) and (rows[x] & (1 << y)):
                    return True
    return False


def has_lifted_zero_sum_brute(q: int, seq: list[tuple[int, int]]) -> bool:
    q = require_strict_int(q, "RANK2_TYPE_BAD", "q must be int")
    require_ok(q >= 2, "RANK2_Q_BAD", f"require q >= 2, got {q}")
    seq = _validate_rank_two_seq(seq)
    for r in range(1, len(seq) + 1):
        for grp in combinations(seq, r):
            sx = sum(item[0] for item in grp)
            sy = sum(item[1] for item in grp)
            if sx % q == 0 and sy % q == 0 and (sx % (q * q) != 0 or sy % (q * q) != 0):
                return True
    return False


def check_rank_two_diff_pair(q: int, seq_list: list[tuple[int, int]], dp_fn: Callable[[int, list[tuple[int, int]]], bool] = has_lifted_zero_sum_dp) -> None:
    q = require_strict_int(q, "RANK2_TYPE_BAD", "q must be int")
    require_ok(
        dp_fn(q, seq_list) == has_lifted_zero_sum_brute(q, seq_list),
        "RANK2_DIFF_MISMATCH",
        f"DP vs brute mismatch on {seq_list}",
    )


def check_rank_two_sharp_witness(q: int, tight: list[tuple[int, int]], extras: tuple[tuple[int, int], ...]) -> dict[str, int]:
    q = require_strict_int(q, "RANK2_TYPE_BAD", "q must be int")
    require_ok(len(tight) == 4 * q - 4, "RANK2_TIGHT_LEN", "tight witness length error")
    require_ok(not has_lifted_zero_sum_dp(q, tight), "RANK2_TIGHT_FALSE_POS", f"tight witness failed lower bound at q={q}")
    for extra in extras:
        require_ok(has_lifted_zero_sum_dp(q, tight + [extra]), "RANK2_EXT_FAIL", f"extension {extra} failed at q={q}")
    return {"q": q, "lower_len": 4 * q - 4, "upper_len": 4 * q - 3, "extensions_checked": len(extras)}


def verify_rank_two_prime_power(study_spec: dict[str, Any]) -> dict[str, Any]:
    sec = study_spec["luminabench_plus4"]
    diff_controls = 0
    for seq in product([(1, 0), (-1, 0), (0, 1), (0, -1), (2, 2)], repeat=4):
        check_rank_two_diff_pair(3, list(seq))
        diff_controls += 1

    witnesses: list[dict[str, int]] = []
    for q in sec["rank_two_prime_powers"]:
        q_int = require_strict_int(q, "RANK2_TYPE_BAD", "q must be int")
        tight = [vec for vec in [(1, 0), (-1, 0), (0, 1), (0, -1)] for _ in range(q_int - 1)]
        named_extras = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (q_int - 1, -q_int - 1))
        if q_int <= 7:
            mod = q_int * q_int
            all_nonzero = tuple((dx, dy) for dx in range(mod) for dy in range(mod) if dx != 0 or dy != 0)
            extras = tuple(dict.fromkeys(named_extras + all_nonzero))
        else:
            extras = named_extras
        witnesses.append(check_rank_two_sharp_witness(q_int, tight, extras))

    return {
        "rank_two_q3_diff_controls": diff_controls,
        "rank_two_witnesses": witnesses,
    }


# ---------------------------------------------------------------------------
# Pillar 3: ISMI / OpenITI Classical Algebraic Heritage
# ---------------------------------------------------------------------------

def _validate_laurent_terms(terms: list[tuple[int, int]]) -> list[tuple[int, int]]:
    require_ok(isinstance(terms, list), "LAURENT_TYPE_BAD", "Laurent terms must be list")
    out: list[tuple[int, int]] = []
    for pair in terms:
        require_ok(isinstance(pair, tuple) and len(pair) == 2, "LAURENT_SHAPE", f"bad Laurent term {pair!r}")
        coeff = require_strict_int(pair[0], "LAURENT_TYPE_BAD", "coeff must be int")
        exp = require_strict_int(pair[1], "LAURENT_TYPE_BAD", "exp must be int")
        out.append((coeff, exp))
    return out


def laurent_eval(terms: list[tuple[int, int]], k: int) -> int:
    terms = _validate_laurent_terms(terms)
    k = require_strict_int(k, "LAURENT_TYPE_BAD", "k must be int")
    return sum(coeff for coeff, exp in terms if exp == k)


def laurent_table_mul(p: list[tuple[int, int]], q: list[tuple[int, int]]) -> list[tuple[int, int]]:
    p = _validate_laurent_terms(p)
    q = _validate_laurent_terms(q)
    out: list[tuple[int, int]] = []
    for a, m in p:
        for b, n in q:
            out.append((a * b, m + n))
    return out


def laurent_conv_coeff(p: list[tuple[int, int]], q: list[tuple[int, int]], k: int) -> int:
    p = _validate_laurent_terms(p)
    q = _validate_laurent_terms(q)
    k = require_strict_int(k, "LAURENT_TYPE_BAD", "k must be int")
    return sum(a * laurent_eval(q, k - m) for a, m in p)


def check_karaji_at(n: int, lin: int, cubes: int) -> None:
    n = require_strict_int(n, "KARAJI_TYPE_BAD", "n must be int")
    lin = require_strict_int(lin, "KARAJI_TYPE_BAD", "lin must be int")
    cubes = require_strict_int(cubes, "KARAJI_TYPE_BAD", "cubes must be int")
    require_ok(n >= 0 and lin >= 0 and cubes >= 0, "KARAJI_NEG", "Karaji arguments must be non-negative")
    require_ok(cubes == lin * lin, "KARAJI_SQ_MISMATCH", f"Karaji n={n}: {cubes} != {lin}^2")
    require_ok(4 * cubes == n * n * (n + 1) * (n + 1), "KARAJI_CLEARED_MISMATCH", f"Karaji cleared n={n}")


def verify_al_karaji_up_to(max_n: int) -> int:
    max_n = require_strict_int(max_n, "KARAJI_TYPE_BAD", "max_n must be int")
    require_ok(max_n >= 0, "KARAJI_NEG", "max_n must be non-negative")
    for n in range(max_n + 1):
        lin = sum(range(1, n + 1))
        cubes = sum(k * k * k for k in range(1, n + 1))
        check_karaji_at(n, lin, cubes)
    return max_n + 1


def check_samawal_eval(lhs: int, rhs: int, k: int) -> None:
    lhs = require_strict_int(lhs, "SAMAWAL_TYPE_BAD", "lhs must be int")
    rhs = require_strict_int(rhs, "SAMAWAL_TYPE_BAD", "rhs must be int")
    k = require_strict_int(k, "SAMAWAL_TYPE_BAD", "k must be int")
    require_ok(lhs == rhs, "SAMAWAL_LAURENT_MISMATCH", f"Laurent k={k}: {lhs} != {rhs}")


def verify_al_samawal_laurent() -> int:
    pairs = [
        ([(2, 2), (3, 1), (4, -1)], [(5, 1), (-1, -2)]),
        ([(7, -3), (-2, 0), (1, 4)], [(3, 2), (-5, -1), (2, 0)]),
    ]
    cases = 0
    for p, q in pairs:
        prod = laurent_table_mul(p, q)
        for k in range(-6, 7):
            check_samawal_eval(laurent_eval(prod, k), laurent_conv_coeff(p, q, k), k)
            cases += 1
    return cases


def check_haytham_at(n: int, denom: int, s_cubes: int, s_fourth: int, s_prefix_cubes: int) -> None:
    n = require_strict_int(n, "IBN_HAYTHAM_TYPE_BAD", "n must be int")
    denom = require_strict_int(denom, "IBN_HAYTHAM_TYPE_BAD", "denom must be int")
    s_cubes = require_strict_int(s_cubes, "IBN_HAYTHAM_TYPE_BAD", "s_cubes must be int")
    s_fourth = require_strict_int(s_fourth, "IBN_HAYTHAM_TYPE_BAD", "s_fourth must be int")
    s_prefix_cubes = require_strict_int(s_prefix_cubes, "IBN_HAYTHAM_TYPE_BAD", "s_prefix_cubes must be int")
    require_ok(n >= 0 and denom >= 1, "IBN_HAYTHAM_ARGS_BAD", "invalid Haytham arguments")
    require_ok((n + 1) * s_cubes == s_fourth + s_prefix_cubes, "IBN_HAYTHAM_SBP", f"SBP failed at n={n}")
    rhs = n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n - 1)
    require_ok(denom * s_fourth == rhs, "IBN_HAYTHAM_CLOSED", f"denom={denom} closed form failed at n={n}")


def verify_ibn_al_haytham_up_to(max_n: int, denom: int) -> int:
    max_n = require_strict_int(max_n, "IBN_HAYTHAM_TYPE_BAD", "max_n must be int")
    denom = require_strict_int(denom, "IBN_HAYTHAM_TYPE_BAD", "denom must be int")
    require_ok(max_n >= 0, "IBN_HAYTHAM_ARGS_BAD", "max_n must be non-negative")
    require_ok(denom == 30, "IBN_HAYTHAM_BAD_DENOM", f"expected true denominator 30 (rejecting denom 15), got {denom}")
    for n in range(max_n + 1):
        s_cubes = sum(k * k * k for k in range(1, n + 1))
        s_fourth = sum(int_pow(k, 4) for k in range(1, n + 1))
        s_prefix_cubes = sum(sum(j * j * j for j in range(1, p + 1)) for p in range(1, n + 1))
        check_haytham_at(n, denom, s_cubes, s_fourth, s_prefix_cubes)
    return max_n + 1


def verify_pillar3_heritage(study_spec: dict[str, Any]) -> dict[str, Any]:
    sec = study_spec["ismi_openiti_heritage"]
    max_n = require_strict_int(sec["heritage_test_max_n"], "HERITAGE_TYPE_BAD", "heritage_test_max_n must be int")
    denom = require_strict_int(sec["ibn_al_haytham_denom"], "HERITAGE_TYPE_BAD", "ibn_al_haytham_denom must be int")
    karaji_cnt = verify_al_karaji_up_to(max_n)
    samawal_cnt = verify_al_samawal_laurent()
    haytham_cnt = verify_ibn_al_haytham_up_to(max_n, denom)
    return {
        "heritage_test_max_n": max_n,
        "al_karaji_ismi_person": sec["al_karaji_ismi_person"],
        "al_karaji_ismi_text": sec["al_karaji_ismi_text"],
        "al_karaji_verified_count": karaji_cnt,
        "al_samawal_ismi_person": sec["al_samawal_ismi_person"],
        "al_samawal_ismi_text": sec["al_samawal_ismi_text"],
        "al_samawal_verified_cases": samawal_cnt,
        "ibn_al_haytham_ismi_person": sec["ibn_al_haytham_ismi_person"],
        "ibn_al_haytham_treatise": sec["ibn_al_haytham_treatise"],
        "ibn_al_haytham_denom": denom,
        "ibn_al_haytham_verified_count": haytham_cnt,
        "ibn_al_haytham_denom15_rejected": True,
    }


# ---------------------------------------------------------------------------
# Lean 4.36.0 Artifact Parity, Cross-Bind & Axiom Audit
# ---------------------------------------------------------------------------

def strip_lean_comments(src: str, strip_strings: bool = False) -> str:
    require_ok(type(src) is str, "LEAN_SRC_TYPE", "Lean source must be str")
    out: list[str] = []
    n = len(src)
    i = 0
    depth = 0
    while i < n:
        ch = src[i]
        if depth > 0:
            if ch == "/" and i + 1 < n and src[i + 1] == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and i + 1 < n and src[i + 1] == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            j = i + 1
            closed = False
            while j < n:
                sc = src[j]
                if sc == "\\":
                    j += 2
                elif sc == '"':
                    closed = True
                    j += 1
                    break
                else:
                    j += 1
            require_ok(closed, "LEAN_UNCLOSED_STRING", "unclosed string literal in Lean source")
            if strip_strings:
                out.append('""')
                nl_count = src[i:j].count("\n")
                if nl_count:
                    out.extend("\n" * nl_count)
            else:
                out.append(src[i:j])
            i = j
            continue
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'₀₁₂₃₄₅₆₇₈₉")):
            if i + 2 < n and src[i + 1] == "\\":
                if i + 3 < n and src[i + 3] == "'" and src[i + 2] != "\n":
                    out.append("''" if strip_strings else src[i : i + 4])
                    i += 4
                    continue
            elif i + 2 < n and src[i + 1] not in ("\\", "\n", "'") and src[i + 2] == "'":
                out.append("''" if strip_strings else src[i : i + 3])
                i += 3
                continue
        out.append(ch)
        i += 1

    require_ok(depth == 0, "LEAN_UNCLOSED_COMMENT", "unclosed block comment in Lean source")
    return "".join(out)


def parse_lean_constants(lean_text: str) -> dict[str, Any]:
    code = strip_lean_comments(lean_text, strip_strings=True)
    seen_defs: set[str] = set()
    for m in re.finditer(r"^\s*(?:private\s+|protected\s+)?def\s+([A-Za-z0-9_']+)", code, re.MULTILINE):
        dname = m.group(1)
        require_ok(dname not in seen_defs, "LEAN_DUP_CONST", f"duplicate Lean def {dname}")
        seen_defs.add(dname)

    out: dict[str, Any] = {}
    int_pat = re.compile(r"^\s*def\s+([A-Za-z0-9_]+)\s*:\s*Nat\s*:=\s*([+-]?[0-9]+)\s*$", re.MULTILINE)
    for m in int_pat.finditer(code):
        name, raw_val = m.group(1), m.group(2)
        out[name] = int(raw_val)

    list_pat = re.compile(r"^\s*def\s+([A-Za-z0-9_]+)\s*:\s*List\s+Nat\s*:=\s*\[([^\]]*)\]\s*$", re.MULTILINE)
    for m in list_pat.finditer(code):
        name, body = m.group(1), m.group(2).strip()
        if not body:
            out[name] = []
        else:
            elems: list[int] = []
            for tok in body.split(","):
                t = tok.strip()
                require_ok(INT_DEC_RE.fullmatch(t) is not None, "LEAN_CONST_LIST", f"non-integer list entry {t!r} in {name}")
                elems.append(int(t))
            out[name] = elems
    return out


def cross_bind_lean_constants(lean_consts: dict[str, Any], study_spec: dict[str, Any]) -> None:
    s1 = study_spec["sidon_and_c1a"]
    s2 = study_spec["luminabench_plus4"]
    s3 = study_spec["ismi_openiti_heritage"]

    singer_qs = require_strict_int_list(s1["singer_moduli_q"], "SINGER_TYPE_BAD", "singer_moduli_q must be list[int]")
    require_ok({2, 3, 4}.issubset(set(singer_qs)), "LEAN_CROSS_BIND_SINGER", "Spec missing Singer q in {2,3,4}")

    _ = parse_fraction_str(s1["c1a_lean_upper_q"])
    raw_c1a_parts = [tok.strip() for tok in s1["c1a_lean_upper_q"].split("/")]
    require_ok(len(raw_c1a_parts) == 2, "BAD_Q_SYNTAX", "c1a_lean_upper_q must be num/den")
    raw_c1a_num, raw_c1a_den = int(raw_c1a_parts[0]), int(raw_c1a_parts[1])

    heis_d14, heis_m2 = 14, 2
    heis_d7, heis_m4 = 7, 4
    require_ok(s2["heisenberg_d14_m2_diam"] == 2 * heis_d14 * (heis_m2 - 1), "HEIS_DIAM_CROSS", "d=14, M=2 diam formula mismatch")
    require_ok(s2["heisenberg_d7_m4_diam"] == 2 * heis_d7 * (heis_m4 - 1), "HEIS_DIAM_CROSS", "d=7, M=4 diam formula mismatch")

    expected_map: dict[str, Any] = {
        "singerQ2Mod": 2 * 2 + 2 + 1,
        "singerQ2Set": s1["singer_sets"]["2"],
        "singerQ3Mod": 3 * 3 + 3 + 1,
        "singerQ3Set": s1["singer_sets"]["3"],
        "singerQ4Mod": 4 * 4 + 4 + 1,
        "singerQ4Set": s1["singer_sets"]["4"],
        "erdosN11SidonSet": s1["erdos_n11_sidon"],
        "c1aCompactWeights": s1["c1a_compact_weights_24"],
        "c1aLeanUpperNum": raw_c1a_num,
        "c1aLeanUpperDen": raw_c1a_den,
        "oqp23Dim": s1["oqp23_d"],
        "unitDiamN36": s2["unit_diameter_n36"],
        "unitDiamBound36": s2["unit_diameter_bound36"],
        "liedahlA136184At36": s2["liedahl_a136184_36"],
        "conj18SampleN": s2["consecutive_cycle_sample_n"],
        "conj18SampleK": s2["consecutive_cycle_sample_k"],
        "conj18SampleDiam": s2["consecutive_cycle_sample_diam"],
        "heisRankD14": heis_d14,
        "heisMod2": heis_m2,
        "heisDiam29": s2["heisenberg_d14_m2_diam"],
        "heisRankD7": heis_d7,
        "heisMod4": heis_m4,
        "heisDiam42": s2["heisenberg_d7_m4_diam"],
        "rankTwoQ5": s2["rank_two_q5"],
        "rankTwoThresholdQ5": s2["rank_two_threshold_q5"],
        "ibnHaythamScaleDenom": s3["ibn_al_haytham_denom"],
    }
    for key, val in expected_map.items():
        require_ok(key in lean_consts, "LEAN_CONST_MISSING", f"missing Lean constant {key}")
        require_ok(strict_eq(lean_consts[key], val), "LEAN_CROSS_BIND_MISMATCH", f"Lean constant {key}: {lean_consts[key]} != {val}")


def validate_lean_axiom_lines(log_text: str, expected_theorems: tuple[str, ...]) -> dict[str, int]:
    lines = [ln.strip() for ln in log_text.splitlines() if ln.strip()]
    require_ok(len(lines) == len(expected_theorems), "LEAN_AXIOM_COUNT", f"expected {len(expected_theorems)} axiom lines, got {len(lines)}")
    for idx, (line, thm) in enumerate(zip(lines, expected_theorems)):
        for forb in FORBIDDEN_LEAN_AXIOMS:
            require_ok(forb not in line, "LEAN_FORBIDDEN_AXIOM", f"forbidden axiom {forb} in line {idx + 1}: {line}")
        expected_line = f"'ConjecturesAndHeritage.{thm}' does not depend on any axioms"
        require_ok(line == expected_line, "LEAN_AXIOM_NAME_MISMATCH", f"line {idx + 1}: {line!r} != {expected_line!r}")
    return {
        "theorems_audited": len(expected_theorems),
        "zero_axiom_theorems": len(expected_theorems),
        "classical_choice_count": 0,
        "propext_count": 0,
        "quot_sound_count": 0,
        "sorry_ax_count": 0,
        "compiler_axiom_count": 0,
    }


def _scan_toml_for_forbidden_opts(obj: Any) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(k not in FORBIDDEN_LAKEFILE_OPTS, "LEAN_LAKEFILE_OPT", f"forbidden lakefile option {k!r}")
            _scan_toml_for_forbidden_opts(v)
    elif isinstance(obj, list):
        for item in obj:
            _scan_toml_for_forbidden_opts(item)


def validate_lakefile_toml(study_dir: Path, lean_spec: dict[str, Any]) -> None:
    lakefile_path = study_dir.joinpath("lakefile.toml")
    require_ok(lakefile_path.is_file(), "LEAN_LAKEFILE_MISSING", "lakefile.toml missing")
    raw_toml = lakefile_path.read_bytes().decode("utf-8")
    require_ok("\r" not in raw_toml, "CRLF_LINE_ENDING", "CRLF forbidden in lakefile.toml")
    require_ok(UNIX_HOME_RE.search(raw_toml) is None, "LEAN_HOME_LEAK", "home path leak in lakefile.toml")
    try:
        parsed = tomllib.loads(raw_toml)
    except tomllib.TOMLDecodeError as exc:
        raise ExactVerificationError("LEAN_LAKEFILE_TOML", f"invalid lakefile.toml: {exc}") from exc

    _scan_toml_for_forbidden_opts(parsed)
    require_ok("require" not in parsed and "lean_exe" not in parsed, "LEAN_LAKEFILE_UNSAFE", "require/lean_exe forbidden in lakefile.toml")
    require_ok(set(parsed.keys()).issubset({"name", "version", "defaultTargets", "lean_lib"}), "LEAN_LAKEFILE_KEYS", f"unexpected lakefile keys {sorted(parsed.keys())}")
    mod_name = lean_spec["module"]
    require_ok(parsed.get("name") == mod_name, "LEAN_LAKEFILE_TARGET", f"lakefile name != {mod_name}")
    require_ok(parsed.get("defaultTargets") == [mod_name], "LEAN_LAKEFILE_TARGET", f"lakefile defaultTargets != [{mod_name}]")
    libs = parsed.get("lean_lib")
    require_ok(isinstance(libs, list) and len(libs) == 1 and isinstance(libs[0], dict), "LEAN_LAKEFILE_LIB", "lakefile lean_lib must have single library")
    lib0 = libs[0]
    require_ok(set(lib0.keys()).issubset({"name", "srcDir", "roots", "globs"}), "LEAN_LAKEFILE_LIB", "unexpected lean_lib keys")
    require_ok(lib0.get("name") == mod_name, "LEAN_LAKEFILE_LIB", f"lean_lib name != {mod_name}")
    if "srcDir" in lib0:
        require_ok(lib0["srcDir"] == ".", "LEAN_LAKEFILE_LIB", "lean_lib srcDir must be '.'")


def check_live_lean_runs(
    study_dir: Path,
    audit_text: str,
    module_name: str = "ConjecturesAndHeritage",
    verify_module: str = "VerifyAxioms",
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> None:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    elan_bin = str(Path.home().joinpath(".elan", "bin"))
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    with tempfile.TemporaryDirectory(prefix="lean_live_check_") as tmp:
        td = Path(tmp)
        for fname in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", f"{module_name}.lean", f"{verify_module}.lean"):
            src_file = study_dir.joinpath(fname)
            require_ok(src_file.is_file(), "MISSING_FILE", f"missing live-lean input: {fname}")
            shutil.copy2(src_file, td.joinpath(fname))

        r_build = cmd_runner(
            ["lake", "build"],
            cwd=str(td),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require_ok(r_build.returncode == 0, "LIVE_LAKE_BUILD_FAIL", f"lake build rc={r_build.returncode}: {r_build.stderr}")

        r_chk = cmd_runner(
            ["lake", "env", "leanchecker", "--fresh", module_name],
            cwd=str(td),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require_ok(r_chk.returncode == 0, "LIVE_LEANCHECKER_FAIL", f"leanchecker rc={r_chk.returncode}: {r_chk.stderr}")

        r_ax = cmd_runner(
            ["lake", "env", "lean", f"{verify_module}.lean"],
            cwd=str(td),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require_ok(r_ax.returncode == 0, "LIVE_VERIFY_AXIOMS_FAIL", f"VerifyAxioms rc={r_ax.returncode}: {r_ax.stderr}")
        require_ok(r_ax.stdout == audit_text, "LIVE_AXIOM_LOG_DRIFT", "live VerifyAxioms stdout drifted from axiom_audit.log")
        validate_lean_axiom_lines(r_ax.stdout, EXPECTED_THEOREM_NAMES)


def verify_lean_artifacts(
    study_dir: Path,
    study_spec: dict[str, Any],
    run_live_lean: bool = False,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> dict[str, Any]:
    lean_spec = study_spec["lean_spec"]
    mod_name = lean_spec["module"]
    verify_mod = lean_spec["verify_module"]

    toolchain = study_dir.joinpath("lean-toolchain").read_text(encoding="utf-8").strip()
    require_ok(toolchain == lean_spec["toolchain"], "LEAN_TOOLCHAIN_MISMATCH", f"{toolchain} != {lean_spec['toolchain']}")
    validate_lakefile_toml(study_dir, lean_spec)

    manifest = loads_strict_json(study_dir.joinpath("lake-manifest.json").read_text(encoding="utf-8"))
    require_ok(isinstance(manifest, dict), "LEAN_MANIFEST_TYPE", "lake-manifest.json must be JSON object")
    require_ok(manifest.get("packages") == [], "LEAN_PKGS_NONEMPTY", "lake-manifest packages must be empty")
    require_ok(manifest.get("name") == mod_name, "LEAN_MANIFEST_NAME", f"lake-manifest name != {mod_name}")
    packages_count = len(manifest["packages"])

    lean_path = study_dir.joinpath(f"{mod_name}.lean")
    verify_path = study_dir.joinpath(f"{verify_mod}.lean")
    audit_path = study_dir.joinpath("axiom_audit.log")
    lean_text = lean_path.read_bytes().decode("utf-8")
    verify_text = verify_path.read_bytes().decode("utf-8")
    audit_text = audit_path.read_bytes().decode("utf-8")

    require_ok("\r" not in lean_text and "\r" not in verify_text and "\r" not in audit_text, "CRLF_LINE_ENDING", "CRLF forbidden in Lean artifacts")
    require_ok(UNIX_HOME_RE.search(lean_text) is None, "LEAN_HOME_LEAK", "home path leak in Lean source")
    require_ok(UNIX_HOME_RE.search(verify_text) is None, "VERIFY_HOME_LEAK", "home path leak in VerifyAxioms.lean")

    lean_code = strip_lean_comments(lean_text, strip_strings=True)
    verify_code = strip_lean_comments(verify_text, strip_strings=True)

    require_ok(re.search(r"(?:^|\s)import(?:\s|$)", lean_code, re.MULTILINE) is None, "LEAN_UNEXPECTED_IMPORT", f"{mod_name}.lean must have zero imports")
    m_banned = BANNED_LEAN_TOKEN_RE.search(lean_code)
    require_ok(m_banned is None, "LEAN_BANNED_TOKEN", f"banned Lean token: {m_banned.group(0) if m_banned else ''}")

    m_verify_banned = BANNED_LEAN_TOKEN_RE.search(verify_code)
    require_ok(m_verify_banned is None, "VERIFY_BANNED_TOKEN", f"banned token in VerifyAxioms: {m_verify_banned.group(0) if m_verify_banned else ''}")

    public_thms = re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", lean_code, re.MULTILINE)
    require_ok(public_thms == list(EXPECTED_THEOREM_NAMES), "LEAN_PUBLIC_THEOREMS", f"unexpected public Lean theorem list ({len(public_thms)})")

    consts = parse_lean_constants(lean_text)
    cross_bind_lean_constants(consts, study_spec)

    verify_lines = [ln.strip() for ln in verify_code.splitlines() if ln.strip()]
    expected_verify_lines = [f"import {mod_name}"] + [f"#print axioms {mod_name}.{name}" for name in EXPECTED_THEOREM_NAMES]
    require_ok(verify_lines == expected_verify_lines, "VERIFY_AXIOMS_MISMATCH", "VerifyAxioms.lean structure/theorem list mismatch")
    audit_counts = validate_lean_axiom_lines(audit_text, EXPECTED_THEOREM_NAMES)

    if run_live_lean:
        check_live_lean_runs(
            study_dir,
            audit_text,
            module_name=mod_name,
            verify_module=verify_mod,
            cmd_runner=cmd_runner,
        )

    return {
        "lean_toolchain": toolchain,
        "lean_verification_mode": "live_lean_verified" if run_live_lean else "static_log_verified",
        "axiom_verification_mode": "live_lean_kernel_and_pinned_log" if run_live_lean else "static_pinned_log_only",
        "live_lean_executed": run_live_lean,
        "lakefile_validated": True,
        "verify_axioms_clean": True,
        "lean_cross_binding_verified": True,
        "packages_count": packages_count,
        "public_theorems": public_thms,
        "lean_src_sha256": sha256_file(lean_path),
        "verify_axioms_sha256": sha256_file(verify_path),
        "axiom_audit_log_sha256": sha256_file(audit_path),
        "axiom_audit": audit_counts,
    }


# ---------------------------------------------------------------------------
# Strict Report Rendering & Certificate Parity
# ---------------------------------------------------------------------------

def render_report(cert: dict[str, Any], cert_sha256: str) -> str:
    lean = cert["part_a_lean_436"]
    p1 = cert["part_b_pillar1_conjectures"]
    p2 = cert["part_c_pillar2_luminabench"]
    p3 = cert["part_d_pillar3_heritage"]
    ax = lean["axiom_audit"]
    neg = cert["negative_controls"]
    ast_h = cert["ast_hygiene"]
    gates = cert["kill_gates"]
    live_lean = bool(lean.get("live_lean_executed", False))

    lines = [
        "# Exact Verification Report: Sidon/Singer, `C1a`, `OQP #23`, Discrete Diameter/Heisenberg Cores, & Classical Algebraic Heritage",
        "",
        "## Overview & Execution Provenance",
        f"- **Certificate Schema:** `{cert['schema_version']}`",
        f"- **Oracle Class / Mode:** `{cert['oracle_class']}` (`{cert['execution_mode']}`)",
        f"- **Lean Verification Mode:** `{lean['lean_verification_mode']}` (`axiom_verification_mode = {lean['axiom_verification_mode']}`, `live_lean_executed = {live_lean}`)",
        f"- **Overall Pass:** `{cert['overall_pass']}` (`{neg['killed']}/{neg['expected']}` negative controls killed)",
        f"- **Spec SHA-256:** `{cert['spec_sha256']}`",
        f"- **Core Payload SHA-256:** `{cert['core_payload_sha256']}`",
        f"- **Certificate File SHA-256:** `{cert_sha256}` (`payload_sha256 = {cert['payload_sha256']}`)",
        f"- **Verifier Script SHA-256:** `{cert['verifier_script_sha256']}`",
        "",
        "## Verification Scorecard",
        "| Gate | Status |",
        "| :--- | :--- |",
    ]
    for gname in sorted(gates.keys()):
        lines.append(f"| `{gname}` | `{gates[gname]}` |")

    lean_status_line = (
        "- **Live Lean Kernel Check:** `live_lean_verified` (isolated temp `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`, target `.lake`-free)"
        if live_lean
        else "- **Live Lean Kernel Check:** `static_log_verified` (live `lake build + leanchecker --fresh + VerifyAxioms.lean` NOT executed in static mode)"
    )

    lines.extend([
        "",
        "## Part A — Pure-`Init` Lean `4.36.0` Kernel Audit (`21/21` Zero-Axiom)",
        f"- **Toolchain / Packages:** `{lean['lean_toolchain']}` / `packages = {lean['packages_count']}` (`lakefile_validated = {lean['lakefile_validated']}`)",
        lean_status_line,
        f"- **Zero-Axiom Theorems:** `{ax['zero_axiom_theorems']}/{ax['theorems_audited']}` (`Classical.choice={ax['classical_choice_count']}`, `propext={ax['propext_count']}`, `Quot.sound={ax['quot_sound_count']}`, `sorryAx={ax['sorry_ax_count']}`)",
        f"- **`ConjecturesAndHeritage.lean` SHA-256:** `{lean['lean_src_sha256']}`",
        f"- **`VerifyAxioms.lean` SHA-256:** `{lean['verify_axioms_sha256']}`",
        f"- **`axiom_audit.log` SHA-256:** `{lean['axiom_audit_log_sha256']}`",
        "",
        "## Part B — `formal-conjectures` / `erdosproblems` / `OQP #23`",
        f"- **Singer Difference Sets Verified (`Z/(q^2+q+1)Z`):** `q in {p1['singer_q_verified']}`",
        f"- **Erdős-Turán `N=11` Sharpness:** `{p1['erdos_n11_sidon']}` (`erdos_turan_gap_sharp_at_n11={p1['erdos_turan_gap_sharp_at_n11']}`)",
        f"- **`C1a` 24-bin Lean Witness:** `C_1a <= {p1['c1a_24bin_q']}` (`<= {p1['c1a_24bin_upper_q']}`)",
        f"- **`C1a` 1319-bin AlphaEvolve V2 (`10^6` exact Q) witness ratio:** `{p1['c1a_av2_1319_q']}`; verified `C_1a <= {p1['c1a_av2_1319_q']} <= {p1['c1a_av2_1319_upper_q']}`. The value `{p1['c1a_pbv_lower_q']}` (`1.292`) is an unverified external 2026 preprint (PBV2026) lower-bound claim (`>=`, not strict `<`); the independently verified literature lower bound is `>= 1.2802` (IX2026). This head does not prove a lower bound on `C_1a`.",
        f"- **`OQP #23` (`d={p1['oqp23_d']}` Bloch Tetrahedral ETF):** off-diagonal `|<psi_i|psi_j>|^2 = {p1['oqp23_offdiag_q']}` (`Welch = 1/3`, frame potential `{p1['oqp23_frame_potential_q']}`, cleared sum `{p1['oqp23_cleared_sq_sum']}`)",
        "",
        "## Part C — Constructive Combinatorial Cores (`LuminaBench +4`, 2026-11-28)",
        f"- **`unit-diameter-v2`:** BFS diameters `n=2..6` = `{p2['unit_diameter_bfs_2_to_6']}`, `64` order-`36` eliminations max moves `{p2['unit_diameter_n36_max_moves']} <= {p2['unit_diameter_bound36']}`, `A136184(36) = {p2['liedahl_a136184_36']}`",
        f"- **`consecutive-cycle-diameter-v2`:** `{p2['consecutive_cycle_graphs']}` graphs (`n <= {p2['consecutive_cycle_max_n']}`, `{p2['consecutive_cycle_ordered_pairs']}` ordered pairs), `conj18Diam(10,5) = {p2['consecutive_cycle_sample_diam']}`",
        f"- **`heisenberg-distance-clt`:** `{p2['heisenberg_cayley_groups']}` Cayley BFS groups `d in {p2['heisenberg_cayley_bfs_verified_d_range']}` (`{p2['heisenberg_cayley_vertices']}` vertices) + DP histograms `H_14(Z/2)` (`diam={p2['heisenberg_d14_m2_diam']}`, `mode={p2['heisenberg_d14_m2_mode']}`), `H_7(Z/4)` (`diam={p2['heisenberg_d7_m4_diam']}`, `mode={p2['heisenberg_d7_m4_mode']}`)",
        f"- **`rank-two-prime-power`:** `{p2['rank_two_q3_diff_controls']}` `q=3` differential DP-vs-brute controls + `q in [5, 7, 25, 49]` sharp `4q-4` lower vs `4q-3` extensions (`q<=7` all nonzero classes mod `q^2` checked)",
        "",
        "## Part D — `ISMI` / `OpenITI` Classical Algebraic Heritage",
        f"- **Al-Karajī (`ISMI /person/{p3['al_karaji_ismi_person']}`, `/text/{p3['al_karaji_ismi_text']}`):** `sum(k^3) = (sum k)^2` verified `n=0..{p3['heritage_test_max_n']}` (`{p3['al_karaji_verified_count']}` cases + universal Lean induction)",
        f"- **Al-Samawʾal (`ISMI /person/{p3['al_samawal_ismi_person']}`, `/text/{p3['al_samawal_ismi_text']}`):** `Z`-indexed Laurent table multiplication (`{p3['al_samawal_verified_cases']}` eval points + universal Lean theorem)",
        f"- **Ibn al-Haytham (`ISMI /person/{p3['ibn_al_haytham_ismi_person']}`, `{p3['ibn_al_haytham_treatise']}`):** `{p3['ibn_al_haytham_denom']} * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)` verified `n=0..{p3['heritage_test_max_n']}` (`ibn_al_haytham_denom15_rejected={p3['ibn_al_haytham_denom15_rejected']}`)",
        "",
        "## Verifier Hygiene, Negative Controls & Scope Boundaries",
        f"- **AST & Safety Hygiene:** `float={ast_h['float_nodes']}`, `div={ast_h['div_nodes']}`, `pow={ast_h['pow_nodes']}`, `assert={ast_h['assert_nodes']}`, `banned_imports={ast_h['banned_imports']}`, `unix_home_leaks={ast_h['unix_home_leaks']}`",
        f"- **Negative Controls Killed:** `{neg['killed']}/{neg['expected']}` adversarial mutants fail closed with exact typed error codes.",
        "- **Fourth-Power Sum Denominator Check (`denom = 30`):** Enforces `30 * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)` universally in Lean and in pure `Q`, while negative control `neg_ibn_al_haytham_denom15_rejected` (`IBN_HAYTHAM_CLOSED`) and schema guard `IBN_HAYTHAM_BAD_DENOM` fail closed on denominator `15`.",
        "- **Scope Limitations:** Open asymptotic conjectures (`B_2[1]` `k <= sqrt(N) + O(N^(1/4))`, true infimum `C_1a in [1.292, 1.50286286]`, Zauner `d`-dimensional SIC-POVM existence) are NOT claimed; verified artifacts establish zero-axiom universal algebraic cores and finite constructive bounds.",
        "- **Cross-Repository Provenance:** Al-Karaji and Al-Samawal identities (`al_karaji_*`, `al_samawal_*`) are anchored to primary `ISMI` identifiers for cross-reference with `Foundation-0/bayt-al-hikma`. The Ibn al-Haytham identities (`ibn_al_haytham_*`) are cited to the paraboloid-measurement treatise via `ISMI /person/74095`; no OpenITI text identifier is claimed.",
    ])
    return "\n".join(lines) + "\n"


def verify_report_parity(report_text: str, cert: dict[str, Any], cert_sha256: str) -> None:
    expected = render_report(cert, cert_sha256)
    require_ok(report_text == expected, "REPORT_PARITY", "REPORT.md does not match canonical deterministic renderer")


# ---------------------------------------------------------------------------
# Adversarial Negative Controls (20 Must-Fail Controls)
# ---------------------------------------------------------------------------

def verify_negative_control_entry(name: str, expected_code: str, fn: Callable[[], Any]) -> dict[str, Any]:
    try:
        fn()
    except ExactVerificationError as exc:
        require_ok(
            exc.code == expected_code,
            "NEG_CONTROL_WRONG_CODE",
            f"Control {name} expected {expected_code}, got {exc.code}: {exc.detail}",
        )
        return {"name": name, "expected_code": expected_code, "killed": True}
    raise ExactVerificationError("NEG_CONTROL_SURVIVED", f"Adversarial control {name} did NOT fail as required")


def check_negative_control_count(count: int) -> None:
    require_ok(is_strict_int(count) and count == EXPECTED_NEGATIVE_CONTROLS, "NEG_CONTROL_COUNT_MISMATCH", f"expected {EXPECTED_NEGATIVE_CONTROLS}, got {count}")


def run_negative_controls(study_dir: Path, study_spec: dict[str, Any]) -> dict[str, Any]:
    valid_log = "\n".join(f"'ConjecturesAndHeritage.{n}' does not depend on any axioms" for n in EXPECTED_THEOREM_NAMES)
    lean_parsed = parse_lean_constants(study_dir.joinpath("ConjecturesAndHeritage.lean").read_text(encoding="utf-8"))
    mutated_lean = dict(lean_parsed)
    mutated_lean["ibnHaythamScaleDenom"] = 15

    bad_spec_c1a = loads_strict_json(canonical_json(study_spec))
    bad_spec_c1a["sidon_and_c1a"]["c1a_lean_upper_q"] = "164/100"

    tight_q5 = [vec for vec in [(1, 0), (-1, 0), (0, 1), (0, -1)] for _ in range(4)]

    def verify_replay_bad() -> None:
        verify_unit_replay_moves([1, 2, 4, 8, 16, 32], [0])

    controls: list[tuple[str, str, Callable[[], Any]]] = [
        ("neg_non_sidon_1_2_3_4_rejected", "SIDON_COLLISION", lambda: verify_sidon_int_set([1, 2, 3, 4], 10)),
        ("neg_singer_q3_wrong_mod12_rejected", "SINGER_MOD_BAD", lambda: verify_singer_diff_set(3, 12, [0, 1, 3, 9])),
        ("neg_singer_missing_residue_rejected", "SINGER_MISSING_RES", lambda: verify_singer_diff_set(3, 13, [0, 1, 3, 8])),
        ("neg_c1a_negative_weight_rejected", "C1A_NEGATIVE_WEIGHT", lambda: convolve_self_int([-1, 5, 5])),
        ("neg_c1a_breach_upper_bound_rejected", "C1A_UPPER_BREACH", lambda: verify_c1a_bounds(bad_spec_c1a)),
        ("neg_oqp23_non_etf_frame_rejected", "OQP23_NORM", lambda: verify_oqp23_bloch_etf(study_spec, [(1, 1, 0), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)])),
        ("neg_oqp23_unbalanced_etf_rejected", "OQP23_ETF_BREACH", lambda: verify_oqp23_bloch_etf(study_spec, [(1, 1, 1), (1, 1, 1), (-1, 1, -1), (-1, -1, 1)])),
        ("neg_unit_diameter_wrong_elim_rejected", "UNIT_ELIM_FAIL", verify_replay_bad),
        ("neg_conj18_corrupted_formula_rejected", "CONJ18_DIAM_MISMATCH", lambda: check_conj18_graph(10, 5, 4)),
        ("neg_heisenberg_zero_var_rejected", "HEIS_VAR_MISMATCH", lambda: check_heisenberg_mean_var_match(Fraction(1, 1), Fraction(0, 1), 2)),
        ("neg_rank_two_tight_extension_fails", "RANK2_EXT_FAIL", lambda: require_ok(has_lifted_zero_sum_dp(5, tight_q5), "RANK2_EXT_FAIL", "4q-4 tight fails lifted zero-sum")),
        ("neg_ibn_al_haytham_denom15_rejected", "IBN_HAYTHAM_CLOSED", lambda: check_haytham_at(2, 15, 9, 17, 10)),
        ("neg_al_karaji_bound_rejected", "KARAJI_CLEARED_MISMATCH", lambda: check_karaji_at(2, 6, 36)),
        ("neg_al_samawal_bad_conv_rejected", "SAMAWAL_LAURENT_MISMATCH", lambda: check_samawal_eval(laurent_eval(laurent_table_mul([(2, 2)], [(5, 1)]), 2), 10, 2)),
        ("neg_poisoned_axiom_propext", "LEAN_FORBIDDEN_AXIOM", lambda: validate_lean_axiom_lines(
            "'ConjecturesAndHeritage.sidon_difference_counting_bound_universal' depends on axioms: [propext]\n" + "\n".join(valid_log.splitlines()[1:]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_poisoned_axiom_choice", "LEAN_FORBIDDEN_AXIOM", lambda: validate_lean_axiom_lines(
            "'ConjecturesAndHeritage.sidon_difference_counting_bound_universal' depends on axioms: [Classical.choice]\n" + "\n".join(valid_log.splitlines()[1:]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_short_axiom_log", "LEAN_AXIOM_COUNT", lambda: validate_lean_axiom_lines(
            "\n".join(valid_log.splitlines()[:-1]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_lean_cross_bind_mismatch", "LEAN_CROSS_BIND_MISMATCH", lambda: cross_bind_lean_constants(mutated_lean, study_spec)),
        ("neg_spec_tamper_rejected", "SPEC_SHA_MISMATCH", lambda: load_and_verify_spec(study_dir, raw_override="{}")),
        ("neg_ast_div_rejected", "AST_HYGIENE_FAIL", lambda: scan_python_ast_hygiene(Path(__file__).resolve(), source_override="x = 3 / 8")),
    ]

    results = [verify_negative_control_entry(name, code, fn) for name, code, fn in controls]
    check_negative_control_count(len(results))
    return {"expected": EXPECTED_NEGATIVE_CONTROLS, "killed": len(results), "results": results}


# ---------------------------------------------------------------------------
# End-to-End Orchestrator
# ---------------------------------------------------------------------------

def check_kill_gates_match(gates: dict[str, bool], study_spec: dict[str, Any]) -> None:
    require_ok(set(gates.keys()) == set(study_spec["kill_gates"].keys()), "KILL_GATE_KEYS_MISMATCH", "kill gates drifted from spec")


def _strip_mode_for_core_hash(payload: dict[str, Any]) -> dict[str, Any]:
    copy_payload = dict(payload)
    copy_payload.pop("payload_sha256", None)
    copy_payload.pop("core_payload_sha256", None)
    lean_part = dict(copy_payload["part_a_lean_436"])
    lean_part.pop("lean_verification_mode", None)
    lean_part.pop("axiom_verification_mode", None)
    lean_part.pop("live_lean_executed", None)
    copy_payload["part_a_lean_436"] = lean_part
    return copy_payload


def build_certificate_payload(
    study_dir: Path,
    run_live_lean: bool = True,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> dict[str, Any]:
    script_path = Path(__file__).resolve()
    ast_hygiene = scan_python_ast_hygiene(script_path)
    study_spec, spec_sha = load_and_verify_spec(study_dir)
    lean_part = verify_lean_artifacts(study_dir, study_spec, run_live_lean=run_live_lean, cmd_runner=cmd_runner)
    p1_sidon = verify_pillar1_sidon_singer_erdos(study_spec)
    p1_c1a = verify_c1a_bounds(study_spec)
    p1_oqp = verify_oqp23_bloch_etf(study_spec)
    p2_unit = verify_unit_diameter_v2(study_spec)
    p2_conj18 = verify_consecutive_cycle_v2(study_spec)
    p2_heis = verify_heisenberg_clt(study_spec)
    p2_rank2 = verify_rank_two_prime_power(study_spec)
    p3 = verify_pillar3_heritage(study_spec)
    neg = run_negative_controls(study_dir, study_spec)

    p1 = {**p1_sidon, **p1_c1a, **p1_oqp}
    p2 = {**p2_unit, **p2_conj18, **p2_heis, **p2_rank2}

    s1_spec = study_spec["sidon_and_c1a"]
    s2_spec = study_spec["luminabench_plus4"]
    s3_spec = study_spec["ismi_openiti_heritage"]
    ax = lean_part["axiom_audit"]

    gates = {
        "lean_zero_axioms_21_of_21": (
            ax["theorems_audited"] == EXPECTED_LEAN_THEOREMS
            and ax["zero_axiom_theorems"] == EXPECTED_LEAN_THEOREMS
            and ax["classical_choice_count"] == 0
            and ax["propext_count"] == 0
            and ax["quot_sound_count"] == 0
            and ax["sorry_ax_count"] == 0
            and ax["compiler_axiom_count"] == 0
            and lean_part["lean_cross_binding_verified"]
            and lean_part["lakefile_validated"]
            and lean_part["verify_axioms_clean"]
            and lean_part["packages_count"] == 0
        ),
        "sidon_singer_c1a_oqp_verified": (
            p1["singer_q_verified"] == s1_spec["singer_moduli_q"]
            and p1["erdos_turan_gap_sharp_at_n11"]
            and parse_fraction_str(p1["c1a_24bin_q"]) <= parse_fraction_str(p1["c1a_24bin_upper_q"])
            and parse_fraction_str(p1["c1a_pbv_lower_q"]) < parse_fraction_str(p1["c1a_av2_1319_q"]) <= parse_fraction_str(p1["c1a_av2_1319_upper_q"])
            and p1["oqp23_offdiag_q"] == s1_spec["oqp23_welch_offdiag_q"]
        ),
        "luminabench_plus4_witnesses_verified": (
            p2["unit_diameter_n36_max_moves"] <= p2["unit_diameter_bound36"]
            and p2["liedahl_a136184_36"] > p2["unit_diameter_bound36"]
            and p2["consecutive_cycle_graphs"] == sum(n - 2 for n in range(3, s2_spec["consecutive_cycle_max_n"] + 1))
            and p2["heisenberg_d14_m2_diam"] == s2_spec["heisenberg_d14_m2_diam"]
            and p2["heisenberg_d7_m4_diam"] == s2_spec["heisenberg_d7_m4_diam"]
            and p2["rank_two_q3_diff_controls"] == 625
            and [w["q"] for w in p2["rank_two_witnesses"]] == s2_spec["rank_two_prime_powers"]
        ),
        "ismi_openiti_heritage_verified": (
            p3["ibn_al_haytham_denom"] == 30
            and p3["ibn_al_haytham_denom15_rejected"]
            and p3["al_karaji_verified_count"] == s3_spec["heritage_test_max_n"] + 1
            and p3["ibn_al_haytham_verified_count"] == s3_spec["heritage_test_max_n"] + 1
            and p3["al_samawal_verified_cases"] == 26
        ),
        "pure_q_ast_and_negative_controls_pass": (
            neg["killed"] == EXPECTED_NEGATIVE_CONTROLS
            and ast_hygiene["float_nodes"] == 0
            and ast_hygiene["div_nodes"] == 0
            and ast_hygiene["pow_nodes"] == 0
            and ast_hygiene["assert_nodes"] == 0
            and ast_hygiene["banned_imports"] == 0
            and ast_hygiene["unix_home_leaks"] == 0
        ),
    }
    check_kill_gates_match(gates, study_spec)

    payload_no_hash: dict[str, Any] = {
        "schema_version": SCHEMA_CERT,
        "execution_mode": study_spec["execution_mode"],
        "oracle_class": ORACLE_CLASS,
        "spec_sha256": spec_sha,
        "verifier_script_sha256": sha256_file(script_path),
        "overall_pass": all(gates.values()),
        "kill_gates": gates,
        "ast_hygiene": ast_hygiene,
        "part_a_lean_436": lean_part,
        "part_b_pillar1_conjectures": p1,
        "part_c_pillar2_luminabench": p2,
        "part_d_pillar3_heritage": p3,
        "negative_controls": neg,
    }
    core_sha = sha256_bytes(canonical_json(_strip_mode_for_core_hash(payload_no_hash)).encode("utf-8"))
    payload_with_core = {**payload_no_hash, "core_payload_sha256": core_sha}
    payload_sha = sha256_bytes(canonical_json(payload_with_core).encode("utf-8"))
    return {**payload_with_core, "payload_sha256": payload_sha}


def write_outputs(
    study_dir: Path,
    run_live_lean: bool = True,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> dict[str, Any]:
    cert = build_certificate_payload(study_dir, run_live_lean=run_live_lean, cmd_runner=cmd_runner)
    cert_text = canonical_json(cert)
    cert_sha = sha256_bytes(cert_text.encode("utf-8"))
    report_text = render_report(cert, cert_sha)
    study_dir.joinpath(CERT_FILENAME).write_text(cert_text, encoding="utf-8")
    study_dir.joinpath(REPORT_FILENAME).write_text(report_text, encoding="utf-8")
    return cert


def check_outputs(
    study_dir: Path,
    run_live_lean: bool = True,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> dict[str, Any]:
    cert_path = study_dir.joinpath(CERT_FILENAME)
    report_path = study_dir.joinpath(REPORT_FILENAME)
    require_ok(cert_path.is_file(), "MISSING_CERT", f"{CERT_FILENAME} missing")
    require_ok(report_path.is_file(), "MISSING_REPORT", f"{REPORT_FILENAME} missing")
    cert_bytes = cert_path.read_bytes()
    actual_cert = loads_strict_json(cert_bytes.decode("utf-8"))
    require_ok(
        isinstance(actual_cert, dict)
        and isinstance(actual_cert.get("part_a_lean_436"), dict)
        and actual_cert["part_a_lean_436"].get("lean_verification_mode") == "live_lean_verified"
        and actual_cert["part_a_lean_436"].get("axiom_verification_mode") == "live_lean_kernel_and_pinned_log"
        and actual_cert["part_a_lean_436"].get("live_lean_executed") is True,
        "CERT_MODE_MISMATCH",
        f"Committed {CERT_FILENAME} must record live_lean_verified",
    )
    expected_cert = build_certificate_payload(study_dir, run_live_lean=run_live_lean, cmd_runner=cmd_runner)
    if run_live_lean:
        require_ok(
            strict_eq(actual_cert, expected_cert) and canonical_json(actual_cert) == canonical_json(expected_cert),
            "CERT_PARITY",
            f"{CERT_FILENAME} disagrees with recomputed certificate",
        )
    else:
        require_ok(
            actual_cert.get("core_payload_sha256") == expected_cert.get("core_payload_sha256"),
            "CERT_CORE_MISMATCH",
            "Core payload SHA-256 mismatch against committed certificate",
        )
        require_ok(
            strict_eq(_strip_mode_for_core_hash(actual_cert), _strip_mode_for_core_hash(expected_cert)),
            "CERT_PARITY",
            f"Rederived core payload != {CERT_FILENAME}",
        )
    verify_report_parity(
        report_path.read_text(encoding="utf-8"),
        actual_cert,
        sha256_bytes(cert_bytes),
    )
    return expected_cert


# ---------------------------------------------------------------------------
# Mutation-Hardened Unit & Boundary Tests
# ---------------------------------------------------------------------------

class TestConjecturesHeritageExact(unittest.TestCase):
    def setUp(self) -> None:
        self.study_dir = Path(__file__).resolve().parent
        self.study_spec, _ = load_and_verify_spec(self.study_dir)

    def assertFailsCode(self, expected_code: str, fn: Callable[[], Any]) -> None:
        with self.assertRaises(ExactVerificationError) as ctx:
            fn()
        self.assertEqual(ctx.exception.code, expected_code)

    def test_math_primitives_and_spec_guards(self) -> None:
        self.assertEqual(int_pow(3, 0), 1)
        self.assertEqual(int_pow(3, 4), 81)
        self.assertEqual(int_pow(2, 5), 32)
        self.assertFailsCode("NEG_EXPONENT", lambda: int_pow(2, -1))
        self.assertFailsCode("BAD_INT_TYPE", lambda: int_pow(True, 2))
        self.assertFailsCode("BAD_INT_TYPE", lambda: int_pow(2, True))
        self.assertEqual(q_pow(Fraction(2, 3), 0), Fraction(1, 1))
        self.assertEqual(q_pow(Fraction(2, 3), 3), Fraction(8, 27))
        self.assertFailsCode("NEG_EXPONENT", lambda: q_pow(Fraction(2, 3), -1))
        self.assertFailsCode("BAD_INT_TYPE", lambda: q_pow(Fraction(2, 3), False))
        self.assertFailsCode("BAD_Q_TYPE", lambda: q_pow("2/3", 2))  # type: ignore[arg-type]

        self.assertTrue(strict_eq({"a": [1, 2]}, {"a": [1, 2]}))
        self.assertFalse(strict_eq({"a": 1}, {"a": 1, "b": 2}))
        self.assertFalse(strict_eq(True, 1))
        self.assertFalse(strict_eq([0, 1], [False, True]))
        self.assertFailsCode("BAD_BOOL", lambda: require_strict_int(True, "BAD_BOOL", "no bool"))
        self.assertFailsCode("BAD_BOOL", lambda: require_strict_int_list([0, False], "BAD_BOOL", "no bool"))

        self.assertEqual(q_div(Fraction(3, 4), Fraction(2, 5)), Fraction(15, 8))
        self.assertFailsCode("ZERO_DIVISOR", lambda: q_div(Fraction(1, 1), Fraction(0, 1)))
        self.assertFailsCode("BAD_Q_TYPE", lambda: q_div("1/2", Fraction(1, 2)))  # type: ignore[arg-type]
        self.assertFailsCode("BAD_Q_TYPE", lambda: q_div(Fraction(1, 2), "1/2"))  # type: ignore[arg-type]

        self.assertEqual(parse_fraction_str("165/100"), Fraction(33, 20))
        self.assertEqual(parse_fraction_str("-7"), Fraction(-7, 1))
        self.assertFailsCode("BAD_Q_TYPE", lambda: parse_fraction_str(123))  # type: ignore[arg-type]
        for bad_syn in ("", "0.5", "1e2", "1E2", "1/2/3", "a/2", "1/b", "abc"):
            self.assertFailsCode("BAD_Q_SYNTAX", lambda s=bad_syn: parse_fraction_str(s))
        self.assertFailsCode("BAD_Q_DENOM", lambda: parse_fraction_str("1/0"))
        self.assertFailsCode("BAD_Q_DENOM", lambda: parse_fraction_str("1/-2"))
        self.assertFailsCode("MISSING_FILE", lambda: sha256_file(self.study_dir.joinpath("DOES_NOT_EXIST_FILE")))

        for field, bad_val, code in (
            ("schema", "bad", "SPEC_SCHEMA_MISMATCH"),
            ("execution_mode", "gpu", "SPEC_EXEC_MODE_MISMATCH"),
            ("oracle_class", "approx", "SPEC_ORACLE_MISMATCH"),
            ("title", "", "SPEC_TITLE_MISMATCH"),
            ("expected_negative_controls", 19, "SPEC_NEG_CTRL_MISMATCH"),
            ("expected_negative_controls", True, "SPEC_NEG_CTRL_MISMATCH"),
        ):
            mut = loads_strict_json(canonical_json(self.study_spec))
            mut[field] = bad_val
            self.assertFailsCode(code, lambda d=mut: validate_spec_schema(d))

        mut_kg = loads_strict_json(canonical_json(self.study_spec))
        del mut_kg["kill_gates"]["pure_q_ast_and_negative_controls_pass"]
        self.assertFailsCode("SPEC_KILL_GATES_MISMATCH", lambda: validate_spec_schema(mut_kg))

        mut_lean1 = loads_strict_json(canonical_json(self.study_spec))
        mut_lean1["lean_spec"]["expected_theorem_count"] = 20
        self.assertFailsCode("SPEC_LEAN_COUNT", lambda: validate_spec_schema(mut_lean1))
        mut_lean2 = loads_strict_json(canonical_json(self.study_spec))
        mut_lean2["lean_spec"]["allow_packages"] = ["std"]
        self.assertFailsCode("SPEC_ALLOW_PKGS", lambda: validate_spec_schema(mut_lean2))
        mut_lean3 = loads_strict_json(canonical_json(self.study_spec))
        mut_lean3["lean_spec"]["forbidden_axioms"] = ["sorryAx"]
        self.assertFailsCode("SPEC_FORBIDDEN_AXIOMS", lambda: validate_spec_schema(mut_lean3))

        mut_s1 = loads_strict_json(canonical_json(self.study_spec))
        mut_s1["sidon_and_c1a"]["singer_moduli_q"] = [2, True]
        self.assertFailsCode("SPEC_S1_Q", lambda: validate_spec_schema(mut_s1))
        mut_s3 = loads_strict_json(canonical_json(self.study_spec))
        mut_s3["ismi_openiti_heritage"]["ibn_al_haytham_denom"] = True
        self.assertFailsCode("SPEC_S3_INT", lambda: validate_spec_schema(mut_s3))
        self.assertFailsCode("SPEC_TYPE_MISMATCH", lambda: validate_spec_schema([]))  # type: ignore[arg-type]
        for sub_k, err_code in (
            ("lean_spec", "SPEC_LEAN_SPEC"),
            ("sidon_and_c1a", "SPEC_S1_TYPE"),
            ("luminabench_plus4", "SPEC_S2_TYPE"),
            ("ismi_openiti_heritage", "SPEC_S3_TYPE"),
        ):
            m_sub = loads_strict_json(canonical_json(self.study_spec))
            m_sub[sub_k] = []
            self.assertFailsCode(err_code, lambda d=m_sub: validate_spec_schema(d))
        for lk, lbad, lcode in (
            ("module", "X", "SPEC_LEAN_MODULE"),
            ("verify_module", "X", "SPEC_VERIFY_MODULE"),
            ("toolchain", "X", "SPEC_TOOLCHAIN"),
        ):
            m_l = loads_strict_json(canonical_json(self.study_spec))
            m_l["lean_spec"][lk] = lbad
            self.assertFailsCode(lcode, lambda d=m_l: validate_spec_schema(d))
        m_ss = loads_strict_json(canonical_json(self.study_spec))
        m_ss["sidon_and_c1a"]["singer_sets"] = []
        self.assertFailsCode("SPEC_S1_SETS", lambda: validate_spec_schema(m_ss))
        m_sk = loads_strict_json(canonical_json(self.study_spec))
        m_sk["sidon_and_c1a"]["singer_sets"] = {123: [0]}
        self.assertFailsCode("SPEC_S1_KEY", lambda: validate_spec_schema(m_sk))
        m_uri = loads_strict_json(canonical_json(self.study_spec))
        m_uri["ismi_openiti_heritage"]["ibn_al_haytham_treatise"] = 123
        self.assertFailsCode("SPEC_S3_TREATISE", lambda: validate_spec_schema(m_uri))
        with tempfile.TemporaryDirectory() as td_miss:
            self.assertFailsCode("MISSING_SPEC", lambda: load_and_verify_spec(Path(td_miss)))

    def test_strict_json_and_ast_hygiene(self) -> None:
        self.assertEqual(loads_strict_json('{"a": 1, "b": [2, 3]}'), {"a": 1, "b": [2, 3]})
        self.assertFailsCode("BAD_JSON_TYPE", lambda: loads_strict_json(123))  # type: ignore[arg-type]
        for bad_json in ('{"a": 0.5}', '{"a": NaN}', '{"a": Infinity}'):
            self.assertFailsCode("JSON_FLOAT_FORBIDDEN", lambda j=bad_json: loads_strict_json(j))
        self.assertFailsCode("JSON_DUP_KEY", lambda: loads_strict_json('{"a": 1, "a": 2}'))

        self.assertEqual(scan_python_ast_hygiene(Path(__file__).resolve()), {
            "float_nodes": 0, "div_nodes": 0, "pow_nodes": 0,
            "assert_nodes": 0, "banned_imports": 0, "unix_home_leaks": 0,
        })
        self.assertFailsCode("LEAN_SRC_TYPE", lambda: strip_lean_comments(123))  # type: ignore[arg-type]
        self.assertNotIn("sorry", strip_lean_comments("a -- sorry\nb /- axiom -/ c"))
        self.assertNotIn("axiom", strip_lean_comments("a -- sorry\nb /- axiom -/ c"))
        self.assertNotIn("sorry", strip_lean_comments("a /- outer /- inner sorry -/ sorry -/ b"))
        self.assertNotIn("sorry", strip_lean_comments('def q := \'"\' -- sorry\n'))
        self.assertNotIn("sorry", strip_lean_comments('def s := "sorry import"\n', strip_strings=True))
        self.assertFailsCode("LEAN_UNCLOSED_COMMENT", lambda: strip_lean_comments("a /- unclosed"))
        self.assertFailsCode("LEAN_UNCLOSED_STRING", lambda: strip_lean_comments('def s := "unclosed'))

        self.assertFailsCode("CRLF_LINE_ENDING", lambda: scan_python_ast_hygiene(Path(__file__).resolve(), source_override="x = 1\r\n"))
        for bad_src in (
            "x = 0.25",
            "x = 1j",
            "x = 3 / 4",
            "x = 1\nx /= 2",
            "x = 2 ** 3",
            "x = 2\nx **= 3",
            "x = pow(2, 3)",
            "x = round(3)",
            "x = float(1)",
            "assert True",
            "import numpy",
            "import math",
            "import operator\noperator.truediv(3, 2)",
            "import importlib",
            "from torch import nn",
            "from math import sqrt",
            "x = __import__('math')",
            "x = globals()",
            "from fractions import Fraction\nx = Fraction('0.5')",
            "from fractions import Fraction as F\nx = F('0.5')",
            "from fractions import Fraction\nx = Fraction(1)",
            "from fractions import Fraction\nb = [1]\nx = Fraction(1, *b)",
            "from fractions import Fraction\nx = Fraction.from_float(1)",
            "x = (lambda: 0).__globals__",
            "x = int.__truediv__(3, 2)",
            "x = '" + chr(47) + "ho" + "me" + chr(47) + "alice/'\n",
        ):
            self.assertFailsCode("AST_HYGIENE_FAIL", lambda s=bad_src: scan_python_ast_hygiene(Path(__file__).resolve(), source_override=s))

    def test_pillar1_sidon_c1a_oqp_boundaries(self) -> None:
        verify_sidon_int_set([], 1)
        verify_sidon_int_set([0, 1], 2)
        verify_sidon_counting_bound(4, 6)
        self.assertFailsCode("SIDON_TYPE_BAD", lambda: verify_sidon_counting_bound(True, 6))
        self.assertFailsCode("SIDON_NEG", lambda: verify_sidon_counting_bound(-1, 5))
        self.assertFailsCode("SIDON_NEG", lambda: verify_sidon_counting_bound(1, -1))
        self.assertFailsCode("SIDON_TYPE_BAD", lambda: verify_sidon_int_set([False, True], 3))
        self.assertFailsCode("SIDON_BOUND_BREACH", lambda: verify_sidon_counting_bound(4, 5))
        self.assertFailsCode("SIDON_DUP", lambda: verify_sidon_int_set([0, 0], 2))
        self.assertFailsCode("SIDON_OOB", lambda: verify_sidon_int_set([0, 2], 2))
        self.assertFailsCode("SIDON_OOB", lambda: verify_sidon_int_set([-1, 1], 3))

        self.assertFailsCode("SINGER_MOD_BAD", lambda: verify_singer_diff_set(1, 3, [0, 1]))
        self.assertFailsCode("SINGER_CARD_BAD", lambda: verify_singer_diff_set(2, 7, [0, 1]))
        self.assertFailsCode("SINGER_ELEM_OOB", lambda: verify_singer_diff_set(2, 7, [0, 1, 7]))
        self.assertFailsCode("SINGER_ELEM_OOB", lambda: verify_singer_diff_set(2, 7, [-1, 1, 2]))
        self.assertFailsCode("SINGER_MISSING_RES", lambda: verify_singer_diff_set(2, 7, [0, 1, 2]))

        p1_bad_erdos = loads_strict_json(canonical_json(self.study_spec))
        p1_bad_erdos["sidon_and_c1a"]["erdos_n11_sidon"] = [0, 1, 3]
        self.assertFailsCode("ERDOS_N11_SHARP", lambda: verify_pillar1_sidon_singer_erdos(p1_bad_erdos))
        verify_erdos_n11_sharpness(1)
        self.assertFailsCode("ERDOS_LIMIT_BAD", lambda: verify_erdos_n11_sharpness(0))
        self.assertFailsCode("ERDOS_N11_NOT_SHARP", lambda: verify_erdos_n11_sharpness(12))

        self.assertEqual(convolve_self_int([1, 2, 3]), [1, 4, 10, 12, 9])
        self.assertEqual(convolve_self_int([0, 3, 0]), [0, 0, 9, 0, 0])
        self.assertFailsCode("C1A_EMPTY", lambda: convolve_self_int([]))
        self.assertFailsCode("C1A_ZERO_SUM", lambda: eval_c1a_step_q([0, 0]))
        self.assertFailsCode("C1A_AV2_LEN", lambda: parse_av2_1319_weights("1,2"))
        self.assertFailsCode("C1A_AV2_TOKEN", lambda: parse_av2_1319_weights(",".join(["abc"] * C1A_AV2_EXPECTED_LEN)))

        verify_c1a_24_slice(self.study_spec["sidon_and_c1a"]["c1a_compact_weights_24"], Fraction(1112, 675))
        self.assertFailsCode("C1A_24_LEN", lambda: verify_c1a_24_slice([1] * 23, Fraction(2, 1)))
        self.assertFailsCode("C1A_24_VALUE", lambda: verify_c1a_24_slice([1] * 24, Fraction(2, 1)))
        self.assertFailsCode("C1A_UPPER_BREACH", lambda: verify_c1a_24_slice(self.study_spec["sidon_and_c1a"]["c1a_compact_weights_24"], Fraction(1111, 675)))

        w_av2 = parse_av2_1319_weights(C1A_AV2_WEIGHTS_1319_CSV)
        q_res, _, _ = verify_c1a_av2_slice(w_av2, C1A_AV2_EXPECTED_Q, Fraction(1292, 1000))
        self.assertEqual(q_res, C1A_AV2_EXPECTED_Q)
        self.assertFailsCode("C1A_AV2_LEN", lambda: verify_c1a_av2_slice([1, 2], Fraction(2, 1), Fraction(1, 1)))
        self.assertFailsCode("C1A_AV2_BOUNDS", lambda: verify_c1a_av2_slice(w_av2, C1A_AV2_EXPECTED_Q - Fraction(1, 1000000), Fraction(1292, 1000)))
        self.assertFailsCode("C1A_AV2_BOUNDS", lambda: verify_c1a_av2_slice(w_av2, Fraction(2, 1), C1A_AV2_EXPECTED_Q))
        w_bad_sum = list(w_av2)
        w_bad_sum[0] += 1
        self.assertFailsCode("C1A_AV2_SUM", lambda: verify_c1a_av2_slice(w_bad_sum, Fraction(2, 1), Fraction(1, 1)))
        w_same_sum_bad_mx = [C1A_AV2_EXPECTED_SUM] + [0] * (C1A_AV2_EXPECTED_LEN - 1)
        self.assertFailsCode("C1A_AV2_CONV", lambda: verify_c1a_av2_slice(w_same_sum_bad_mx, Fraction(2, 1), Fraction(1, 1)))

        bad_oqp = loads_strict_json(canonical_json(self.study_spec))
        bad_oqp["sidon_and_c1a"]["oqp23_d"] = 3
        self.assertFailsCode("OQP23_DIM", lambda: verify_oqp23_bloch_etf(bad_oqp))
        self.assertFailsCode("OQP23_COUNT", lambda: verify_oqp23_bloch_etf(self.study_spec, [(1, 1, 1)] * 3))
        self.assertFailsCode("OQP23_VEC_SHAPE", lambda: verify_oqp23_bloch_etf(self.study_spec, [(1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]))  # type: ignore[list-item]
        self.assertFailsCode("OQP23_VEC_TYPE", lambda: verify_oqp23_bloch_etf(self.study_spec, [(True, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]))
        bad_welch = loads_strict_json(canonical_json(self.study_spec))
        bad_welch["sidon_and_c1a"]["oqp23_welch_offdiag_q"] = "1/2"
        self.assertFailsCode("OQP23_WELCH_MISMATCH", lambda: verify_oqp23_bloch_etf(bad_welch))
        self.assertFailsCode("OQP23_SHAPE", lambda: check_oqp23_overlap_grid([], 2, Fraction(1, 3)))
        self.assertFailsCode("OQP23_SHAPE", lambda: check_oqp23_overlap_grid([[Fraction(1, 1)], [Fraction(1, 3), Fraction(1, 1)]], 2, Fraction(1, 3)))
        self.assertFailsCode("OQP23_FRAC", lambda: check_oqp23_overlap_grid([[1, Fraction(1, 3)], [Fraction(1, 3), 1]], 2, Fraction(1, 3)))  # type: ignore[list-item]
        self.assertFailsCode("OQP23_DIAG", lambda: check_oqp23_overlap_grid([[Fraction(1, 2), Fraction(1, 3)], [Fraction(1, 3), Fraction(1, 1)]], 2, Fraction(1, 3)))
        self.assertFailsCode("OQP23_FRAME_POTENTIAL", lambda: check_oqp23_overlap_grid([[Fraction(1, 1), Fraction(1, 3)], [Fraction(1, 3), Fraction(1, 1)]], 3, Fraction(1, 3)))
        self.assertFailsCode("OQP23_CLEARED_SUM", lambda: check_oqp23_cleared_sum(100, 4))

    def test_pillar2_luminabench_and_pillar3_boundaries(self) -> None:
        self.assertEqual(unit_group_id(1), 1)
        self.assertFailsCode("UNIT_N_BAD", lambda: unit_group_id(0))
        self.assertFailsCode("UNIT_GROUP_SIZE", lambda: unit_diameter_bfs(2, step_fn=lambda x, n, idx: x))
        bad_bfs = loads_strict_json(canonical_json(self.study_spec))
        bad_bfs["luminabench_plus4"]["unit_diameter_bfs_small"] = [1, 4, 8, 12, 20]
        self.assertFailsCode("UNIT_BFS_MISMATCH", lambda: verify_unit_diameter_v2(bad_bfs))
        bad_bnd = loads_strict_json(canonical_json(self.study_spec))
        bad_bnd["luminabench_plus4"]["unit_diameter_bound36"] = 1259
        self.assertFailsCode("UNIT_BOUND_MISMATCH", lambda: verify_unit_diameter_v2(bad_bnd))

        verify_unit_elim_result([3, 2], [1, 2], [0], 1)
        self.assertFailsCode("UNIT_REDUCE_MISMATCH", lambda: verify_unit_elim_result([1, 2], [0, 2], [], 1))
        self.assertFailsCode("UNIT_MOVES_EXCEED", lambda: verify_unit_elim_result([1, 2], [1, 2], [0, 0], 1))
        self.assertFailsCode("UNIT_MOVE_OOB", lambda: verify_unit_replay_moves([1, 2], [1]))
        self.assertFailsCode("UNIT_MOVE_OOB", lambda: verify_unit_replay_moves([1, 2], [-1]))

        self.assertFailsCode("POLY_EMPTY", lambda: poly_mul_int_list([], [1]))
        self.assertFailsCode("POLY_EMPTY", lambda: poly_mul_int_list([1], []))
        terms36 = compute_liedahl_a136184(36)
        self.assertEqual(compute_liedahl_a136184(3), terms36[:4])
        self.assertFailsCode("LIEDAHL_MAX_N", lambda: compute_liedahl_a136184(2))
        self.assertFailsCode("LIEDAHL_SEQ_MISMATCH", lambda: check_liedahl_counterexample(terms36, 36, 1260, 1433))
        self.assertFailsCode("LIEDAHL_NOT_STRICT_GT", lambda: check_liedahl_counterexample(terms36, 36, 1434, 1434))

        self.assertEqual(conj18_diam(3, 2), 2)
        self.assertEqual(conj18_diam(10, 5), 3)
        self.assertEqual(conj18_diam(9, 5), 3)
        self.assertEqual(conj18_diam(6, 3), 3)
        self.assertFailsCode("CONJ18_ARGS", lambda: conj18_diam(3, 3))
        self.assertFailsCode("CONJ18_ARGS", lambda: conj18_diam(3, 1))
        self.assertEqual(conj18_graph_bfs(3, 2, 0), {0: 0, 1: 1, 2: 2})
        self.assertFailsCode("CONJ18_ARGS", lambda: conj18_graph_bfs(3, 1, 0))
        self.assertFailsCode("CONJ18_ARGS", lambda: conj18_graph_bfs(3, 2, 3))
        self.assertEqual(check_conj18_graph(3, 2, 2), 9)
        self.assertFailsCode("CONJ18_ARGS", lambda: check_conj18_graph(3, 3, 1))
        self.assertFailsCode("CONJ18_ARGS", lambda: check_conj18_graph(3, 1, 1))
        self.assertFailsCode("CONJ18_DISCONNECTED", lambda: check_conj18_graph(4, 2, 2, bfs_fn=lambda n, k, s: {0: 0}))
        self.assertFailsCode("CONJ18_DIAM_MISMATCH", lambda: check_conj18_graph(6, 3, 2))
        self.assertFailsCode("CONJ18_DIST0_MISMATCH", lambda: check_conj18_graph(6, 3, 3, bfs_fn=lambda n, k, s: {0: 0, 1: 3, 2: 3, 3: 3, 4: 3, 5: 3}))
        self.assertFailsCode("CONJ18_ALLPAIRS_BREACH", lambda: check_conj18_graph(6, 3, 3, bfs_fn=lambda n, k, s: conj18_graph_bfs(n, k, 0) if s == 0 else {i: 4 for i in range(n)}))
        bad_conj_sample = loads_strict_json(canonical_json(self.study_spec))
        bad_conj_sample["luminabench_plus4"]["consecutive_cycle_sample_diam"] = 4
        bad_conj_sample["luminabench_plus4"]["consecutive_cycle_max_n"] = 3
        self.assertFailsCode("CONJ18_SAMPLE_MISMATCH", lambda: verify_consecutive_cycle_v2(bad_conj_sample))

        self.assertEqual(heisenberg_predicted_dist(0, 0, 1, 2), 4)
        self.assertEqual(heisenberg_predicted_dist(2, 1, 1, 2), 2)
        self.assertEqual(heisenberg_predicted_dist(2, 1, 2, 2), 4)
        self.assertEqual(verify_heisenberg_pair_variance_q(1), Fraction(0, 1))
        self.assertEqual(verify_heisenberg_pair_variance_q(2), Fraction(1, 2))
        self.assertFailsCode("HEIS_MOD_BAD", lambda: verify_heisenberg_pair_variance_q(0))
        self.assertFailsCode("HEIS_TYPE_BAD", lambda: verify_heisenberg_pair_variance_q(True))
        self.assertFailsCode("HEIS_ARGS_BAD", lambda: heisenberg_predicted_dist(2, 1, -1, 2))
        self.assertFailsCode("HEIS_MOD_BAD", lambda: heisenberg_cayley_bfs(0, 2))
        self.assertFailsCode("HEIS_MOD_BAD", lambda: heisenberg_cayley_bfs(1, 1))
        self.assertFailsCode("HEIS_MOD_BAD", lambda: heisenberg_dp_histogram(0, 2))
        self.assertFailsCode("HEIS_MOD_BAD", lambda: heisenberg_dp_histogram(1, 1))
        self.assertFailsCode("HEIS_TYPE_BAD", lambda: check_heisenberg_mean_var_match(0, Fraction(1, 2), 2))  # type: ignore[arg-type]
        self.assertFailsCode("HEIS_MEAN_MISMATCH", lambda: check_heisenberg_mean_var_match(Fraction(0, 1), Fraction(1, 2), 2))
        self.assertFailsCode("HEIS_VAR_MISMATCH", lambda: check_heisenberg_mean_var_match(Fraction(1, 1), Fraction(0, 1), 2))
        self.assertFailsCode("HEIS_MOD_BAD", lambda: check_heisenberg_cayley_group(0, 2, bfs_fn=lambda d, m: {}))
        self.assertFailsCode("HEIS_MOD_BAD", lambda: check_heisenberg_cayley_group(1, 1, bfs_fn=lambda d, m: {}))
        self.assertFailsCode("HEIS_SIZE_MISMATCH", lambda: check_heisenberg_cayley_group(1, 2, bfs_fn=lambda d, m: {(0, 0, 0): 0}))
        self.assertFailsCode("HEIS_DIST_FORMULA", lambda: check_heisenberg_cayley_group(1, 2, dist_fn=lambda t, c, z, m: 99))
        self.assertFailsCode("HEIS_DP_MISMATCH", lambda: check_heisenberg_cayley_group(1, 2, dp_fn=lambda d, m: Counter({0: 8})))
        self.assertFailsCode("HEIS_HIST_EMPTY", lambda: check_heisenberg_dp_summary(Counter(), 0, 0, 0, "HEIS_29"))
        self.assertFailsCode("HEIS_29_SIZE", lambda: check_heisenberg_dp_summary(Counter({14: 1}), 2, 14, 14, "HEIS_29"))
        self.assertFailsCode("HEIS_29_DIAM", lambda: check_heisenberg_dp_summary(Counter({14: 2}), 2, 28, 14, "HEIS_29"))
        self.assertFailsCode("HEIS_29_MODE", lambda: check_heisenberg_dp_summary(Counter({14: 2}), 2, 14, 13, "HEIS_29"))

        self.assertTrue(has_lifted_zero_sum_dp(2, [(1, 0), (1, 0), (0, 1), (0, 1)]))
        self.assertFalse(has_lifted_zero_sum_dp(2, [(1, 0), (0, 1)]))
        self.assertFalse(has_lifted_zero_sum_brute(2, [(1, 0)]))
        self.assertFailsCode("RANK2_TYPE_BAD", lambda: has_lifted_zero_sum_dp(True, []))
        self.assertFailsCode("RANK2_TYPE_BAD", lambda: has_lifted_zero_sum_dp(2, "bad"))  # type: ignore[arg-type]
        self.assertFailsCode("RANK2_VEC_SHAPE", lambda: has_lifted_zero_sum_dp(2, [(1,)]))  # type: ignore[list-item]
        self.assertFailsCode("RANK2_Q_BAD", lambda: has_lifted_zero_sum_dp(1, []))
        self.assertFailsCode("RANK2_Q_BAD", lambda: has_lifted_zero_sum_brute(1, []))
        self.assertFailsCode("RANK2_DIFF_MISMATCH", lambda: check_rank_two_diff_pair(3, [(1, 0)], dp_fn=lambda q, s: True))
        self.assertFailsCode("RANK2_Q_BAD", lambda: check_rank_two_sharp_witness(1, [], ((1, 0),)))
        self.assertFailsCode("RANK2_TIGHT_LEN", lambda: check_rank_two_sharp_witness(2, [(1, 0)], ((1, 0),)))
        self.assertFailsCode("RANK2_TIGHT_FALSE_POS", lambda: check_rank_two_sharp_witness(2, [(1, 0), (1, 0), (0, 1), (0, 1)], ((1, 0),)))
        tight_q2 = [(1, 0), (-1, 0), (0, 1), (0, -1)]
        self.assertFailsCode("RANK2_EXT_FAIL", lambda: check_rank_two_sharp_witness(2, tight_q2, ((0, 0),)))

        self.assertEqual(laurent_eval([(3, -1), (2, -1), (5, 2)], -1), 5)
        self.assertEqual(laurent_conv_coeff([(2, -1)], [(3, 2)], 1), 6)
        self.assertFailsCode("LAURENT_TYPE_BAD", lambda: laurent_eval("bad", 0))  # type: ignore[arg-type]
        self.assertFailsCode("LAURENT_SHAPE", lambda: laurent_eval([(1,)], 0))  # type: ignore[list-item]
        self.assertEqual(verify_al_karaji_up_to(0), 1)
        self.assertEqual(verify_al_karaji_up_to(5), 6)
        self.assertFailsCode("KARAJI_NEG", lambda: verify_al_karaji_up_to(-1))
        self.assertFailsCode("KARAJI_TYPE_BAD", lambda: check_karaji_at(True, True, True))
        self.assertFailsCode("KARAJI_NEG", lambda: check_karaji_at(-1, 0, 0))
        self.assertFailsCode("KARAJI_SQ_MISMATCH", lambda: check_karaji_at(2, 3, 8))
        self.assertFailsCode("IBN_HAYTHAM_TYPE_BAD", lambda: check_haytham_at(True, 30, 1, 1, 1))
        self.assertFailsCode("IBN_HAYTHAM_ARGS_BAD", lambda: check_haytham_at(-1, 30, 0, 0, 0))
        self.assertFailsCode("IBN_HAYTHAM_ARGS_BAD", lambda: check_haytham_at(0, 0, 0, 0, 0))
        self.assertEqual(verify_ibn_al_haytham_up_to(0, 30), 1)
        self.assertFailsCode("IBN_HAYTHAM_ARGS_BAD", lambda: verify_ibn_al_haytham_up_to(-1, 30))
        self.assertFailsCode("IBN_HAYTHAM_BAD_DENOM", lambda: verify_ibn_al_haytham_up_to(5, 15))
        self.assertFailsCode("IBN_HAYTHAM_SBP", lambda: check_haytham_at(1, 30, 1, 2, 1))
        self.assertFailsCode("IBN_HAYTHAM_CLOSED", lambda: check_haytham_at(2, 15, 9, 17, 10))

    def test_end_to_end_lean_controls_and_parity_refusals(self) -> None:
        audit_text = self.study_dir.joinpath("axiom_audit.log").read_text(encoding="utf-8")

        def mk_proc(rc: int, out: str = "") -> subprocess.CompletedProcess[str]:
            return subprocess.CompletedProcess(args=["lake"], returncode=rc, stdout=out, stderr="")

        with tempfile.TemporaryDirectory() as tmp_round:
            td_r = Path(tmp_round)
            for fname in (SPEC_FILENAME, "lean-toolchain", "lakefile.toml", "lake-manifest.json", "ConjecturesAndHeritage.lean", "VerifyAxioms.lean", "axiom_audit.log"):
                shutil.copy2(self.study_dir.joinpath(fname), td_r.joinpath(fname))

            static_v = build_certificate_payload(td_r, run_live_lean=False)
            self.assertEqual(static_v["part_a_lean_436"]["lean_verification_mode"], "static_log_verified")
            self.assertFalse(static_v["part_a_lean_436"]["live_lean_executed"])
            static_text = canonical_json(static_v)
            static_report = render_report(static_v, sha256_bytes(static_text.encode("utf-8")))
            self.assertIn("static_log_verified", static_report)
            self.assertIn("NOT executed in static mode", static_report)
            self.assertNotIn("live_lean_verified", static_report)
            td_r.joinpath(CERT_FILENAME).write_text(static_text, encoding="utf-8")
            td_r.joinpath(REPORT_FILENAME).write_text(static_report, encoding="utf-8")
            self.assertFailsCode("CERT_MODE_MISMATCH", lambda: check_outputs(td_r, run_live_lean=False))

            live_v = write_outputs(td_r, run_live_lean=True, cmd_runner=lambda *a, **kw: mk_proc(0, audit_text))
            self.assertEqual(live_v["part_a_lean_436"]["lean_verification_mode"], "live_lean_verified")
            self.assertTrue(live_v["part_a_lean_436"]["live_lean_executed"])
            self.assertEqual(live_v["core_payload_sha256"], static_v["core_payload_sha256"])
            check_outputs(td_r, run_live_lean=False)
            check_outputs(td_r, run_live_lean=True, cmd_runner=lambda *a, **kw: mk_proc(0, audit_text))
            live_report = td_r.joinpath(REPORT_FILENAME).read_text(encoding="utf-8")
            self.assertIn("live_lean_verified", live_report)
            self.assertNotIn("NOT executed in static mode", live_report)
            self.assertFalse(td_r.joinpath(".lake").exists())

            bad_core = loads_strict_json(td_r.joinpath(CERT_FILENAME).read_text(encoding="utf-8"))
            bad_core["core_payload_sha256"] = "0" * 64
            td_r.joinpath(CERT_FILENAME).write_text(canonical_json(bad_core), encoding="utf-8")
            self.assertFailsCode("CERT_CORE_MISMATCH", lambda: check_outputs(td_r, run_live_lean=False))

        if self.study_dir.joinpath(CERT_FILENAME).is_file() and self.study_dir.joinpath(REPORT_FILENAME).is_file():
            cert_static = check_outputs(self.study_dir, run_live_lean=False)
            self.assertTrue(cert_static["overall_pass"])
            self.assertEqual(cert_static["negative_controls"]["killed"], EXPECTED_NEGATIVE_CONTROLS)
            self.assertEqual(cert_static["part_a_lean_436"]["axiom_audit"]["zero_axiom_theorems"], EXPECTED_LEAN_THEOREMS)

        self.assertFailsCode("REPORT_PARITY", lambda: verify_report_parity("stale", static_v, "0" * 64))
        self.assertFailsCode("NEG_CONTROL_SURVIVED", lambda: verify_negative_control_entry("always_passes", "SOME_CODE", lambda: None))
        self.assertFailsCode("NEG_CONTROL_WRONG_CODE", lambda: verify_negative_control_entry("wrong_code", "CODE_A", lambda: require_ok(False, "CODE_B", "diff")))
        self.assertFailsCode("NEG_CONTROL_COUNT_MISMATCH", lambda: check_negative_control_count(EXPECTED_NEGATIVE_CONTROLS - 1))
        self.assertFailsCode("NEG_CONTROL_COUNT_MISMATCH", lambda: check_negative_control_count(True))
        self.assertFailsCode("LEAN_AXIOM_NAME_MISMATCH", lambda: validate_lean_axiom_lines(
            "\n".join(["'dummy' does not depend on any axioms"] * EXPECTED_LEAN_THEOREMS),
            EXPECTED_THEOREM_NAMES,
        ))
        lean_consts = parse_lean_constants(self.study_dir.joinpath("ConjecturesAndHeritage.lean").read_text(encoding="utf-8"))
        missing_const = dict(lean_consts)
        del missing_const["ibnHaythamScaleDenom"]
        self.assertFailsCode("LEAN_CONST_MISSING", lambda: cross_bind_lean_constants(missing_const, self.study_spec))
        bool_const = dict(lean_consts)
        bool_const["oqp23Dim"] = True
        self.assertFailsCode("LEAN_CROSS_BIND_MISMATCH", lambda: cross_bind_lean_constants(bool_const, self.study_spec))
        bad_ps = loads_strict_json(canonical_json(self.study_spec))
        bad_ps["sidon_and_c1a"]["singer_moduli_q"] = [2, 3]
        self.assertFailsCode("LEAN_CROSS_BIND_SINGER", lambda: cross_bind_lean_constants(lean_consts, bad_ps))
        bad_pc = loads_strict_json(canonical_json(self.study_spec))
        bad_pc["sidon_and_c1a"]["c1a_lean_upper_q"] = "2"
        self.assertFailsCode("BAD_Q_SYNTAX", lambda: cross_bind_lean_constants(lean_consts, bad_pc))
        bad_ph1 = loads_strict_json(canonical_json(self.study_spec))
        bad_ph1["luminabench_plus4"]["heisenberg_d14_m2_diam"] = 29
        self.assertFailsCode("HEIS_DIAM_CROSS", lambda: cross_bind_lean_constants(lean_consts, bad_ph1))
        bad_ph2 = loads_strict_json(canonical_json(self.study_spec))
        bad_ph2["luminabench_plus4"]["heisenberg_d7_m4_diam"] = 41
        self.assertFailsCode("HEIS_DIAM_CROSS", lambda: cross_bind_lean_constants(lean_consts, bad_ph2))
        self.assertFailsCode("LEAN_CONST_LIST", lambda: parse_lean_constants("def x : List Nat := [0, abc]\n"))
        self.assertFailsCode("KILL_GATE_KEYS_MISMATCH", lambda: check_kill_gates_match({"only_one": True}, self.study_spec))

        check_live_lean_runs(self.study_dir, audit_text, cmd_runner=lambda *a, **kw: mk_proc(0, audit_text))
        self.assertFailsCode("LIVE_LAKE_BUILD_FAIL", lambda: check_live_lean_runs(self.study_dir, audit_text, cmd_runner=lambda *a, **kw: mk_proc(1, "")))

        def mk_fail_step(fail_idx: int) -> Callable[..., subprocess.CompletedProcess[str]]:
            calls = {"n": 0}

            def _run(*a: Any, **kw: Any) -> subprocess.CompletedProcess[str]:
                calls["n"] += 1
                return mk_proc(1, "") if calls["n"] == fail_idx else mk_proc(0, audit_text)

            return _run

        self.assertFailsCode("LIVE_LEANCHECKER_FAIL", lambda: check_live_lean_runs(self.study_dir, audit_text, cmd_runner=mk_fail_step(2)))
        self.assertFailsCode("LIVE_VERIFY_AXIOMS_FAIL", lambda: check_live_lean_runs(self.study_dir, audit_text, cmd_runner=mk_fail_step(3)))
        self.assertFailsCode("LIVE_AXIOM_LOG_DRIFT", lambda: check_live_lean_runs(self.study_dir, audit_text, cmd_runner=lambda *a, **kw: mk_proc(0, "drift")))

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            for fname in (SPEC_FILENAME, "lean-toolchain", "lakefile.toml", "lake-manifest.json", "ConjecturesAndHeritage.lean", "VerifyAxioms.lean", "axiom_audit.log"):
                shutil.copy2(self.study_dir.joinpath(fname), td.joinpath(fname))
            self.assertFailsCode("MISSING_CERT", lambda: check_outputs(td, run_live_lean=False))
            td.joinpath(CERT_FILENAME).write_text(canonical_json(live_v), encoding="utf-8")
            self.assertFailsCode("MISSING_REPORT", lambda: check_outputs(td, run_live_lean=False))
            td.joinpath(REPORT_FILENAME).write_text(live_report, encoding="utf-8")
            live_diff = dict(live_v)
            live_diff["spec_sha256"] = "0" * 64
            td.joinpath(CERT_FILENAME).write_text(canonical_json(live_diff), encoding="utf-8")
            self.assertFailsCode("CERT_PARITY", lambda: check_outputs(td, run_live_lean=False))

            td.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.0.0\n", encoding="utf-8")
            self.assertFailsCode("LEAN_TOOLCHAIN_MISMATCH", lambda: verify_lean_artifacts(td, self.study_spec))
            shutil.copy2(self.study_dir.joinpath("lean-toolchain"), td.joinpath("lean-toolchain"))

            td.joinpath("lakefile.toml").write_text("bad = [\n", encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_TOML", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\nmoreLeanArgs = ["-O0"]\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_OPT", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\n[[require]]\nname = "mathlib"\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_UNSAFE", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\nextraKey = 1\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_KEYS", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "Wrong"\ndefaultTargets = ["ConjecturesAndHeritage"]\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_TARGET", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["Wrong"]\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_TARGET", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_LIB", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\nbadOpt = 1\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_LIB", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\n[[lean_lib]]\nname = "Wrong"\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_LIB", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\nsrcDir = "src"\n', encoding="utf-8")
            self.assertFailsCode("LEAN_LAKEFILE_LIB", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\ndefaultTargets = ["ConjecturesAndHeritage"]\n[[lean_lib]]\nname = "ConjecturesAndHeritage"\nsrcDir = "."\n', encoding="utf-8")
            verify_lean_artifacts(td, self.study_spec)
            td.joinpath("lakefile.toml").write_text('name = "ConjecturesAndHeritage"\r\n', encoding="utf-8")
            self.assertFailsCode("CRLF_LINE_ENDING", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").write_text("# " + chr(47) + "ho" + "me" + chr(47) + "alice/\n", encoding="utf-8")
            self.assertFailsCode("LEAN_HOME_LEAK", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lakefile.toml").unlink()
            self.assertFailsCode("LEAN_LAKEFILE_MISSING", lambda: verify_lean_artifacts(td, self.study_spec))
            shutil.copy2(self.study_dir.joinpath("lakefile.toml"), td.joinpath("lakefile.toml"))

            td.joinpath("lake-manifest.json").write_text("[]\n", encoding="utf-8")
            self.assertFailsCode("LEAN_MANIFEST_TYPE", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lake-manifest.json").write_text('{"name": "ConjecturesAndHeritage", "packages": ["mathlib"]}\n', encoding="utf-8")
            self.assertFailsCode("LEAN_PKGS_NONEMPTY", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("lake-manifest.json").write_text('{"name": "Wrong", "packages": []}\n', encoding="utf-8")
            self.assertFailsCode("LEAN_MANIFEST_NAME", lambda: verify_lean_artifacts(td, self.study_spec))
            shutil.copy2(self.study_dir.joinpath("lake-manifest.json"), td.joinpath("lake-manifest.json"))

            td.joinpath("VerifyAxioms.lean").write_text("import ConjecturesAndHeritage\ndef sneak := 1\n", encoding="utf-8")
            self.assertFailsCode("VERIFY_AXIOMS_MISMATCH", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("VerifyAxioms.lean").write_text("import ConjecturesAndHeritage\n-- sorry\n#print axioms ConjecturesAndHeritage.a\n", encoding="utf-8")
            self.assertFailsCode("VERIFY_AXIOMS_MISMATCH", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("VerifyAxioms.lean").write_text("import ConjecturesAndHeritage\nsorry\n", encoding="utf-8")
            self.assertFailsCode("VERIFY_BANNED_TOKEN", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("VerifyAxioms.lean").write_text("import ConjecturesAndHeritage\n-- " + chr(47) + "ho" + "me" + chr(47) + "alice/\n", encoding="utf-8")
            self.assertFailsCode("VERIFY_HOME_LEAK", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("VerifyAxioms.lean").write_text("import ConjecturesAndHeritage\r\n", encoding="utf-8")
            self.assertFailsCode("CRLF_LINE_ENDING", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("VerifyAxioms.lean").unlink()
            self.assertFailsCode("MISSING_FILE", lambda: check_live_lean_runs(td, audit_text, cmd_runner=lambda *a, **kw: mk_proc(0, audit_text)))
            shutil.copy2(self.study_dir.joinpath("VerifyAxioms.lean"), td.joinpath("VerifyAxioms.lean"))

            td.joinpath("ConjecturesAndHeritage.lean").write_text("\timport Mathlib\n", encoding="utf-8")
            self.assertFailsCode("LEAN_UNEXPECTED_IMPORT", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("ConjecturesAndHeritage.lean").write_text("theorem t : True := admit\n", encoding="utf-8")
            self.assertFailsCode("LEAN_BANNED_TOKEN", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("ConjecturesAndHeritage.lean").write_text("set_option pp.all true\n", encoding="utf-8")
            self.assertFailsCode("LEAN_BANNED_TOKEN", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("ConjecturesAndHeritage.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            self.assertFailsCode("LEAN_PUBLIC_THEOREMS", lambda: verify_lean_artifacts(td, self.study_spec))
            dup_src = self.study_dir.joinpath("ConjecturesAndHeritage.lean").read_text(encoding="utf-8") + "\ndef singerQ2Mod : Nat := 8\n"
            td.joinpath("ConjecturesAndHeritage.lean").write_text(dup_src, encoding="utf-8")
            self.assertFailsCode("LEAN_DUP_CONST", lambda: verify_lean_artifacts(td, self.study_spec))
            td.joinpath("ConjecturesAndHeritage.lean").write_text("-- " + chr(47) + "ho" + "me" + chr(47) + "alice/\n", encoding="utf-8")
            self.assertFailsCode("LEAN_HOME_LEAK", lambda: verify_lean_artifacts(td, self.study_spec))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Z/Q and Lean 4.36.0 exact verifier for Sidon/C1a/OQP #23, discrete cores, and classical heritage")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help=f"Verify {SPEC_FILENAME}, math, Lean, negative controls, and {CERT_FILENAME} parity (default)")
    mode.add_argument("--write", action="store_true", help=f"Write canonical {CERT_FILENAME} and {REPORT_FILENAME} (requires --live-lean)")
    mode.add_argument("--test", action="store_true", help="Run mutation-hardened unit test suite")
    lean_mode = parser.add_mutually_exclusive_group()
    lean_mode.add_argument("--live-lean", action="store_true", help="Run isolated lake build, leanchecker --fresh, and VerifyAxioms (default)")
    lean_mode.add_argument("--static-lean", action="store_true", help="Run static Lean AST/cross-bind and pinned axiom_audit.log without live Lean")
    parser.add_argument("--json", action="store_true", dest="json_out", help="Emit full canonical JSON certificate payload")
    args = parser.parse_args(argv)

    study_dir = Path(__file__).resolve().parent
    if args.test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestConjecturesHeritageExact)
        runner = unittest.TextTestRunner(verbosity=1, stream=sys.stdout)
        result = runner.run(suite)
        return 0 if result.wasSuccessful() else 1

    run_live_lean = not args.static_lean
    if args.write:
        require_ok(run_live_lean, "WRITE_REQUIRES_LIVE_LEAN", "--write requires live Lean verification")
        cert = write_outputs(study_dir, run_live_lean=True)
    else:
        cert = check_outputs(study_dir, run_live_lean=run_live_lean)

    if args.json_out:
        sys.stdout.write(canonical_json(cert))
    else:
        summary = {
            "axiom_verification_mode": cert["part_a_lean_436"]["axiom_verification_mode"],
            "core_payload_sha256": cert["core_payload_sha256"],
            "lean_theorems_zero_axioms": cert["part_a_lean_436"]["axiom_audit"]["zero_axiom_theorems"],
            "lean_verification_mode": cert["part_a_lean_436"]["lean_verification_mode"],
            "negative_controls_killed": cert["negative_controls"]["killed"],
            "overall_pass": cert["overall_pass"],
            "payload_sha256": cert["payload_sha256"],
        }
        sys.stdout.write(canonical_json(summary))
    return 0 if cert["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
