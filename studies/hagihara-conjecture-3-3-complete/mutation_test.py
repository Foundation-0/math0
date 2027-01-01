#!/usr/bin/env python3
"""mutation_test.py -- adversarial mutation harness for verify_conj33_complete.py and
independent_recheck.py (Hagihara arXiv:2611.10920v2, Conjecture 3.3).

Kill criterion (standard): a mutant is KILLED iff, on at least one input of its test set, its
(exit code, stdout) differs from the reference behaviour.
  * certificate / file mutants (verifier input):  reference = REJECT, i.e. the mutant input must
    make the unmodified verifier exit 1 with a 'REJECT:' line and empty stderr;
  * verifier source mutants: the mutated verifier is run on the golden certificate and on the
    targeted malicious inputs listed with the mutant; reference = unmodified verifier on the same;
  * re-checker source mutants: reference = golden (exit 0, golden stdout).  Literals in the
    CONFIG_* tables (series truncation orders, Laurent expansion depth, hypothesis-grid
    points -- labeled "configuration (not claims)" in independent_recheck.py) are audited
    separately: a +1 perturbation there is an equivalent mutant, so each CONFIG mutant must
    be behavior-IDENTICAL to golden (any difference fails the harness loudly) and is
    excluded from the kill-rate denominator.
A run CRASHES iff its exit code is not in {0, 1} or its stderr is nonempty; the harness
exits 0 only if no mutant run crashes.
Children inherit the interpreter mode of this harness (-O, -W error), always with -I -B.
Output is deterministic (sorted ids, no timings).  Exit 0 iff every kill-rate mutant is killed,
every CONFIG mutant is behavior-identical to golden, and no run crashes.
"""
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFIER = os.path.join(HERE, "verify_conj33_complete.py")
RECHECK = os.path.join(HERE, "independent_recheck.py")
CERT = os.path.join(HERE, "cert", "conj33_certificate.json")
RAT = re.compile(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?")

FLAGS = ["-I", "-B"] + (["-O"] if sys.flags.optimize else []) + \
        (["-W", "error"] if "error" in sys.warnoptions else [])
ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "PYTHONDONTWRITEBYTECODE": "1", "PYTHONHASHSEED": "0"}


def run(script, args):
    p = subprocess.run([sys.executable] + FLAGS + [script] + list(args), capture_output=True,
                       env=ENV, timeout=600)
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")


def crashed(res):
    """a run crashes iff its exit code is not in {0, 1} or its stderr is nonempty"""
    return res[0] not in (0, 1) or res[2] != ""


def canon(obj):
    return json.dumps(obj, indent=1, sort_keys=True, ensure_ascii=True) + "\n"


def ratstr(q):
    return str(q.numerator) if q.denominator == 1 else "%d/%d" % (q.numerator, q.denominator)


# =====================================================================  certificate mutants
def leaves(x, path=()):
    """yield (path, value) for every leaf and every list node (lists also get a 'drop' op)."""
    if isinstance(x, dict):
        for k in sorted(x):
            yield from leaves(x[k], path + (k,))
    elif isinstance(x, list):
        yield path, x
        for i, v in enumerate(x):
            yield from leaves(v, path + (i,))
    else:
        yield path, x


def get_parent(obj, path):
    for p in path[:-1]:
        obj = obj[p]
    return obj


def pstr(path):
    return "/".join(str(p) for p in path)


def cert_leaf_mutants(base):
    out = []
    for path, val in leaves(base):
        is_init = len(path) >= 3 and path[0] == "orbits" and path[2] == "init"
        if isinstance(val, list):
            if val:
                m = json.loads(json.dumps(base))
                tgt = m
                for p in path:
                    tgt = tgt[p]
                tgt.pop()
                out.append(("leaf:drop:" + pstr(path), canon(m)))
            continue
        if is_init:
            continue  # init values: any nonzero change can give an equivalent (still true) certificate
        m = json.loads(json.dumps(base))
        par = get_parent(m, path)
        if val is None:
            par[path[-1]] = 0
            op = "null->0"
        elif type(val) is bool:
            par[path[-1]] = not val
            op = "flip"
        elif type(val) is int:
            par[path[-1]] = val + 1
            op = "int+1"
        elif type(val) is str and RAT.fullmatch(val):
            par[path[-1]] = ratstr(Fraction(val) + 1)
            op = "rat+1"
        else:
            par[path[-1]] = val + "_m"
            op = "str+_m"
        out.append(("leaf:%s:%s" % (op, pstr(path)), canon(m)))
    return out


def text_mutants(base, text):
    """hand-written parser / canonical-form / schema mutants (each must be REJECTed)."""
    M = []

    def add(name, t):
        M.append(("struct:" + name, t))

    def with_obj(fn):
        m = json.loads(json.dumps(base))
        fn(m)
        return canon(m)
    # duplicate keys (textual, so json.dumps cannot dedupe them)
    add("dup_top_key", text.replace('{\n "format"', '{\n "format": "hagihara-conj33-complete-v1",\n "format"', 1))
    add("dup_witness_key", text.replace('"case": "II-3"', '"case": "II-3",\n   "case": "II-3"', 1))
    # extra keys
    for where, fn in (
            ("top", lambda m: m.__setitem__("extra", 1)),
            ("witness", lambda m: m["witnesses"][0].__setitem__("extra", "1")),
            ("witness_data", lambda m: m["witnesses"][0]["data"].__setitem__("extra", "1")),
            ("orbit", lambda m: m["orbits"][0].__setitem__("extra", 1)),
            ("series", lambda m: m["series_claims"][0].__setitem__("extra", 1)),
            ("k_transform", lambda m: m["k_transform"].__setitem__("extra", 1)),
            ("gaps", lambda m: m["gaps"].__setitem__("extra", [])),
            ("protocol", lambda m: m["protocol"].__setitem__("extra", 1)),
            ("statements", lambda m: m["statements"].__setitem__("EXTRA", "x")),
            ("manifest", lambda m: m["manifest"].__setitem__("extra", [])),
            ("plaurent", lambda m: m["witnesses"][0]["plaurent"].__setitem__("extra", 1))):
        add("extra_key_" + where, with_obj(fn))
    # missing keys
    for where, fn in (
            ("top_orbits", lambda m: m.pop("orbits")),
            ("witness_data", lambda m: m["witnesses"][3].pop("data")),
            ("data_entry", lambda m: m["witnesses"][0]["data"].pop("C")),
            ("statement_DPL", lambda m: m["statements"].pop("DPL")),
            ("protocol_key", lambda m: m["protocol"].pop("orbit_nmax")),
            ("series_upto", lambda m: m["series_claims"][2].pop("upto")),
            ("kt_c", lambda m: m["k_transform"].pop("c"))):
        add("missing_" + where, with_obj(fn))
    # type confusion / floats / numbers
    add("float_nmax", text.replace('"orbit_nmax": 300', '"orbit_nmax": 300.0', 1))
    add("float_rational", text.replace('"1/2"', '0.5', 1))
    add("exp_number", text.replace('"orbit_nmax": 300', '"orbit_nmax": 3e2', 1))
    add("neg_zero", text.replace('"top": 0', '"top": -0', 1))
    add("nan", text.replace('"orbit_nmax": 300', '"orbit_nmax": NaN', 1))
    add("infinity", text.replace('"orbit_nmax": 300', '"orbit_nmax": Infinity', 1))
    add("plus_number", text.replace('"orbit_nmax": 300', '"orbit_nmax": +300', 1))
    add("leading_zero", text.replace('"orbit_nmax": 300', '"orbit_nmax": 0300', 1))
    add("bool_as_int", text.replace('"orbit_nmax": 300', '"orbit_nmax": true', 1))
    add("bool_top", text.replace('"top": 0', '"top": false', 1))
    add("int_as_rational_string", text.replace('"orbit_nmax": 300', '"orbit_nmax": "300"', 1))
    add("rational_as_int", text.replace('"1/2"', '1', 1))
    add("rat_not_lowest", text.replace('"1/2"', '"2/4"', 1))
    add("rat_den_one", text.replace('"1/2"', '"1/1"', 1))
    add("rat_zero_over", text.replace('"1/2"', '"0/2"', 1))
    add("rat_neg_zero", text.replace('"1/2"', '"-0"', 1))
    add("rat_plus", text.replace('"1/2"', '"+1/2"', 1))
    add("rat_neg_den", text.replace('"1/2"', '"1/-2"', 1))
    add("rat_spaces", text.replace('"1/2"', '"1 /2"', 1))
    # canonical form / encoding
    add("indent2", json.dumps(base, indent=2, sort_keys=True, ensure_ascii=True) + "\n")
    add("unsorted_keys", json.dumps(dict(reversed(list(base.items()))), indent=1, ensure_ascii=True) + "\n")
    add("compact", json.dumps(base, sort_keys=True) + "\n")
    add("no_final_newline", text[:-1])
    add("double_final_newline", text + "\n")
    add("crlf", text.replace("\n", "\r\n"))
    add("trailing_space", text.replace(",\n", ", \n", 1))
    add("tab_indent", text.replace("\n ", "\n\t", 1))
    add("bom", "\ufeff" + text)
    add("trailing_data", text + "x")
    add("trailing_object", text + "{}\n")
    add("empty", "")
    add("lone_high_surrogate", text.replace('"hagihara-conj33-complete-v1"', '"hagihara-conj33-complete-v1\\ud800"', 1))
    add("lone_low_surrogate", text.replace('"hagihara-conj33-complete-v1"', '"hagihara-conj33-complete-v1\\udc00"', 1))
    add("raw_control_char", text.replace('"hagihara-conj33-complete-v1"', '"hagihara-conj33-complete-v1\x01"', 1))
    add("escaped_equal_string", text.replace('"hagihara-conj33-complete-v1"', '"hagihara-conj33-complete-v\\u0031"', 1))
    add("non_ascii_raw", text.replace('"hagihara-conj33-complete-v1"', '"hagihara-conj33-complete-v1\u00e9"', 1))
    add("depth_bomb", text.replace('{\n "format"', '{\n "deep": ' + "[" * 70 + "]" * 70 + ',\n "format"', 1))
    add("bad_escape", text.replace('"hagihara-conj33-complete-v1"', '"hagihara-conj33-complete-v1\\x"', 1))
    add("single_quotes", text.replace('"format"', "'format'", 1))
    add("unterminated", text[: len(text) // 2])
    # schema-level edits
    add("manifest_reorder", with_obj(lambda m: m["manifest"]["checks"].reverse()))
    add("manifest_add_check", with_obj(lambda m: m["manifest"]["checks"].append("V14")))
    add("witness_swap", with_obj(lambda m: m["witnesses"].__setitem__(slice(0, 2), m["witnesses"][1::-1])))
    add("witness_dup", with_obj(lambda m: m["witnesses"].append(m["witnesses"][0])))
    add("orbit_swap", with_obj(lambda m: m["orbits"].reverse()))
    add("series_dup", with_obj(lambda m: m["series_claims"].append(m["series_claims"][0])))
    add("series_drop", with_obj(lambda m: m["series_claims"].pop()))
    add("orbit_init_zero", with_obj(lambda m: m["orbits"][0].__setitem__("init", ["0", "0", "0"])))
    add("orbit_init_len4", with_obj(lambda m: m["orbits"][0]["init"].append("1")))
    add("orbit_witness_unknown", with_obj(lambda m: m["orbits"][0].__setitem__("witness", "W99")))
    add("witness_verdict_flip", with_obj(lambda m: m["witnesses"][0].__setitem__("verdict", "holds")))
    add("witness_regime_swap", with_obj(lambda m: m["witnesses"][0].__setitem__("regime", "cube")))
    add("witness_case_swap", with_obj(lambda m: m["witnesses"][0].__setitem__("case", "II-2")))
    add("statement_main_whitespace", with_obj(
        lambda m: m["statements"].__setitem__("MAIN", m["statements"]["MAIN"] + " ")))
    add("qinf_L_below_3", with_obj(lambda m: m["witnesses"][13]["data"].__setitem__("L", 2)))
    add("P_pole_at_0", with_obj(lambda m: m["witnesses"][13]["P"].__setitem__("den", ["0", "1"])))
    add("Q_zero_on_N", with_obj(lambda m: m["witnesses"][13]["Q"].__setitem__("num", ["-4", "1"])))
    add("P_outside_hypothesis", with_obj(lambda m: m["witnesses"][13]["P"].__setitem__("num", ["-1/2"])))
    add("zero_poly", with_obj(lambda m: m["witnesses"][13]["Q"].__setitem__("num", ["0"])))
    add("series_upto_too_weak", with_obj(lambda m: m["series_claims"][2].__setitem__("upto", 1)))
    add("kt_upto_too_large", with_obj(lambda m: m["k_transform"].__setitem__("upto", 9)))
    add("series_entry_out_of_range", with_obj(lambda m: m["series_claims"][0].__setitem__("entry", [0, 3])))
    add("series_entry_bool", with_obj(lambda m: m["series_claims"][0].__setitem__("entry", [False, True])))
    return M


# =====================================================================  verifier source mutants
def src_mutants_verifier(src):
    """(id, find, replace, inputs) -- inputs are ids of certificate mutants to run besides golden."""
    S = []

    def add(name, find, repl, inputs=()):
        S.append(("vsrc:" + name, find, repl, tuple(inputs)))
    # ---- self-audit must catch every banned construct (injected just before main)
    inj = "\n\ndef main(argv):"
    for nm, code in (("float_literal", "_MUT = 0.5"), ("complex_literal", "_MUT = 1j"),
                     ("div_operator", "_MUT = 1 / 2"), ("augdiv", "def _mut():\n    x = 1\n    x /= 2\n    return x"),
                     ("assert_stmt", "def _mut():\n    assert True"), ("float_name", "_MUT = float"),
                     ("eval_name", "_MUT = eval"), ("exec_name", "_MUT = exec"), ("import_math", "import math"),
                     ("from_import_json", "from json import loads"), ("dunder_import", "_MUT = __import__"),
                     ("truediv_attr", "_MUT = (1).__truediv__"), ("compile_name", "_MUT = compile")):
        add("selfaudit_" + nm, inj, "\n\n" + code + inj)
    # ---- pinned constants
    add("pin_FORMAT", 'FORMAT = "hagihara-conj33-complete-v1"', 'FORMAT = "hagihara-conj33-complete-v2"')
    add("pin_MANIFEST", '"W11", "W12", "W13", "W14"],', '"W11", "W13", "W12", "W14"],')
    add("pin_STATEMENT_QINF", "Q(n)<=-3 for all n>=N", "Q(n)<=-2 for all n>=N")
    add("pin_STATEMENT_EULER3", "iff C+2t^3<0 iff", "iff C+2t^3<=0 iff")
    add("pin_PROTO_nmax", '"orbit_nmax": 300', '"orbit_nmax": 299')
    add("pin_PROTO_T_sqrt", '"series_T_sqrt": 9', '"series_T_sqrt": 7')
    # ---- every check made mathematically false must REJECT the golden certificate (liveness)
    add("V00_format_check", 'need(c["format"] == FORMAT, "V00: format")',
        'need(c["format"] == FORMAT + "x", "V00: format")')
    add("V01_B", "B = padd(psc(P, 9), C_(3))", "B = padd(psc(P, 9), C_(4))")
    add("V01_A", "A = padd(psc(P, 9), psc(Q, 27), C_(2))", "A = padd(psc(P, 9), psc(Q, 27), C_(1))")
    add("V01_cube", "psc(l, Fraction(1, 3)), C_(Fraction(-1, 27))", "psc(l, Fraction(1, 3)), C_(Fraction(1, 27))")
    add("V02_k", "k = padd(C_(3), pneg(ai))", "k = padd(C_(2), pneg(ai))")
    add("V02_r0p0", "ppow(s, 3), padd(s, C_(-2))), Fraction(1, 27))", "ppow(s, 3), padd(s, C_(-1))), Fraction(1, 27))")
    add("V02_r0", "padd(psc(s, 2), C_(-1))), Fraction(-1, 27))", "padd(psc(s, 2), C_(1))), Fraction(-1, 27))")
    add("V03_phi", "need(peq(phn, padd(pmul(padd(C_(1), pneg(k)), ph), L))",
        "need(peq(phn, padd(pmul(padd(C_(2), pneg(k)), ph), L))")
    add("V03_Lc", "pmul(padd(pneg(pmul(be, ki)), pmul(al, ki, ki)), ph))",
        "pmul(padd(pneg(pmul(be, ki)), pmul(al, ki)), ph))")
    add("V04_M", "[a3, psc(p2, 9), C_(2)]]", "[a3, psc(p2, 9), C_(3)]]")
    add("V04_threshold", "need(peq(psc(padd(q3, c_h), 27), padd(C_t, psc(ppow(t, 3), 2)))",
        "need(peq(psc(padd(q3, c_h), 27), padd(C_t, psc(ppow(t, 3), 3)))")
    add("V04_matrix", "pmul(n1, n1, B, ni)", "pmul(n1, n1, B)")
    add("V05_M0", "[C_(-1), C_(0), C_(0)]]", "[C_(1), C_(0), C_(0)]]")
    add("V05_modulus", "psc(pmul(h, h), Fraction(3, 4)))\n    need(peq(mod2, padd(C_(1), h, pmul(h, h)))",
        "psc(pmul(h, h), Fraction(1, 4)))\n    need(peq(mod2, padd(C_(1), h, pmul(h, h)))")
    add("V06_disc", "psc(pmul(k, alpha2), 4)", "psc(pmul(k, alpha2), 3)")
    add("V07_vieta", "z = padd(C_(1), psc(u, -2))", "z = padd(C_(1), psc(u, -3))")
    add("V08_mu_sign", "R = [[one, zero, zero], [zero, one, sneg(m0)], [n0, zero, one]]",
        "R = [[one, zero, zero], [zero, one, m0], [n0, zero, one]]")
    add("V08_nu", "return smulp(alx, ki)", "return smulp(alx, pmul(ki, ki))")
    add("V09_c", "c_true = padd(C_(Fraction(1, 2))", "c_true = padd(C_(Fraction(1, 3))")
    add("V09_kappa", "psc(pmul(cK, X(\"eta\", -1)), Fraction(-1, 4))", "psc(pmul(cK, X(\"eta\", -1)), Fraction(-1, 2))")
    add("V10_euler_m", "binom_ser(Fraction(1, 2), 1, 3)", "binom_ser(Fraction(1, 3), 1, 3)")
    add("V10_sqrt_m", "binom_ser(Fraction(1, 4), 2, 5)", "binom_ser(Fraction(1, 3), 2, 5)")
    add("V11_majorant", "F5 = padd(F4, F3, pneg(pmul(L, F2)))", "F5 = padd(F4, F3, pneg(pmul(L, F1)))")
    add("V11_L3", 'need(peq(psubs(F5, "ll", C_(3)), padd(pneg(F1), psc(F0, -6)))',
        'need(peq(psubs(F5, "ll", C_(3)), padd(pneg(F1), psc(F0, -5)))')
    add("V12_b", "b_hag = p[-2] * a + (a + p[0] + p[-1]) ** 2 * rinv(4 * s)",
        "b_hag = p[-2] * a + (a + p[0] + p[-1]) ** 2 * rinv(3 * s)")
    add("V12_hold_threshold", "sign_C_plus_2t3(Cc, 1 + 9 * p[-2]) >= 0", "sign_C_plus_2t3(Cc, 1 + 9 * p[-2]) > 0")
    add("V12_t6", "t6 = (s * Fraction(1, 3)) ** 3", "t6 = (s * Fraction(1, 3)) ** 2")
    add("V12_RP_II2", "R = {0: Fraction(1, 27), -1: -p[-1] * Fraction(1, 3)}",
        "R = {0: Fraction(1, 27), -1: -p[-1] * Fraction(1, 4)}")
    add("V12_RP_II3", "R = {0: Fraction(1, 27), -1: Fraction(0), -2: -p[-2] * Fraction(1, 3)}",
        "R = {0: Fraction(1, 27), -1: Fraction(0), -2: -p[-2] * Fraction(1, 2)}")
    add("V12_alpha3", "alpha3 = 9 * p[-3] + 27 * q(-3)\n        Cc", "alpha3 = 9 * p[-3] + 26 * q(-3)\n        Cc")
    add("V12_qinf_L", 'need(N >= 0 and L >= 3, "%s: N, L" % where)', 'need(N >= 0 and L >= 6, "%s: N, L" % where)')
    add("V12_sign_C2t3", "d = C * C - 4 * t6", "d = C * C - 3 * t6")
    add("V12_hyp_p1", "(p0 == 1 and p1 < -2)", "(p0 == 1 and p1 < -3)")
    add("V12_hyp_p2", "p2 >= Fraction(-1, 9)", "p2 > Fraction(-1, 9)")
    add("V12_poinc_chi", "chi = -p[0] ** 3 - q(0)", "chi = -p[0] ** 3 + q(0)")
    add("V12_alpha1", "alpha1 = (p[-1] * a + q(-1)) * rinv(a ** 3)", "alpha1 = (p[-1] * a + q(-1)) * rinv(a ** 2)")
    add("V12_laurent", "acc -= Dh[j] * c[i - j]", "acc += Dh[j] * c[i - j]")
    add("V13_recurrence", "f.append(f[-1] + Pn * f[-2] + Qn * f[-3])", "f.append(f[-1] + Pn * f[-2] - Qn * f[-3])")
    add("V13_casoratian", "need(dv == Qn * W,", "need(dv == -Qn * W,")
    # ---- weakening mutants: killed by the targeted malicious inputs
    add("weak_dup_key", 'need(k not in out, "json: duplicate key %r" % k)', 'need(True, "x")',
        ["struct:dup_top_key"])
    add("weak_depth_obj", 'need(self.depth < 64, "json: too deep")\n        self.i += 1\n        out = {}',
        'need(True, "x")\n        self.i += 1\n        out = {}', ["struct:depth_bomb_obj"])
    add("weak_depth_arr", 'need(self.depth < 64, "json: too deep")\n        self.i += 1\n        out = []',
        'need(True, "x")\n        self.i += 1\n        out = []', ["struct:depth_bomb"])
    add("weak_canonical", 'need(text == canon(c) + "\\n",', 'need(True,', ["struct:indent2"])
    add("weak_symlink", 'need(not stat.S_ISLNK(st.st_mode), "file: symlink not allowed")',
        'need(True, "x")', ["file:symlink"])
    add("weak_regular", 'need(stat.S_ISREG(st.st_mode), "file: not a regular file")', 'need(True, "x")',
        ["file:directory"])
    add("weak_size", 'need(0 < st.st_size <= MAX_CERT_BYTES, "file: size out of range")', 'need(True, "x")',
        ["file:oversize_valid_prefix"])
    add("weak_bom", 'need(not text.startswith("\\ufeff"), "json: BOM")', 'need(True, "x")', ["struct:bom"])
    add("weak_trailing", 'need(p.i == len(text), "json: trailing data")', 'need(True, "x")',
        ["struct:trailing_object"])
    add("weak_int_only", 'need(re.fullmatch(_INT_RE, tok) is not None,', 'need(True,', ["struct:float_nmax"])
    add("weak_neg_zero", 'need(tok != "-0", "json: -0 not allowed")', 'need(True, "x")', ["struct:neg_zero"])
    add("weak_surrogate_hi", 'need(self.s.startswith("\\\\u", self.i), "json: lone high surrogate")',
        'need(True, "x")', ["struct:lone_high_surrogate"])
    add("weak_surrogate_lo", 'need(not (0xDC00 <= cp <= 0xDFFF), "json: lone low surrogate")', 'need(True, "x")',
        ["struct:lone_low_surrogate"])
    add("weak_control", 'need(ord(c) >= 0x20, "json: raw control char")', 'need(True, "x")',
        ["struct:raw_control_char"])
    add("weak_obj_keys", 'need(set(x.keys()) == set(keys),', 'need(set(keys) <= set(x.keys()),',
        ["struct:extra_key_top"])
    add("weak_jint_bool", 'need(type(x) is int, "%s: not an int" % where)',
        'need(isinstance(x, int), "%s: not an int" % where)', ["struct:bool_top"])
    add("weak_rat_lowest", 'need(_gcd(abs(fa), fb) == 1, "%s: not in lowest terms" % where)', 'need(True, "x")',
        ["struct:rat_not_lowest"])
    add("weak_rat_den1", 'need(fb > 1, "%s: denominator must be > 1" % where)', 'need(fb > 0, "x")',
        ["struct:rat_den_one_consistent"])
    add("weak_manifest", 'need(ids == MANIFEST["witnesses"], "V12: witness list != manifest")', 'need(True, "x")',
        ["struct:witness_swap"])
    add("weak_orbit_init", 'need(len(init) == 3 and any(v != 0 for v in init), "%s: init" % where)',
        'need(len(init) == 3, "x")', ["struct:orbit_init_zero_consistent"])
    add("weak_series_id", 'need(cid == "%s_N%d%d" % (reg, ent[0], ent[1]),', 'need(True,',
        ["leaf:str+_m:series_claims/0/id"])
    add("weak_qinf_P", 'need(nonneg_from(rf_add(rf_const(1), rf_sc(Prf, -1)), N), "%s: P <= 1 from N" % where)',
        'need(True, "x")', ["struct:qinf_P_above_1"])
    add("weak_pole", 'need(no_root_in_N(r[1]), "%s: %s has a pole in N" % (where, nm))', 'need(True, "x")',
        ["struct:P_removable_pole_at_0"])
    add("weak_Qzero", 'need(no_root_in_N(Qrf[0]), "%s: Q vanishes on N" % where)', 'need(True, "x")',
        ["struct:Q_zero_on_N_consistent"])
    add("weak_usage", 'need(len(argv) <= 2,', 'need(True,', ["args:extra_argument"])
    # ---- gutting a whole cert-reading check (all its need() become no-ops): killed by its cert mutants
    for fn, target in (("check_V00", "leaf:str+_m:statements/MAIN"), ("check_V08", "leaf:rat+1:series_claims/2/coeffs/0/1/0/0"),
                       ("check_V09", "leaf:rat+1:k_transform/Z/0/0/1/1/0/0"), ("check_V10", "leaf:rat+1:gaps/euler_gap/0/0"),
                       ("check_witness", "leaf:rat+1:witnesses/0/data/C"), ("check_V13", "leaf:int+1:orbits/0/sign_changes/0")):
        S.append(("vsrc:gut_" + fn, ("GUT", fn), None, (target,)))
    return S


def gut(src, fn):
    tree = ast.parse(src)
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == fn:
            lines = src.split("\n")
            for i in range(node.lineno - 1, node.end_lineno):
                lines[i] = lines[i].replace("need(", "_gutneed(")
            return "\n".join(lines).replace("\n\ndef main(argv):", "\n\ndef _gutneed(*a):\n    return None\n\n\ndef main(argv):")
    raise SystemExit("gut: function %s not found" % fn)


# =====================================================================  re-checker source mutants
def src_mutants_recheck(src):
    S = []
    tree = ast.parse(src)
    lines = src.split("\n")
    # (1) self-audit liveness: every banned construct must be caught
    anchor = "\ndef main("
    if anchor not in src:
        raise SystemExit("recheck: no 'def main(' anchor")
    for nm, code in (("float_literal", "_MUT = 0.5"), ("complex_literal", "_MUT = 1j"),
                     ("div_operator", "_MUT = 1 / 2"), ("augdiv", "def _mut():\n    x = 1\n    x /= 2\n    return x"),
                     ("assert_stmt", "def _mut():\n    assert True"), ("float_name", "_MUT = float"),
                     ("eval_name", "_MUT = eval"), ("exec_name", "_MUT = exec"), ("import_math", "import math"),
                     ("import_json", "import json"), ("compile_name", "_MUT = compile"),
                     ("dunder_import", "_MUT = __import__")):
        S.append(("rsrc:selfaudit_" + nm, anchor, "\n" + code + "\n" + anchor, ()))
    # (2) every rational-looking string literal and every int literal inside the claim/witness data
    #     tables (module-level assignments whose name is upper case) is perturbed by +1
    for node in tree.body:
        if not isinstance(node, ast.Assign) or not all(isinstance(t, ast.Name) for t in node.targets):
            continue
        name = node.targets[0].id
        if name != name.upper() or name.startswith("_") or name in ("ALLOWED_IMPORTS", "BANNED_NAMES", "BANNED"):
            continue
        for sub in ast.walk(node.value):
            if not isinstance(sub, ast.Constant) or sub.lineno != sub.end_lineno:
                continue
            v = sub.value
            if type(v) is str and RAT.fullmatch(v):
                new = repr(ratstr(Fraction(v) + 1))
            elif type(v) is int and not isinstance(v, bool):
                new = repr(v + 1)
            else:
                continue
            ln = lines[sub.lineno - 1]
            seg = ln.encode("utf-8")
            old = seg[sub.col_offset:sub.end_col_offset].decode("utf-8")
            mutated_line = (seg[:sub.col_offset] + new.encode("utf-8") + seg[sub.end_col_offset:]).decode("utf-8")
            tag = "rsrc:cfg:" if name.startswith("CONFIG_") else "rsrc:lit:"
            S.append((tag + "%s:L%d:C%d" % (name, sub.lineno, sub.col_offset),
                      ("LINE", sub.lineno, ln, mutated_line), old, ()))
    return S


def apply_src(src, m):
    _, find, repl, _ = m
    if isinstance(find, tuple) and find[0] == "GUT":
        return gut(src, find[1])
    if isinstance(find, tuple) and find[0] == "LINE":
        _, lineno, old_line, new_line = find
        lines = src.split("\n")
        if lines[lineno - 1] != old_line:
            raise SystemExit("line mutant stale: %s" % m[0])
        lines[lineno - 1] = new_line
        return "\n".join(lines)
    if src.count(find) != 1:
        raise SystemExit("source mutant %s: anchor found %d times" % (m[0], src.count(find)))
    return src.replace(find, repl)


# =====================================================================  main
def main():
    for p in (VERIFIER, RECHECK, CERT):
        if not os.path.isfile(p):
            print("MISSING %s" % os.path.basename(p))
            return 2
    tmp = tempfile.mkdtemp(prefix="conj33_mut_")
    try:
        return _main(tmp)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def _main(tmp):
    with open(CERT, "r", encoding="utf-8") as fh:
        text = fh.read()
    base = json.loads(text)
    with open(VERIFIER, "r", encoding="utf-8") as fh:
        vsrc = fh.read()
    with open(RECHECK, "r", encoding="utf-8") as fh:
        rsrc = fh.read()

    g_v = run(VERIFIER, [CERT])
    g_r = run(RECHECK, [])
    ok_gold = (g_v[0] == 0 and g_v[2] == "" and g_v[1].endswith("ACCEPT (14 checks)\n")
               and g_r[0] == 0 and g_r[2] == "")
    print("golden verifier: exit %d, stdout sha256 %s" % (g_v[0], hashlib.sha256(g_v[1].encode()).hexdigest()))
    print("golden recheck : exit %d, stdout sha256 %s" % (g_r[0], hashlib.sha256(g_r[1].encode()).hexdigest()))
    if not ok_gold:
        print("GOLDEN RUN FAILED")
        return 1

    # ---------------- certificate-input mutants
    cm = cert_leaf_mutants(base) + text_mutants(base, text)
    # consistent-but-wrong variants used by weakening mutants (each must still be rejected by the original)
    def with_obj(fn):
        m = json.loads(text)
        fn(m)
        return canon(m)
    cm.append(("struct:orbit_init_zero_consistent",
               with_obj(lambda m: m["orbits"][0].update({"init": ["0", "0", "0"], "sign_changes": [], "zeros": list(range(300))}))))
    # W12 with P = -1/3 + 100/(x+1): hypothesis holds (case II-2), Laurent data consistent, but P(4) > 1
    cm.append(("struct:qinf_P_above_1", with_obj(lambda m: m["witnesses"][13].update(
        {"P": {"num": ["299/3", "-1/3"], "den": ["1", "1"]}, "case": "II-2",
         "plaurent": {"top": 0, "coeffs": ["-1/3", "100", "-100", "100", "-100"]}}))))
    # W12 with P = (-x/3)/x: same Laurent data, but the denominator vanishes at x = 0
    cm.append(("struct:P_removable_pole_at_0", with_obj(lambda m: m["witnesses"][13].__setitem__(
        "P", {"num": ["0", "-1/3"], "den": ["0", "1"]}))))
    # W12 with Q = 1 - x^2 (Q(1) = 0), all other data made consistent (failure order 2)
    cm.append(("struct:Q_zero_on_N_consistent", with_obj(lambda m: m["witnesses"][13].update(
        {"Q": {"num": ["1", "0", "-1"], "den": ["1"]}, "order": 2,
         "qlaurent": {"top": 2, "coeffs": ["-1", "0", "1", "0", "0", "0", "0"]},
         "data": {"N": 3, "L": 5}}))))
    cm.append(("struct:rat_den_one_consistent", text.replace('"r0": "-1"', '"r0": "-1/1"', 1)))
    cm.append(("struct:depth_bomb_obj", text.replace('{\n "format"', '{\n "deep": ' + '{"a": ' * 70 + "1" + "}" * 70 + ',\n "format"', 1)))
    names = [n for n, _ in cm]
    if len(set(names)) != len(names):
        print("DUPLICATE MUTANT IDS")
        return 1
    jobs = {}
    for i, (name, t) in enumerate(cm):
        path = os.path.join(tmp, "c%05d.json" % i)
        with open(path, "w", encoding="utf-8", newline="") as fh:
            fh.write(t)
        jobs[name] = [path]
    # file-system mutants
    link = os.path.join(tmp, "symlink.json")
    os.symlink(CERT, link)
    jobs["file:symlink"] = [link]
    d = os.path.join(tmp, "adir.json")
    os.mkdir(d)
    jobs["file:directory"] = [d]
    fifo = os.path.join(tmp, "fifo.json")
    os.mkfifo(fifo)
    jobs["file:fifo"] = [fifo]
    big = os.path.join(tmp, "big.json")
    with open(big, "w", encoding="utf-8", newline="") as fh:
        fh.write(text + " " * (1 << 20))
    jobs["file:oversize_valid_prefix"] = [big]
    jobs["file:missing"] = [os.path.join(tmp, "does_not_exist.json")]
    bad8 = os.path.join(tmp, "bad_utf8.json")
    with open(bad8, "wb") as fh:
        fh.write(text.encode("utf-8").replace(b"hagihara-conj33-complete-v1", b"hagihara-conj33-complete-v1\xff", 1))
    jobs["file:invalid_utf8"] = [bad8]
    jobs["args:extra_argument"] = [CERT, CERT]

    def reject_job(item):
        name, args = item
        return name, run(VERIFIER, args)
    with ThreadPoolExecutor(max_workers=min(16, os.cpu_count() or 1)) as ex:
        cres = dict(ex.map(reject_job, sorted(jobs.items())))
    c_kill = {n: (r[0] == 1 and r[1].startswith("REJECT:") and r[1].count("\n") == 1 and r[2] == "")
              for n, r in cres.items()}
    c_crash = {n: crashed(r) for n, r in cres.items()}

    # ---------------- verifier source mutants
    vs = src_mutants_verifier(vsrc)
    vjobs = []
    for i, m in enumerate(vs):
        sp = os.path.join(tmp, "v%03d" % i)
        os.mkdir(sp)
        script = os.path.join(sp, "verify_conj33_complete.py")
        with open(script, "w", encoding="utf-8") as fh:
            fh.write(apply_src(vsrc, m))
        for inp in (m[3] or ()):
            if inp not in jobs:
                print("UNKNOWN TARGET INPUT %s for %s" % (inp, m[0]))
                return 1
        vjobs.append((m[0], script, [("golden", [CERT])] + [(inp, jobs[inp]) for inp in m[3]]))

    def vsrc_job(item):
        name, script, inputs = item
        crash = False
        for inp, args in inputs:
            ref = g_v if inp == "golden" else cres[inp]
            got = run(script, args)
            crash = crash or crashed(got)
            if (got[0], got[1]) != (ref[0], ref[1]):
                return name, True, crash
        return name, False, crash
    with ThreadPoolExecutor(max_workers=min(16, os.cpu_count() or 1)) as ex:
        v_res = {n: (k, c) for n, k, c in ex.map(vsrc_job, vjobs)}
    v_kill = {n: k for n, (k, c) in v_res.items()}
    v_crash = {n: c for n, (k, c) in v_res.items()}

    # ---------------- re-checker source mutants
    rs = src_mutants_recheck(rsrc)
    rjobs = []
    for i, m in enumerate(rs):
        sp = os.path.join(tmp, "r%04d" % i)
        os.mkdir(sp)
        script = os.path.join(sp, "independent_recheck.py")
        with open(script, "w", encoding="utf-8") as fh:
            fh.write(apply_src(rsrc, m))
        rjobs.append((m[0], script))

    def rsrc_job(item):
        name, script = item
        got = run(script, [])
        return name, (got[0], got[1]) != (g_r[0], g_r[1]), crashed(got)
    with ThreadPoolExecutor(max_workers=min(16, os.cpu_count() or 1)) as ex:
        r_res = {n: (k, c) for n, k, c in ex.map(rsrc_job, rjobs)}
    r_kill_all = {n: k for n, (k, c) in r_res.items()}
    r_crash = {n: c for n, (k, c) in r_res.items()}
    # CONFIG_* tables are series truncation orders, the Laurent expansion depth and the
    # hypothesis-grid points -- labeled "configuration (not claims)" in independent_recheck.py.
    # A +1 perturbation there is an equivalent mutant (deeper truncation preserves the checked
    # equalities; the hypothesis rule agrees with its definition at every grid point), so these
    # are audited separately: each must be behavior-IDENTICAL to golden, and they are excluded
    # from the kill-rate denominator.  The exclusion is by the a-priori CONFIG_* labeling, not
    # by observed survival.
    r_kill = {n: v for n, v in r_kill_all.items() if not n.startswith("rsrc:cfg:")}
    r_cfg = {n: v for n, v in r_kill_all.items() if n.startswith("rsrc:cfg:")}
    cfg_ok = all(not v for v in r_cfg.values())

    # ---------------- report
    total = killed = 0
    survivors = []
    for label, res in (("verifier certificate/file/argument mutants", c_kill),
                       ("verifier source mutants", v_kill),
                       ("independent_recheck source mutants (claim literals)", r_kill)):
        k = sum(1 for v in res.values() if v)
        print("%-44s %4d / %4d killed" % (label, k, len(res)))
        total += len(res)
        killed += k
        survivors += sorted(n for n, v in res.items() if not v)
    cfg_same = sum(1 for v in r_cfg.values() if not v)
    print("configuration equivalence audit (CONFIG_* truncation/depth/grid) %4d / %4d behavior-identical%s"
          % (cfg_same, len(r_cfg), "" if cfg_ok else "  CONFIG-MUTANT-CHANGED-BEHAVIOR"))
    n_crash = (sum(1 for v in c_crash.values() if v) + sum(1 for v in v_crash.values() if v)
               + sum(1 for v in r_crash.values() if v))
    print("crashes (exit not in {0,1} or nonempty stderr) across all mutant runs: %d" % n_crash)
    cats = {}
    for n in list(c_kill) + list(v_kill) + list(r_kill):
        key = ":".join(n.split(":")[:2])
        cats[key] = cats.get(key, 0) + 1
    for key in sorted(cats):
        print("  category %-34s %4d" % (key, cats[key]))
    ids_digest = hashlib.sha256("\n".join(sorted(list(c_kill) + list(v_kill) + list(r_kill_all))).encode()).hexdigest()
    print("mutant id list sha256 %s" % ids_digest)
    for n in survivors:
        print("SURVIVOR %s" % n)
    print("TOTAL %d kill-rate mutants, %d killed, %d survivors, kill rate %s" %
          (total, killed, total - killed, "100%" if killed == total else "%d/%d" % (killed, total)))
    return 0 if (killed == total and cfg_ok and n_crash == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
