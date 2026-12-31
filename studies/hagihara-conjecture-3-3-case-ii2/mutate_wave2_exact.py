#!/usr/bin/env python3
"""mutate_wave2_exact.py -- adversarial mutation harness for verify_wave2_exact.py.

Every mutant must be REJECTED by the verifier (kill).  Categories:
  parser    : raw-text JSON strictness (duplicates, floats, NaN, -0, bools, surrogates, ...)
  struct    : schema / key-set / protocol-constant tampering
  poly      : every certificate polynomial, term-level and structural mutations
  example   : rational-function data, closed forms, flags, positivity certificates
  orbit     : exact orbit claims (sign changes, counts, indices, runs)
  source    : verifier self-audit (injected float, '/', assert, banned imports/names)
No float, no '/' operator, no assert.  Deterministic output.
"""
import ast
import copy
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load_verifier():
    spec = importlib.util.spec_from_file_location("verify_wave2_exact",
                                                  os.path.join(HERE, "verify_wave2_exact.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def dump(o):
    return json.dumps(o, indent=1, sort_keys=True, ensure_ascii=True) + "\n"


def self_audit_harness():
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            return "float literal in harness"
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            return "'/' in harness"
        if isinstance(node, ast.Assert):
            return "assert in harness"
    return None


def _canon(q):
    return str(q.numerator) if q.denominator == 1 else "%d/%d" % (q.numerator, q.denominator)


def rat_bump(s):
    """a different valid canonical rational, never 0 and never the negation of s"""
    from fractions import Fraction
    if "/" in s:
        a, b = s.split("/")
        q = Fraction(int(a), int(b))
    else:
        q = Fraction(int(s))
    for d in (1, 2, 3):
        r = q + d
        if r != 0 and r != -q:
            return _canon(r)
    return _canon(q + 5)


def rat_neg(s):
    return s[1:] if s.startswith("-") else "-" + s


POLY_PATHS = [
    ("operator", "A"), ("operator", "B"), ("operator", "a_plus_b"),
    ("lemmaB", "kappa"), ("lemmaB", "p"),
    ("tail", "cD"), ("tail", "cV"), ("tail", "wb"), ("tail", "wa"),
    ("sums", "w"), ("sums", "F"), ("sums", "doubling_gap"),
    ("rate", "gap_poly"),
    ("II2", "remainder_num"), ("II2", "remainder_den"),
    ("II3", "remainder_x4"), ("II3", "c_prime"),
]


def gen_poly(base):
    out = []
    for p1, p2 in POLY_PATHS:
        poly = base[p1][p2]
        nt = len(poly["terms"])
        tag = "%s.%s" % (p1, p2)
        for i in range(nt):
            m = copy.deepcopy(base)
            m[p1][p2]["terms"][i][1] = rat_bump(poly["terms"][i][1])
            out.append(("poly", tag + "[%d]+1" % i, dump(m)))
            m = copy.deepcopy(base)
            m[p1][p2]["terms"][i][1] = rat_neg(poly["terms"][i][1])
            out.append(("poly", tag + "[%d]neg" % i, dump(m)))
            m = copy.deepcopy(base)
            del m[p1][p2]["terms"][i]
            out.append(("poly", tag + "[%d]drop" % i, dump(m)))
            m = copy.deepcopy(base)
            m[p1][p2]["terms"][i][0][0] += 1
            m[p1][p2]["terms"].sort(key=lambda t: t[0], reverse=True)
            out.append(("poly", tag + "[%d]exp+1" % i, dump(m)))
        nv = len(poly["vars"])
        m = copy.deepcopy(base)
        m[p1][p2]["terms"].insert(0, [[9] * nv, "1"])
        out.append(("poly", tag + "+term", dump(m)))
        m = copy.deepcopy(base)
        m[p1][p2]["terms"].append([[0] * nv, "0"]) if [0] * nv not in [t[0] for t in poly["terms"]] \
            else m[p1][p2]["terms"].insert(0, [[8] * nv, "0"])
        out.append(("poly", tag + "zero-coeff", dump(m)))
        m = copy.deepcopy(base)
        m[p1][p2]["terms"].append(copy.deepcopy(poly["terms"][0]))
        out.append(("poly", tag + "dup-term", dump(m)))
        m = copy.deepcopy(base)
        m[p1][p2]["vars"][0] = m[p1][p2]["vars"][0] + "_"
        out.append(("poly", tag + "var-rename", dump(m)))
        m = copy.deepcopy(base)
        m[p1][p2]["vars"].append("z")
        for t in m[p1][p2]["terms"]:
            t[0].append(0)
        out.append(("poly", tag + "extra-var", dump(m)))
        if nt >= 2:
            m = copy.deepcopy(base)
            m[p1][p2]["terms"].reverse()
            out.append(("poly", tag + "order", dump(m)))
        m = copy.deepcopy(base)
        m[p1][p2]["terms"][0][0][0] = -1
        out.append(("poly", tag + "neg-exp", dump(m)))
        m = copy.deepcopy(base)
        m[p1][p2]["terms"] = []
        out.append(("poly", tag + "empty", dump(m)))
    return out


def gen_examples(base):
    out = []
    for ei, ex in enumerate(base["examples"]):
        nm = ex["name"]
        for fld in ("P", "Q", "b_closed", "a_closed") + (("A_closed",) if "A_closed" in ex else ()):
            for part in ("num", "den"):
                for j in range(len(ex[fld][part])):
                    m = copy.deepcopy(base)
                    m["examples"][ei][fld][part][j] = rat_bump(ex[fld][part][j])
                    out.append(("example", "%s.%s.%s[%d]+1" % (nm, fld, part, j), dump(m)))
                m = copy.deepcopy(base)
                m["examples"][ei][fld][part].append("1")
                out.append(("example", "%s.%s.%s+deg" % (nm, fld, part), dump(m)))
            m = copy.deepcopy(base)
            m["examples"][ei][fld]["num"], m["examples"][ei][fld]["den"] = \
                ex[fld]["den"], ex[fld]["num"]
            out.append(("example", "%s.%s.swap" % (nm, fld), dump(m)))
        for fld in [k for k in ex if k.endswith("limit")] + ["p1"]:
            m = copy.deepcopy(base)
            m["examples"][ei][fld] = rat_bump(ex[fld])
            out.append(("example", "%s.%s" % (nm, fld), dump(m)))
        m = copy.deepcopy(base)
        m["examples"][ei]["hagihara_II2_holds"] = not ex["hagihara_II2_holds"]
        out.append(("example", nm + ".flag", dump(m)))
        m = copy.deepcopy(base)
        m["examples"][ei]["role"] = ex["role"] + "x"
        out.append(("example", nm + ".role", dump(m)))
        m = copy.deepcopy(base)
        m["examples"][ei]["n_start"] = 2
        out.append(("example", nm + ".n_start", dump(m)))
        m = copy.deepcopy(base)
        m["examples"][ei]["name"] = "E9"
        out.append(("example", nm + ".name", dump(m)))
        m = copy.deepcopy(base)
        m["examples"][ei]["extra"] = 1
        out.append(("example", nm + ".extrakey", dump(m)))
    e1 = base["examples"][0]
    for fld, vals in (("Lambda", ["1/2", "2", "-1", "0"]), ("K", ["1/2", "2", "-1", "0"])):
        for v in vals:
            m = copy.deepcopy(base)
            m["examples"][0][fld] = v
            out.append(("example", "E1.%s=%s" % (fld, v), dump(m)))
    for key in ("cert_Lambda_a_minus_b", "cert_a_minus_K_over_n2"):
        for j in range(len(e1[key])):
            m = copy.deepcopy(base)
            m["examples"][0][key][j] = rat_bump(e1[key][j])
            out.append(("example", "E1.%s[%d]+1" % (key, j), dump(m)))
            m = copy.deepcopy(base)
            m["examples"][0][key][j] = rat_neg(e1[key][j]) if e1[key][j] != "0" else "-1"
            out.append(("example", "E1.%s[%d]neg" % (key, j), dump(m)))
        m = copy.deepcopy(base)
        m["examples"][0][key].append("1")
        out.append(("example", "E1.%s+deg" % key, dump(m)))
    m = copy.deepcopy(base)
    m["examples"].reverse()
    out.append(("example", "order", dump(m)))
    m = copy.deepcopy(base)
    del m["examples"][2]
    out.append(("example", "drop-E3", dump(m)))
    # make E1's Q satisfy Hagihara while keeping its claims: must be rejected
    m = copy.deepcopy(base)
    m["examples"][0]["Q"] = copy.deepcopy(base["examples"][1]["Q"])
    out.append(("example", "E1.Q:=E2.Q", dump(m)))
    # make Q vanish at n = 27 : (2x-54)/(54x+27)
    m = copy.deepcopy(base)
    m["examples"][0]["Q"]["num"] = ["-54", "2"]
    out.append(("example", "E1.Q-zero-on-N", dump(m)))
    m = copy.deepcopy(base)
    m["examples"][0]["P"]["den"] = ["-3", "3"]
    out.append(("example", "E1.P-pole-on-N", dump(m)))
    return out


def gen_orbit(base):
    out = []
    O = base["orbit"]
    for ri, r in enumerate(O["runs"]):
        tag = "run%d" % ri
        sc = r["sign_change_indices"]
        for j in (0, len(sc) >> 1, len(sc) - 1):
            m = copy.deepcopy(base)
            m["orbit"]["runs"][ri]["sign_change_indices"][j] += 1
            out.append(("orbit", "%s.sc[%d]+1" % (tag, j), dump(m)))
            m = copy.deepcopy(base)
            del m["orbit"]["runs"][ri]["sign_change_indices"][j]
            out.append(("orbit", "%s.sc[%d]drop" % (tag, j), dump(m)))
        m = copy.deepcopy(base)
        m["orbit"]["runs"][ri]["sign_change_indices"].append(299)
        out.append(("orbit", tag + ".sc+299", dump(m)))
        m = copy.deepcopy(base)
        m["orbit"]["runs"][ri]["num_negative"] += 1
        out.append(("orbit", tag + ".numneg+1", dump(m)))
        for fld in ("first_V_negative_while_positive", "first_negative_after"):
            m = copy.deepcopy(base)
            v = r[fld]
            m["orbit"]["runs"][ri][fld] = 7 if v is None else (None if ri % 2 else v + 1)
            out.append(("orbit", "%s.%s" % (tag, fld), dump(m)))
        m = copy.deepcopy(base)
        m["orbit"]["runs"][ri]["init"][2] += 1
        out.append(("orbit", tag + ".init", dump(m)))
    m = copy.deepcopy(base)
    m["orbit"]["nmax"] = 299
    out.append(("orbit", "nmax-1", dump(m)))
    m = copy.deepcopy(base)
    m["orbit"]["example"] = "E2"
    out.append(("orbit", "example", dump(m)))
    m = copy.deepcopy(base)
    m["orbit"]["runs"] = m["orbit"]["runs"][:3]
    out.append(("orbit", "few-runs", dump(m)))
    m = copy.deepcopy(base)
    m["orbit"]["runs"] = [r for r in m["orbit"]["runs"] if r["init"] != [0, 1, 0]]
    out.append(("orbit", "drop-unit", dump(m)))
    m = copy.deepcopy(base)
    m["orbit"]["runs"].append(copy.deepcopy(m["orbit"]["runs"][0]))
    out.append(("orbit", "dup-run", dump(m)))
    return out


def gen_struct(base):
    out = []
    for k in sorted(base):
        m = copy.deepcopy(base)
        del m[k]
        out.append(("struct", "drop-top-" + k, dump(m)))
    m = copy.deepcopy(base)
    m["extra"] = 0
    out.append(("struct", "extra-top", dump(m)))
    for k, v in (("schema", "candidate-wave2-cert-v2"), ("target", "something else")):
        m = copy.deepcopy(base)
        m[k] = v
        out.append(("struct", "str-" + k, dump(m)))
    for sec, fld, vals in (("lemmaB", "seed", [20261231]), ("lemmaB", "symbolic_depth", [5]),
                           ("lemmaB", "random_trials", [7]), ("lemmaB", "random_depth", [59]),
                           ("tail", "seed", [4243]), ("tail", "random_trials", [7]),
                           ("tail", "depth", [49]), ("sums", "check_upto", [299]),
                           ("sums", "renewal_series_depth", [39]), ("operator", "g_scale", [2, 4])):
        for v in vals:
            m = copy.deepcopy(base)
            m[sec][fld] = v
            out.append(("struct", "%s.%s=%d" % (sec, fld, v), dump(m)))
    for sec in ("operator", "lemmaB", "tail", "sums", "rate", "II2", "II3", "orbit"):
        m = copy.deepcopy(base)
        m[sec]["junk"] = 1
        out.append(("struct", sec + ".extrakey", dump(m)))
    return out


def gen_parser(text):
    out = []
    first = text.index("{") + 1

    def add(name, t):
        out.append(("parser", name, t))
    add("dup-key-top", text[:first] + '\n "schema": "x",' + text[first:])
    add("float-gscale", text.replace('"g_scale": 3', '"g_scale": 3.0', 1))
    add("exp-gscale", text.replace('"g_scale": 3', '"g_scale": 3e0', 1))
    add("NaN", text.replace('"g_scale": 3', '"g_scale": NaN', 1))
    add("Infinity", text.replace('"g_scale": 3', '"g_scale": Infinity', 1))
    add("-Infinity", text.replace('"g_scale": 3', '"g_scale": -Infinity', 1))
    add("minus-zero-int", text.replace('"n_start": 1', '"n_start": -0', 1))
    add("bool-as-int", text.replace('"n_start": 1', '"n_start": true', 1))
    add("bool-gscale", text.replace('"g_scale": 3', '"g_scale": true', 1))
    add("leading-zero", text.replace('"nmax": 300', '"nmax": 0300', 1))
    add("plus-sign", text.replace('"nmax": 300', '"nmax": +300', 1))
    add("lone-high-surrogate", text.replace('"theorem_applies"', '"\\ud83d"', 1))
    add("lone-low-surrogate", text.replace('"theorem_applies"', '"\\ude00"', 1))
    add("bad-escape", text.replace('"theorem_applies"', '"theorem\\qapplies"', 1))
    add("raw-tab-in-string", text.replace('"theorem_applies"', '"theorem\tapplies"', 1))
    add("trailing-garbage", text + "x")
    add("trailing-object", text + "{}")
    add("single-quotes", text.replace('"g_scale"', "'g_scale'", 1))
    add("comment", text[:first] + " // c\n" + text[first:])
    add("trailing-comma", text.replace('"g_scale": 3', '"g_scale": 3,', 1))
    add("bom", "\ufeff" + text)
    add("rat-newline", text.replace('"Lambda": "1"', '"Lambda": "1\\n"', 1))
    add("rat-not-lowest", text.replace('"Lambda": "1"', '"Lambda": "2/2"', 1))
    add("rat-den-one", text.replace('"Lambda": "1"', '"Lambda": "1/1"', 1))
    add("rat-plus", text.replace('"Lambda": "1"', '"Lambda": "+1"', 1))
    add("rat-space", text.replace('"Lambda": "1"', '"Lambda": " 1"', 1))
    add("rat-minus-zero", text.replace('"x_times_Q_minus_RP_limit": "0"', '"x_times_Q_minus_RP_limit": "-0"', 1))
    add("rat-zero-over", text.replace('"x_times_Q_minus_RP_limit": "0"', '"x_times_Q_minus_RP_limit": "0/5"', 1))
    add("rat-as-int", text.replace('"Lambda": "1"', '"Lambda": 1', 1))
    add("rat-decimal", text.replace('"Lambda": "1"', '"Lambda": "1.0"', 1))
    add("rat-leading-zero", text.replace('"Lambda": "1"', '"Lambda": "01"', 1))
    add("rat-neg-den", text.replace('"x_times_Q_minus_RP_limit": "-2/3"', '"x_times_Q_minus_RP_limit": "2/-3"', 1))
    add("unterminated", text[: len(text) >> 1])
    add("empty", "")
    add("null-top", "null")
    return out


SRC_INJECT = [
    ("float-literal", "_X_ = 1.5\n"),
    ("div-op", "_X_ = 3 / 2\n"),
    ("div-assign", "_X_ = 3\n_X_ /= 2\n"),
    ("assert", "assert True\n"),
    ("float-call", "_X_ = float('1')\n"),
    ("import-math", "import math\n"),
    ("from-math", "from math import sqrt\n"),
    ("import-subprocess", "import subprocess\n"),
    ("complex-literal", "_X_ = 1j\n"),
    ("eval", "_X_ = eval('1')\n"),
    ("exec", "exec('_Y_ = 1')\n"),
    ("dunder-import", "_X_ = __import__('math')\n"),
    ("import-json", "import json\n"),
]


def main():
    bad = self_audit_harness()
    if bad:
        print("HARNESS SELF-AUDIT FAILED:", bad)
        return 2
    V = load_verifier()
    path = os.path.join(HERE, "cert", "wave2_certificate.json")
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    base = json.loads(text)
    try:
        V.verify_text(text)
    except Exception as ex:
        print("BASELINE FAILED:", type(ex).__name__, ex)
        return 2
    print("baseline ACCEPT")
    muts = gen_parser(text) + gen_struct(base) + gen_poly(base) + gen_examples(base) + gen_orbit(base)
    seen = {text}
    cats = {}
    survivors = []
    crashed = []
    total = 0
    for cat, name, mt in muts:
        if mt in seen:
            print("DUPLICATE/NO-OP MUTANT", cat, name)
            return 2
        seen.add(mt)
        total += 1
        st = cats.setdefault(cat, [0, 0])
        st[0] += 1
        try:
            V.verify_text(mt)
            survivors.append("%s:%s" % (cat, name))
        except V.Reject:
            st[1] += 1
        except Exception as ex:
            crashed.append("%s:%s:%s" % (cat, name, type(ex).__name__))
    with open(os.path.join(HERE, "verify_wave2_exact.py"), "r", encoding="utf-8") as fh:
        vsrc = fh.read()
    try:
        V.self_audit(vsrc)
    except V.Reject as ex:
        print("BASELINE SOURCE AUDIT FAILED:", ex)
        return 2
    st = cats.setdefault("source", [0, 0])
    anchor = "\ndef main(argv):"
    for name, inj in SRC_INJECT:
        msrc = vsrc.replace(anchor, "\n" + inj + anchor, 1)
        if msrc == vsrc:
            print("SOURCE ANCHOR MISSING")
            return 2
        total += 1
        st[0] += 1
        try:
            V.self_audit(msrc)
            survivors.append("source:" + name)
        except V.Reject:
            st[1] += 1
        except Exception as ex:
            crashed.append("source:%s:%s" % (name, type(ex).__name__))
    killed = sum(v[1] for v in cats.values())
    for cat in ("parser", "struct", "poly", "example", "orbit", "source"):
        print("category %-8s mutants=%4d killed=%4d" % (cat, cats[cat][0], cats[cat][1]))
    for s in survivors:
        print("SURVIVOR", s)
    for s in crashed:
        print("CRASHED", s)
    print("SUMMARY mutants=%d killed=%d survived=%d crashed=%d baseline=ACCEPT"
          % (total, killed, len(survivors), len(crashed)))
    return 0 if (not survivors and not crashed and killed == total) else 1


if __name__ == "__main__":
    sys.exit(main())
