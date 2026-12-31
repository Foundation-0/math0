#!/usr/bin/python3
# -*- coding: ascii -*-
"""Adversarial mutation suite for verify_conjectures_exact.py.

Every mutant certificate (or mutant verifier source, for the self-audit) must be
REJECTED by the verifier.  Outcomes: KILLED (Reject raised), SURVIVED (accepted),
CRASH (any other exception).  Required: 100% killed, 0 survived, 0 crashes.
Stdlib only; no float, no '/', no assert (self-audited with the verifier's audit).
"""
import json
import os
import sys
import tempfile

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_conjectures_exact as V  # noqa: E402

CERT = os.path.join(HERE, "cert", "hagihara_certificate.json")


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n"


def load():
    with open(CERT, "r", encoding="ascii") as fh:
        return json.loads(fh.read())


def deep(obj):
    return json.loads(json.dumps(obj))


POLY_KEYS = ["phi", "g", "p", "L", "M", "chi", "Pw", "resultant_cofactor"]


def poly_slots(c):
    """(label, getter) for every polynomial object in the certificate"""
    out = []
    for k in POLY_KEYS:
        out.append((k, (lambda kk: (lambda o: o[kk]))(k)))
    for i in range(4):
        out.append(("a%d" % i, (lambda ii: (lambda o: o["recurrence"][ii]))(i)))
    for i in range(len(c["telescoper_Q"])):
        out.append(("q%d" % i, (lambda ii: (lambda o: o["telescoper_Q"][ii]))(i)))
    return out


def mutants():
    base = load()
    text = canon(base)
    M = []  # (name, kind, payload) kind in {"text","src"}

    def addobj(name, fn):
        o = deep(base)
        fn(o)
        M.append((name, "text", canon(o)))

    # ---- raw text / JSON strictness
    M.append(("raw:trailing-space", "text", text[:-1] + " \n"))
    M.append(("raw:no-final-newline", "text", text[:-1]))
    M.append(("raw:space-after-colon", "text", text.replace('":', '": ', 1)))
    M.append(("raw:duplicate-key", "text", '{"sanity_N":36,' + text[1:]))
    M.append(("raw:float-literal", "text", text.replace('"sanity_N":36', '"sanity_N":36.0')))
    M.append(("raw:exp-literal", "text", text.replace('"sanity_N":36', '"sanity_N":3.6e1')))
    M.append(("raw:NaN", "text", text.replace('"sanity_N":36', '"sanity_N":NaN')))
    M.append(("raw:Infinity", "text", text.replace('"sanity_N":36', '"sanity_N":Infinity')))
    M.append(("raw:non-ascii", "text", text.replace('pringsheim', 'pr\u00efngsheim')))
    M.append(("raw:empty", "text", ""))
    M.append(("raw:truncated", "text", text[: len(text) // 2]))
    M.append(("raw:unsorted-keys", "text",
              json.dumps(dict(reversed(list(base.items()))), separators=(",", ":"),
                         ensure_ascii=True) + "\n"))
    M.append(("raw:swap-L-M", "text",
              text.replace('"L":', '"ZZ":', 1).replace('"M":', '"L":', 1).replace('"ZZ":', '"M":', 1)))
    M.append(("raw:list-top", "text", "[" + text[:-1] + "]\n"))

    # ---- structure
    for k in sorted(base.keys()):
        addobj("drop-key:%s" % k, (lambda kk: (lambda o: o.pop(kk)))(k))
    addobj("extra-key", lambda o: o.__setitem__("zz_extra", "1"))
    addobj("schema", lambda o: o.__setitem__("schema", "hagihara-ex37-pringsheim-v2"))
    addobj("sanity_N:11", lambda o: o.__setitem__("sanity_N", 11))
    addobj("sanity_N:61", lambda o: o.__setitem__("sanity_N", 61))
    addobj("sanity_N:str", lambda o: o.__setitem__("sanity_N", "36"))
    addobj("sanity_N:bool", lambda o: o.__setitem__("sanity_N", True))
    addobj("recurrence:3-terms", lambda o: o["recurrence"].pop())
    addobj("recurrence:swap01", lambda o: o["recurrence"].insert(0, o["recurrence"].pop(1)))
    addobj("telescoper:drop-last", lambda o: o["telescoper_Q"].pop())
    addobj("telescoper:empty", lambda o: o.__setitem__("telescoper_Q", []))
    addobj("telescoper:shift", lambda o: o["telescoper_Q"].insert(0, o["telescoper_Q"].pop()))

    def scale_all(o, c):
        for P in o["recurrence"] + o["telescoper_Q"]:
            for tm in P["terms"]:
                tm[1] = str(int(tm[1]) * c)
    addobj("recurrence:scale-by-2", lambda o: scale_all(o, 2))
    addobj("recurrence:scale-by-minus1", lambda o: scale_all(o, -1))
    addobj("recurrence:scale-by-3", lambda o: scale_all(o, 3))
    # ---- polynomial coefficient / exponent mutations
    for label, get in poly_slots(base):
        def m_coef_first(o, get=get):
            tm = get(o)["terms"][0]
            tm[1] = str(int(tm[1]) + 1) if int(tm[1]) != -1 else "-2"
        def m_coef_last(o, get=get):
            tm = get(o)["terms"][-1]
            tm[1] = str(int(tm[1]) - 1) if int(tm[1]) != 1 else "2"
        def m_sign_mid(o, get=get):
            ts = get(o)["terms"]
            tm = ts[len(ts) // 2]
            tm[1] = str(-int(tm[1]))
        def m_drop_term(o, get=get):
            ts = get(o)["terms"]
            ts.pop(len(ts) // 2)
            if not ts:
                ts.append([[0] * len(get(o)["vars"]), "7"])
        def m_add_term(o, get=get):
            ts = get(o)["terms"]
            nv = len(get(o)["vars"])
            ex = [0] * nv
            ex[0] = 9
            ts.append([ex, "1"])
            ts.sort()
        def m_exp_bump(o, get=get):
            ts = get(o)["terms"]
            ex = list(ts[-1][0])
            ex[-1] += 1
            ts[-1] = [ex, ts[-1][1]]
            ts.sort()
        def m_unsorted(o, get=get):
            ts = get(o)["terms"]
            if len(ts) >= 2:
                ts[0], ts[1] = ts[1], ts[0]
            else:
                ts.append([[0] * len(get(o)["vars"]), "0"])
        def m_zero_coef(o, get=get):
            get(o)["terms"][0][1] = "0"
        def m_int_coef(o, get=get):
            get(o)["terms"][0][1] = int(get(o)["terms"][0][1])
        def m_lead_zero(o, get=get):
            c = get(o)["terms"][0][1]
            get(o)["terms"][0][1] = ("-0" + c[1:]) if c.startswith("-") else ("0" + c)
        def m_vars(o, get=get):
            vs = get(o)["vars"]
            vs[0] = "x"
        def m_neg_exp(o, get=get):
            get(o)["terms"][0][0][0] = -1
        for nm, fn in [("coef+1", m_coef_first), ("coef-1", m_coef_last), ("sign", m_sign_mid),
                       ("drop-term", m_drop_term), ("add-term", m_add_term),
                       ("exp-bump", m_exp_bump), ("unsorted", m_unsorted),
                       ("zero-coef", m_zero_coef), ("int-coef", m_int_coef),
                       ("leading-zero", m_lead_zero), ("vars", m_vars), ("neg-exp", m_neg_exp)]:
            addobj("poly:%s:%s" % (label, nm), fn)

    # ---- alpha bracket, beta, quoted alpha
    lo, hi = base["alpha_bracket"]
    addobj("alpha:swap", lambda o: o.__setitem__("alpha_bracket", [hi, lo]))
    addobj("alpha:equal", lambda o: o.__setitem__("alpha_bracket", [lo, lo]))
    addobj("alpha:wide", lambda o: o.__setitem__("alpha_bracket", ["-1/1", "0/1"]))
    addobj("alpha:wrong-side", lambda o: o.__setitem__("alpha_bracket", ["-3/20", "-1/10"]))
    addobj("alpha:below", lambda o: o.__setitem__("alpha_bracket", ["-1/5", "-4/25"]))
    addobj("alpha:unreduced", lambda o: o.__setitem__("alpha_bracket", ["-2/4", hi]))
    addobj("alpha:decimal", lambda o: o.__setitem__("alpha_bracket", ["-0.1507", hi]))
    addobj("alpha:three", lambda o: o.__setitem__("alpha_bracket", [lo, hi, hi]))
    addobj("alpha:int", lambda o: o.__setitem__("alpha_bracket", [-1, hi]))
    addobj("alpha:zero-den", lambda o: o.__setitem__("alpha_bracket", ["-1/0", hi]))
    addobj("alpha:plus", lambda o: o.__setitem__("alpha_bracket", ["+" + lo, hi]))
    addobj("alpha:space", lambda o: o.__setitem__("alpha_bracket", [lo + " ", hi]))
    addobj("beta:changed", lambda o: o.__setitem__("beta_issue", "-200065405508/1099511627776"))
    addobj("beta:above-alpha", lambda o: o.__setitem__("beta_issue", "-3/20"))
    addobj("hag-alpha:changed", lambda o: o.__setitem__("hagihara_alpha_decimal_6", "-3/20"))
    addobj("hag-alpha:unreduced", lambda o: o.__setitem__("hagihara_alpha_decimal_6",
                                                          "-150645/1000000"))

    # ---- witnesses
    nw = len(base["witnesses"])
    for i in range(nw):
        def w_nplus(o, i=i):
            o["witnesses"][i]["n_first_negative"] += 1
        def w_nminus(o, i=i):
            o["witnesses"][i]["n_first_negative"] -= 1
        def w_val(o, i=i):
            a, b = o["witnesses"][i]["f_value"].split("/")
            q = V.Fraction(int(a), int(b)) + V.Fraction(1, int(b))
            o["witnesses"][i]["f_value"] = "%d/%d" % (q.numerator, q.denominator)
        def w_sign(o, i=i):
            o["witnesses"][i]["f_value"] = o["witnesses"][i]["f_value"].lstrip("-")
        def w_t(o, i=i):
            a, b = o["witnesses"][i]["t"].split("/")
            q = V.Fraction(int(a) - 1, int(b))
            o["witnesses"][i]["t"] = "%d/%d" % (q.numerator, q.denominator)
        def w_nstr(o, i=i):
            o["witnesses"][i]["n_first_negative"] = str(o["witnesses"][i]["n_first_negative"])
        def w_extra(o, i=i):
            o["witnesses"][i]["note"] = "x"
        for nm, fn in [("n+1", w_nplus), ("n-1", w_nminus), ("value", w_val),
                       ("sign", w_sign), ("t", w_t), ("n-str", w_nstr), ("extra", w_extra)]:
            addobj("witness%d:%s" % (i, nm), fn)
    addobj("witness:dup", lambda o: o["witnesses"].append(deep(o["witnesses"][0])))
    addobj("witness:empty", lambda o: o.__setitem__("witnesses", []))
    addobj("witness:t-above-alpha", lambda o: o["witnesses"].append(
        {"t": "-3/20", "n_first_negative": 10, "f_value": "1/1"}))
    addobj("witness:t=-1", lambda o: o["witnesses"].append(
        {"t": "-1/1", "n_first_negative": 10, "f_value": "1/1"}))
    addobj("witness:not-first", lambda o: o["witnesses"].__setitem__(0,
        {"t": "-1/2", "n_first_negative": 9,
         "f_value": "%d/%d" % (V.f_value_def(9, V.Fraction(-1, 2)).numerator,
                               V.f_value_def(9, V.Fraction(-1, 2)).denominator)}))
    addobj("witness:n-too-small", lambda o: o["witnesses"].append(
        {"t": "-1/3", "n_first_negative": 2, "f_value": "1/1"}))

    # ---- verifier-source mutations (self-audit must refuse)
    with open(os.path.join(HERE, "verify_conjectures_exact.py"), "r", encoding="ascii") as fh:
        src = fh.read()
    anchor = "class Reject(Exception):"
    for nm, inj in [("float-literal", "_X = 0.5\n"), ("true-div", "_X = 1 // 1 + (3 / 2)\n"),
                    ("aug-div", "_X = 4\n_X /= 2\n"), ("assert", "assert True\n"),
                    ("float-call", "_X = float(1)\n"), ("import-math", "import math\n"),
                    ("from-math", "from math import comb\n"), ("import-subprocess", "import subprocess\n"),
                    ("complex-literal", "_X = 1j\n"), ("eval", "_X = eval('1')\n")]:
        M.append(("src:" + nm, "src", src.replace(anchor, inj + anchor, 1)))
    return M


def main():
    V.self_audit(os.path.abspath(__file__), extra=("verify_conjectures_exact", "tempfile"))
    TMPDIR = tempfile.mkdtemp(dir=HERE)
    killed = survived = crashed = 0
    lines = []
    try:
        cases = mutants()
        if len(cases) != 346 or len({item[0] for item in cases}) != 346:
            raise RuntimeError("release mutation census changed")
        for i, (name, kind, payload) in enumerate(cases):
            path = os.path.join(TMPDIR, "m%04d.%s" % (i, "json" if kind == "text" else "py"))
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(payload)
            try:
                if kind == "text":
                    V.run(path)
                else:
                    V.self_audit(path)
                outcome = "SURVIVED"
                survived += 1
            except V.Reject as e:
                outcome = "KILLED"
                killed += 1
                reason = str(e)
                if name == "witness:not-first" and "term 8 not positive" not in reason:
                    raise RuntimeError("first-negative check not exercised")
            except Exception as e:  # noqa: BLE001
                outcome = "CRASH"
                crashed += 1
                reason = "%s: %s" % (type(e).__name__, e)
            if outcome == "SURVIVED":
                reason = "accepted"
            lines.append("%-8s %-36s %s" % (outcome, name, reason[:90]))
            os.remove(path)
    finally:
        for fn in os.listdir(TMPDIR):
            os.remove(os.path.join(TMPDIR, fn))
        os.rmdir(TMPDIR)
    # unmutated certificate must be accepted
    V.run(CERT)
    for ln in lines:
        sys.stdout.write(ln + "\n")
    total = killed + survived + crashed
    sys.stdout.write("SUMMARY mutants=%d killed=%d survived=%d crashed=%d baseline=ACCEPT\n"
                     % (total, killed, survived, crashed))
    return 0 if (survived == 0 and crashed == 0 and killed == total) else 1


if __name__ == "__main__":
    sys.exit(main())
