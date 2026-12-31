"""Boundary / adversarial-input audit of the checker verify_quantum_codes.py.

Loads the checker by path (read-only, -B so no bytecode is written) and feeds it
adversarial certificates and out-of-range parameters.  Each test records whether the
input was rejected and HOW: by the checker's own Invalid exception (controlled), by
some other exception (uncontrolled crash, still a rejection), or accepted.

Usage: python3 -I -B check_boundaries.py [CHECKER_DIR]
"""
import json
import runpy
import sys
from fractions import Fraction as F
from pathlib import Path

DIR = sys.argv[1] if len(sys.argv) > 1 else str(Path(__file__).resolve().parent)
V = runpy.run_path(DIR + "/verify_quantum_codes.py")
Invalid = V["Invalid"]
verify = V["verify"]
def read(name):
    with open(DIR + "/certificates/" + name + ".json", "rb") as fh:
        return fh.read()


results = []


def attempt(label, fn, expect="reject"):
    try:
        fn()
        outcome = "ACCEPTED"
    except Invalid as exc:
        outcome = "rejected(Invalid: %s)" % exc
    except RecursionError:
        outcome = "rejected(UNCONTROLLED RecursionError)"
    except Exception as exc:  # noqa: BLE001 - classification is the point
        outcome = "rejected(UNCONTROLLED %s: %s)" % (type(exc).__name__, str(exc)[:60])
    good = (outcome == "ACCEPTED") == (expect == "accept")
    controlled = outcome.startswith("rejected(Invalid") or outcome == "ACCEPTED"
    results.append((label, expect, outcome, good, controlled))


def doc(name):
    return json.loads(read(name))


def enc(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":")).encode()


# --- baseline
for name in V["TARGETS"]:
    attempt("baseline " + name, lambda name=name: verify(name, read(name)), "accept")

raw9 = read("detect09")
d9 = doc("detect09")

# --- malformed transport
attempt("invalid UTF-8 byte", lambda: verify("detect09", b"\xff" + raw9))
attempt("UTF-8 BOM prefix", lambda: verify("detect09", b"\xef\xbb\xbf" + raw9))
attempt("trailing garbage", lambda: verify("detect09", raw9 + b"x"))
attempt("empty input", lambda: verify("detect09", b""))
attempt("top-level array", lambda: verify("detect09", b"[]"))
attempt("top-level number", lambda: verify("detect09", b"1"))
attempt("deep nesting 100000", lambda: verify("detect09", b"[" * 100000 + b"]" * 100000))
attempt("oversize 262145 bytes", lambda: verify("detect09", raw9 + b" " * (262145 - len(raw9))))
attempt("non-bytes input (str)", lambda: verify("detect09", raw9.decode()))
attempt("unknown target name", lambda: verify("detect27", raw9))

# --- numbers
big = "9" * 5000
attempt("5000-digit integer in U", lambda: verify("detect09", raw9.replace(b'"U":[108,1]', b'"U":[' + big.encode() + b',1]')))
attempt("4000-digit numerator in dual budget", lambda: verify(
    "detect09", raw9.replace(b'"budget":[93750,36347]', b'"budget":[' + b"1" * 4000 + b',36347]')))
attempt("float token", lambda: verify("detect09", raw9.replace(b'"U":[108,1]', b'"U":[108.0,1]')))
attempt("exponent token", lambda: verify("detect09", raw9.replace(b'"U":[108,1]', b'"U":[1.08e2,1]')))
attempt("NaN token", lambda: verify("detect09", raw9.replace(b'"U":[108,1]', b'"U":[NaN,1]')))
attempt("unicode-escaped duplicate key \\u0055", lambda: verify(
    "detect09", raw9.replace(b'"U":[108,1]', b'"\\u0055":[108,1],"U":[108,1]')))
attempt("negative zero denominator", lambda: verify("detect09", raw9.replace(b'"U":[108,1]', b'"U":[108,-0]')))
attempt("-0 numerator in price8 (equals 0)", lambda: verify(
    "detect09", raw9.replace(b'"price8":[0,1]', b'"price8":[-0,1]')), "accept")


def mutate(name, path, value, expect="reject", label=None):
    d = doc(name)
    node = d
    for k in path[:-1]:
        node = node[k]
    node[path[-1]] = value
    attempt(label or ("%s %s=%r" % (name, "/".join(map(str, path)), value)), lambda: verify(name, enc(d)), expect)


# --- dual semantics (moment row)
mutate("detect09", ("dual", "spin"), [15, 1], label="spin != gamma")
mutate("detect09", ("dual", "price1"), [11, 5], label="price1 below f^2/(C-f) (indefinite block)")
mutate("detect09", ("dual", "price1"), [13, 5], label="price1 above minimum (PSD, residual shrinks)")
mutate("detect09", ("dual", "root"), [1, 1], label="root u with u^2 > A")
mutate("detect09", ("dual", "r"), [1, 1], label="r > p")
mutate("detect09", ("dual", "budget"), [1, 1], label="budget mu too small")
mutate("detect09", ("dual", "lambda"), [0, 1], label="lambda = 0")
mutate("detect09", ("dual", "tangent"), [0, 1], label="tangent L0 = 0")
mutate("detect09", ("dual", "even"), [0, 1], label="rho = 0")
mutate("detect09", ("dual", "cubic"), [0, 1], label="cubic tangent v = 0")
mutate("detect11", ("dual", "energy"), [1, 1], label="shell row C = 1")
mutate("code05", ("dual", "spin"), [0, 1], label="LP shadow multiplier eta = 0")
mutate("code10", ("dual", "reverse2"), [0, 1], label="LP reverse2 = 0")
mutate("ame04", ("dual", "weight"), [0, 1], label="AME weight = 0")
mutate("detect09", ("theorem", "K"), 108, label="header K lowered to 108")
mutate("detect09", ("U",), [107, 1], label="U tightened to 107")
mutate("detect09", ("gap",), [1, 1], label="gap overstated")

# --- out-of-range parameters at the function level (targets are hard-coded, so
#     these probe the internal guards that protect future target edits)
dual9 = {k: F(*v) for k, v in d9["dual"].items()}
attempt("shell(): h < 1 (n=9,K=129)", lambda: V["shell"](9, 129, 2, 2, dual9))
attempt("shell(): h > 6/5 (n=9,K=100)", lambda: V["shell"](9, 100, 2, 2, dual9))
attempt("shell(): even n=10", lambda: V["shell"](10, 200, 2, 2, dual9))
attempt("shell(): n=7 < 9", lambda: V["shell"](7, 27, 2, 2, dual9))
attempt("shell(): d=3", lambda: V["shell"](9, 109, 3, 2, dual9))
attempt("swap(): K=2", lambda: V["swap"](4, 2, 3, 2, {"weight": F(1)}))
attempt("swap(): non-AME d", lambda: V["swap"](4, 1, 2, 2, {"weight": F(1)}))
attempt("linear(): q=3", lambda: V["linear"](5, 7, 2, 3, {"reverse0": F(3, 16), "reverse1": F(1, 16), "spin": F(14, 16)}))
attempt("linear(): K=6 (a real code exists)", lambda: V["prove"](("linear", 5, 6, 2, 2),
        {"reverse0": F(3, 16), "reverse1": F(1, 16), "spin": F(14, 16)}))
attempt("psd(): [[0,1],[1,0]]", lambda: V["psd"]([[0, 1], [1, 0]]))
attempt("psd(): 3x3 indefinite with zero leading pivot", lambda: V["psd"]([[0, 0, 0], [0, 1, 2], [0, 2, 1]]))
attempt("psd(): 3x3 PSD singular", lambda: V["psd"]([[1, 1, 0], [1, 1, 0], [0, 0, 0]]), "accept")
attempt("psd(): empty", lambda: V["psd"]([]))

# --- stale logs: recompute the portfolio digest and compare with verification.txt
import hashlib  # noqa: E402
dg = hashlib.sha256()
for name in V["TARGETS"]:
    dg.update(name.encode("ascii") + b"\0" + hashlib.sha256(read(name)).digest())
with open(DIR + "/verification.txt") as fh:
    logtext = fh.read()
logged = logtext.split("portfolio_sha256 ")[-1].strip()
stale = dg.hexdigest() != logged

print("%-58s %-7s %s" % ("test", "expect", "outcome"))
bad = 0
uncontrolled = 0
for label, expect, outcome, good, controlled in results:
    flag = "" if good else "   <-- UNEXPECTED"
    if good and not controlled:
        flag = "   <-- uncontrolled rejection"
        uncontrolled += 1
    bad += 0 if good else 1
    print("%-58s %-7s %s%s" % (label[:58], expect, outcome[:110], flag))
print()
print("portfolio digest now   :", dg.hexdigest())
print("portfolio digest logged:", logged, "(STALE LOG)" if stale else "(match)")
print("TESTS %d  unexpected %d  uncontrolled-rejections %d  stale-log %s"
      % (len(results), bad, uncontrolled, stale))
