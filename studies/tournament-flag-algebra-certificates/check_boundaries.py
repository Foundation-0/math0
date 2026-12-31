#!/usr/bin/env python3
"""Boundary-condition tests against the verifier in this directory.

Usage:  python3 -I -B check_boundaries.py [STUDY_DIR]
STUDY_DIR defaults to the directory containing this script.  It must contain
verify_flag_algebras.py and certificates/.  Nothing in STUDY_DIR is
written.  Temporary files (for AST-audit injection tests) live in a private
directory under this script's directory and are removed before exit.

Each test states the SAFE expected behaviour (REJECT with any Rejected, a
specific Rejected reason, or ACCEPT).  A test whose observed behaviour differs
is reported as DEVIATION; the suite must end with zero deviations.

The independent reference PSD routine is imported from this study's own
independent_flag_algebras_recheck.py (independent code, shared with no
other script here).
"""

import json
import math
import os
import random
import runpy
import shutil
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CAND = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else HERE
VERIFY = os.path.join(CAND, "verify_flag_algebras.py")

v = runpy.run_path(VERIFY)                 # verifier namespace (copy)
G = v["verify"].__globals__               # live globals used by verifier functions
Rejected = G["Rejected"]
ref = runpy.run_path(os.path.join(HERE, "independent_flag_algebras_recheck.py"), run_name="audit_ref")
ref_psd = ref["psd_rank"]

RESULTS = []


def outcome(fn):
    try:
        r = fn()
    except Rejected as e:
        return "REJECT(%s)" % e
    except RecursionError:
        return "CRASH(RecursionError)"
    except Exception as e:  # noqa: BLE001 - we record the exact type
        return "CRASH(%s)" % type(e).__name__
    if r is False:
        return "WRONG_RESULT"
    return "ACCEPT" if r is None or r is True else "ACCEPT(%s)" % (r,)


def record(tid, label, expect, fn):
    got = outcome(fn)
    if expect == "REJECT":
        ok = got.startswith("REJECT(")
    elif expect.startswith("REJECT("):
        ok = got == expect
    elif expect == "ACCEPT":
        ok = got.startswith("ACCEPT")
    else:
        ok = got == expect
    RESULTS.append((tid, ok))
    print("%-6s %-66s expect=%-28s got=%-40s %s" % (tid, label, expect, got, "PASS" if ok else "DEVIATION"))


def raw_of(name):
    with open(os.path.join(CAND, "certificates", name + ".json"), "rb") as fh:
        return fh.read()


def doc_of(name):
    return json.loads(raw_of(name))


def run_doc(name, doc):
    return v["verify"](name, v["parse"](json.dumps(doc, separators=(",", ":")).encode()))


def run_raw(name, raw):
    return v["verify"](name, v["parse"](raw))


def mutated(name, fn):
    d = doc_of(name)
    fn(d)
    return lambda: run_doc(name, d)


# --------------------------------------------------------------- helpers
def kernel_vector(Q):
    """Exact integer vector in the kernel of a singular symmetric matrix."""
    n = len(Q)
    A = [[Fraction(x) for x in row] for row in Q]
    piv_cols, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, n) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
    free = next(c for c in range(n) if c not in piv_cols)
    x = [Fraction(0)] * n
    x[free] = Fraction(1)
    for row, c in enumerate(piv_cols):
        x[c] = -A[row][free]
    den = 1
    for t in x:
        den = den * t.denominator // math.gcd(den, t.denominator)
    xi = [int(t * den) for t in x]
    if any(sum(Q[i][j] * xi[j] for j in range(n)) for i in range(n)):
        raise RuntimeError("kernel vector check failed")
    return xi


def null_attack(name, bi):
    """lambda*Q - x x^T with x in ker(Q): every diagonal stays positive but
    x^T (lambda Q - x x^T) x = -|x|^4 < 0, so the matrix is indefinite."""
    d = doc_of(name)
    Q = d["blocks"][bi]["Q"]
    x = kernel_vector(Q)
    lam = 10 ** 6 * max(t * t for t in x)
    d["blocks"][bi]["Q"] = [[lam * Q[i][j] - x[i] * x[j] for j in range(len(Q))] for i in range(len(Q))]
    if min(d["blocks"][bi]["Q"][i][i] for i in range(len(Q))) <= 0:
        raise RuntimeError("attack needs positive diagonal")
    return lambda: run_doc(name, d)


def verify_psd(M):
    G["RANKS"].clear()
    return G["psd"]([row[:] for row in M])


def with_patch(key, value, fn):
    def run():
        old = G[key]
        G[key] = value
        try:
            return fn()
        finally:
            G[key] = old
    return run


TMP = os.path.join(HERE, "_tmp_boundaries")


def audit_with_injection(snippet):
    """Copy the verifier to a private temp file, append `snippet`
    as dead code, and run its own audit() on that copy."""
    def run():
        os.makedirs(TMP, exist_ok=True)
        path = os.path.join(TMP, "verify_flag_algebras.py")
        with open(VERIFY, "r") as fh:
            src = fh.read()
        with open(path, "w") as fh:
            fh.write(src + "\n\ndef _injected():\n    " + snippet + "\n")
        ns = runpy.run_path(path)
        import contextlib
        import io
        with contextlib.redirect_stdout(io.StringIO()):
            try:
                ns["audit"]()
            except ns["Rejected"] as e:
                raise Rejected(str(e)) from None
    return run


# ====================================================================== tests
def main():
    print("STUDY_DIR", os.path.relpath(CAND, HERE))
    v["audit"]()  # prints the verifier AST banner
    # warm caches and confirm all originals pass first
    for name in v["NAMES"]:
        record("O-" + name[:4], "original certificate %s" % name, "ACCEPT", lambda n=name: run_raw(n, raw_of(n)) and None)

    # ------------------------------------------------------ PSD unit tests
    unit = [
        ("P01", "[[0,1],[1,0]] zero diagonal, live off-diagonal", [[0, 1], [1, 0]], "REJECT"),
        ("P02", "[[0,0],[0,1]] singular PSD", [[0, 0], [0, 1]], "ACCEPT(1)"),
        ("P03", "[[1,2],[2,4]] rank-one PSD", [[1, 2], [2, 4]], "ACCEPT(1)"),
        ("P04", "[[1,2],[2,3]] indefinite, positive diagonal", [[1, 2], [2, 3]], "REJECT"),
        ("P05", "3x3 indefinite: zero Schur pivot with live row", [[1, 1, 0], [1, 1, 1], [0, 1, 1]], "REJECT"),
        ("P06", "all-ones 3x3 (rank 1)", [[1, 1, 1]] * 3, "ACCEPT(1)"),
        ("P07", "[[-1]]", [[-1]], "REJECT"),
        ("P08", "[[0]]", [[0]], "ACCEPT(0)"),
        ("P09", "tridiag(-1,2,-1) 3x3", [[2, -1, 0], [-1, 2, -1], [0, -1, 2]], "ACCEPT(3)"),
        ("P10", "[[4,2,2],[2,1,1],[2,1,0]] negative Schur pivot", [[4, 2, 2], [2, 1, 1], [2, 1, 0]], "REJECT"),
        ("P11", "leading zero row then PSD tail", [[0, 0, 0], [0, 4, 2], [0, 2, 1]], "ACCEPT(1)"),
        ("P12", "zero diagonal deep inside (row 2) with live entry", [[1, 0, 0], [0, 0, 5], [0, 5, 9]], "REJECT"),
    ]
    for tid, label, M, exp in unit:
        record(tid, "psd " + label, exp, lambda M=M: verify_psd(M))

    # differential fuzz against the independent Fraction LDL^T
    rng = random.Random(20261230)
    disagreements, accepted, rejected = 0, 0, 0
    for trial in range(3000):
        n = rng.randint(1, 6)
        kind = trial % 3
        if kind == 0:   # random symmetric
            M = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i, n):
                    M[i][j] = M[j][i] = rng.randint(-3, 3)
        else:           # Gram of rank k (often singular), maybe perturbed
            k = rng.randint(0, n)
            A = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(k)]
            M = [[sum(A[r][i] * A[r][j] for r in range(k)) for j in range(n)] for i in range(n)]
            if kind == 2:
                i, j = rng.randrange(n), rng.randrange(n)
                M[i][j] -= 1
                if i != j:
                    M[j][i] -= 1
        mine = ref_psd(M)
        try:
            theirs = verify_psd(M)
        except Rejected:
            theirs = None
        if mine != theirs:
            disagreements += 1
        if theirs is None:
            rejected += 1
        else:
            accepted += 1
    record("P13", "fuzz 3000 matrices: verifier psd == independent LDL (rank)",
           "ACCEPT(0)", lambda: disagreements)
    print("       fuzz detail: verifier accepted=%d rejected=%d disagreements=%d" % (accepted, rejected, disagreements))

    # ------------------------------------------------ certificate mutations
    record("C01", "G3 block0 lambda*Q - x x^T, x in kernel (indefinite, diag>0)", "REJECT", null_attack("G3", 0))
    record("C02", "G3 5-root type-0 block (rank 23) null-direction attack", "REJECT", null_attack("G3", 3))
    record("C03", "Reg7 block (rank 29) null-direction attack", "REJECT", null_attack("Reg7", 2))

    def zero_diag(d):
        q = d["blocks"][1]["Q"]
        q[5][5] = 0
        q[5][6] = q[6][5] = 1
    record("C04", "E5 block1: zero diagonal with nonzero off-diagonal", "REJECT", mutated("E5", zero_diag))

    g3 = raw_of("G3")
    record("C05", "duplicate top-level key U", "REJECT(duplicate key)",
           lambda: run_raw("G3", g3.replace(b'"U":', b'"U":[1,1],"U":', 1)))
    record("C06", "duplicate key inside a block type", "REJECT(duplicate key)",
           lambda: run_raw("G3", g3.replace(b'"type":{"n":', b'"type":{"n":1,"n":', 1)))
    record("C07", "duplicate key inside an H pattern", "REJECT(duplicate key)",
           lambda: run_raw("G3", g3.replace(b'"H":[{"n":', b'"H":[{"n":7,"n":', 1)))

    def setp(path, val):
        def f(d):
            p = d
            for k in path[:-1]:
                p = p[k]
            p[path[-1]] = val
        return f
    record("C08", "bool vertex index True in H edge", "REJECT(integer required)", mutated("G3", setp(("H", 0, "edges", 0, 0), True)))
    record("C09", "bool Q entry False", "REJECT(integer required)", mutated("G3", setp(("blocks", 0, "Q", 0, 0), False)))
    record("C10", "bool automorphism count True", "REJECT(integer required)", mutated("G3", setp(("models", 0, 1), True)))
    record("C11", "bool type order n=True", "REJECT(integer required)", mutated("G3", setp(("blocks", 0, "type", "n"), True)))
    record("C12", "bool U numerator", "REJECT(integer required)", mutated("C3", setp(("U", 0), True)))
    record("C13", "missing N-vertex model (drop last receipt)", "REJECT", mutated("G3", lambda d: d["models"].pop()))

    def swap_models(d):
        d["models"][3], d["models"][4] = d["models"][4], d["models"][3]
    record("C14", "two model receipts swapped", "REJECT(model mismatch)", mutated("G3", swap_models))
    record("C15", "model receipt duplicated over another", "REJECT(model mismatch)",
           mutated("G3", lambda d: d["models"].__setitem__(7, list(d["models"][6]))))

    def tighten(name, k, fix_receipts=False):
        def f(d):
            U = Fraction(*d["U"]) - Fraction(k, d["D"] * math.factorial(d["N"]))
            d["U"] = [U.numerator, U.denominator]
        return mutated(name, f)
    record("C16", "G3 sharp: U - 1/(D*7!)", "REJECT(inequality)", tighten("G3", 1))
    record("C17", "E5 strict: U - 2/(D*7!)", "REJECT(inequality)", tighten("E5", 2))
    record("C18", "E5 strict: U - 1/(D*7!) (receipts stale)", "REJECT", tighten("E5", 1))
    record("C19", "asymmetric Q (G3 5-root block [0][1]+1)", "REJECT(asymmetric matrix)",
           mutated("G3", lambda d: d["blocks"][3]["Q"][0].__setitem__(1, d["blocks"][3]["Q"][0][1] + 1)))
    record("C20", "swapped orientation of one arc in G3 target", "REJECT(target mismatch)",
           mutated("G3", lambda d: d["H"][0]["edges"].__setitem__(0, d["H"][0]["edges"][0][::-1])))
    record("C21", "full converse labelling of G3 target (G3 is self-converse)", "REJECT(target mismatch)",
           mutated("G3", lambda d: d["H"][0].__setitem__("edges", [e[::-1] for e in d["H"][0]["edges"]])))

    def relabel_H(d):
        perm = [1, 0, 2, 3, 4, 5, 6]
        d["H"][0]["edges"] = [[perm[a], perm[b]] for a, b in d["H"][0]["edges"]]
    record("C22", "isomorphic non-canonical relabelling of G3 target", "REJECT(target mismatch)", mutated("G3", relabel_H))
    record("C23", "swapped orientation of an arc in a root type", "REJECT(type mismatch)",
           mutated("G3", lambda d: d["blocks"][2]["type"]["edges"].__setitem__(0, d["blocks"][2]["type"]["edges"][0][::-1])))

    def swap_blocks(d):
        d["blocks"][3], d["blocks"][4] = d["blocks"][4], d["blocks"][3]
    record("C24", "two blocks swapped", "REJECT(type mismatch)", mutated("G3", swap_blocks))

    def pad(d):
        q = d["blocks"][0]["Q"]
        for row in q:
            row.append(0)
        q.append([0] * len(q[0]))
    record("C25", "Q padded with an extra zero row/column", "REJECT(array size)", mutated("G3", pad))
    record("C26", "U > 1", "REJECT", mutated("C3", setp(("U",), [3, 2])))
    record("C27", "U not in lowest terms", "REJECT(fraction)", mutated("C3", setp(("U",), [2, 8])))
    record("C28", "U negative denominator", "REJECT(fraction)", mutated("C3", setp(("U",), [-1, -4])))
    record("C29", "D = 0", "REJECT(matrix denominator)", mutated("C3", setp(("D",), 0)))
    record("C30", "D negative", "REJECT(matrix denominator)", mutated("C3", setp(("D",), -4)))
    c3 = raw_of("C3")
    record("C31", "float token in U", "REJECT(noninteger number)", lambda: run_raw("C3", c3.replace(b'"U":[1,4]', b'"U":[1.0,4]')))
    record("C32", "NaN token", "REJECT(noninteger number)", lambda: run_raw("C3", c3.replace(b'"D":4', b'"D":NaN')))
    record("C33", "exponent token 4e0", "REJECT(noninteger number)", lambda: run_raw("C3", c3.replace(b'"D":4', b'"D":4e0')))
    record("C34", "top-level JSON array", "REJECT", lambda: run_raw("C3", b"[" + c3 + b"]"))
    record("C35", "string \"3\" for N", "REJECT", mutated("C3", setp(("N",), "3")))
    record("C36", "G3 certificate presented as P7", "REJECT", lambda: run_raw("P7", g3))
    record("C37", "unregistered problem name", "REJECT(unregistered problem)", lambda: run_raw("G4", g3))
    record("C38", "extra element in a model receipt row", "REJECT(array size)",
           mutated("G3", lambda d: d["models"][0].append(0)))
    record("C39", "extra unknown top-level key", "REJECT(object keys)", mutated("C3", setp(("extra",), 0)))
    record("C40", "Mantel: forbidden K3 weakened to a path", "REJECT(forbidden mismatch)",
           mutated("Mantel", lambda d: d["F"][0].__setitem__("edges", [[0, 1], [1, 2]])))
    record("C41", "Mantel: forbidden family removed", "REJECT(array size)", mutated("Mantel", setp(("F",), [])))
    record("C42", "two_triples: target with three triples", "REJECT",
           mutated("two_triples", lambda d: d["H"][0]["edges"].append([0, 2, 3])))
    record("C43", "self-loop arc [0,0] in tournament target", "REJECT",
           mutated("C3", lambda d: d["H"][0]["edges"].__setitem__(0, [0, 0])))
    record("C44", "out-of-range vertex in a type", "REJECT(vertex range)",
           mutated("G3", lambda d: d["blocks"][1]["type"]["edges"][0].__setitem__(0, 3)))

    def scale_g3(d):
        d["D"] *= 2
        for b in d["blocks"]:
            b["Q"] = [[2 * x for x in row] for row in b["Q"]]
        for row in d["models"]:
            row[2] *= 2
    record("C45", "G3 equivalently rescaled (D,Q,receipts x2) - sound", "ACCEPT", mutated("G3", scale_g3))

    # malformed-input exception hygiene
    record("C46", "integer with 5000 digits in Q", "REJECT",
           lambda: run_raw("C3", c3.replace(b'"Q":[[3,', b'"Q":[[' + b"9" * 5000 + b",", 1)))
    record("C47", "truncated JSON", "REJECT", lambda: run_raw("C3", c3[:-5]))
    record("C48", "deeply nested JSON (200000 levels)", "REJECT", lambda: run_raw("C3", b"[" * 200000 + b"]" * 200000))
    record("C49", "invalid UTF-8 byte", "REJECT", lambda: run_raw("C3", c3.replace(b'"C3"', b'"C\xff"', 1)))

    # ------------------------------------------ witnesses / stability / comparisons
    lower = G["lower"]
    U_E5 = Fraction(*doc_of("E5")["U"])
    record("W01", "E5 witness corrupted to exceed U", "REJECT(construction)",
           with_patch("lower", lambda nm: U_E5 + Fraction(1, 10 ** 9) if nm == "E5" else lower(nm),
                      lambda: run_raw("E5", raw_of("E5"))))
    record("W02", "G3 sharp witness corrupted to 7/64 - 1e-12", "REJECT(construction)",
           with_patch("lower", lambda nm: Fraction(7, 64) - Fraction(1, 10 ** 12) if nm == "G3" else lower(nm),
                      lambda: run_raw("G3", g3)))
    record("W03", "E7 witness replaced by SK two-part example (71/4096)", "REJECT(seven-set witness)",
           with_patch("lower", lambda nm: G["parity_lower"](7, (1, 1), 0) if nm == "E7" else lower(nm),
                      lambda: run_raw("E7", raw_of("E7"))))
    record("W04", "P7 witness corrupted to 120/19607 (> U)", "REJECT(construction)",
           with_patch("lower", lambda nm: Fraction(120, 19607) if nm == "P7" else lower(nm),
                      lambda: run_raw("P7", raw_of("P7"))))
    record("W05", "E5 witness weakened to SK five-part value (not > SK)", "REJECT(five-set witness)",
           with_patch("lower", lambda nm: Fraction(717435971, 16 * 458066416) if nm == "E5" else lower(nm),
                      lambda: run_raw("E5", raw_of("E5"))))
    spec = G["specification"]

    def spec_variant(nm):
        f, n, forb, m, targets = spec(nm)
        if nm == "G3":   # pivot beats blue instead of red: H_(BR)^3, i.e. the carousel
            return f, n, forb, m, spec("Reg7")[-1][1:2]
        return f, n, forb, m, targets
    record("W06", "G3 definition swapped to pivot-beats-blue variant", "REJECT(target mismatch)",
           with_patch("specification", spec_variant, lambda: run_raw("G3", g3)))

    d = doc_of("G3")
    models, _, _ = G["space"]("tournament", 7, ())
    D = d["D"]
    slack = [row[2] for row in d["models"]]
    scale = D * math.factorial(7) * Fraction(*d["U"]).denominator
    q1 = d["blocks"][0]["Q"]
    record("W07", "G3 stability: control (original data)", "ACCEPT",
           lambda: G["stability"](q1, D, models, slack, scale))
    record("W08", "G3 stability: first block replaced by 0 matrix", "REJECT(negative pivot)",
           lambda: G["stability"]([[0] * 12 for _ in range(12)], D, models, slack, scale))
    bad_i = next(i for i, s in enumerate(slack) if s > 0)
    s2 = list(slack)
    s2[bad_i] = 0
    record("W09", "G3 stability: a non-locally-transitive model made tight", "REJECT(local transitivity)",
           lambda: G["stability"](q1, D, models, s2, scale))
    s3 = list(slack)
    s3[bad_i] = -(-scale // 125) - 1
    record("W10", "G3 stability: non-LT slack just below 1/125", "REJECT(stability slack)",
           lambda: G["stability"](q1, D, models, s3, scale))
    record("W11", "G3 stability: rank-one weight 1/1000 -> D scaled x1000 fails", "REJECT(negative pivot)",
           lambda: G["stability"](q1, D * 1000, models, slack, scale))
    record("W12", "comparison: P7 U above 120/19607", "REJECT(deletion bound)",
           lambda: G["comparisons"]("P7", 7, Fraction(5, 817), Fraction(120, 19607)))
    record("W13", "comparison: G3 U = 7/64 + 1e-9", "REJECT(pivot bound)",
           lambda: G["comparisons"]("G3", 7, Fraction(7, 64), Fraction(7, 64) + Fraction(1, 10 ** 9)))
    record("W14", "comparison: twotop U at 5B/2 lower enclosure", "REJECT(diamond deletion bound)",
           lambda: G["comparisons"]("twotop", 5, Fraction(0), Fraction(39375, 100000)))

    # ------------------------------------------------------- hygiene findings
    record("H01", "AST audit control: injected '1/2' (true division)", "REJECT(unsafe syntax)", audit_with_injection("return 1/2"))
    record("H02", "AST audit control: injected float('1')", "REJECT(unsafe call)", audit_with_injection("return float('1')"))
    record("H03", "AST audit control: injected 'import os'", "REJECT(foreign import)", audit_with_injection("import os"))
    record("H04", "AST audit: injected math.sqrt(2) (inexact float)", "REJECT", audit_with_injection("return math.sqrt(2)"))
    record("H05", "AST audit: injected math.pow(2, 3) (float pow)", "REJECT", audit_with_injection("return math.pow(2, 3)"))
    record("H06", "AST audit: injected math.e (float constant)", "REJECT", audit_with_injection("return math.e"))
    record("H07", "AST audit: injected (7).__truediv__(2)", "REJECT", audit_with_injection("return (7).__truediv__(2)"))

    def relative_read():
        old = os.getcwd()
        os.chdir(CAND)
        try:
            ns = runpy.run_path("verify_flag_algebras.py")
            return ns["read"]("C3") == raw_of("C3")
        finally:
            os.chdir(old)
    record("H08", "read() when loaded via a relative path (finds ./certificates)", "ACCEPT", relative_read)

    def orbit_beyond_21():
        orb = G["orbit_function"]("3graph", 7)      # 35 slots -> 5 chunks of 7 bits
        x = 1 << 30                                  # one triple, encoded in chunk 4
        words = orb(x)
        return all(w != 0 and w & (w - 1) == 0 for w in words) and len(set(words)) == 35
    record("H09", "orbit_function on >21 slots (3-graphs, n=7)", "ACCEPT", orbit_beyond_21)

    shutil.rmtree(TMP, ignore_errors=True)
    dev = [t for t, ok in RESULTS if not ok]
    print("SUMMARY tests=%d as_expected=%d deviations=%d %s" % (len(RESULTS), len(RESULTS) - len(dev), len(dev),
                                                                 ",".join(dev) if dev else "-"))
    return 1 if dev else 0


if __name__ == "__main__":
    try:
        rc = main()
    finally:
        shutil.rmtree(TMP, ignore_errors=True)
    sys.exit(rc)
