"""Exact certificate for a nontrivial logical pair of a pair-deleted 4x10 witness.

Reads data/code_P<P>.txt and the ISD witnesses (results/isd_P<P>_{Z,X}_full.txt),
re-checks H_X v = 0 and H_Z x = 0 exactly, and searches the P block-cyclic shifts of
x for one with odd overlap with v (shifts preserve ker H_Z).  Odd overlap proves both
v and x nontrivial (v not in rowspace H_Z = (ker H_Z)^perp, and symmetrically).
Writes results/certificate_P<P>.json and lean/Dist/Data<P>.lean. Checks raise RuntimeError.
"""
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def load(P):
    with open(os.path.join(ROOT, "data", "code_P%d.txt" % P)) as f:
        n, P2, mx, mz = map(int, f.readline().split())
        rows = [list(map(int, f.readline().split())) for _ in range(mx + mz)]
    return n, rows[:mx], rows[mx:]


def witness(P, sec):
    with open(os.path.join(ROOT, "results", "isd_P%d_%s_full.txt" % (P, sec))) as f:
        for line in f:
            if line.startswith("WITNESS"):
                return sorted(map(int, line.split()[1:]))
    raise RuntimeError("no witness")


def in_kernel(rows, v):
    s = set(v)
    return all(sum(1 for c in r if c in s) % 2 == 0 for r in rows)


def kernel_odd(rows, n, v):
    """Lightest RREF-nullspace basis vector of `rows` with odd overlap with v."""
    piv = {}
    for r in rows:
        a = 0
        for c in r:
            a ^= 1 << c
        for p, b in piv.items():
            if (a >> p) & 1:
                a ^= b
        if a:
            p = (a & -a).bit_length() - 1
            for q in list(piv):
                if (piv[q] >> p) & 1:
                    piv[q] ^= a
            piv[p] = a
    vm = 0
    for c in v:
        vm ^= 1 << c
    best = None
    for f in range(n):
        if f in piv:
            continue
        y = 1 << f
        for p, b in piv.items():
            if (b >> f) & 1:
                y ^= 1 << p
        if (y & vm).bit_count() % 2 == 1 and (best is None or y.bit_count() < best.bit_count()):
            best = y
    check(best is not None, "v is trivial")
    return [i for i in range(n) if (best >> i) & 1]


def main(P):
    n, HX, HZ = load(P)
    v = witness(P, "Z")
    x0 = witness(P, "X")
    check(in_kernel(HX, v), "v not in ker H_X")
    check(in_kernel(HZ, x0), "x not in ker H_Z")
    found = None
    for c in range(P):
        x = sorted((e // P) * P + (e % P + c) % P for e in x0)
        check(in_kernel(HZ, x), "shift left ker H_Z")
        if len(set(v) & set(x)) % 2 == 1:
            found = (c, x)
            break
    if found is None:
        found = (-1, kernel_odd(HZ, n, v))
        check(in_kernel(HZ, found[1]), "fallback x not in ker H_Z")
        check(len(set(v) & set(found[1])) % 2 == 1, "fallback overlap even")
    c, x = found
    cert = {"P": P, "n": n, "v_Zlogical": v, "wt_v": len(v), "x_Xlogical": x, "wt_x": len(x),
            "shift": c, "overlap": len(set(v) & set(x))}
    with open(os.path.join(ROOT, "results", "certificate_P%d.json" % P), "w") as f:
        json.dump(cert, f)
    with open(os.path.join(ROOT, "data", "witness_codes_A.json")) as f:
        W = json.load(f)[str(P)]
    def lst(l):
        return "[" + ", ".join(str(t) for t in l) + "]"
    def mat(M):
        return "[" + ", ".join("[" + ", ".join("(%d, %d)" % (j, s) for j, s in row) + "]" for row in M) + "]"
    os.makedirs(os.path.join(ROOT, "lean", "Dist"), exist_ok=True)
    with open(os.path.join(ROOT, "lean", "Dist", "Data%d.lean" % P), "w") as f:
        f.write("import Init\n\nnamespace Dist.P%d\n\n" % P)
        f.write("/-- X-check monomial matrix: entry `(j, s)` of row `i` is `t^s` in column block `j`. -/\n")
        f.write("def A : List (List (Nat × Nat)) := %s\n\n" % mat(W["A"]))
        f.write("/-- Z-check monomial matrix (pair-partition lift of `A`). -/\n")
        f.write("def B : List (List (Nat × Nat)) := %s\n\n" % mat(W["B"]))
        f.write("/-- Weight-%d Z-logical (binary coordinates `j*P + e`). -/\n" % len(v))
        f.write("def v : List Nat := %s\n\n" % lst(v))
        f.write("/-- Weight-%d X-logical with odd overlap with `v`. -/\n" % len(x))
        f.write("def x : List Nat := %s\n\nend Dist.P%d\n" % (lst(x), P))
    print("P=%d wt(v)=%d wt(x)=%d overlap=%d shift=%d: v in ker H_X, x in ker H_Z, odd overlap" % (
        P, len(v), len(x), cert["overlap"], c))
    return 0


if __name__ == "__main__":
    sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 61))
