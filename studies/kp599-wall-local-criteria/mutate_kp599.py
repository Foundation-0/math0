#!/usr/bin/env python3
"""mutate_kp599.py -- adversarial mutation testing of the two exact verifiers.

Each mutant is a single exact-substring replacement (which must occur exactly once) in
verify_kp599.py or independent_recheck.py.  The mutant is run in a private temporary copy of
the release directory; it is KILLED iff its exit status is 1 with a reported failed check,
empty stderr and changed stdout.  Required: 100% killed, 0 survivors, 0 invalid mutants.
Runs strictly sequentially (1 worker); temporary directories are removed afterwards.
"""
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
V = "verify_kp599.py"
I = "independent_recheck.py"

MUTANTS = [
    # ---- certificate / data tampering (primary)
    ("E1 mover 13 loses its out-of-pattern component", V, "(8, HALF, 0), (0, 8, HALF)", "(8, 0, 0), (0, 8, HALF)"),
    ("E1 mover 14 contracts", V, "(0, 8, HALF), (HALF, 0, 8)", "(0, 3, 0), (HALF, 0, 8)"),
    ("E1 cluster point moved far away", V, "(1, 0, 1), (0, 1, 1)]", "(1, 0, 1), (5, 5, 5)]"),
    ("E1 radii inflated (local ranks blow up)", V, "R = [Fraction(1)] * 16", "R = [Fraction(9)] * 16"),
    ("E1 frame not scaled (no strict expansion)", V, "Q = [vscale(2, p) for p in P[:13]]", "Q = [vscale(1, p) for p in P[:13]]"),
    ("E3 phase moves inward", V, "        cur[a][a] += 1", "        cur[a][a] -= 1"),
    ("E3 monotonicity test inverted", V, "if k != a and dot(e, vsub(cur[a], cur[k])) < 0:", "if k != a and dot(e, vsub(cur[a], cur[k])) > 0:"),
    ("E4 l-balls contracted", V, "vscale(Fr(11, 10), P[2 + t])", "vscale(Fr(9, 10), P[2 + t])"),
    ("E4 perturbation too large", V, "    c = Fr(1, 100)", "    c = Fr(1, 10)"),
    ("E4 ball i placed further out", V, "P = to_frac_pts([(-1, 0, 0), (1, 0, 0), (0, f5, 0)", "P = to_frac_pts([(-2, 0, 0), (1, 0, 0), (0, f5, 0)"),
    ("E4 perturbation rank reduced", V, "(0, 0, c), (c, -c, 0)", "(0, 0, 0), (c, -c, 0)"),
    ("E2 halfspace-cut radius changed", V, "Rk2 = Fr(198, 25)", "Rk2 = Fr(196, 25)"),
    ("E2 final position of j changed", V, "xj0, xj1 = Fraction(1), Fr(5, 4)", "xj0, xj1 = Fraction(1), Fr(3, 2)"),
    ("E2 touch radius changed", V, "Rk1 = Fr(15129, 2500)", "Rk1 = Fr(15625, 2500)"),
    ("E2 witness point moved", V, "    w = Fraction(1)\n", "    w = Fraction(3)\n"),
    ("E1 Gorbovickis witness moved", V, "c = (Fr(3, 7), Fr(3, 7), Fr(3, 7))", "c = (Fr(6, 7), Fr(6, 7), Fr(6, 7))"),
    # ---- matrix / sign flips (primary)
    ("phi sign flip", V, "return 2 * Dij * (Rl - Ri - Dil) - (Dij + Ri - Rj) * (Djl - Dil - Dij)",
     "return 2 * Dij * (Rl - Ri - Dil) + (Dij + Ri - Rj) * (Djl - Dil - Dij)"),
    ("phi wrong radius", V, "return 2 * Dij * (Rl - Ri - Dil) - (Dij", "return 2 * Dij * (Rl - Rj - Dil) - (Dij"),
    ("disjointness certificate inverted", V, "    return t > 0 and t * t > 4 * Ri * Rj", "    return t < 0 and t * t > 4 * Ri * Rj"),
    ("joint rank computed linearly", V, "list(P[i]) + list(Q[i]) + [Fraction(1)]", "list(P[i]) + list(Q[i]) + [Fraction(0)]"),
    ("affine rank off by one", V, "    return rank([list(p) + [Fraction(1)] for p in pts]) - 1", "    return rank([list(p) + [Fraction(1)] for p in pts]) - 0"),
    ("rank counter doubled", V, "        r += 1\n        if r == rows:", "        r += 2\n        if r == rows:"),
    ("LDL inertia sign flip", V, "        if piv > 0:\n            pos += 1", "        if piv < 0:\n            pos += 1"),
    ("centroid weight wrong", V, "sum((p[t] for p in P), Fraction(0)) * Fr(1, n)", "sum((p[t] for p in P), Fraction(0)) * Fr(1, n + 1)"),
    ("double-centring sign", V, "G[i][j] == -HALF * JDJ[i][j]", "G[i][j] == HALF * JDJ[i][j]"),
    ("ball-volume recursion wrong", V, "w[n] = 2 * inv(n) * w[n - 2]", "w[n] = inv(n) * w[n - 2]"),
    ("endpoint factorial wrong", V, "target = [fact(k - 1) * x for x in V]", "target = [fact(k) * x for x in V]"),
    ("binomial sign wrong", V, "cj = binom(k - 1, j) * (-1) ** j", "cj = binom(k - 1, j) * (-1) ** (j + 1)"),
    ("sign table A inverted", V, "if b == 2 * k - 3 and k >= 2 and not Pprod(beta, k) < 0:", "if b == 2 * k - 3 and k >= 2 and not Pprod(beta, k) > 0:"),
    ("Pochhammer direction flipped", V, "        r *= (beta - m)", "        r *= (beta + m)"),
    ("radical foot ratio wrong", V, "lam = (Dij + Ri - Rj) * inv(2 * Dij)", "lam = (Dij - Ri + Rj) * inv(2 * Dij)"),
    ("Cayley-Menger coefficient wrong", V, "CM = padd(pscale(2, padd(", "CM = padd(pscale(3, padd("),
    ("barycentric identity sign", V, "if val != -lam2 * cmv or", "if val != lam2 * cmv or"),
    ("E3b truncated wrongly", V, "P2, Q2, ok2 = example_E3(2)", "P2, Q2, ok2 = example_E3(1)"),
    ("quadratic certificate inverted", V, "cert = C > 0 and A + B + C > 0", "cert = C > 0 and A + B + C < 0"),
    ("quadratic interpolation wrong", V, "A = 2 * v1 - 4 * vh + 2 * v0", "A = 2 * v1 - 4 * vh + v0"),
    ("interpolation weight wrong", V, "rhs = (1 + c) * HALF * sqd(P[i], P[j])", "rhs = (1 - c) * HALF * sqd(P[i], P[j])"),
    ("circle parameter wrong", V, "            s = 2 * m * den", "            s = m * den"),
    ("expected inertia tampered", V, "dict(N=7, jr=6, inert=(3, 3, 1))", "dict(N=7, jr=6, inert=(3, 2, 2))"),
    # ---- AST hygiene (primary)
    ("float literal injected", V, "HALF = Fraction(1, 2)", "HALF = Fraction(1, 2) + 0 * 0.0"),
    ("division operator injected", V, "HALF = Fraction(1, 2)", "HALF = Fraction(1) / 2"),
    ("assert injected", V, "def check(name, ok):\n    ok = type(ok) is bool and ok", "def check(name, ok):\n    assert True\n    ok = type(ok) is bool and ok"),
    ("non-stdlib-whitelist import injected", V, "import ast\n", "import ast\nimport math\n"),
    ("float() call injected", V, "def Fr(a, b=1):\n    return Fraction(a, b)", "def Fr(a, b=1):\n    return Fraction(a, b) if float(1) else 0"),
    ("floor-division injected", V, "return (1103515245 * x + 12345) % 2147483648", "return (1103515245 * x + 12345) // 1 % 2147483648"),
    # ---- independent re-checker
    ("[indep] Phi sign flip", I, "return 2 * Dij * (Rl - Ri - Dil) - (Dij + Ri - Rj)", "return 2 * Dij * (Rl - Ri - Dil) + (Dij + Ri - Rj)"),
    ("[indep] E1 mover tampered", I, "pts([(8, Q(1, 2), 0), (0, 8, Q(1, 2))", "pts([(8, 0, 0), (0, 8, Q(1, 2))"),
    ("[indep] Faddeev-LeVerrier sign", I, "ck = -tr * recip(k)", "ck = tr * recip(k)"),
    ("[indep] Bareiss counter doubled", I, "        rk += 1\n        col += 1", "        rk += 2\n        col += 1"),
    ("[indep] grid CM coefficient", I, "cm = 2 * (A * B + A * C + B * C) - A * A - B * B - C * C", "cm = 3 * (A * B + A * C + B * C) - A * A - B * B - C * C"),
    ("[indep] E4 contraction", I, "Pp.append(tuple(Q(11, 10) * a + b", "Pp.append(tuple(Q(9, 10) * a + b"),
    ("[indep] float literal injected", I, "RESULTS = []", "RESULTS = [] if 1.0 else None"),
    ("[indep] E2 cut radius", I, "    Rk = Q(198, 25)", "    Rk = Q(199, 25)"),
]

RELEASE = [V, I, "CLAIMS_SPEC.md"]


def run(path, cwd):
    p = subprocess.run([sys.executable, "-I", "-B", path], cwd=cwd, capture_output=True, text=True,
                       env={"PYTHONHASHSEED": "0", "LC_ALL": "C", "PATH": os.environ.get("PATH", "")})
    if p.stderr:
        raise RuntimeError("unexpected child stderr", p.stderr)
    return p.returncode, p.stdout


def main():
    golden = {}
    for target in (V, I):
        rc, out = run(os.path.join(HERE, target), HERE)
        if rc != 0:
            print("golden run of %s failed (rc=%d)" % (target, rc))
            return 2
        golden[target] = out
    killed = survived = invalid = 0
    tmp = tempfile.mkdtemp(prefix="kp599_mut_")
    try:
        for idx, (desc, target, old, new) in enumerate(MUTANTS, 1):
            with open(os.path.join(HERE, target), encoding="utf-8") as fh:
                src = fh.read()
            if src.count(old) != 1:
                invalid += 1
                print("M%02d INVALID (pattern count %d): %s" % (idx, src.count(old), desc))
                continue
            d = os.path.join(tmp, "m%02d" % idx)
            os.mkdir(d)
            for f in RELEASE:
                shutil.copy(os.path.join(HERE, f), os.path.join(d, f))
            with open(os.path.join(d, target), "w", encoding="utf-8") as fh:
                fh.write(src.replace(old, new))
            rc, out = run(os.path.join(d, target), d)
            marker = "FAIL  " if target == V else "[XX] "
            if rc == 1 and out != golden[target] and any(line.startswith(marker) for line in out.splitlines()):
                killed += 1
                print("M%02d KILLED   (rc=%d) [%s] %s" % (idx, rc, target, desc))
            else:
                survived += 1
                print("M%02d SURVIVED (rc=%d) [%s] %s" % (idx, rc, target, desc))
            shutil.rmtree(d)
    finally:
        shutil.rmtree(tmp)
    total = len(MUTANTS)
    print("MUTATION: %d mutants, %d killed, %d survived, %d invalid -> kill rate %d/%d" %
          (total, killed, survived, invalid, killed, total))
    return 0 if (killed == total and survived == 0 and invalid == 0 and total == 53) else 1


if __name__ == "__main__":
    sys.exit(main())
