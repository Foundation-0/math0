#!/usr/bin/env python3
"""Mutation test for verify_hodge_motives_bridge.py.

Each mutant changes one place in the verifier and is run on one group. It is killed if the named check fails.
If the group fails but the named check does not, it is misattributed. If the group passes, it survives.
If nothing but an exception fails, it is counted as exception-only, which is not a kill.
Kind F changes a formula or an input object, kind P changes only a claimed value.
Usage: mutate_hodge_motives_bridge.py [--jobs N]     1 <= N <= 4
Exit codes: 0 all mutants killed as named, 1 otherwise, 2 usage error.
"""
import os
import sys
from concurrent.futures import ProcessPoolExecutor

TARGET = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_hodge_motives_bridge.py")

# (kind, group, start of the check that must fail, old text, new text)
MUTANTS = [
    # octonions and the cubic Jordan algebra
    ("F", "cubic", "octonion law", "(1, 7, 6)", "(1, 6, 7)"),
    ("F", "cubic", "octonion law", "(3, 6, 5)", "(3, 5, 6)"),
    ("F", "cubic", "octonion law", "cr = cj((u[0] - v[0], u[1] - v[1]))", "cr = (u[0] - v[0], u[1] - v[1])"),
    ("F", "cubic", "octonion law", "s, t = cm(a, w[k]), cm(cj(b), z[k])", "s, t = cm(a, w[k]), cm(b, z[k])"),
    ("F", "cubic", "octonion law from the Fano plane = Cayley", "omul_cd(cj(d), b)", "omul_cd(d, b)"),
    ("F", "cubic", "slots 23, 31, 12", "((1, 2), (2, 0), (0, 1))", "((1, 2), (0, 2), (0, 1))"),
    ("F", "cubic", "slots 23, 31, 12", "((1, 2), (2, 0), (0, 1))", "((1, 2), (0, 1), (2, 0))"),
    ("F", "cubic", "composition law", "t[i][i] = (-1, 0)", "t[i][i] = (1, 0)"),
    ("F", "cubic", "adjoint identity", "out += [u[t] - d[i] * x[i][t] for t in range(8)]", "out += [u[t] + d[i] * x[i][t] for t in range(8)]"),
    ("F", "cubic", "T(X#,X) = 3N(X)", "+ 2 * omul(omul(x[0], x[1]), x[2])[0])", "+ omul(omul(x[0], x[1]), x[2])[0])"),
    ("F", "cubic", "cup cube is 6N", "return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))", "return sub(sharp(add(X, Y)), sharp(X))"),
    ("F", "cubic", "U_X Y", "return sub(scale(2, jordan(X, XY)), jordan(jordan(X, X), Y))", "return sub(scale(2, jordan(X, XY)), jordan(X, XY))"),
    ("F", "cubic", "Jordan product = cup", "u, v = oconj(omul(y[j], x[k])), oconj(omul(x[j], y[k]))", "u, v = oconj(omul(x[k], y[j])), oconj(omul(x[j], y[k]))"),
    ("F", "cubic", "inverse Lefschetz at the unit", "scale(Fraction(T(Z, E), 2 * n), E)", "scale(Fraction(T(Z, E), n), E)"),
    ("F", "cubic", "inverse Lefschetz at a second", "scale(Fraction(1, n), U(E, Z)))", "Z)"),
    ("F", "cubic", "Jordan product = cup", "c = Fraction(3 * cup3(E, X, Y), 2 * v)", "c = Fraction(3 * cup3(E, X, Y), v)"),
    ("F", "cubic", "Jordan product = cup", "star = lefschetz_inverse(E, cross(X, Y))", "star = cross(X, Y)"),
    ("F", "cubic", "Jordan product = cup", "sub(add(scale(tx, Y), scale(ty, X)), star)", "add(add(scale(tx, Y), scale(ty, X)), star)"),
    ("F", "cubic", "second polarisation: the product", "return sub(scale(HALF, sub(add(scale(tx, Y), scale(ty, X)), star)), scale(c, E))",
     "return sub(scale(HALF, sub(add(scale(tx, Y), scale(ty, X)), star)), scale(c, ONE))"),
    # signatures
    ("F", "index", "Hodge index at the unit", "cols = [cross(E, b) for b in bas]", "cols = [jordan(E, b) for b in bas]"),
    ("F", "index", "Hodge index at points", "pts = [U(invertible(rng), ONE) for _ in range(2)]", "pts = [U(invertible(rng), mk((1, -1, -1))) for _ in range(2)]"),
    ("F", "index", "rank of the Hessian", "2: mk((2, -5, 0))", "2: mk((2, -5, 1))"),
    ("P", "index", "rank of the Hessian", "want = {1: lambda a: 2 + a", "want = {1: lambda a: 1 + a"),
    ("F", "index", "dense rank-one", "oconj(omul(p, q)), p, q)", "oconj(omul(q, p)), p, q)"),
    ("F", "index", "the other component", "norm(mk((1, -1, -1))) > 0 and inertia(hess(mk((1, -1, -1)), basis(a)))",
     "norm(mk((1, -1, -1))) > 0 and inertia(hess(mk((1, 1, -1)), basis(a)))"),
    ("F", "index", "split form", "-2 if k < 4 else 2", "-2 if k < 5 else 2"),
    ("F", "index", "-D^2 log|N| at P^2", "return [[lin[i] * lin[j] - Fraction(h[i][j], n)", "return [[lin[i] * lin[j] + Fraction(h[i][j], n)"),
    ("F", "index", "-D^2 log|N| = values", "lin = [Fraction(T(sharp(E), b), n) for b in bas]", "lin = [Fraction(T(sharp(E), b), abs(n)) for b in bas]\n    n = abs(n)"),
    ("F", "index", "-D^2 log|N| = values", "return Fraction(norm(add(E, w)) - norm(sub(E, w)), 2) - norm(w)", "return Fraction(norm(add(E, w)) - norm(sub(E, w)), 2)"),
    ("F", "index", "at -1 the metric", "inertia(hess(scale(-1, ONE), B)) == (26, 1, 0)", "inertia(hess(ONE, B)) == (26, 1, 0)"),
    ("F", "index", "-D^2 log|N| at P^2", "Pi = scale(Fraction(1, norm(P)), sharp(P))", "Pi = P"),
    ("F", "index", "-D^2 log|N|: (27,0)", "inertia(koecher(mk((1, -1, -1)), B))", "inertia(koecher(mk((1, 2, 3)), B))"),
    ("F", "index", "J3(R) at diag", "neg, real = mk((1, -1, -1)), basis(1)", "neg, real = mk((-1, -1, -1)), basis(1)"),
    # Glennie
    ("F", "glennie", "free ring", "(-1, quad(x, quad(y, quad(z, xy))))", "(1, quad(x, quad(y, quad(z, xy))))"),
    ("F", "glennie", "free ring", "(1, h8(x, y, z)), (-1, h8(y, x, z))", "(1, h8(x, y, z)), (-1, h8(y, z, x))"),
    ("F", "glennie", "free ring: H9", "return mul(quad(X, Z), tri(Y, quad(Z, mul(Y, Y)), X))", "return mul(quad(X, Z), tri(Y, quad(Z, mul(X, Y)), X))"),
    ("F", "glennie", "free ring: H9", "quad(X, quad(Z, tri(X, quad(Y, Z), Y)))", "quad(X, quad(Z, tri(Y, quad(X, Z), Y)))"),
    ("F", "glennie", "G9 vanishes", "return sub(sub(scale(2, p), q), sub(scale(2, r), s))", "return sub(scale(2, p), q)"),
    ("F", "glennie", "G9 vanishes", "any(G9(rnd(rng), rnd(rng), rnd(rng)))", "any(G9(rnd(rng, 2), rnd(rng, 2), rnd(rng, 2)))"),
    ("F", "glennie", "exceptional triple", "return scale(2, sub(add(a, b), c))", "return scale(2, sub(add(a, b), scale(2, c)))"),
    ("F", "glennie", "exceptional triple", "return sub(H8(A, B, C, mul, quad), H8(B, A, C, mul, quad))", "return H8(A, B, C, mul, quad)"),
    ("F", "glennie", "exceptional triple", "return T(G8(A, B, C), C) * Fraction(1, 3)", "return T(G8(A, B, C), C) * Fraction(1, 6)"),
    ("F", "glennie", "exceptional triple", "mk((0, 0, 0), e(2), e(4), e(7))", "mk((0, 0, 0), e(2), e(4), e(5))"),
    ("F", "glennie", "special triple", "mk((0, 0, 0), e(1), e(2), minus)", "mk((0, 0, 0), e(1), e(4), minus)"),
    ("F", "glennie", "the 20 intersection numbers", "minus = scale(-1, e(1))", "minus = e(1)"),
    ("F", "glennie", "the 20 intersection numbers", "A2, B2 = mk((0, 0, 0), e(0), e(0), e(3))", "A2, B2 = mk((0, 0, 0), e(0), e(0), e(2))"),
    ("F", "glennie", "G8 vanishes on J3(H)", "G8(rnd(rng, 4), rnd(rng, 4), rnd(rng, 4)) == [0] * 27", "G8(rnd(rng, 8), rnd(rng, 8), rnd(rng, 8)) == [0] * 27"),
    ("F", "glennie", "G8 vanishes on J3(H)", "any(G8(rnd(rng), rnd(rng), rnd(rng)))", "any(G8(rnd(rng, 2), rnd(rng, 2), rnd(rng, 2)))"),
    ("F", "glennie", "Hodge form of the bound", "Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v)", "Fraction(2, 3) * t[i] * t[j] - Fraction(3 * cup3(E, Xs[i], Xs[j]), v)"),
    ("F", "glennie", "Hodge form of the bound", "det(hodge_gram(E, [A, B, C])) ** 2", "det(hodge_gram(E, [A, B, C]))"),
    ("F", "glennie", "second polarisation", "return U(X, U(Ei, Y))", "return U(X, Y)"),
    ("F", "glennie", "second polarisation", "size = Fraction(T(sharp(E), GE), n) ** 2 - Fraction(h(E, GE, GE), n)", "size = T(GE, GE)"),
    ("F", "glennie", "the second polarisation is not", "    P = invertible(rng)\n    E = U(P, ONE)\n    mul, quad", "    P = ONE\n    E = U(P, ONE)\n    mul, quad"),
    ("P", "glennie", "the bound on dense triples", "Fraction(1, 2592)", "Fraction(1, 2592 * 10 ** 9)"),
    ("F", "glennie", "the primitive Gram matrix", "Fraction(2, 3) * t[i] * t[j]", "Fraction(1, 3) * t[i] * t[j]"),
    # nefness of K
    ("F", "minimal", "a cubic l*q", "E[0] = -sum(a * b for a, b in zip(l[1:], E[1:]))", "E[0] = 1 - sum(a * b for a, b in zip(l[1:], E[1:]))"),
    ("F", "minimal", "a cubic l*q", "l[i] * qE[j] + l[j] * qE[i] + 2 * lE * q[i][j]", "l[i] * qE[j] + l[j] * qE[i] + q[i][j]"),
    # regression: the rank test on l = 0 alone cannot see these two
    ("F", "minimal", "the Hessian of l*q equals", "l[i] * qE[j] + l[j] * qE[i] + 2 * lE * q[i][j]", "l[i] * qE[j] + l[j] * qE[j] + 2 * lE * q[i][j]"),
    ("F", "minimal", "the Hessian of l*q is symmetric", "l[i] * qE[j] + l[j] * qE[i] + 2 * lE * q[i][j]", "l[i] * qE[j] + l[i] * qE[j] + 2 * lE * q[i][j]"),
    ("F", "minimal", "the Hessian of l*q equals", "l[i] * qE[j] + l[j] * qE[i] + 2 * lE * q[i][j]", "l[i] * qE[j] + l[j] * qE[i] + lE * q[i][j]"),
    # regression: l(E) = 0 and 1 alone cannot see a power of l(E)
    ("F", "minimal", "the Hessian of l*q equals", "l[i] * qE[j] + l[j] * qE[i] + 2 * lE * q[i][j]", "l[i] * qE[j] + l[j] * qE[i] + 2 * lE ** 2 * q[i][j]"),
    ("F", "minimal", "exceptional divisors", "pt, line = {(0, 0, 0): 1, (1, 1, 1): 1}", "pt, line = {(0, 0, 0): 1, (0, 1, 1): 1, (1, 1, 1): 1}"),
    ("F", "minimal", "controls: K^3", "((pt, (-4, 2)), (line, (-4, 1)))", "((pt, (-4, 1)), (line, (-4, 1)))"),
    ("F", "minimal", "controls: K^3", "(0, 1, 1): -1, (1, 1, 1): -2}", "(0, 1, 1): -1, (1, 1, 1): -1}"),
    ("F", "minimal", "(P^1)^3", "p13 = {(0, 1, 2): 1}", "p13 = {(0, 1, 2): 1, (0, 0, 0): 1, (1, 1, 1): 1, (2, 2, 2): 1}"),
    ("P", "minimal", "minimal Hessian rank", "== a + 2\n        and a + 2 >= 3", "== a + 2\n        and a + 2 >= 4"),
    ("F", "minimal", "minimal Hessian rank", "((1, 0, 0), (0, 4, 0), (1, 1, 0)", "((0, 0, 0), (0, 4, 0), (1, 1, 0)"),
    ("F", "minimal", "Picard numbers", "combinations(range(6), 2)", "combinations(range(8), 2)"),
    ("F", "minimal", "K, K^2, K^3", "[any(X), any(sharp(X)), norm(X) != 0]", "[any(X), any(cross(ONE, X)), norm(X) != 0]"),
    # rank-one families on a full nef cone
    ("F", "fibres", "the classes killed", "for f in (f1, f2) for r in range(27)]", "for f in (f1, f1) for r in range(27)]"),
    ("F", "fibres", "f1 w = f2 w = 0", "f1, f2 = scale(s, move(mk((1, 0, 0)))), move(mk((0, 1, 0)))", "f1, f2 = scale(s, move(mk((1, 0, 0)))), move(mk((0, 0, 1)))"),
    ("F", "fibres", "f1 w = f2 w = 0", "cross(w, w) == scale(-2 * q, e)", "cross(w, w) == scale(2 * q, e)"),
    ("F", "fibres", "f1 + m w", "fp, fm = add(f1, scale(m, w), scale(m * m * q, f2))", "fp, fm = add(f1, scale(m, w), scale(m * q, f2))"),
    ("F", "fibres", "its divisibility", "form = next(l for l in nullspace([f2, w], 27) if odot(l, f1))", "form = next(l for l in nullspace([f2, w], 27) if not odot(l, f1))\n            form = [t + 1 for t in form]"),
    ("F", "fibres", "a linear form grows", "2 * v1 + 2 * m * m * q * v2", "2 * v1 + 2 * m * q * v2"),
    ("F", "fibres", "the family stays", "pair.append(T(add(fp, fm), U(P, ONE)) > 0)", "pair.append(T(sub(fp, fm), U(P, ONE)) > 0)"),
    # lines
    ("F", "lines", "intersection numbers", "s += (-1) ** (d - r) * det(m)", "s += det(m)"),
    ("F", "lines", "intersection numbers", "gram = odot(x, x) * odot(y, y) - odot(x, y) ** 2", "gram = odot(x, x) * odot(y, y)"),
    ("F", "lines", "fourfold numbers", "det([[odot(u, v) for v in vs] for u in vs])", "det([[odot(u, v) ** 2 for v in vs] for u in vs])"),
    ("F", "lines", "the index inequality", "FF = n * (n - 1) * (1 - Fraction(1, a * a))", "FF = n * n * (1 - Fraction(1, a * a))"),
    ("F", "lines", "the index inequality", "LL, LF = d * (d - 1), n * (d - 1)", "LL, LF = d * d, n * (d - 1)"),
    ("F", "lines", "equality only", "return Fraction(d * (a * a - 1), a * a - d)", "return Fraction(d * (a * a - 2), a * a - d)"),
    ("F", "lines", "unit vectors", "Fraction(2, 5) * (1 if i == j else -HALF)", "Fraction(1, 1) * (1 if i == j else -HALF)"),
    ("F", "lines", "28 lines", "3 if k in p else -1", "3 if k in p else 1"),
    ("F", "lines", "pointed Hodge-Riemann", "one[i] * one[j] - top * mixed(", "top * mixed("),
    ("F", "lines", "Hodge index inequality", "mixed([eye(3)] * 3, 3) ** 2 ==", "2 * mixed([eye(3)] * 3, 3) =="),
    # the all-degree optimum
    ("F", "feasible", "the degree-two test", "p.append(((2 * k + h - 4) * t * p[-1]", "p.append(((2 * k + h - 3) * t * p[-1]"),
    ("F", "feasible", "the kernel of the index", "fact(d - 1) ** 2 - fact(d - 2) * fact(d) * (1 - t * t)", "fact(d - 1) ** 2 - fact(d - 2) * fact(d) * (1 - t)"),
    ("F", "feasible", "the split at size R", "BP = bsum(BM, bmul(bcon(-1), BA, BV))", "BP = bsum(BM, bmul(bcon(-1), BV))"),
    ("F", "feasible", "transverse tests", "* sign ** k * odd_factorial(j)", "* odd_factorial(j)"),
    ("F", "feasible", "transverse tests", "bsum(BD, bmul(bcon(-2), BZ))", "bsum(BD, bmul(bcon(-1), BZ), bcon(0))"),
    ("F", "feasible", "pair tests", "c, u, v, p, q = bcon(1), BA, BA, BM, BM", "c, u, v, p, q = bcon(1), BA, BA, bmul(bcon(2), BM), BM"),
    ("F", "feasible", "the clearing factors", "clear = bmul(bcon(2), c, BV,", "clear = bmul(bcon(-2), c, BV,"),
    ("F", "feasible", "the cleared polynomials", "bcon(comb(3, j) * odd_factorial(j))", "bcon(comb(3, j))"),
    ("F", "feasible", "the cleared polynomials", "out *= 2 * i - 1", "out *= i"),
    ("F", "feasible", "the envelope bounds", "mom *= Fraction(2 * j + 1, h - 1 + 2 * j)", "mom *= Fraction(2 * j + 1, h + 2 * j)"),
    ("F", "feasible", "transverse cosines", "Fraction(s * a - 1, a * a - 1)", "Fraction(s * a + 1, a * a - 1)"),
    ("F", "feasible", "a = 7, 14 <= d <= 40", "(m - a) * (a + 1) * Fraction(1, 2 * a), (m + a) * (a - 1)", "(m + a) * (a + 1) * Fraction(1, 2 * a), (m - a) * (a - 1)"),
    # the upper table at cosine 1/7
    ("F", "parity", "the characteristic polynomial", "[[HALF * x for x in r] for r in shift(s, 7)]", "[[HALF * x for x in r] for r in shift(s, 6)]"),
    ("F", "parity", "odd order, even degrees", "s = [[x * (-1) ** (low[i] + low[j]) for", "s = [[x * (-1) ** (0 * low[i] * low[j]) for"),
    ("F", "parity", "odd order: Q is odd", "q = mat(m0, shift(s, -c - 2))", "q = mat(m0, shift(s, -c - 1))"),
    # regression: this adds 4 M0, which keeps every congruence
    ("F", "parity", "Q = (S+7)(S-c)(S-c-2)", "q = mat(m0, shift(s, -c - 2))", "q = mat(m0, shift(s, -c + 2))"),
    ("F", "parity", "even order: M0/2", "(q[i][i] // 4 + low[i]) % 2", "(q[i][i] // 4) % 2"),
    ("F", "parity", "the exponential bound", "Fraction(7, 5) ** k * Fraction(1, fact(k)) for k in range(6)", "Fraction(13, 10) ** k * Fraction(1, fact(k)) for k in range(6)"),
    ("F", "parity", "root tools", "return sum(1 for a, b in zip(s, s[1:]) if a * b < 0)", "return sum(1 for a, b in zip(s, s[1:]) if a * b > 0)"),
    ("F", "parity", "root tools", "if top[0] < 0 or top[0] == 0 and any(top):", "if top[0] == 0 and any(top):"),
    ("F", "parity", "lists of small defect", "box = coefficient_bound(l, g, j, square)", "box = coefficient_bound(l, g, j, square) // 2"),
    ("F", "parity", "the coefficient bound", "b = (l * comb(g, j)) ** 2", "b = (l + comb(g, j)) ** 2"),
    ("F", "parity", "root window", "values(p, [Fraction(5, 2), -1])", "values(p, [Fraction(5, 2), 1])"),
    ("F", "table", "a defect above", "    if delta > LIMIT:\n        return False\n", ""),
    ("F", "parity", "lists of small defect", "top = (delta if l == 1 else delta + Fraction(7, 5)) // 1", "top = (delta if l == 1 else delta) // 1"),
    ("F", "parity", "the lists of defect 2", "e2 = l * (t * t - square) * HALF", "e2 = l * (t * t - square)"),
    ("F", "parity", "defect 4, degree 2", "b * b - 2 * c + b == 4", "b * b - 2 * c - b == 4"),
    ("F", "table", "defects and numbers", "m = 7 * n // (2 * d)", "m = 7 * n // (2 * d) + 1"),
    ("F", "table", "defects and numbers", "if ones.denominator == 1 and 0 <= ones <= d - g:", "if ones.denominator == 1 and 0 <= ones <= 20:"),
    ("F", "table", "each spectrum has", "ones = total + (Fraction(p[1], p[0]) if g else 0)", "ones = total - (Fraction(p[1], p[0]) if g else 0)"),
    ("F", "table", "trace route", "return n % 2 == 1 and k in (0, len(sp[0]) - 1) and abs(t) < n, t", "return n % 2 == 1 and k in (0, len(sp[0]) - 1), t"),
    ("F", "table", "rank route", "return r * (n + diag * diag - 1) > diag * diag * n,", "return r * (n + diag * diag - 1) >= diag * diag * n,"),
    ("F", "table", "unit route", "f = pmul([HALF], forms(m)[1])", "f = pmul([HALF], forms(m)[0])"),
    ("F", "table", "zero-set route", "2 * n - k - tau - 2 * ones * (1 + Fraction(w, 4))", "2 * n - k - tau - ones * (1 + Fraction(w, 4))"),
    ("F", "table", "residue route", "slack = (3 * n * n - trace(sp, pmul(f, f)))", "slack = (n * n - trace(sp, pmul(f, f)))"),
    ("F", "table", "residue route", "positive_on(sp[0], [f[0] + slack] + f[1:]), slack", "True, slack"),
    ("F", "table", "subset route", "margin = 5 * n - 8 * max(0, 6 * k - 1) - t", "margin = 5 * n - 6 * max(0, 6 * k - 1) - t"),
    ("F", "table", "subset route", "size = -((t - 9 * n) // 8)", "size = -((t - 9 * n) // 9)"),
    ("F", "table", "subset route", "margin > 0 and root_window(p) == (True, True), 1", "margin > 0 and root_window(p) == (True, False), 1"),
    ("F", "table", "subset route", "pmul(q, [4, -12, 4])", "pmul(q, [4, -12, 5])"),
    ("F", "table", "the identities", "pmul([8], pmul(nu, [0, -1, 1]))", "pmul([8], pmul(nu, [0, 1, 1]))"),
    # regression: every entry is tied to its certificate, the first one included
    ("P", "table", "every entry of the upper table", "UPPER = (18, 21, 23,", "UPPER = (17, 21, 23,"),
    ("P", "table", "every entry of the upper table", "UPPER = (18, 21, 23,", "UPPER = (18, 20, 23,"),
    ("P", "table", "every entry of the upper table", "164, 186, 212)", "164, 186, 211)"),
    ("P", "table", "every entry of the upper table", "64, 68, 74, 81", "64, 68, 75, 81"),
    ("F", "table", "every entry of the upper table", "    if n <= relative_bound(d - 1, 7): ", "    if n <= relative_bound(d + 1, 7): "),
    ("F", "table", "the table is below", "if floor[d] > u]", "if floor[d] >= u]"),
    ("F", "table", "the floor of R is attained", "21: quadratic_system(6, True, True)", "21: quadratic_system(6, True, False)"),
    ("F", "table", "the floor of R is attained", "return 0 if w == (0, 0) else 1 if w in squares else -1", "return 0 if w == (0, 0) else 1 if u < v else -1"),
    ("F", "table", "no route excludes", "return bool(sps) and all(test(n, m, sp)[0] for sp in sps)", "return bool(sps) and all(test(n, m, sp)[0] or n in (36, 50, 64, 120) for sp in sps)"),
    # relative position
    ("F", "pos", "m_ij = dim gr", "return {(i, j): d[i][j] - d[i + 1][j] - d[i][j + 1] + d[i + 1][j + 1]\n", "return {(i, j): d[i][j] - d[i + 1][j]\n"),
    ("F", "pos", "m_ij = dim gr", "a = rank(meet(P[i], Q[j], n) + p1) - rank(meet(P[i], q1, n) + p1)", "a = rank(meet(P[i], Q[j], n)) - rank(meet(P[i], q1, n))"),
    ("F", "pos", "sum of pos", "return sorted(j - i for (i, j), m in table(P, Q, dim).items()", "return sorted(j + i for (i, j), m in table(P, Q, dim).items()"),
    ("F", "pos", "pos(Q,P)", "anti.append(pos(Q, P) == sorted(-x for x in w))", "anti.append(pos(Q, P) == w)"),
    ("F", "pos", "min pos >= -r", "contained(P[j + r], Q[j])", "contained(Q[j], P[j + r])"),
    ("F", "pos", "min pos >= -r", "trans.append(lhs == (min(w) >= -r))", "trans.append(lhs == (min(w) >= 1 - r))"),
    ("F", "pos", "common splitting", "sorted(y - x for x, y in zip(a, b))", "sorted(x - y for x, y in zip(a, b))"),
    ("F", "pos", "Sym^2", "return [v[0], v[1] + 2 * z * v[0], v[2] + z * v[1] + z * z * v[0]]", "return [v[0], v[1] + 2 * z * v[0], v[2]]"),
    ("F", "pos", "Sym^2", "return [0, 2 * v[0], v[1]]", "return [0, 2 * v[0], v[1] + v[0]]"),
    # regression: a wrong quadratic term keeps the tested flags opposite
    ("F", "pos", "exp(zN) = 1", "v[2] + z * v[1] + z * z * v[0]]", "v[2] + z * v[1] + 2 * z * z * v[0]]"),
    ("F", "pos", "exp(zN) = 1", "v[2] + z * v[1] + z * z * v[0]]", "v[2] + z * v[1] - z * z * v[0]]"),
    ("F", "pos", "exp(zN) = 1", "scale(HALF * z * z, nil(w))", "scale(z * z, nil(w))"),
    # regression: v0 = 0 and 1 alone cannot see a power of v0
    ("F", "pos", "exp(zN) = 1", "v[2] + z * v[1] + z * z * v[0]]", "v[2] + z * v[1] + z * z * v[0] ** 2]"),
    ("F", "pos", "position 0 means", "alt = [[add(v, p[0]) if k else v for k, v in enumerate(p)] for p in P]", "alt = [p[:1] for p in P]"),
    ("F", "pos", "position 0 means", "for _ in range(m))\n", "for _ in range(m) if j != i or i)\n"),
    ("F", "pos", "a chain without jumps", "return chain[0] if all(pos(p, q) == [0] * n for p, q in zip(chain, chain[1:])) else None", "return zero if all(pos(p, q) == [0] * n for p, q in zip(chain, chain[1:])) else None"),
    ("F", "pos", "a chain without jumps", "flag(rand_basis(rng, n), [0, 1, 1, 2])", "flag(rand_basis(rng, n), [0, 0, 0, 0])"),
    ("F", "pos", "the similitude hypothesis", "pull(eye(2), s) == s and", "pull(eye(2), s) == s and q == 1 and"),
    ("F", "pos", "two Hodge arrays", "H1, H2 = [(0, 3), (3, 0)], [(1, 1), (2, 2)]", "H1, H2 = [(0, 3), (3, 0)], [(1, 2), (2, 1)]"),
    ("F", "pos", "extension family", "(Fraction(1, 3), 5)", "(Fraction(1, 3), 0)"),
    ("F", "pos", "on the real axis", "ext(0, 0) == ext(Fraction(1, 2), 0)", "ext(0, 0) == ext(Fraction(1, 2), 1)"),
    ("F", "pos", "closed chains", "for _ in range(3)] + [c[0]]", "for _ in range(3)]"),
    ("F", "pos", "the simplest leg", "line = flag(eye(3), [1, 0, 0])", "line = flag(eye(3), [0, 0, 0])"),
    ("F", "pos", "similitudes", "S, f = [[0, 1], [1, 0]], [[1, 0], [0, q]]", "S, f = [[1, 0], [0, 1]], [[1, 0], [0, q]]"),
    ("F", "pos", "similitudes", "[[1, -2], [2, 1]]", "[[1, 2], [2, 1]]"),
    # the 56-dimensional algebra
    ("F", "cuspalg", "multiplications commute", "return [0] + scale(a, E) + cross(E, X) + [T(E, Z)]", "return [0] + scale(a, E) + jordan(E, X) + [T(add(E, ONE), Z)]"),
    ("F", "cuspalg", "ranks of N", "dia = [mk((1, 0, 0)), mk((1, 1, 0)), ONE]\n    ck(\"ranks", "dia = [mk((1, 0, 0)), mk((1, 1, 1)), ONE]\n    ck(\"ranks"),
    ("F", "metric", "Hodge metric", "return [x - HALF * y for x, y in zip(v, b2)]", "return [x for x, y in zip(v, b2)]"),
    ("F", "opposed", "pos(F, conj F) is the Hodge", "[table(hodge_flag(ONE), hodge_flag(ONE, -1), cmeet) == opp]", "[table(hodge_flag(ONE), hodge_flag(ONE), cmeet) == opp]"),
    ("F", "opposed", "pos(F, conj F) is the same", "    neg = mk((1, -1, -1))\n    ck(", "    neg = mk((1, -1, 0))\n    ck("),
    ("F", "opposed", "opposition fails", "table(hodge_flag(dia[1]), hodge_flag(dia[1], -1), cmeet) != opp", "table(hodge_flag(dia[2]), hodge_flag(dia[2], -1), cmeet) != opp"),
    ("F", "metric", "Hodge-Riemann form", "return x[0] * y[55] - T(x[1:28], y[28:55])", "return x[0] * y[55] + T(x[1:28], y[28:55])"),
    ("F", "metric", "Hodge metric", "Fraction(y, 6)", "Fraction(y, 3)"),
    ("F", "metric", "Hodge metric", "schur[i][j] == -2 * n * g[i][j]", "schur[i][j] == 2 * n * g[i][j]"),
    ("F", "metric", "Hodge metric", "re[i][0] * re[0][j] + im[i][0] * im[j][0]", "re[i][0] * re[0][j] - im[i][0] * im[j][0]"),
    ("F", "cusp1", "limit Hodge numbers", "E = mk([1] * r + [0] * (3 - r))", "E = mk([1] * (r + 1) + [0] * (2 - r))"),
    ("F", "cusp1", "rank 1: the graded pieces", "Hodge structures of weight k\", graded_pure(E, ONE))", "Hodge structures of weight k\", graded_pure(E, mk((0, 0, 0))))"),
    ("F", "cusp1", "rank 1: pos(F,W) is the same", "        zero = mk((0, 0, 0))", "        zero = mk((0, 1, 1))"),
    ("F", "cusp2", "rank 2: the graded pieces", "bar = [r[:56] + [-x for x in r[56:]] for r in G[k + 1 - p]]", "bar = [r[:56] + r[56:] for r in G[k + 1 - p]]"),
    ("F", "cusp2", "rank 2: the graded pieces", "[r.get(n + k, 0) for k in range(n)]", "[r.get(k, 0) for k in range(n)]"),
    ("F", "cusp3", "rank 3: the graded pieces", "out.append(both == hi and", "out.append(both == lo and"),
    ("F", "cusp3", "rank 3: symmetry", "return {(p, 6 - j - p): m for", "return {(p, 5 - j - p): m for"),
    ("F", "cusp1", "rank 1: symmetry", "OFF = {3: 1, 2: 28, 1: 55, 0: 56}", "OFF = {3: 1, 2: 27, 1: 55, 0: 56}"),
    ("F", "cusp2", "limit Hodge numbers", "vs = kers[min(2 * j + l + 1, 4)]", "vs = kers[min(2 * j + l + 2, 4)]"),
    ("F", "cusp2", "limit Hodge numbers", "for w in reversed(W)]", "for w in list(reversed(W))[:1] + list(reversed(W))[:6]]"),
    ("F", "cusp2", "rank 2: symmetry", "return {(p, 6 - j - p): m for", "return {(p, 6 - j): m for"),
    ("F", "cusp3", "limit Hodge numbers", "for j in range(max(0, -l), 4):", "for j in range(max(0, -l), 1):"),
    ("P", "cusp3", "limit Hodge numbers", "3: {(3, 3): 1, (2, 2): 27", "3: {(3, 3): 1, (2, 2): 26"),
    # the Cayley plane
    ("F", "cayley", "27 weights", "(2, 0, -1, 0, 0, 0), (0, 2, 0, -1, 0, 0)", "(2, -1, 0, 0, 0, 0), (0, 2, 0, -1, 0, 0)"),
    ("F", "cayley", "27 weights", "top = (1, 0, 0, 0, 0, 0)", "top = (0, 1, 0, 0, 0, 0)"),
    ("F", "cayley", "Poincare polynomial", "ROST3 = [1, 0, 0, 0, 1, 0, 0, 0, 1]", "ROST3 = [1, 0, 0, 1, 0, 0, 1]"),
    ("F", "cayley", "duality reverses", "return (-w[5], -w[1], -w[4], -w[3], -w[2], -w[0])", "return w"),
    ("F", "cayley", "h is self-adjoint", "(dual(w) in edges[dual(v)])", "(dual(v) in edges[dual(w)])"),
    ("F", "cayley", "degree of the Cayley plane", "n[v] = n.get(v, 0) + x\n", "n[v] = x\n"),
    ("F", "cayley", "primitive classes", "prim = [b[k] - (b[k - 1] if k else 0) for k in range(9)]", "prim = [b[k] for k in range(9)]"),
    ("F", "cayley", "Hodge-Riemann", "cols = [hpow({w: 1}, dim - 2 * k) for w in ws[k]]", "cols = [hpow({w: -1}, dim - 2 * k) for w in ws[k]]"),
    ("F", "cayley", "Hodge-Riemann", "[[c.get(dual(v), 0) for v in ws[k]] for c in cols]", "[[c.get(dual(v), 0) for v in ws[k][::-1]] for c in cols]"),
    ("F", "cayley", "hyperplane section", "y = b[:8] + b[:8][::-1]", "y = b[:8] + b[:7][::-1]"),
    ("F", "cayley", "P(E6/P1) - t P(F4/P4)", "psub(b, [0] + y) == ROST3", "psub(b, y) == ROST3"),
    ("F", "cayley", "[E6/P1] - [F4/P4]", "aff = psub(b, y)", "aff = psub(b, [0] + y)"),
    ("F", "cayley", "|F4(q)|", "order((2, 6, 8, 12), 24)", "order((2, 6, 8, 10), 24)"),
    ("F", "count", "F_2: rank-one", "mul[x][y] = M[a][c] ^ M[J[d]][b]", "mul[x][y] = M[a][c] ^ M[d][b]"),
    ("F", "count", "F_2: projective", "d2, d3, x1 = nrm[x3], nrm[x2], con[mul[x2][x3]]", "d2, d3, x1 = nrm[x2], nrm[x3], con[mul[x2][x3]]"),
    ("F", "count", "F_2: projective", "if mul[x2][x3]:\n                continue", "if mul[x2][x3] and x3 > x2:\n                continue"),
]


def run(index):
    _, group, want, old, new = MUTANTS[index]
    with open(TARGET, encoding="utf-8") as f:
        src = f.read()
    if src.count(old) != 1 or old == new:
        return "invalid", f"pattern occurs {src.count(old)} times"
    space = {"__name__": "mutant"}
    exec(compile(src.replace(old, new), "mutant", "exec"), space)
    res = space["run_group"](group)
    failed = [label for label, _, ok in res if not ok]
    if not failed:
        return "survived", ""
    if all(label.startswith("exception ") for label in failed):
        return "exception-only", failed[0]
    if any(label.startswith(want) for label in failed):
        return "killed", f"{len(failed)} of {len(res)}"
    return "misattributed", "; ".join(failed)


def main():
    argv, jobs = sys.argv[1:], 4
    if argv:
        if len(argv) != 2 or argv[0] != "--jobs" or argv[1] not in ("1", "2", "3", "4"):
            print("usage: mutate_hodge_motives_bridge.py [--jobs 1..4]", file=sys.stderr)
            return 2
        jobs = int(argv[1])
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(run, range(len(MUTANTS))))
    count = {"killed": 0, "survived": 0, "misattributed": 0, "exception-only": 0, "invalid": 0}
    for (kind, group, want, _, _), (state, note) in zip(MUTANTS, results):
        count[state] += 1
        print(f"{state} [{kind}] {group}: {want}{' (' + note + ')' if note else ''}")
    kinds = [sum(1 for m in MUTANTS if m[0] == k) for k in "FP"]
    print(f"{count['killed']}/{len(MUTANTS)} killed, {count['survived']} survivors, {count['misattributed']} misattributed, "
          f"{count['exception-only']} exception-only, {count['invalid']} invalid; {kinds[0]} formula or input mutants, {kinds[1]} claimed-value mutants")
    return 0 if count["killed"] == len(MUTANTS) else 1


if __name__ == "__main__":
    sys.exit(main())
