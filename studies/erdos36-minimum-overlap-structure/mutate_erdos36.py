#!/usr/bin/env python3
"""Mutation test for verify_erdos36.py.

Each mutant changes one place in the verifier or in the data it reads and runs one group of checks.
Killed: the named check returns a false result. Misattributed: only other checks fail.
Exception-only: the group raises before the named check is reported; this is not counted as a kill.
Kind F changes a formula, kind D changes certificate data, kind P changes a claimed value. Kind A repeats edits with which
independent reviewers had passed earlier versions of the verifier: thirteen in the first review, four in the second. The last
five entries, of kind F, belong to further reviews: a cosine without charge, two spellings of a distance from 0 and not from
the centre, simultaneous opposite-sign cosine and sine coefficients, and a centre negated inside the allowance loop.
Usage: mutate_erdos36.py [--jobs N]     1 <= N <= 4
Exit codes: 0 every mutant is killed as named, 1 otherwise, 2 usage error.
"""
import os
import sys
from concurrent.futures import ProcessPoolExecutor

TARGET = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_erdos36.py")
READ = "        return strict_json(handle.read())\n"


def patch(statement):
    return READ, f"        d = strict_json(handle.read())\n    {statement}\n    return d\n"


# (kind, group, start of the check that must fail, old text, new text)
MUTANTS = [
    ("F", "norm", "without a cut-off", "HALF - correlate(c01, vals, c01, vals, t)", "overlap(c01, vals, t)"),
    ("F", "norm", "on [0,1] with integral 1/2", "2 * overlap(c01, vals, t * HALF)", "overlap(c01, vals, t * HALF)"),
    ("F", "norm", "on [0,1] with integral 1/2", "2 * overlap(c01, vals, t * HALF)", "2 * overlap(c01, vals, t)"),
    ("F", "norm", "M_k(A)/n is the overlap", "comp = full & ~mask", "comp = full"),
    ("F", "norm", "M_k(A)/n is the overlap", "(comp << k) & full", "(comp >> k) & full"),
    ("F", "norm", "M(1),...,M(6)", "min(max(max(r) for r in", "min(max(min(r) for r in"),
    ("P", "norm", "M(1),...,M(6)", "[1, 1, 2, 2, 3, 3]", "[1, 1, 2, 2, 3, 4]"),
    ("P", "norm", "M(n)/n is above", "LOWER = Q(3806, 10000)", "LOWER = Q(5001, 10000)"),
    ("F", "knots", "the overlap is affine", "{b - a for a in cuts for b in cuts}", "{b - a for a in cuts[1:] for b in cuts[1:]}"),
    ("F", "knots", "the overlap is affine", "at[a] + w * (at[b] - at[a])", "at[a] + w * w * (at[b] - at[a])"),
    ("F", "knots", "its maximum is attained", "        ks = knots(cuts)\n        at = {k:", "        ks = knots(cuts)[::9]\n        at = {k:"),
    ("F", "knots", "the large-integer product", "pack(a[::-1]) * pack(", "pack(a) * pack("),
    ("F", "knots", "the large-integer product", "pack([d - z for z in a])", "pack(a)"),
    ("F", "knots", "the large-integer product", "width = 2 * d.bit_length() + n.bit_length() + 2", "width = d.bit_length() + 1"),
    ("F", "moments", "int M = 1", "Q(2, 3) + 2 * e * e]", "Q(2, 3) + e * e]"),
    ("F", "moments", "int M = 1", "[1, -2 * e,", "[1, 2 * e,"),
    ("F", "moments", "int M = 1", "4 * (u + v) * HALF * mid ** power", "4 * u * mid ** power"),
    ("F", "moments", "reversal and complement", "overlap(back, vals[::-1], -k)", "overlap(back, vals[::-1], k)"),
    ("F", "moments", "reversal and complement", "overlap(cuts, [1 - z for z in vals], -k)", "overlap(cuts, vals, -k)"),
    ("F", "moments", "if f(-x) = 1 - f(x)", "left + [1 - v for v in left[::-1]]", "left + [1 - v for v in left]"),
    ("F", "moments", "int M cos", "(s * al - al * al - be * be)", "(s * al - al * al + be * be)"),
    ("F", "moments", "int M cos", "abs(ss + s * be)", "abs(ss - s * be)"),
    ("F", "moments", "int M cos", "Q(m, 2) * (Q(2 * i, n) - 1)", "Q(m, 2) * Q(2 * i, n)"),
    ("F", "tables", "the cosine table", "// ((k + 1) * (k + 2))\n                k += 2", "// ((k + 2) * (k + 3))\n                k += 2"),
    ("F", "tables", "the cosine table", "table[turn - i] = -c", "table[turn - i] = c"),
    ("F", "tables", "the enclosure of pi", "4 * arctan_inverse(239)", "4 * arctan_inverse(238)"),
    ("F", "tables", "integrals of positive parts", "if min(u, v) >= rise:", "if max(u, v) >= rise:"),
    ("F", "tables", "integrals of positive parts", "edge += max(u + rise, 0) + max(v + rise, 0)", "edge += 0"),
    ("F", "tables", "integrals of positive parts", "elif max(u, v) + rise <= 0:", "elif min(u, v) + rise <= 0:"),
    ("F", "tables", "integrals of positive parts", "lin * HALF + x * quad * Q(1, 3)", "lin * HALF + x * quad * HALF"),
    ("F", "tables", "integrals of positive parts", "(a * sin_at(m, j) - b * cos_at(m, j))", "(a * sin_at(m, j) + b * cos_at(m, j))"),
    ("F", "tables", "every entry of the cosine table", "table[i] = c\n", "table[i] = c + 5 * (i == 4097)\n"),
    ("F", "tables", "tabulated cell moments", "return sign * total\n\n\n# Each number", "return sign * (total + (1 << 15))\n\n\n# Each number"),
    ("P", "tables", "2/pi is below", "ROOT = Q(6367, 10000)", "ROOT = Q(6366, 10000)"),
    ("P", "tables", "2/pi is below", "PI_HIGH ** 2 < 4 * Q(24675, 10000)", "PI_HIGH ** 2 < 4 * Q(24674, 10000)"),
    ("F", "input", "input: duplicate keys", "if len({k for k, _ in items}) != len(items):", "if not items:"),
    ("F", "input", "input: duplicate keys", "parse_float=refuse, ", ""),
    ("F", "input", "input: duplicate keys", ", parse_constant=refuse", ""),
    ("D", "input", "input: certificates have", *patch("d['lower']['ms'][-1] = 23")),
    ("D", "input", "input: certificates have", *patch("d['localisation']['certs'][4]['q'].append(5)")),
    ("D", "input", "input: certificates have", *patch("d['lower']['certs'][4]['p'][1] = -(1 << 32)")),
    ("D", "input", "input: the step functions", *patch("d['even']['D'] = -d['even']['D']")),
    ("D", "input", "input: the step functions", *patch("d['wall']['f'][3].pop()")),
    ("D", "input", "input: finite mixtures", *patch("d['mixtures'].append(d['mixtures'][0])")),
    ("D", "input", "input: finite mixtures", *patch("d['mixtures'][5]['dual'].pop()")),
    ("D", "input", "input: finite mixtures", *patch("d['mixtures'][5]['dual'][0] = [46, 1808]")),
    ("D", "input", "input: pair tables", *patch("d['psd_pair'][3][2][1] *= -1")),
    ("D", "input", "input: pair tables", *patch("d['pairs'].append(d['pairs'][0])")),
    ("F", "input", "input: no pair table", "x[i][i] = HALF\n", "x[i][i] = Q(1)\n"),
    ("D", "input", "input: no pair table", *patch("d['psd_pair'].append([0, 0, [1, 2]])")),
    ("F", "input", "input: each of 30 damaged copies", "all(a[0] != b[0] for a, b in combinations(e[\"support\"], 2))", "True"),
    ("F", "input", "input: each of 30 damaged copies", "and len(set(z[1:-1])) == ARITY[z[0]] and ratio(z[-1])", "and ratio(z[-1])"),
    ("F", "input", "input: each of 30 damaged copies", "return type(x) is int and low <= x <= high", "return low <= x <= high"),
    ("F", "enclosures", "Lemma 4: constant and slope", "Q(2 * u2 * one, 3)", "Q(2 * u2 * one, 3) + 1"),
    ("F", "enclosures", "Lemma 4: the errors of all", "a = sign * (4 * p[i] << (GUARD + COEF)) // (m * PI)", "a = sign * (4 * p[i] << (GUARD + COEF)) // (m * (PI + (1 << 46)))"),
    ("F", "enclosures", "Lemma 4: the integral of psi_+", 'p, ce["q"], ms, -2, 2)', 'p, ce["q"], ms, -2, 1)'),
    ("F", "enclosures", "Lemma 4: the integral of (lam - Phi)_+", "cosines, sines, ms, -1, 1)", "cosines, sines, ms, -1, 0)"),
    ("F", "enclosures", "Lemma 4: V(omega)", "- bath - omega * mass", "- omega * mass"),
    ("D", "lower", "lower bound: multipliers off", *patch("d['lower']['certs'][7]['p'][5] = 1")),
    ("D", "lower", "lower bound: the tree covers", *patch("d['lower']['tree'].pop()")),
    ("D", "lower", "lower bound: the tree covers", *patch("d['lower']['tree'][-1] = (d['lower']['tree'][-1] + 9) % 45")),
    ("D", "lower", "lower bound: the tree covers", *patch("d['lower']['certs'][3]['u'][0] += 1 << 24")),
    ("D", "lower", "lower bound: the tree covers", *patch("d['lower']['certs'][11]['p'][3] -= 1 << 27")),
    ("D", "lower", "lower bound: the tree covers", *patch("d['lower']['certs'][20]['c'][1] += 1 << 24")),
    ("D", "lower", "lower bound: the tree covers", *patch("d['lower']['certs'][5]['u'][3] += 1 << 25")),
    ("P", "lower", "lower bound: the tree covers", "LOWER = Q(3806, 10000)", "LOWER = Q(3807, 10000)"),
    ("F", "lower", "lower bound: the tree covers", "a = sign * (4 * p[i]", "a = sign * (2 * p[i]"),
    ("F", "lower", "lower bound: the tree covers", "a -= 2 * p[i] * z[0]", "a -= p[i] * z[0]"),
    ("F", "lower", "lower bound: the tree covers", "u1 * one + 4 * u2 * c[0]", "u1 * one + 2 * u2 * c[0]"),
    ("P", "lower", "lower bound: 45 certificates", "(45, 45, 45, 203, 0)", "(45, 45, 45, 202, 0)"),
    ("F", "lower", "lower bound: the inequalities hold for the best", "[Q(-2 * u2, one)]", "[Q(2 * u2, one)]"),
    ("F", "lower", "lower bound: the inequalities hold for the best", 'p, ce["q"], ms, -2, 2)', 'p, ce["q"], ms, -2, 0)'),
    ("F", "lower", "lower bound: the leaves have exact", "mid = (lo + hi) * HALF\n        stack", "mid = (lo + hi) * HALF\n        hi -= Q(1, 1 << 90)\n        stack"),
    ("F", "lower", "lower bound: the leaves have exact", "ROOT = Q(6367, 10000)", "ROOT = Q(6368, 10000)"),
    ("F", "lower", "lower bound: every box minimum", "Q(ce[\"g\"][i], 1 << COEF) * HALF * Q(weights", "Q(ce[\"g\"][i], 1 << COEF) * Q(weights"),
    ("P", "lower", "lower bound: the smallest margin", "LOWER = Q(3806, 10000)", "LOWER = Q(38059, 100000)"),
    ("F", "lower", "lower bound: the integral of (lam - Phi)_+", "cosines, sines, ms, -1, 1)", "cosines, sines, ms, -1, 0)"),
    ("F", "lower", "lower bound: the integral of (lam - Phi)_+", "cosines, sines, ms, -1, 1)", "cosines, sines, ms, 0, 1)"),
    ("F", "lower", "lower bound: the integral of (lam - Phi)_+", '(ce["u"][3] << COEF) + rounding, -slope', '(ce["u"][3] << COEF) + rounding, slope'),
    ("F", "lower", "lower bound: the tree covers", "Q(2 * u2 * one, 3)", "Q(4 * u2 * one, 3)"),
    ("F", "lower", "lower bound: the tree covers", "const -= Q(2 * u2 * c[0] ** 2, one)", "const += Q(2 * u2 * c[0] ** 2, one)"),
    ("F", "lower", "lower bound: each certified inequality", "const += Q(p[i] * (z[0] ** 2 + z[1] ** 2), one)", "const -= Q(p[i] * (z[0] ** 2 + z[1] ** 2), one)"),
    ("F", "lower", "lower bound: the box minimum", "total -= max(worst)", "total -= min(worst)"),
    ("F", "lower", "0.3806 lies above", "< LOWER < WETCH < TABLE_LOWER", "< LOWER > WETCH < TABLE_LOWER"),
    ("P", "antisymmetric", "antisymmetric class: every leaf", "ANTI = Q(41, 100)", "ANTI = Q(43, 100)"),
    ("F", "antisymmetric", "antisymmetric class: every leaf", "Q(0) if zero_c1 else ROOT", "ROOT"),
    ("D", "antisymmetric", "antisymmetric class: every leaf", *patch("d['antisymmetric']['certs'][0]['u'][2] = 0")),
    ("D", "antisymmetric", "antisymmetric class: 5 certificates", *patch("p = d['antisymmetric']; p['certs'][3] = p['certs'][4]")),
    ("D", "antisymmetric", "antisymmetric class: 5 certificates", *patch("t = d['antisymmetric']['tree']; t[t.index(4)] = 3")),
    ("F", "antisymmetric", "antisymmetric class: the leaves have exact", "[(lo, mid)] + b[d + 1:]", "[(lo, mid - Q(1, 1 << 60))] + b[d + 1:]"),
    ("F", "antisymmetric", "antisymmetric class: every box minimum", "deviation(ce, weights, i, lo), deviation(ce, weights, i, hi)]", "deviation(ce, weights, i, lo)]"),
    ("P", "antisymmetric", "antisymmetric class: the smallest margin", "ANTI = Q(41, 100)", "ANTI = Q(4099, 10000)"),
    ("P", "antisymmetric", "antisymmetric class: 0.41 exceeds", "ANTI = Q(41, 100)", "ANTI = Q(38, 100)"),
    ("P", "localisation", "localisation: every resolved leaf", "LOCAL = Q(38089, 100000)", "LOCAL = Q(38200, 100000)"),
    ("D", "localisation", "localisation: every resolved leaf", *patch("t = d['localisation']['tree']; t[t.index(10 ** 6)] = 0")),
    ("D", "localisation", "localisation: the unresolved boxes", *patch("d['localisation']['tree'] = [10 ** 6]")),
    ("P", "localisation", "localisation: the unresolved boxes", '"c1": (Q(375, 1000)', '"c1": (Q(380, 1000)'),
    ("P", "localisation", "localisation: the unresolved boxes", '"d1": (Q(-75, 10000)', '"d1": (Q(-76, 10000)'),
    ("D", "localisation", "localisation: 19 certificates", *patch("p = d['localisation']; p['certs'].append(p['certs'][0])")),
    ("D", "localisation", "localisation: their hull", *patch("t = d['localisation']['tree']; i = t.index(10 ** 6); t[i:i + 1] = [-1, 10 ** 6, 10 ** 6]; k = len(t) - 1 - t[::-1].index(18); t[k] = 10 ** 6")),
    ("P", "localisation", "localisation: the threshold", "LOCAL = Q(38089, 100000)", "LOCAL = Q(38060, 100000)"),
    ("D", "upper", "upper bound: heights in [0,1]", *patch("d['upper']['a'][500] += 1")),
    ("D", "upper", "upper bound: the maximum over all shifts of", *patch("a = d['upper']['a']; a[:] = a[1:] + a[:1]; a[3], a[-3] = a[-3], a[3]; a.sort()")),
    ("F", "upper", "upper bound: the largest overlap", "return Q(2 * top, len(a) * d * d)", "return Q(top, len(a) * d * d)"),
    ("P", "upper", "upper bound: the maximum over all shifts of", "UPPER_EXACT = Q(8633597276311755431699483", "UPPER_EXACT = Q(8633597276311755431699484"),
    ("P", "upper", "upper bound: the maximum over all shifts is", "UPPER_CLAIM = Q(380882362, 10 ** 9)", "UPPER_CLAIM = Q(380882361, 10 ** 9)"),
    ("P", "upper", "upper bound: the witness does not reach", 'TABLE_UPPER < Q("0.380854837") < top),', 'TABLE_UPPER < Q("0.380854836") < top),'),
    ("P", "upper", "every decimal quoted", '(TABLE_UPPER, "0.380854837")', '(TABLE_UPPER, "0.380854836")'),
    ("P", "upper", "every decimal quoted", '(top, "0.380882362")', '(top, "0.380882363")'),
    ("F", "upper", "every decimal quoted", '(PREFIX_1996[0], "0.382003")', '(PREFIX_1996[0], "0.382002")'),
    ("P", "upper", "the decimal expansions", '"0.3807185192272369"', '"0.38071851927"'),
    ("P", "upper", "even witness: the maximum", "EVEN_CLAIM = Q(380907440, 10 ** 9)", "EVEN_CLAIM = Q(38091, 100000)"),
    ("D", "upper", "even witness: 160 legal", *patch("a = d['even']['a']; k = len(a) // 2; a[k] -= 1; a[k + 9] += 1")),
    ("D", "upper", "the best witness is not even", *patch("d['upper'] = d['even']")),
    ("P", "upper", "lower bound < upper bound", "LOWER = Q(3806, 10000)", "LOWER = Q(3812, 10000)"),
    ("D", "mixtures", "mixtures: probability weights", *patch("d['mixtures'][3]['support'][0][1][0] += 1")),
    ("D", "mixtures", "mixtures: probability weights", *patch("e = d['mixtures'][2]['support']; e.append([e[0][0], [1, 9]]); e[0][1] = [1, 3]; e[0][1] = [4 * 9 - 4 * 1, 81]")),
    ("F", "mixtures", "mixtures: the largest expected overlap", "Q(*w) * (a + b) * HALF", "Q(*w) * a"),
    ("D", "mixtures", "mixtures: the dual weights", *patch("e = d['mixtures'][4]['dual']; e[0], e[4] = e[4], e[0]")),
    ("F", "mixtures", "mixtures: n = 2 by hand", "Q(3, 4) * (a + b) + Q(1, 4) * (c + e)", "Q(1, 4) * (a + b) + Q(3, 4) * (c + e)"),
    ("P", "mixtures", "mixtures: 3/8 < 0.379005", "MOSER = Q(356393, 10 ** 6)", "MOSER = Q(292893, 10 ** 6)"),
    ("D", "pairs", "n = 4, 5, 6: pair bounds", *patch("d['pairs'][4]['x'][0][2][0] += 1")),
    ("F", "pairs", "n = 4, 5, 6: pair bounds", "all(sum(r) == n * HALF for r in x)", "all(sum(r) == n for r in x)"),
    ("D", "pairs", "n = 5: a point with all pair", *patch("d['psd_pair'][4][2][0] += 1")),
    ("F", "pairs", "n = 5: a point with all pair", "[[v - Q(1, 4) for v in r] for r in x]", "[[v - Q(2, 7) for v in r] for r in x]"),
    ("D", "pairs", "n = 5: the same covariance", *patch("d['psd_pair'][4][2][0] += 1")),
    ("F", "pairs", "n = 5: the same covariance", "a[i][j] * a[k][k] - a[i][k] * a[k][j]", "a[i][j] * a[k][k] + a[i][k] * a[k][j]"),
    ("F", "pairs", "the elimination test", "if any(a[k][j] != 0 for j in range(k, n)):", "if n < 0:"),
    ("F", "pairs", "the elimination test", "        if d < 0:\n", "        if d <= 0:\n"),
    ("D", "pairs", "n = 4, 5, 6: the listed values", *patch("d['pairs'][1]['value'][0] += 1")),
    ("D", "pairs", "n = 5: every dual row", *patch("r = d['pairs'][3]['dual'][3]; r[2] = r[3]")),
    ("F", "pairs", "n = 5: its value is 111089/70000", "sum(HALF - x[i][i + k] for i in range(size - k))", "sum(HALF - x[i][i + k] * HALF for i in range(size - k))"),
    ("D", "pairs", "n = 5: the triple facets force", *patch("e = [z for z in d['pairs'] if 'dual' in z][0]; e['mu'][2][0] += 1")),
    ("F", "pairs", "n = 5: the triple facets force", "add(a, c, w)", "add(a, c, -w)"),
    ("F", "pairs", "n = 5: the pair point violates", "return a + b + c - HALF, HALF - a - b + c, HALF - a - c + b, HALF - b - c + a", "return a + b + c, 1 - a - b + c, 1 - a - c + b, 1 - b - c + a"),
    ("D", "pairs", "n = 5: 27/17 is attained", *patch("d['pairs'][3]['x'][0][2][0] += 1")),
    ("D", "pairs", "n = 6: triple facets allow", *patch("d['pairs'][5]['x'] = d['pairs'][4]['x']")),
    ("F", "triple", "f(1-h) <= f(1-g)", "a * (1 - b) + b * (1 - c) for a", "a * (1 - b) + a * b * (1 - c) * b * 0 for a"),
    ("F", "triple", "M(x+y) <= M(x) + M(y)", "overlap(cuts, vals, s * x) + overlap(cuts, vals, s * y)", "overlap(cuts, vals, s * x)"),
    ("F", "triple", "the inequality fails", "fail = overlap(cuts, vals, Q(3, 2) - HALF)", "fail = overlap(cuts, vals, Q(3, 2) + HALF)"),
    ("D", "wall", "wall: probability weights", *patch("d['wall']['f'][4][30] += 1")),
    ("D", "wall", "wall: probability weights", *patch("d['wall']['weights'][2] *= -1")),
    ("D", "wall", "wall: all functions share", *patch("f = d['wall']['f'][6]; f[20], f[40] = f[40] - 900, f[20] + 900")),
    ("F", "wall", "wall: all functions share", "pins = [moments([2], f, d)", "pins = [moments([4], f, d)"),
    ("D", "wall", "wall: the averaged overlap", *patch("w = d['wall']['weights']; w[0], w[-1] = w[-1], w[0]")),
    ("D", "wall", "wall: the averaged overlap", *patch("d['wall']['weights'] = [1] * len(d['wall']['f'])")),
    ("F", "wall", "wall: the averaged overlap", "scale = Q(1, n * d * d * total)", "scale = Q(2, n * d * d * total)"),
    ("P", "wall", "wall: the averaged overlap", "WALL = Q(38072, 100000)", "WALL = Q(38071, 100000)"),
    ("D", "wall", "wall: its maximum is", *patch("w = d['wall']['weights']; w[0] += 1; w[1] -= 1")),
    ("D", "wall", "wall: 30 functions", *patch("p = d['wall']; p['weights'] = [2 * w for w in p['weights']]")),
    ("F", "wall", "wall: every single function", "single = min(max(m.values()) for m in over)", "single = min(min(m.values()) for m in over)"),
    ("F", "wall", "wall: the certificates for three moments", "both, max(mean), LOCAL, n)", "both, max(mean) - Q(1, 100), LOCAL, n)"),
    ("P", "wall", "wall: it lies below", "WALL = Q(38072, 100000)", "WALL = Q(38077, 100000)"),
    # the edits of the first review
    ("A", "lower", "lower bound: every box minimum", "if weights[i] < 0:", "if weights[i] > 0:"),
    ("A", "localisation", "localisation: every box minimum", "if weights[i] < 0:", "if weights[i] > 0:"),
    ("A", "enclosures", "Lemma 4: the errors of all", "rounding += 4", "rounding += 0"),
    ("A", "tables", "integrals over given intervals", "8 * size * len(runs)", "0 * size * len(runs)"),
    ("A", "upper", "even witness: the maximum", *patch("a = d['even']['a']; a[16] += 10 ** 7; a[-17] += 10 ** 7; a[17] -= 10 ** 7; a[-18] -= 10 ** 7")),
    ("A", "mixtures", "mixtures: probability weights", *patch("d['mixtures'][0]['support'][0][0].extend([1] * 8)")),
    ("A", "antisymmetric", "antisymmetric class: 5 certificates", *patch("c = d['antisymmetric']['certs']; c.append(c[0])")),
    ("A", "pairs", "n = 5: every dual row", *patch("d['pairs'][3]['dual'][-1][0] = 'slope'")),
    ("A", "pairs", "n = 5: the triple facets force", *patch("d['pairs'][3]['dual'][-1][0] = 'slope'")),
    ("A", "pairs", "the elimination test", "        if d < 0:\n", "        if d < -1:\n"),
    ("A", "wall", "wall: the box B", "Q(3898434, 10 ** 7)", "Q(3898440, 10 ** 7)"),
    ("A", "wall", "wall: 30 functions", *patch("d['wall']['weights'][0] += 1")),
    ("A", "wall", "wall: its maximum is", *patch("d['wall']['weights'][0] += 1")),
    ("A", "localisation", "localisation: the threshold", "LOCAL = Q(38089, 100000)", "LOCAL = Q(380885, 1000000)"),
    ("A", "localisation", "localisation: the smallest margin", "LOCAL = Q(38089, 100000)", "LOCAL = Q(380885, 1000000)"),
    ("A", "lower", "lower bound: the leaves have exact", "[(mid, hi)]", "[(mid + (hi - mid) * Q(1, 1 << 25), hi)]"),
    ("A", "localisation", "localisation: the leaves have exact", "[(mid, hi)]", "[(mid + (hi - mid) * Q(1, 1 << 25), hi)]"),
    ("A", "enclosures", "Lemma 4: the integral of psi_+", 'p, ce["q"], ms, -2, 2)', 'p, ce["q"], ms, -1, 2)'),
    ("A", "enclosures", "Lemma 4: a psi that is positive only", 'p, ce["q"], ms, -2, 2)', 'p, ce["q"], ms, -1, 2)'),
    # edits with which a second review had passed the next version
    ("A", "lower", "lower bound: this sum stays below", "(Q(2 * lam, n) - charge)", "(Q(2 * lam, n) + charge)"),
    ("A", "wall", "wall: the radius is at least", "    error = moment_radius(n)\n    close", "    error = -moment_radius(n)\n    close"),
    ("A", "tables", "reference cosine and sine", "return sign * total\n\n\ndef fine_sin", "return sign * (total + 1024)\n\n\ndef fine_sin"),
    ("A", "tables", "reference pi", "    return low.__floor__()\n", "    return high.__ceil__() + 2\n"),
    ("A", "enclosures", "Lemma 4: the value of pi", "    return low.__floor__()\n", "    return high.__ceil__() + 2\n"),
    # and changes of the same kind
    ("F", "tables", "reference pi", "FINE_PI = fine_pi()", "FINE_PI = fine_pi() + 3"),
    ("F", "tables", "reference pi", "FINE_PI = fine_pi()", "FINE_PI = fine_pi() - 2"),
    ("F", "enclosures", "Lemma 4: the value of pi", "FINE_PI = fine_pi()", "FINE_PI = fine_pi() + 3"),
    ("F", "tables", "reference cosine and sine", "fine_cos(2 * top - bottom, 2 * bottom)", "fine_cos(2 * top + bottom, 2 * bottom)"),
    ("F", "tables", "reference cosine and sine", "    odd = 4 * top > bottom\n", "    odd = 4 * top > bottom\n    sign *= 1 if 3 * top != bottom else 2\n"),
    ("F", "tables", "reference table", "first = [fine_cos(i, turn) for i", "first = [fine_cos(i, turn) + 300 * (i == 5000) for i"),
    ("F", "lower", "lower bound: this sum stays below", "* MOMENT_ERROR + Q(2 * rounding, n)", "* MOMENT_ERROR + Q(rounding, n)"),
    ("F", "lower", "lower bound: this sum stays below", "* MOMENT_ERROR + Q(2 * rounding, n)", "* 0 + Q(2 * rounding, n)"),
    ("F", "lower", "lower bound: the allowance for the errors", "in points)\n    return centre - error, centre + error", "in points)\n    return centre + error, centre - error"),
    ("F", "lower", "lower bound: the allowance for the errors", "+ 2 * abs(w) * abs(t - Q(c, 1 << COEF))) * error", "+ abs(w) * abs(t - Q(c, 1 << COEF))) * error"),
    ("F", "lower", "lower bound: the allowance for the errors", "* error + abs(w) * error ** 2\n", "* error\n"),
    ("F", "lower", "lower bound: the allowance for the errors", "sum(share * moment_allowance(", "sum(0 * moment_allowance("),
    ("F", "lower", "lower bound: the allowance for the errors", "return n * MOMENT_ERROR", "return -n * MOMENT_ERROR"),
    ("F", "wall", "wall: the radius is at least", "return n * MOMENT_ERROR", "return -n * MOMENT_ERROR"),
    ("F", "wall", "wall: the radius is at least", "return n * MOMENT_ERROR", "return 0 * MOMENT_ERROR"),
    ("F", "wall", "wall: the radius is at least", "abs(y - c) + error < Q(1, 10 ** 7)", "abs(y - c) - error < Q(1, 10 ** 7)"),
    ("F", "wall", "wall: the radius is at least", "faces, strict=True)) - error", "faces, strict=True)) + error"),
    ("P", "upper", "Theorem 4 lies between", "GEORGIEV, HAUGLAND = Q(380924, 10 ** 6)", "GEORGIEV, HAUGLAND = Q(380882, 10 ** 6)"),
    ("P", "upper", "Theorem 4 lies between", "Q(3809268534330870, 10 ** 16)", "Q(3809270534330870, 10 ** 16)"),
    ("P", "upper", "every decimal quoted", "Q(382003, 10 ** 6))", "Q(382004, 10 ** 6))"),
    ("D", "upper", "the best witness: max", *patch("a = d['upper']['a']; a[:] = [(x + y) // 2 for x, y in zip(a, a[::-1])]")),
    ("P", "upper", "the best witness is above", 'Q("0.0000275")', 'Q("0.0000276")'),
    # a third review: the charge of the cosines, and the distance from a centre that is not 0
    ("F", "lower", "lower bound: this sum stays below", "charge = sum(abs(a) + abs(b) for a, b", "charge = sum(abs(b) for a, b"),
    ("F", "lower", "lower bound: the allowance for the errors", "abs(t - Q(c, 1 << COEF))) * error", "abs(t)) * error"),
    ("F", "lower", "lower bound: the allowance for the errors", 'ce["c"], y, strict=True):\n', 'ce["c"], y, strict=True):\n        c = 0\n'),
    # and simultaneous opposite-sign coefficients, and a centre negated inside the loop
    ("F", "lower", "lower bound: this sum stays below", "for a, b in zip(cosines, sines, strict=True)) * MOMENT_ERROR", "for a, b in zip(cosines, sines, strict=True) if a + b) * MOMENT_ERROR"),
    ("F", "lower", "lower bound: the allowance for the errors", 'ce["c"], y, strict=True):\n        total +=', 'ce["c"], y, strict=True):\n        c = -c\n        total +='),
]


def attempt(index):
    kind, group, label, old, new = MUTANTS[index]
    with open(TARGET, encoding="utf-8") as handle:
        source = handle.read()
    if source.count(old) != 1 or old == new:
        return "invalid", source.count(old)
    space = {"__name__": "mutant", "__file__": TARGET}
    try:
        exec(compile(source.replace(old, new), "mutant", "exec"), space)
        rows = space["GROUPS"][group](space["load"]())
    except Exception as error:  # reported as its own outcome, never as a kill
        return "exception-only", type(error).__name__
    named = [bool(ok) for text, ok in rows if text.startswith(label)]
    if len(named) != 1:
        return "invalid", len(named)
    failed = sum(not ok for _, ok in rows)
    if not named[0]:
        return "killed", failed
    return ("misattributed", failed) if failed else ("survived", 0)


def main():
    argv = sys.argv[1:]
    if argv and not (len(argv) == 2 and argv[0] == "--jobs" and argv[1] in ("1", "2", "3", "4")):
        print("usage: mutate_erdos36.py [--jobs 1..4]", file=sys.stderr)
        return 2
    with ProcessPoolExecutor(max_workers=int(argv[1]) if argv else 4) as pool:
        results = list(pool.map(attempt, range(len(MUTANTS))))
    for i, ((kind, group, label, _, _), (state, extra)) in enumerate(zip(MUTANTS, results), 1):
        print(f"{state} [{kind}] {group}: {label} (mutant {i}, {extra})")
    count = {s: sum(r[0] == s for r in results) for s in ("killed", "survived", "misattributed", "exception-only", "invalid")}
    print(", ".join(f"{v} {k}" for k, v in count.items()) + f"; {len(MUTANTS)} mutants")
    return 0 if count["killed"] == len(MUTANTS) else 1


if __name__ == "__main__":
    sys.exit(main())
