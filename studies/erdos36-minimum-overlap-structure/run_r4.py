#!/usr/bin/env python3
"""Reproducibility runner.

Usage: run_r4.py --write [--jobs N]   run everything, write R4_RECEIPT.json and SHA256SUMS.txt
       run_r4.py --check [--jobs N]   run everything again and compare with these two files
Source and text gate (every number in its own statement), usage tests, the verifier in three interpreter modes, then the mutation test. At most N workers
(1..4, default 2) compute at a time; N does not influence the receipt. Exit codes: 0 success, 1 failure, 2 usage error.
"""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY, MUTATE, SELF, DATA = "verify_erdos36.py", "mutate_erdos36.py", "run_r4.py", "erdos36_certificates.json"
PAPER, RECEIPT, SUMS = "MANUSCRIPT.md", "R4_RECEIPT.json", "SHA256SUMS.txt"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
IMPORTS = {"os", "sys", "re", "ast", "json", "hashlib", "random", "subprocess", "itertools", "fractions", "concurrent.futures"}
MATH = {"gcd", "isqrt"}
# names of tools and host paths, split so that this file passes its own gate
WORDS = ["/ho" + "me/", "/Us" + "ers/", "clau" + "de", "anthro" + "pic", "ope" + "nai", "gp" + "t-", "gemi" + "ni",
         "as" + "tra", "cod" + "ex", "op" + "us", "mis" + "tral", "vi" + "be", "qw" + "en"]
TRACKER = r"\b(?:lp" + r"i|so" + r"p|ex" + r"p|aud" + r"it)-\w*\d"
BAD = ["assert x", "x = 1.5", "x = 2j", "x = a / b", "x /= 2", "x = float(1)", "x = complex(1)", "import socket", "import math",
       "from math import sqrt", "from socket import socket", "x = 1e3", "eval('1')"]
# ---- numbers in the texts. name: (value, or half-open interval that contains it), evidence. The evidence is a part of the label
# of a check of the verifier, or, for a number that is only reported, "source [k]" with the entry of the reference list.
LISTED = "the largest expected overlap is the listed value"
PI = Fraction(31415926535, 10 ** 10), Fraction(31415926536, 10 ** 10)  # pi lies between these
SOURCES = {
    "lower": ("3806/10000", "every leaf is certified at 0.3806"),
    "anti": ("41/100", "every leaf is certified at 0.41"),
    "local": ("38089/100000", "the threshold is 0.38089"),
    "upper": ("8633597276311755431699483/22667359117774297025740800", None),
    "even": ("4604888387070102497298769/12089258196146291747061760", None),
    "wall": ("214325472665603890063/562949953421312000000", None),
    "hull_e": ("3/512", "their hull is [0,3/512] x"),
    "hull_a0": ("961417/2560000", "x [961417/2560000,515727/1280000] x"),
    "hull_a1": ("515727/1280000", "x [961417/2560000,515727/1280000] x"),
    "hull_b0": ("19101/2560000", "x [-19101/2560000,19101/1280000]"),
    "hull_b1": ("19101/1280000", "x [-19101/2560000,19101/1280000]"),
    "centre": ("3898434/10000000", "the centre (0, 0.3898434, 0)"),
    "margin": ("242/100 249/100", "the smallest margin lies between 2.42*10^-7 and 2.49*10^-7"),
    "mass": ("1000001/1000000", "at most 1.000001"),
    "tight": ("4/10000", "one is tight up to 0.0004"),
    "apart": ("24239131713/68719476736", None),
    "single": ("30107555103851/70368744177664", None),
    "v2": ("3/4", LISTED), "v4": ("47/36", LISTED), "v7": ("991/452", LISTED),
    "v5": ("27/17", "27/17 is attained with triple facets, and by a mixture"),
    "v6": ("411/218", "below the mixture value 411/218"),
    "v8": ("2333/936", LISTED),
    "v8n": ("2333/7488", "2333/7488 < 0.31157"),
    "pair4": ("13/10", "allow 13/10, 19/12, 15/8"), "pair5": ("19/12", "allow 13/10, 19/12, 15/8"), "pair6": ("15/8", "allow 13/10, 19/12, 15/8"),
    "psd5": ("111089/70000", "its value is 111089/70000, below 27/17"),
    "tri6": ("111/59", "triple facets allow 111/59"),
    "table_low": ("38076031/100000000", "source [6]"),
    "table_up": ("380854836204745776345931/1000000000000000000000000", "source [6]"),
    "kirschenman": ("38059/100000", "source [6]"),
    "sonny": ("3806434808813632/10000000000000000", "source [6]"),
    "sonny_h": ("6/1000", "source [6]"),
    "wetch": ("380627425/1000000000", "source [8]"),
    "white": ("379005/1000000", "source [5]"),
    "moser": ("356393/1000000 356394/1000000", "source [2]"),
    "haugland_1996": ("382002/1000000 382003/1000000", "source [4]"),
    "haugland_2016": ("3809268534330870/10000000000000000", "source [4]"),
    "georgiev": ("380924/1000000", "source [7]"),
}
SOURCES = {k: ([Fraction(z) for z in v.split()], e or v) for k, (v, e) in SOURCES.items()}
SOURCES["root"] = [Fraction(2 * p.denominator, p.numerator) for p in PI[::-1]], "2/pi is below the root bound 0.6367"
SOURCES["curve"] = [p * p * Fraction(1, 4) for p in PI], "pi^2/4 below 2.4675"
SOURCES["behind"] = [(SOURCES["upper"][0][0] - SOURCES["table_up"][0][0]) * 10 ** 5], "above the public upper bound by more than 2.75*10^-5"
for n_steps, v_n in ((2, "3/4"), (3, "1"), (4, "47/36"), (5, "27/17"), (6, "411/218"), (7, "991/452")):
    SOURCES[f"v{n_steps}n"] = [Fraction(v_n) * Fraction(1, n_steps)], LISTED
# Statements. A number is written {source:relation digits}:
#   up d     an upper bound: above the value, and the least such decimal with d digits
#   down d   a lower bound or the beginning of an expansion: not above the value, and the largest such decimal with d digits
#   is d     the value itself, with d digits        is     the value itself, as a reduced fraction
# Everything else in a statement, the comparison signs included, is literal text. Each statement occurs exactly once.
PAPER_TEXT = """
| **Theorem 1.** μ > {lower:is 4} | N0
| **Theorem 2.** If ∫ f cos πx = 0 then max M_f > {anti:is 2}. This
| **Theorem 3.** If max M_f ≤ {local:is 5} then,
(E, a₂, b₂) ∈ [0, {hull_e:up 3}] × [{hull_a0:down 3}, {hull_a1:up 3}] × [−{hull_b0:up 4}, {hull_b1:up 3}] |
| **Theorem 4.** μ < {upper:up 9}, by an explicit step function that is not even |
contains a pair with sup M ≤ V₈/8 = {v8n:is} < {v8n:up 4} |
Let B be a certain box of half-width 10⁻⁶ in the low moments.
with low moments in B contains a pair with sup M < {wall:up 5}. So no single convex relaxation that is valid throughout B proves {wall:up 5} |
lists {table_low:is 8} < μ and μ ≤ {table_up:is 24}, so μ < {table_up:up 9}.
An earlier public lower bound is {wetch:is 9}, due to J. Wetch and recorded in [8]. White's published bound is {white:is 6} [5].
In Theorem 1 the smallest margin is above {margin:down 2}·10⁻⁷, and every ∫ψ₊ is below {mass:is 6}.
are at most 2/π < {root:up 4}: the largest
**Theorem 1.** μ > {lower:is 4}. So M(n) > {lower:is 4} n for every n.
[0,1/2] × [0,{root:up 4}] × [−{root:up 4},{root:up 4}]³, and has 203 leaves.
for ω = {lower:is 4}, is positive on it.
dx = 0, then max M_f > {anti:is 2}. In
A tree with 6 leaves and 5 certificates covers [0,1/2] × {0} × [−{root:up 4},{root:up 4}] for ω = {anti:is 2}.
Since {anti:is 2} is above the bound of Theorem 4,
**Theorem 3.** Let max M_f ≤ {local:is 5}. After
0 ≤ E ≤ {hull_e:up 3}, {hull_a0:down 3} ≤ a₂ ≤ {hull_a1:up 3}, −{hull_b0:up 4} ≤ b₂ ≤ {hull_b1:up 3}.
and ω = {local:is 5}. A tree with 19 certificates excludes 118 leaves.
The other 92 leaves lie in [0, {hull_e:is}] × [{hull_a0:is}, {hull_a1:is}] × [−{hull_b0:is}, {hull_b1:is}].
The threshold {local:is 5} lies above the bound of Theorem 4.
We use π²/4 < {curve:up 4} to bound
halved down to width 2⁻¹³, and
max M_f = {upper:is} = {upper:down 17}…
So μ < {upper:up 9}. This is the exact value rounded up.
  {even:is} = {even:down 17}… < {even:up 9}.
The larger function has max |f(x) − f(−x)| > {apart:down 2}, so
Of its 2399 overlaps at grid shifts, 819 lie within 10⁻⁷ of the maximum.
The best public step function is better by more than {behind:down 2}·10⁻⁵ (Section 7).
| V_n | {v2:is} | 1 | {v4:is} | {v5:is} | {v6:is} | {v7:is} | {v8:is} |
| V_n/n | {v2n:is} | {v3n:is} | {v4n:is} | {v5n:is} | {v6n:is} | {v7n:is} | {v8n:is} |
contains a pair with sup M ≤ {v8n:is} < {v8n:up 5}.
Minimising sup M over such a set gives at most {v8n:is}.
Moser's bound √(4−√15) > {moser:down 5} [2]
We do not claim that {v8n:is} is the exact infimum over the convex hull.
For n = 4, 5, 6 the pair conditions allow max_k 𝔼M_k = {pair4:is}, {pair5:is}, {pair6:is}. All three are below V_n.
together allow {psd5:is} < {v5:is}. The pair and triple conditions force {v5:is}, and this value is V₅.
the pair and triple conditions allow {tri6:is} < {v6:is} = V₆.
This gives ω ≥ {v5:is}. By Theorem 5 the value {v5:is} is attained
with |E| < 10⁻⁶, |a₂ − {centre:is 7}| < 10⁻⁶ and |b₂| < 10⁻⁶. Let
sup M̄ ≤ {wall:is} = {wall:down 16}… < {wall:up 5}.
cannot prove max M_f ≥ {wall:up 5} for the functions
all low moments are within 10⁻⁷ of the centre of B.
affine between multiples of 1/32. Its largest value at these points is the fraction above, attained at ±1/16.
sup M̄ ∫ψ₊, so ω < {wall:up 5}.
Then its optimal value is below {wall:up 5}.
the first two values of E are 1/2³² and 67/2³².
The public lower bound {table_low:is 8} is above {wall:up 5}, so
Each of the 30 functions alone has a maximum above {single:down 4}.
and a margin above 10⁻⁴ remains.
The numbers {v8n:is} and {wall:up 5} are upper bounds for
Moser √(4−√15) = {moser:down 5}…, White {white:is 6} (2022). J. Wetch {wetch:is 9} (2026), as recorded in [8].
computer-assisted bounds up to {table_low:is 8}. One entry ({kirschenman:is 5}, W. Kirschenman)
Haugland 1996: {haugland_1996:up 6} [3, 4]; the prefix {haugland_1996:down 6}… is printed in [4], so the value is below {haugland_1996:up 6}.
Haugland 2016: {haugland_2016:up 6} [4]; the reported upper bound is μ < {haugland_2016:is 16}.
Wagner: μ ≤ {georgiev:is 6}, as printed in [7].
Later entries of [6] go down to {table_up:up 9}; the value in the table is {table_up:is 24} (R. Czajkowski).
The bound of Theorem 4 lies between {table_up:up 9} and {georgiev:is 6}.
One of them is a ceiling below {sonny:is 16} from a mixture of 91 even functions.
The same author announces |h| < {sonny_h:is 3} for a first
They differ by less than 10⁻⁵, in the right direction,
one certificate is tight up to {tight:is 4}.
have an error ε < n·2⁻⁸⁶.
gives only |E| ≤ {hull_e:up 3} and |b₂| ≤ {hull_b1:up 3} for near-minimisers.
a single additional frequency gained 1 to 2·10⁻⁵ in the certified bound.
It is at most {v8n:is}. Replacing
"""
REPORT_TEXT = """
Our bounds are {lower:is 4} < μ < {upper:up 9}. The public table (read 31 December 2026) has {table_low:is 8} < μ < {table_up:up 9}.
| 1 | μ > {lower:is 4}; 45 certificates, 203 leaves, five moments |
| 2 | ∫f cos πx = 0 implies max M_f > {anti:is 2}; this
| 3 | max M_f ≤ {local:is 5} implies E ∈ [0, {hull_e:up 3}], a₂ ∈ [{hull_a0:down 3}, {hull_a1:up 3}], b₂ ∈ [−{hull_b0:up 4}, {hull_b1:up 3}], up to symmetry |
| 4 | μ < {upper:up 9}; 1200 equal steps, not even. Our best even function: below {even:up 9} with 160 steps |
| 5 | Random sets: V_n = {v2:is}, 1, {v4:is}, {v5:is}, {v6:is}, {v7:is}, {v8:is} for n = 2,…,8, all with dual proofs |
| 6 | Objective max_k 𝔼M_k. n = 5: pairs with semidefinite covariance allow {psd5:is} < {v5:is}, triples force {v5:is}, so
n = 6: triples allow {tri6:is} < {v6:is} |
| 7 | Let B be the box of half-width 10⁻⁶ around (E, a₂, b₂) = (0, {centre:is 7}, 0).
with moments in B contains a pair with sup M < {wall:up 5} |
| | Lower | Upper |
| This study | {lower:is 4} | {upper:up 9} |
| Haugland 1996, printed as {haugland_1996:down 6}… | | {haugland_1996:up 6} |
| White 2022 / Haugland 2016 (reported upper bound {haugland_2016:is 16}) | {white:is 6} | {haugland_2016:up 6} |
| Georgiev, Gómez-Serrano, Tao and Wagner 2025 | | {georgiev:is 6} |
| Wetch 2026, recorded by MathWorld | {wetch:is 9} | |
| Public table, 31 December 2026 (marked provisional there) | {table_low:is 8} | {table_up:up 9} |
{v8n:is} < {v8n:up 4} (Theorem 5).
Neither {v8n:is} nor {wall:up 5} is
"""
# The other numbers: constants in formulas, multipliers in proofs, an example, numbers of documents. (start of the line, numbers)
PAPER_REST = """
**Rounding.** ## 0.123
**Lemma 1 (normalisation).** ## 1/2 1/2
*Proof.* The first part is a substitution. ## 1/2 1/2
So a statement of the problem that extends ## 1/2
  ∫M_f = 1, ∫xM_f = −2E, ## 2/3
*Proof.* Substitute u = x + t. ## 2/3
  ∫M_fψ = u₀ − 2u₁E ## 2/3
**Range of y.** ## 1/2
*Proof.* Take S = {2} and frequencies m ≤ 20. ## 1/2
| s_m p_m and s_m q_m, m odd | ## 2⁻²⁹
| tabulated cell moments (tests only) | ## 2⁻⁸⁶
For the fifth row: ## 2⁻⁹³ 2⁻³⁰ 1/2 1/3 2⁻¹⁶⁰
(b) Replace each set ## 1/8
*The case n = 2 by hand.* ## 3/4 1/4 3/2 3/2 3/4 1/4 1/4 3/4 3/4 3/4
**Pairs and triples.** ## 1/2 1/2 1/2 1/2 1/4
  x_ij + x_ik + x_jk ≥ ## 1/2 1/2
* x₀₁ ≤ ## 1/2 2/51
* x_ij + x_ik − x_jk ≤ ## 1/2 4/51 2/17 2/51
* −(x_ij + x_ik + x_jk) ≤ ## 1/2 4/51 2/51 2/17 8/51
* Σ_i(1/2 − x_{i,i+k}) − ω ≤ 0, ## 1/2 2/17 3/17 4/17 11/51 2/17 7/51
* Σ_{j≠i} x_ij = 2, ## 2/51 8/51 2/17 4/17 14/51
*Proof.* For a, b, c ∈ [0,1] ## 3/2 1/2 1/2
* *Lower bounds.* ## 1/4
* *Ceilings.* ## 10.5281 .24658044
4. J. K. Haugland ## 1609.08000
5. E. P. White ## 2201.05704
7. B. Georgiev ## 2511.02864
"""
# wording in the paper, and the part of a check of the verifier that has the same numbers
STATEMENTS = [("45 certificates and a binary tree", "45 certificates, all different"), ("and has 203 leaves", "and 203 leaves"),
              ("A tree with 6 leaves and 5 certificates", "5 certificates, all different and all used, and 6 leaves"),
              ("A tree with 19 certificates excludes 118 leaves. The other 92", "19 certificates, all different and all used, 118 resolved and 92 other"),
              ("Of its 2399 overlaps at grid shifts, 819 lie within 10⁻⁷", "819 of 2399 overlaps lie within 10^-7"),
              ("30 step functions f_i with 64 equal steps, heights over 2²²", "30 functions with 64 steps over 2^22"),
              ("with the sum 10⁷", "the weights have the sum 10^7"), ("refuses 30 damaged copies", "each of 30 damaged copies")]
HOLE = re.compile(r"\{(\w+):(up|down|is)(?: (\d+))?\}")
NUMBER = re.compile(r"(?:\d+(?:\.\d+)?·)?\d+⁻[⁰¹²³⁴⁵⁶⁷⁸⁹]+|\d*\.\d+|\d+/\d+")
# wording that belongs to the preparation of the study and not to its results
PRIVATE = ["ax" + "is 3", "ta" + "sk descr", "of the ta" + "sk", "new con" + "tent", "alpha" + "evolve"]


def read(name):
    with open(os.path.join(HERE, name), "rb") as f:
        return f.read()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def report_name():
    found = sorted(n for n in os.listdir(HERE) if n.endswith("_REPORT.md"))
    if len(found) != 1:
        raise SystemExit(f"FAIL: expected one report, found {len(found)}")
    return found[0]


def lint(src, allow=()):
    out = []
    for n in ast.walk(ast.parse(src)):
        at = getattr(n, "lineno", 0)
        if isinstance(n, ast.Assert):
            out.append((at, "assert statement"))
        elif isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
            out.append((at, "inexact literal"))
        elif isinstance(n, (ast.BinOp, ast.AugAssign)) and isinstance(n.op, ast.Div):
            out.append((at, "true division"))
        elif isinstance(n, ast.Name) and n.id in {"float", "complex", "eval", "exec", "__import__"} - set(allow):
            out.append((at, f"name {n.id}"))
        elif isinstance(n, ast.Import):
            out += [(at, f"import {a.name}") for a in n.names if a.name not in IMPORTS]
        elif isinstance(n, ast.ImportFrom):
            if n.module == "math":
                out += [(at, f"math.{a.name}") for a in n.names if a.name not in MATH]
            elif n.module not in IMPORTS:
                out.append((at, f"import {n.module}"))
    return out


def text_errors(name, raw):
    text = raw.lower()
    return ([f"{name}: contains {w!r}" for w in WORDS if w.lower() in text]
            + [f"{name}: contains {w!r}" for w in re.findall(TRACKER, text)])


def compiled(statements):
    """[(statement, pattern, holes)] for the lines of a block; a decimal in the literal text is not allowed"""
    out = []
    for line in statements.strip().splitlines():
        if re.search(r"\d\.\d", HOLE.sub("", line)):
            raise SystemExit(f"FAIL: decimal without a source in {line!r}")
        holes = [(m[1], m[2], int(m[3] or 0)) for m in HOLE.finditer(line)]
        literal = [re.escape(t) for t in HOLE.sub("\0", line).split("\0")]
        out.append((line, re.compile(r"(\d+\.\d+|\d+/\d+)".join(literal)), holes))
    return out


def fault(token, source, relation, digits):
    """None, or what is wrong with a printed number: its side, its precision or its value"""
    values = SOURCES[source][0]
    low, high = values[0], values[-1]
    if not digits:
        return None if token == f"{low.numerator}/{low.denominator}" else "value"
    if "/" in token:
        return "value"
    value, unit = Fraction(token), Fraction(1, 10 ** digits)
    if relation == "is" and value != low:
        return "value"
    # an interval does not contain its right end
    if relation == "up" and not (value > low if low == high else value >= high) or relation == "down" and value > low:
        return "side"
    closest = {"is": True, "up": value - unit <= low, "down": low < value + unit}[relation]
    return None if closest and len(token.partition(".")[2]) == digits else "precision"


def number_errors(text, statements, rest):
    """(errors, numbers with a source as (start, end, relation, digits)). Three questions for each statement: does it occur exactly
    once, is every number on the correct side of its source, has it the stated precision. Then every other number is looked up."""
    err, spans, found = [], [], []
    for line, pattern, holes in statements:
        hits = list(pattern.finditer(text))
        if len(hits) != 1:
            err.append(("presence", f"{len(hits)} times instead of once: {line!r}"))
            continue
        spans.append(hits[0].span())
        for i, (source, relation, digits) in enumerate(holes, 1):
            token = hits[0][i]
            found.append((*hits[0].span(i), relation, digits))
            wrong = fault(token, source, relation, digits)
            if wrong:
                err.append((wrong, f"{token} for {source} in {line!r}"))
    lists, start = [tuple(z.split(" ## ")) for z in rest.strip().splitlines()], 0
    seen = [0] * len(lists)
    for line in text.splitlines(keepends=True):
        free = [m[0] for m in NUMBER.finditer(line) if not any(a <= start + m.start() and start + m.end() <= b for a, b in spans)]
        known = [i for i, (head, _) in enumerate(lists) if line.startswith(head)]
        for i in known:
            seen[i] += 1
        if free != [t for i in known for t in lists[i][1].split()]:
            err.append(("unassigned", f"numbers {free} in {line[:60]!r}"))
        start += len(line)
    err += [("presence", f"{n} lines instead of one begin with {head!r}") for n, (head, _) in zip(seen, lists) if n != 1]
    return err, found


def neighbours(token):
    """the token with its last digit or its numerator changed by one, down and up"""
    if "/" in token:
        p, q = token.split("/")
        return [f"{int(p) - 1}/{q}", f"{int(p) + 1}/{q}"]
    head, _, tail = token.partition(".")
    return [f"{head}.{str(int(tail) + step).zfill(len(tail))}" for step in (-1, 1)]


def weight_rows():
    """the table of dual weights in the proof of Theorem 5, written from the certificate file"""
    out = []
    for entry in json.loads(read(DATA))["mixtures"]:
        weights = [f"{p}/{q}" if p else "0" for p, q in entry["dual"]]
        while weights[-1] == "0":
            weights.pop()
        if entry["n"] <= 6:
            out.append(f"| {entry['n']} | {', '.join(weights)} |")
    return "\n".join(out)


def number_gate():
    """checks all numbers of both texts, then the check itself: every number with a source is changed alone, at one place, while
    all other places keep the correct number; every statement is removed alone. Each change must be found, for the right reason."""
    err, count, changes = [], 0, 0
    low, high = [(4 - v * v) ** 2 for v in SOURCES["moser"][0]]
    if not low > 15 > high:
        err.append("the digits of Moser's bound are wrong")
    texts = ((PAPER, PAPER_TEXT + weight_rows(), PAPER_REST), (report_name(), REPORT_TEXT, ""))
    for name, block, rest in texts:
        text, statements = read(name).decode(), compiled(block)
        wrong, found = number_errors(text, statements, rest)
        err += [f"{name}: {kind}: {what}" for kind, what in wrong]
        count += len(found)
        if wrong:
            continue
        for a, b, relation, digits in found:
            kinds = {"up": ("side", "precision"), "down": ("precision", "side"), "is": ("value", "value")}[relation]
            for new, kind in zip(neighbours(text[a:b]), kinds):
                changes += 1
                if [k for k, _ in number_errors(text[:a] + new + text[b:], statements, rest)[0]] != [kind]:
                    err.append(f"{name}: the change of {text[a:b]} at {a} to {new} is not found")
            changes += digits > 0
            if digits and "precision" not in [k for k, _ in number_errors(text[:b] + "0" + text[b:], statements, rest)[0]]:
                err.append(f"{name}: a digit added to {text[a:b]} at {a} is not found")
        for line, pattern, _ in statements:
            changes += 1
            if "presence" not in [k for k, _ in number_errors(pattern.sub("", text), statements, rest)[0]]:
                err.append(f"{name}: the removal of {line!r} is not found")
        for extra in ("so μ < 0.38.", "about 3·10⁻⁵", "or 1/7", "or .5"):
            changes += 1
            if [k for k, _ in number_errors(text + extra + "\n", statements, rest)[0]] != ["unassigned"]:
                err.append(f"{name}: the added number in {extra!r} is not found")
        if name != PAPER:  # the change with which a reviewer had passed this gate: one table entry, all other places unchanged
            row = "| This study | 0.3806 | 0.38088236"
            bad = text.replace(row + "2 |", row + "0 |")
            changes += 1
            if text.count(row + "2 |") != 1 or "0.380882362" not in bad or [k for k, _ in number_errors(bad, statements, rest)[0]] != ["side"]:
                err.append(f"{name}: 0.380882360 in the first row of the comparison is not found")
    return err, count, changes


def bytecode():
    return [os.path.relpath(b, HERE) for b, dirs, files in os.walk(HERE) if "__pycache__" in dirs or any(f.endswith(".pyc") for f in files)]


def gate():
    err = [f"the gate accepts {s!r}" for s in BAD if not lint(s)]
    err += [f"the text gate misses {w!r}" for w in WORDS + ["lp" + "i-12", "ex" + "p-7"] if not text_errors("probe", f"see {w.upper()} here")]
    for name in (VERIFY, MUTATE, SELF):
        err += [f"{name}:{at}: {what}" for at, what in lint(read(name), ("exec",) if name == MUTATE else ())]
    for name in (PAPER, report_name(), VERIFY, MUTATE, SELF, DATA):
        err += text_errors(name, read(name).decode())
    for name in (PAPER, report_name()):
        text = read(name).decode()
        if re.search(r"[0-9a-fA-F]{64}", text):
            err.append(f"{name}: contains a digest")
        err += [f"{name}: contains {w!r}" for w in PRIVATE if w in text.lower()]
        err += [f"{name}: contains a long dash" for c in "\u2013\u2014" if c in text]
    paper = read(PAPER).decode()
    err += [f"{PAPER}: does not state {v!r}" for v, _ in STATEMENTS if v not in paper]
    err += [f"{PAPER}: no reference for {k}" for k, (_, e) in SOURCES.items() if e.startswith("source [") and f"\n{e[8:-1]}. " not in paper]
    if len(read(report_name()).decode().splitlines()) > 70:
        err.append("the report is longer than 70 lines")
    return err + [f"bytecode in {b}" for b in bytecode()]


def launch(mode, name, args):
    return subprocess.run([sys.executable, *mode, os.path.join(HERE, name), *args], capture_output=True, cwd=HERE, timeout=1800)


def usage_errors(jobs):
    """Wrong command lines must give exit code 2 with a message and no traceback."""
    cases = []
    for name in (VERIFY, MUTATE, SELF):
        first = ["--check"] if name == SELF else []
        for args in (["--bogus"], ["--jobs"], ["--jobs", "x"], ["--jobs", "0"], ["--jobs", "5"], ["--jobs", "-1"], ["--jobs", "\u00b2"],
                     ["--jobs", "\u0663"], ["--jobs", "9" * 5000], ["extra"]):
            cases.append((name, first + args))
    cases += [(SELF, []), (SELF, ["--write", "--check"])]
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        done = list(ex.map(lambda c: launch(MODES[0], *c), cases))
    err = [f"usage: {name} {ascii(args)[:60]} gave {p.returncode}" for (name, args), p in zip(cases, done)
           if p.returncode != 2 or p.stdout or not p.stderr or b"Traceback" in p.stderr]
    return err, len(cases)


def run_all(jobs):
    err = gate()
    wrong, numbers, changes = number_gate()
    if err + wrong:
        return err + wrong, None
    err, usages = usage_errors(jobs)
    runs, last = [], {}
    for mode, name in [(m, VERIFY) for m in MODES] + [(MODES[0], MUTATE)]:
        p = launch(mode, name, ["--jobs", str(jobs)])
        lines = p.stdout.decode().splitlines()
        last[name] = lines
        runs.append({"mode": " ".join(mode), "program": name, "exit": p.returncode, "stdout_sha256": digest(p.stdout),
                     "summary": lines[-1] if lines else ""})
        if p.returncode or p.stderr or not lines:
            err.append(f"{name} {' '.join(mode)}: exit {p.returncode} {p.stderr.decode()[-300:]}")
    if len({r["stdout_sha256"] for r in runs if r["program"] == VERIFY}) != 1:
        err.append("the output of the verifier depends on the mode")
    if err:
        return err, None
    # every check has a mutant that must break it, and the texts state the true totals
    checks = [re.fullmatch(r"ok   \[(\w+)\] (.*)", ln).groups() for ln in last[VERIFY][:-1]]
    aims = [re.fullmatch(r"killed \[\w\] (\w+): (.*) \(mutant \d+, \d+\)", ln).groups() for ln in last[MUTATE][:-1]]
    evidence = [v for _, v in STATEMENTS] + [e for _, e in SOURCES.values() if not e.startswith("source [")]
    err += [f"no check of the verifier contains {v!r}" for v in evidence if not any(v in c for _, c in checks)]
    err += [f"no mutant for {g}: {c}" for g, c in checks if not any(g == h and c.startswith(w) for h, w in aims)]
    totals = {"checks": len(checks), "mutants": len(aims), "groups": len({g for g, _ in checks})}
    for name in (PAPER, report_name()):
        for word, total in totals.items():
            stated = re.findall(rf"(\d+) {word}\b", read(name).decode())
            if set(stated) - {str(total)} or not stated and (word != "groups" or name == PAPER):
                err.append(f"{name}: states {stated} {word} instead of {total}")
    receipt = {"status": "PASS", "checks": len(checks), "mutants": len(aims), "usage_tests": usages, "runs": runs,
               "text_numbers": numbers, "text_changes_refused": changes,
               "sources": {n: digest(read(n)) for n in (PAPER, report_name(), VERIFY, MUTATE, SELF, DATA)}}
    return err, (json.dumps(receipt, indent=1, sort_keys=True) + "\n").encode()


def sums():
    names = sorted((PAPER, VERIFY, MUTATE, SELF, DATA, RECEIPT, report_name()))
    return "".join(f"{digest(read(n))}  {n}\n" for n in names).encode()


def main():
    argv, jobs = sys.argv[1:], 2
    if not argv or argv[0] not in ("--write", "--check") or not (
            len(argv) == 1 or len(argv) == 3 and argv[1] == "--jobs" and argv[2] in ("1", "2", "3", "4")):
        print("usage: run_r4.py --write|--check [--jobs 1..4]", file=sys.stderr)
        return 2
    if len(argv) == 3:
        jobs = int(argv[2])
    err, receipt = run_all(jobs)
    if not err and argv[0] == "--write":
        for name, data in ((RECEIPT, receipt), (SUMS, None)):
            with open(os.path.join(HERE, name), "wb") as f:
                f.write(sums() if data is None else data)
    elif not err:
        if not os.path.exists(os.path.join(HERE, RECEIPT)) or read(RECEIPT) != receipt:
            err.append("the receipt differs")
        elif not os.path.exists(os.path.join(HERE, SUMS)) or read(SUMS) != sums():
            err.append("the checksums differ")
    for e in err:
        print("FAIL:", e)
    if err:
        return 1
    r = json.loads(receipt)
    print(f"R4 PASS: {r['checks']} checks, {r['mutants']} mutants killed, {len(MODES)} modes, {r['usage_tests']} usage tests, "
          f"{r['text_numbers']} printed values, {r['text_changes_refused']} text changes refused")
    return 0


if __name__ == "__main__":
    sys.exit(main())
