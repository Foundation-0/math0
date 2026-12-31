#!/usr/bin/env python3
"""Challenge the verifier with in-memory changes to data and computations.

Mathematical mutants preserve the acceptance predicates. The bookkeeping
mutant changes only an internal identity counter, not a calculation. Lint,
claim-text and argument-refusal probes have their own counts. An exact
semantic exit and a single terminal diagnostic on stdout are required, with
empty stderr.
"""
import ast
import hashlib
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = "verify_a27_6_11.py"
USAGE = b"usage: verify_a27_6_11.py\n"
SEMANTIC_FAILURE = 3
DIAGNOSTIC = rb"FAIL ([a-z_]+) [!-~][ -~]*"
BOOTSTRAP = (
    "import sys\n"
    "src = sys.argv[1]\n"
    "sys.argv = ['<mutant>'] + sys.argv[2:]\n"
    "g = {'__name__': '__main__', '__file__': '<mutant>', '__verifier_source__': src}\n"
    "exec(compile(src, '<mutant>', 'exec'), g)\n"
)

# Each substitution must have exactly one match in the verifier.
# (name, assigned check, old computation or data, replacement)
MATH = [
    ("hamming-distance", "target_parameters", "N, W, K, DMIN = 27, 11, 8, 6",
     "N, W, K, DMIN = 27, 11, 8, 4"),
    ("johnson-distance", "target_parameters", "DELTA = DMIN // 2", "DELTA = 4"),
    ("word-weight", "target_parameters", "N, W, K, DMIN = 27, 11, 8, 6",
     "N, W, K, DMIN = 27, 10, 8, 6"),
    ("test-size", "target_parameters", "N, W, K, DMIN = 27, 11, 8, 6",
     "N, W, K, DMIN = 27, 11, 7, 6"),
    ("eig-sign", "orthogonality", "total += neg1(i) * choose(j, i)",
     "total += choose(j, i)"),
    ("eig-range", "johnson_basics", "for i in range(s + 1):", "for i in range(s):"),
    ("choose-edge", "johnson_basics", "if b < 0 or b > a:", "if b < 0 or b >= a:"),
    ("word-population", "johnson_basics", "WORDS = comb(N, W)", "WORDS = comb(N, W - 1)"),
    ("valency-eigenspace", "johnson_basics", "VS = [eberlein(s, 0)", "VS = [eberlein(s, 1)"),
    ("orth-domain", "orthogonality", "for j in range(W + 1):\n        for jp in range(W + 1):",
     "for j in range(W):\n        for jp in range(W + 1):"),
    ("orth-normalization", "orthogonality", "over(fr(eberlein(s, j) * eberlein(s, jp)), VS[s])",
     "over(fr(eberlein(s, j) * eberlein(s, jp)), WORDS)"),
    ("kernel-square", "target_psd", "counts[a][b] * kernel[a] * kernel[b]",
     "counts[a][b] * kernel[a] * kernel[a]"),
    ("kernel-scale", "target_psd", "scale = fr(WORDS, comb(N, j) - choose(N, j - 1))",
     "scale = fr(WORDS, comb(N, j))"),
    ("kernel-region", "target_psd", "choose(N - W - s, d)", "choose(N - W, d)"),
    ("kernel-distance", "target_psd", "counts[W - u - a][W - u - b] += ways",
     "counts[W - u - a][W - u - a] += ways"),
    ("small-zero-h", "eigenidentity_small", "x0 = next(x for x in words if hfunc(x))",
     "x0 = words[0]"),
    ("small-distance", "eigenidentity_small", "if (x0 & ~y).bit_count() == s:",
     "if (x0 & y).bit_count() == s:"),
    ("small-eigen-sum", "eigenidentity_small", "total += hfunc(y)", "total += hfunc(x0)"),
    ("dual-row-init", "dual_feasibility", "row = fr(VS[s])", "row = fr(0)"),
    ("dual-row-sign", "dual_feasibility", "row += DUAL[j] * eberlein(s, j)",
     "row -= DUAL[j] * eberlein(s, j)"),
    ("dual-sum-domain", "dual_feasibility", "for j in range(1, W + 1):\n        total += DUAL[j]",
     "for j in range(1, W):\n        total += DUAL[j]"),
    ("dual-entry", "dual_feasibility", "Fraction(1768, 95)", "Fraction(1768, 96)"),
    ("dual-coefficients", "dual_feasibility", "over(DUAL[j] * eberlein(s, j), VS[s])",
     "over(DUAL[j] * eberlein(s, j), WORDS)"),
    ("small-ex2", "counting_small", "ex2 += fr(c * c, ntest)", "ex2 += fr(c, ntest)"),
    ("small-pair-overlap", "counting_small", "and not (S & T):", "and (S & T):"),
    ("small-ordered-pairs", "counting_small", "B[(x & ~y).bit_count()] += 1",
     "B[(x & ~y).bit_count()] += int(x < y)"),
    ("paired-count-index", "counting_small", "choose(w - i, k)", "choose(w - i, k - i)"),
    ("covariance-sign", "counting_small", "fr(neg1(j) * comb(k, j), comb(n - k, j))",
     "fr(comb(k, j), comb(n - k, j))"),
    ("constant-moment", "expansion_identities",
     "fs = [f_gen(j, N, W, K) for j in range(K + 1)]",
     "fs = [f_gen(j, N, W, K) for j in range(K + 1)]\n    fs[0] += 1"),
    ("mean-incidence", "expansion_identities", "MEAN_NUM = comb(W, K)", "MEAN_NUM = comb(W, K) + 1"),
    ("expansion-support", "expansion_identities",
     "for j in range(K + 1):\n            lhs += fs[j] * eberlein(s, j)",
     "for j in range(K):\n            lhs += fs[j] * eberlein(s, j)"),
    ("disjoint-normalization", "expansion_identities", "LPAIR = comb(N - K, K)",
     "LPAIR = comb(N, K)"),
    ("moment-index", "expansion_identities", "lhs2 += gs[j] * eberlein(s, j)",
     "lhs2 += gs[j] * eberlein(W - s, j)"),
    ("extremum-direction", "multiplier", "h = max(ratios)", "h = min(ratios)"),
    ("crossing-input", "multiplier", "T = Fraction(19, 68)", "T = Fraction(19, 67)"),
    ("active-ratio", "multiplier", "ratios.append(divf(f_gen(j, N, W, K) + t * g_gen(j, N, W, K), DUAL[j]))",
     "ratios.append(divf(f_gen(j, N, W, K) + t * g_gen(j, N, W, K), DUAL[1]))"),
    ("slope-sign", "multiplier", "slopes.append(divf(g_gen(j, N, W, K), DUAL[j]))",
     "slopes.append(divf(-g_gen(j, N, W, K), DUAL[j]))"),
    ("linearity", "multiplier", "rhs = ratios[j - 1] + (tp - t) * slopes[j - 1]",
     "rhs = ratios[j - 1] + (tp + t) * slopes[j - 1]"),
    ("variance-product", "variance_floor", "product = (z - kk) * (z - kk - 1)",
     "product = (z - kk) * (z - kk - 2)"),
    ("variance-centering", "variance_floor", "lhs = (2 * kk + 1) * u - kk * (kk + 1) - u * u",
     "lhs = (2 * kk + 1) * u - kk * (kk + 1)"),
    ("gap-modulus", "exclusion", "p, q = t.numerator, t.denominator\n    a = (MEAN_NUM * m) % CTEST",
     "p, q = t.numerator, t.denominator\n    a = (MEAN_NUM * m) % (CTEST - 1)"),
    ("gap-parabola", "exclusion", "rhs = h * CTEST * m * (LP_CAP - m)",
     "rhs = h * CTEST * m * (LP_CAP - m + 1)"),
    ("gap-floor-coeff", "exclusion", "fr(p, 2 * q) * b * (CTEST - b)",
     "fr(p, q) * b * (CTEST - b)"),
    ("skip-first-exclusion", "exclusion", "for m in range(1, LP_CAP + 1):\n        if gap_value(m, t, h)",
     "for m in range(FIRST_EXCL + 1, LP_CAP + 1):\n        if gap_value(m, t, h)"),
    ("excl-range-end", "exclusion", "for m in range(FIRST_EXCL, LP_CAP + 1):",
     "for m in range(FIRST_EXCL, LP_CAP):"),
    ("excl-boundary", "exclusion", "g71 = gap_value(FIRST_EXCL - 1, t, h)",
     "g71 = gap_value(FIRST_EXCL - 2, t, h)"),
    ("baseline-ratio", "prior_bound", "h0 = combined_h(t0)", "h0 = combined_h(T)"),
    ("baseline-neighbor", "prior_bound", "g = gap_value(PRIOR, t0, h0)",
     "g = gap_value(PRIOR + 1, t0, h0)"),
    ("baseline-domain", "prior_bound", "for m in range(FIRST_EXCL0, LP_CAP + 1):",
     "for m in range(FIRST_EXCL0, LP_CAP):"),
    ("scan-domain", "nearby_scan", "SCAN_Q = 160", "SCAN_Q = 159"),
    ("scan-best", "nearby_scan", "if best is None or b < best:", "if best is None or b > best:"),
    ("scan-ties", "nearby_scan", "elif b == best:\n                ties += 1",
     "elif b == best:\n                ties += 2"),
    ("scan-reduced", "nearby_scan", "if gcd(p, q) != 1:", "if gcd(p, q) > 2:"),
    ("scan-ratio", "nearby_scan", ") * yj.denominator\n    den =",
     ") * yj.numerator\n    den ="),
    ("scan-gap-sign", "nearby_scan", "sign_frac = 1 if g > 0 else (-1 if g < 0 else 0)",
     "sign_frac = -1 if g > 0 else (1 if g < 0 else 0)"),
]

# Bookkeeping mutants change only an internal counter, not a computation.
BOOKKEEPING = [
    ("orth-recording", "orthogonality", "count += 1\n    require(count == ORTH_COUNT",
     "count += int(j != jp)\n    require(count == ORTH_COUNT"),
]

LINT = [
    ("lint-float", "source_lint", "RECORD = 65719", "RECORD = 65719 + 0 * 1.5"),
    ("lint-div", "source_lint", "CITED = 66078", "CITED = int(66078 / 1)"),
    ("lint-assert", "source_lint", "LP_CAP = 66079", "LP_CAP = 66079\nassert LP_CAP > 0"),
    ("lint-import", "source_lint", "import ast", "import ast\nimport random"),
]
CLAIMS = [
    ("deficit-text", "claims", 'DEF_TEXT = "531063658125/1156"', 'DEF_TEXT = "531063658125/1157"'),
    ("theorem-text", "claims", 'THEOREM_TEXT = "A(27,6,11) <= 65719"',
     'THEOREM_TEXT = "A(27,6,11) <= 65720"'),
    ("height-text", "claims", 'H_TEXT = "800/86411"', 'H_TEXT = "800/86412"'),
]
REFUSAL = [
    ("refuse-argc", "", "if len(argv) > 1:", "if len(argv) > 2:"),
    ("refuse-exit", "", 'sys.stderr.write("usage: verify_a27_6_11.py\\n")\n        return 2',
     'sys.stderr.write("usage: verify_a27_6_11.py\\n")\n        return 0'),
]


def classify(proc, expected, refusal):
    if refusal:
        if proc.returncode == 2 and proc.stdout == b"" and proc.stderr == USAGE:
            return "survivor", "still refuses"
        if proc.returncode == 0 and (
            (proc.stdout == b"" and proc.stderr == USAGE)
            or (proc.stdout.endswith(b"\nPASS\n") and not proc.stderr)
        ):
            return "killed", "refusal broken"
        return "crash", "unexpected refusal result"
    if proc.stderr:
        return "crash", "unexpected stderr"
    if proc.returncode == 0:
        return "survivor", "verifier passed"
    if proc.returncode != SEMANTIC_FAILURE:
        return "crash", "exit %d" % proc.returncode
    lines = proc.stdout.splitlines()
    match = re.fullmatch(DIAGNOSTIC, lines[-1]) if lines else None
    if not match or not proc.stdout.endswith(b"\n") or sum(
        line.startswith(b"FAIL ") for line in lines
    ) != 1:
        return "crash", "invalid terminal diagnostic"
    got = match[1].decode("ascii")
    if got != expected:
        return "misassigned", "expected %s got %s" % (expected, got)
    return "killed", got


def predicates(source):
    return [ast.dump(node) for node in ast.walk(ast.parse(source))
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == "require"]


def execute(source, mutant, refusal=False, acceptance=None):
    name, check, old, new = mutant
    found = source.count(old)
    if found != 1:
        return name, "suite-error", "old text occurs %d times" % found
    changed = source.replace(old, new, 1)
    if acceptance is not None and predicates(changed) != acceptance:
        return name, "suite-error", "mathematical mutant changed an acceptance predicate"
    cmd = [sys.executable, "-I", "-B", "-c", BOOTSTRAP, changed]
    if refusal:
        cmd.append("--bogus")
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    try:
        proc = subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, timeout=180)
    except subprocess.TimeoutExpired:
        return name, "crash", "timeout"
    return (name, *classify(proc, check, refusal))


def classifier_probes(source):
    exceptions = ("ZeroDivisionError", "TypeError", "KeyError", "RuntimeError")
    results = [execute(source, (error, "dual_feasibility", "    source_lint()\n",
                               '    print("FAIL dual_feasibility synthetic")\n'
                               "    raise " + error + "()\n"))
               for error in exceptions]
    # A genuine caught verification error followed by an unexpected exception.
    broken = source.replace("    compare_certificate(blob)",
                            '    compare_certificate(b"")', 1)
    results.append(execute(broken, ("after-semantic-failure", "certificate",
                                   "return SEMANTIC_FAILURE", "raise RuntimeError()")))
    fixtures = (
        (b"FAIL certificate synthetic\n", b"Traceback\n"),
        (b"FAIL certificate synthetic\nmore output\n", b""),
        (b"FAIL certificate first\nFAIL certificate second\n", b""),
    )
    statuses = [classify(subprocess.CompletedProcess([], SEMANTIC_FAILURE, out, err),
                         "certificate", False)[0] for out, err in fixtures]
    return [result[1] for result in results] + statuses


def main(argv):
    if len(argv) > 1:
        sys.stderr.write("usage: mutate_a27_6_11.py\n")
        return 2
    with open(os.path.join(HERE, TARGET), "r", encoding="utf-8") as handle:
        source = handle.read()
    groups = (("mathematical", MATH), ("bookkeeping", BOOKKEEPING),
              ("lint", LINT), ("claim text", CLAIMS), ("refusal", REFUSAL))
    acceptance = predicates(source)
    lines = []
    all_results = []
    with ThreadPoolExecutor(max_workers=8) as pool:
        for category, jobs in groups:
            results = list(pool.map(
                lambda job: execute(source, job, category == "refusal",
                                    acceptance if category in ("mathematical", "bookkeeping")
                                    else None),
                jobs,
            ))
            all_results.extend(results)
            killed = sum(status == "killed" for _, status, _ in results)
            lines.append("%s: %d/%d killed" % (category, killed, len(results)))
    problems = [r for r in all_results if r[1] != "killed"]
    lines.extend("PROBLEM %s %s: %s" % problem for problem in problems)
    survivors = sum(status == "survivor" for _, status, _ in all_results)
    crashes = len(problems) - survivors
    killed = len(all_results) - len(problems)
    lines.append("total: %d mutants, %d killed, %d survivors, %d crashes"
                 % (len(all_results), killed, survivors, crashes))
    classified = classifier_probes(source)
    rejected = classified.count("crash")
    lines.append("classifier probes: %d/%d rejected as crashes or malformed results"
                 % (rejected, len(classified)))
    for line in lines:
        print(line)
    digest = hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()
    if not problems and rejected == len(classified):
        print("MUTATION-PASS sha256 " + digest)
        return 0
    print("MUTATION-FAIL sha256 " + digest)
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
