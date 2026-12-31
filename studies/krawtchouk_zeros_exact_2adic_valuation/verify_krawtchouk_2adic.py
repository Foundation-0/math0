"""Check the signed convolution and the valuations of its normalized terms."""
import argparse
import json
import os
import stat
import sys
from fractions import Fraction
from math import comb
from pathlib import Path


PUBLIC_FILES = (
    "README.md", "MANUSCRIPT.md", "verify_krawtchouk_2adic.py", "independent_oracle.py",
    "mutate_krawtchouk_2adic.py", "verify_bundle.py", "CERTIFICATES.json",
    "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)


class MathRejection(Exception):
    pass


class CertificateRejection(Exception):
    pass


class PathRejection(Exception):
    pass


def demand(ok, reason):
    if not ok:
        raise MathRejection(reason)


def inspected_path(raw, *, reject_links=True):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    prefix = Path(path.anchor)
    for part in (None, *path.parts[1:]):
        if part is not None:
            prefix = prefix.joinpath(part)
        try:
            mode = os.lstat(prefix).st_mode
        except OSError:
            raise PathRejection("path-component") from None
        if reject_links and stat.S_ISLNK(mode):
            raise PathRejection("symlink")
    try:
        return path, path.resolve(strict=True)
    except (OSError, RuntimeError):
        raise PathRejection("path-component") from None


def check_temp(root):
    for name in ("TMPDIR", "TEMP", "TMP"):
        raw = os.environ.get(name)
        if raw is None:
            continue
        unresolved = Path.cwd().joinpath(raw)
        if any(path.is_relative_to(root) for path in
               (unresolved, Path(os.path.normpath(unresolved)))):
            raise PathRejection("temp-contained")
        _, resolved = inspected_path(raw, reject_links=False)
        if resolved.is_relative_to(root):
            raise PathRejection("temp-contained")
        if not resolved.is_dir():
            raise PathRejection("temp-directory")


def check_present_files(root):
    for name in PUBLIC_FILES:
        path = root.joinpath(name)
        try:
            mode = os.lstat(path).st_mode
        except FileNotFoundError:
            continue
        inspected_path(path)
        if not stat.S_ISREG(mode):
            raise PathRejection("file-type")


def coefficient(a, b, k):
    return sum((1 if j % 2 == 0 else -1) * comb(a, j) * comb(b, k-j)
               for j in range(max(0, k-b), min(a, k)+1))


def v2(value):
    demand(value != 0, "valuation-of-zero")
    return (value & -value).bit_length() - 1


def rational_v2(value):
    return v2(value.numerator) - v2(value.denominator)


def delta_for(a, k, r):
    return 1 + v2(a) + v2(k) - r


def exclusions(n, a, k):
    r = v2(n) if n else None
    reasons = []
    if not n or r == 0:
        reasons.append("even-positive-n")
    if not 1 <= a <= k <= n:
        reasons.append("ordered-range")
    if r is not None and a >= 1 << r:
        reasons.append("cutoff")
    if a and k and r is not None:
        delta = delta_for(a, k, r)
        if (a % 2 == 1 or k % 2 == 1) and delta == 0:
            reasons.append("delta")
        if a % 2 == 0 and k % 2 == 0 and delta < 0:
            reasons.append("both-even-negative")
    return reasons


def normalized_term(n, a, k, j):
    sign = 1 if j % 2 == 0 else -1
    return Fraction(sign * (1 << j) * comb(a, j) * comb(k, j), comb(n, j))


def inspect_band(n, a, k, r, value):
    baseline = comb(n, k)
    delta = delta_for(a, k, r)
    terms = [normalized_term(n, a, k, j) for j in range(a+1)]
    demand(sum(terms) == Fraction(value, baseline), "normalized-sum")
    valuations = [rational_v2(t) for t in terms]
    demand(valuations[0] == 0 and valuations[1] == delta, "initial-terms")
    odd = a % 2 == 1 or k % 2 == 1
    for j in range(1, a+1):
        denominator = comb(n-1, j-1)
        demand(denominator % 2 == 1, "kummer-oddness")
        if j == 1:
            continue
        gap = (j - 1 - v2(j) + v2(comb(a-1, j-1))
               + v2(comb(k-1, j-1)) - v2(denominator))
        demand(valuations[j] - valuations[1] == gap, "relative-valuation")
        if j == 2:
            demand(gap >= 1 if odd else gap == 0, "second-term-gap")
        else:
            demand(j-1 > v2(j) and gap >= 1, "later-term-gap")
    expected = None
    if odd and delta:
        minimum = min(0, delta)
        winner = 1 if delta < 0 else 0
        demand(min(valuations) == minimum and valuations.count(minimum) == 1
               and valuations[winner] == minimum, "unique-minimum")
        expected = v2(baseline) + minimum
    if odd and delta == 0:
        demand(value == 0 or v2(value) > v2(baseline), "boundary-rise")
        if n == 1 << r:
            demand(value == 0 and (a == n//2 or k == n//2), "power-boundary")
    if not odd and delta < 0:
        demand(value == 0 or v2(value) >= v2(baseline) + delta + 1,
               "both-even-rise")
    if not odd and delta >= 0:
        if delta > 0:
            demand(min(valuations) == 0 and valuations.count(0) == 1
                   and valuations[0] == 0, "both-even-unique-minimum")
        else:
            demand(valuations[:3] == [0, 0, 0]
                   and all(v >= 1 for v in valuations[3:]),
                   "both-even-triple-tie")
        expected = v2(baseline)
    return delta, odd, len(terms), expected


# The small witnesses specify exact signed values. Larger ones specify valuations.
SMALL = {
    "negative-delta": (3, 5, 3, -6),
    "positive-delta": (7, 1, 8, -1),
    "both-even-rise": (2, 14, 2, 64),
    "both-even-zero": (2, 14, 6, 0),
    "both-even-positive": (2, 2, 2, -2),
    "both-even-delta-zero": (2, 6, 2, 4),
    "both-even-delta-zero-wide": (2, 22, 2, 188),
    "general-boundary-rise": (1, 5, 1, 4),
    "general-boundary-zero": (1, 5, 3, 0),
    "power-boundary-left": (8, 8, 9, 0),
    "power-boundary-degree": (3, 5, 4, 0),
    "cutoff-rise": (3, 31, 4, 19344),
    "cutoff-zero": (3, 31, 12, 0),
    "offset-seven-even-index": (2, 47, 21, 0),
    "offset-seven-odd-index": (3, 14, 5, 0),
    "reversed-order": (3, 5, 1, 2),
    "zero-index": (0, 8, 2, 28),
    "outside-support": (1, 7, 9, 0),
    "high-power-boundary": (256, 256, 257, 0),
}
HIGH = {
    "high-128": (63, 65, 96, 1),
    "high-256-mixed": (127, 129, 192, 1),
    "high-256-odd": (255, 1, 255, 1),
    "high-384": (95, 289, 256, 0),
    "high-512-middle": (255, 257, 257, 1),
    "high-512-mixed": (257, 255, 384, 1),
    "high-512-odd": (511, 1, 511, 1),
    "high-512-end": (511, 1, 512, 0),
}


# Small witnesses that also run the full term-by-term band inspection.
BAND_SMALL = frozenset((
    "both-even-rise", "both-even-zero", "both-even-positive",
    "both-even-delta-zero", "both-even-delta-zero-wide",
))


def witness_report():
    rows = {}
    for label, (a, b, k, expected) in (SMALL | HIGH).items():
        n = a + b
        value = coefficient(a, b, k)
        power = v2(value) if value else None
        r = v2(n)
        if label in SMALL:
            demand(value == expected, "signed-witness")
        else:
            demand(power == expected, "large-witness")
        if label in HIGH or label in BAND_SMALL:
            _, _, _, band_expected = inspect_band(n, a, k, r, value)
            if band_expected is not None:
                demand(value != 0 and power == band_expected, "valuation-formula")
        reasons = exclusions(n, a, k)
        demand(value != 0 or bool(reasons), "zero-exclusion")
        prefix = [rational_v2(normalized_term(n, a, k, j))
                  for j in range(min(a, k, 3)+1)] if k <= n else []
        baseline = v2(comb(n, k)) if k <= n else None
        delta = delta_for(a, k, r) if a and k else None
        rows[label] = {"input": [a, b, k], "coefficient": value,
                       "valuation": power, "baseline": baseline, "delta": delta,
                       "excluded": reasons, "term_prefix": prefix}
    demand(rows["both-even-zero"]["term_prefix"] == [0, -1, -1], "witness-second-tie")
    demand(rows["both-even-positive"]["delta"] == 1, "witness-positive-tie")
    demand(rows["both-even-delta-zero"]["term_prefix"] == [0, 0, 0], "witness-triple-tie")
    demand(rows["both-even-delta-zero"]["valuation"]
           == rows["both-even-delta-zero"]["baseline"], "witness-delta-zero-exact")
    demand(rows["both-even-delta-zero-wide"]["term_prefix"] == [0, 0, 0],
           "witness-triple-tie-wide")
    demand(rows["both-even-delta-zero-wide"]["valuation"]
           == rows["both-even-delta-zero-wide"]["baseline"], "witness-delta-zero-wide-exact")
    demand(rows["general-boundary-rise"]["term_prefix"] == [0, 0], "witness-first-tie")
    demand(rows["general-boundary-rise"]["valuation"] == 2, "witness-boundary-rise")
    demand(rows["cutoff-zero"]["excluded"] == ["cutoff"]
           and comb(33, 2) % 2 == 0, "witness-cutoff")
    return rows


def math_report():
    witnesses = witness_report()
    counts = dict.fromkeys((
        "box_triples", "box_zeros", "negative_delta", "positive_delta",
        "even_baseline", "both_even", "both_even_formula", "counterexamples",
        "power_boundary_zeros", "power_boundary_nonzeros",
        "general_boundary_zeros", "general_boundary_nonzeros", "normalized_terms",
    ), 0)
    for n in range(65):
        r = v2(n) if n else 0
        for a in range(n+1):
            for k in range(n+1):
                value = coefficient(a, n-a, k)
                counts["box_triples"] += 1
                if value == 0:
                    counts["box_zeros"] += 1
                    demand(bool(exclusions(n, a, k)), "zero-exclusion")
                if not (r and 1 <= a <= k and a < 1 << r):
                    continue
                delta, odd, terms, expected = inspect_band(n, a, k, r, value)
                counts["normalized_terms"] += terms
                if expected is not None and (value == 0 or v2(value) != expected):
                    counts["counterexamples"] += 1
                if not odd:
                    counts["both_even_formula" if delta >= 0 else "both_even"] += 1
                elif delta == 0:
                    size = "power" if n == 1 << r else "general"
                    result = "nonzeros" if value else "zeros"
                    counts[f"{size}_boundary_{result}"] += 1
                else:
                    counts["negative_delta" if delta < 0 else "positive_delta"] += 1
                    counts["even_baseline"] += comb(n, k) % 2 == 0
    demand(counts["counterexamples"] == 0, "valuation-formula")
    counts["high_theorem"] = len(HIGH)
    return {"format": 1, "counts": counts, "witnesses": witnesses}


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise CertificateRejection("duplicate")
        obj[key] = value
    return obj


def reject_number(_token):
    raise CertificateRejection("number")


def load_certificate(root):
    _, path = inspected_path(root.joinpath("CERTIFICATES.json"))
    if not stat.S_ISREG(os.lstat(path).st_mode):
        raise PathRejection("file-type")
    try:
        return json.loads(path.read_bytes(), object_pairs_hook=unique_object,
                          parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeError, ValueError):
        raise CertificateRejection("json") from None


def exact_match(actual, expected):
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return actual.keys() == expected.keys() and all(
            exact_match(actual[key], value) for key, value in expected.items())
    if isinstance(expected, list):
        return len(actual) == len(expected) and all(
            exact_match(x, y) for x, y in zip(actual, expected))
    return actual == expected


def check_certificate_header(data):
    if type(data) is not dict or set(data) != {"format", "counts", "witnesses"}:
        raise CertificateRejection("fields")
    if type(data["format"]) is not int or data["format"] != 1:
        raise CertificateRejection("format")
    if not exact_match(data["witnesses"], witness_report()):
        raise CertificateRejection("witnesses")
    if type(data["counts"]) is not dict or any(type(v) is not int for v in data["counts"].values()):
        raise CertificateRejection("counts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=os.fspath(Path(__file__).parent))
    parser.add_argument("--pure-math", action="store_true")
    args = parser.parse_args()
    try:
        inspected_path(__file__)
        _, root = inspected_path(args.root)
        if not root.is_dir():
            raise PathRejection("root-directory")
        check_temp(root)
        if not args.pure_math:
            check_present_files(root)
            certificate = load_certificate(root)
            check_certificate_header(certificate)
        report = math_report()
        if not args.pure_math and not exact_match(certificate["counts"], report["counts"]):
            raise CertificateRejection("counts")
    except PathRejection as err:
        print(f"guard-reject:{err}", file=sys.stderr)
        return 12
    except MathRejection as err:
        print(f"math-reject:{err}", file=sys.stderr)
        return 10
    except CertificateRejection as err:
        print(f"certificate-reject:{err}", file=sys.stderr)
        return 11
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
