"""Rebuild the coefficient rows from their differential recurrence."""
import argparse
import json
import os
import stat
import sys
from pathlib import Path


PUBLIC_FILES = (
    "README.md", "MANUSCRIPT.md", "verify_krawtchouk_2adic.py", "independent_oracle.py",
    "mutate_krawtchouk_2adic.py", "verify_bundle.py", "CERTIFICATES.json",
    "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)


class IncorrectMath(Exception):
    pass


class BadCertificate(Exception):
    pass


class UnsafePath(Exception):
    pass


def safe_path(text, allow_links=False):
    candidate = Path(text)
    if not candidate.is_absolute():
        candidate = Path(os.getcwd()).joinpath(candidate)
    try:
        for prefix in (*reversed(candidate.parents), candidate):
            info = os.lstat(prefix)
            if stat.S_ISLNK(info.st_mode) and not allow_links:
                raise UnsafePath("symlink")
        target = candidate.resolve(strict=True)
    except (OSError, RuntimeError):
        raise UnsafePath("path-component") from None
    return target


def validate_environment(directory):
    for key in ("TMPDIR", "TEMP", "TMP"):
        if key in os.environ:
            raw = Path(os.getcwd()).joinpath(os.environ[key])
            lexical = Path(os.path.normpath(raw))
            if directory in (raw, *raw.parents, lexical, *lexical.parents):
                raise UnsafePath("temp-contained")
            target = safe_path(raw, allow_links=True)
            if directory in (target, *target.parents):
                raise UnsafePath("temp-contained")
            if not target.is_dir():
                raise UnsafePath("temp-directory")


def validate_files(directory):
    for entry in directory.iterdir():
        if entry.name in PUBLIC_FILES and not safe_path(entry).is_file():
            raise UnsafePath("file-type")


def factorial_power(m):
    return m - m.bit_count()


def integer_power(nonzero):
    m = abs(nonzero)
    if m == 0:
        raise IncorrectMath("zero-input")
    return factorial_power(m) - factorial_power(m-1)


def choose_power(n, k):
    return factorial_power(n) - factorial_power(k) - factorial_power(n-k)


def coefficient_row(a, b, end):
    n = a + b
    result = [1]
    previous = 0
    for k in range(1, min(n, end)+1):
        numerator = (b-a)*result[-1] - (n-k+2)*previous
        coefficient, remainder = divmod(numerator, k)
        if remainder:
            raise IncorrectMath("recurrence-integrality")
        previous = result[-1]
        result.append(coefficient)
    return result


def exclusion_list(n, a, k):
    why = []
    rank = integer_power(n) if n > 0 else None
    if n < 2 or n & 1:
        why.append("even-positive-n")
    if a < 1 or k < a or k > n:
        why.append("ordered-range")
    if rank is not None and a.bit_length() > rank:
        why.append("cutoff")
    if n and a and k and rank:
        loss = 1 + integer_power(a) + integer_power(k) - rank
        if (a | k) & 1 and loss == 0:
            why.append("delta")
        if (a | k) & 1 == 0 and loss < 0:
            why.append("both-even-negative")
    return why


def term_powers(n, a, k, last):
    return [j + choose_power(a, j) + choose_power(k, j) - choose_power(n, j)
            for j in range(last+1)]


def band_case(n, a, k, r, value):
    baseline = choose_power(n, k)
    loss = integer_power(a) + integer_power(k) + 1 - r
    odd_index = (a | k) & 1
    power_of_two = n.bit_count() == 1
    orders = term_powers(n, a, k, a)
    if orders[:2] != [0, loss]:
        raise IncorrectMath("first-orders")
    if any(order <= loss for order in orders[3:]):
        raise IncorrectMath("later-orders")
    if a >= 2 and (orders[2] > loss if odd_index else orders[2] == loss) is False:
        raise IncorrectMath("second-order")
    if odd_index:
        if loss != 0:
            expected = baseline + (loss if loss < 0 else 0)
            mismatch = value == 0 or integer_power(value) != expected
            if not mismatch and power_of_two and k < n:
                if loss >= 0 or integer_power(value) != 1 + integer_power(a):
                    raise IncorrectMath("power-law")
            return ("negative_delta" if loss < 0 else "positive_delta"), baseline, expected
        if value and integer_power(value) <= baseline:
            raise IncorrectMath("boundary-gain")
        if power_of_two:
            if value or n//2 not in (a, k):
                raise IncorrectMath("power-tie")
            return "power_boundary_zeros", baseline, None
        return ("general_boundary_nonzeros" if value else "general_boundary_zeros"), baseline, None
    if loss >= 0:
        return "both_even_formula", baseline, baseline
    if value and integer_power(value) <= baseline + loss:
        raise IncorrectMath("even-index-gain")
    return "both_even", baseline, None


# Each tuple gives the exponents, degree, and expected signed coefficient.
EXAMPLES = (
    ("negative-delta", 3, 5, 3, -6),
    ("positive-delta", 7, 1, 8, -1),
    ("both-even-rise", 2, 14, 2, 64),
    ("both-even-zero", 2, 14, 6, 0),
    ("both-even-positive", 2, 2, 2, -2),
    ("both-even-delta-zero", 2, 6, 2, 4),
    ("both-even-delta-zero-wide", 2, 22, 2, 188),
    ("general-boundary-rise", 1, 5, 1, 4),
    ("general-boundary-zero", 1, 5, 3, 0),
    ("power-boundary-left", 8, 8, 9, 0),
    ("power-boundary-degree", 3, 5, 4, 0),
    ("cutoff-rise", 3, 31, 4, 19344),
    ("cutoff-zero", 3, 31, 12, 0),
    ("offset-seven-even-index", 2, 47, 21, 0),
    ("offset-seven-odd-index", 3, 14, 5, 0),
    ("reversed-order", 3, 5, 1, 2),
    ("zero-index", 0, 8, 2, 28),
    ("outside-support", 1, 7, 9, 0),
    ("high-power-boundary", 256, 256, 257, 0),
)
EXTENSIONS = (
    ("high-128", 63, 65, 96, 1),
    ("high-256-mixed", 127, 129, 192, 1),
    ("high-256-odd", 255, 1, 255, 1),
    ("high-384", 95, 289, 256, 0),
    ("high-512-middle", 255, 257, 257, 1),
    ("high-512-mixed", 257, 255, 384, 1),
    ("high-512-odd", 511, 1, 511, 1),
    ("high-512-end", 511, 1, 512, 0),
)


# Examples that also run the full term-order band inspection.
BAND_EXAMPLES = frozenset((
    "both-even-rise", "both-even-zero", "both-even-positive",
    "both-even-delta-zero", "both-even-delta-zero-wide",
))


def generate_witnesses():
    result = {}
    for case in EXAMPLES + EXTENSIONS:
        name, a, b, k, expected = case
        n = a+b
        value = coefficient_row(a, b, k)[k] if k <= n else 0
        order = integer_power(value) if value else None
        if case in EXAMPLES and value != expected:
            raise IncorrectMath("example-coefficient")
        if case in EXTENSIONS:
            if order != expected:
                raise IncorrectMath("extension-order")
        if case in EXTENSIONS or name in BAND_EXAMPLES:
            _, _, band_expected = band_case(n, a, k, integer_power(n), value)
            if band_expected is not None and (value == 0 or order != band_expected):
                raise IncorrectMath("valuation-law")
        reasons = exclusion_list(n, a, k)
        if value == 0 and not reasons:
            raise IncorrectMath("unexcluded-zero")
        row = {
            "input": [a, b, k],
            "coefficient": value,
            "valuation": order,
            "baseline": choose_power(n, k) if k <= n else None,
            "delta": 1 + integer_power(a) + integer_power(k) - integer_power(n) if a*k else None,
            "excluded": reasons,
            "term_prefix": term_powers(n, a, k, min(3, a, k)) if k <= n else [],
        }
        result[name] = row
    if result["general-boundary-rise"]["term_prefix"] != [0, 0]:
        raise IncorrectMath("first-pair-tie")
    if result["both-even-rise"]["term_prefix"] != [0, -1, -1]:
        raise IncorrectMath("second-pair-tie")
    if result["both-even-delta-zero"]["term_prefix"] != [0, 0, 0]:
        raise IncorrectMath("triple-tie-control")
    if (result["both-even-delta-zero"]["valuation"]
            != result["both-even-delta-zero"]["baseline"]):
        raise IncorrectMath("delta-zero-exact")
    if result["both-even-delta-zero-wide"]["term_prefix"] != [0, 0, 0]:
        raise IncorrectMath("triple-tie-wide")
    if (result["both-even-delta-zero-wide"]["valuation"]
            != result["both-even-delta-zero-wide"]["baseline"]):
        raise IncorrectMath("delta-zero-wide-exact")
    if result["cutoff-zero"]["excluded"] != ["cutoff"]:
        raise IncorrectMath("cutoff-control")
    return result


def enumerate_box():
    counts = {"negative_delta": 0, "positive_delta": 0, "both_even": 0,
              "both_even_formula": 0, "counterexamples": 0,
              "general_boundary_nonzeros": 0, "general_boundary_zeros": 0,
              "power_boundary_nonzeros": 0, "power_boundary_zeros": 0,
              "box_triples": 0, "box_zeros": 0, "normalized_terms": 0,
              "even_baseline": 0, "high_theorem": len(EXTENSIONS)}
    for n in range(65):
        r = integer_power(n) if n else 0
        for a in range(n+1):
            row = coefficient_row(a, n-a, n)
            counts["box_triples"] += len(row)
            if row[-1] != (1 if a % 2 == 0 else -1):
                raise IncorrectMath("leading-coefficient")
            for k, value in enumerate(row):
                if value == 0:
                    if not exclusion_list(n, a, k):
                        raise IncorrectMath("unexcluded-zero")
                    counts["box_zeros"] += 1
                if n and not n & 1 and a and k >= a and a.bit_length() <= r:
                    category, baseline, expected = band_case(n, a, k, r, value)
                    counts[category] += 1
                    counts["normalized_terms"] += len(range(a+1))
                    if category in ("negative_delta", "positive_delta") and baseline > 0:
                        counts["even_baseline"] += 1
                    if expected is not None and (value == 0
                                                 or integer_power(value) != expected):
                        counts["counterexamples"] += 1
    if counts["counterexamples"]:
        raise IncorrectMath("valuation-law")
    return counts


def parse_distinct_fields(items):
    if len({name for name, _ in items}) < len(items):
        raise BadCertificate("duplicate")
    return dict(items)


def bad_json_number(_number):
    raise BadCertificate("number")


def load_certificate(directory):
    source = safe_path(directory.joinpath("CERTIFICATES.json"))
    if not source.is_file():
        raise UnsafePath("file-type")
    try:
        with source.open("rb") as stream:
            return json.load(stream, parse_constant=bad_json_number, parse_float=bad_json_number,
                             object_pairs_hook=parse_distinct_fields)
    except (ValueError, UnicodeError):
        raise BadCertificate("json") from None


def serialized(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def validate_certificate_header(certificate, witnesses):
    if not isinstance(certificate, dict) or sorted(certificate) != ["counts", "format", "witnesses"]:
        raise BadCertificate("fields")
    if serialized(certificate["format"]) != "1":
        raise BadCertificate("format")
    if serialized(certificate["witnesses"]) != serialized(witnesses):
        raise BadCertificate("witnesses")
    if not isinstance(certificate["counts"], dict) or any(
            type(number) is not int for number in certificate["counts"].values()):
        raise BadCertificate("counts")


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--root", default=str(Path(__file__).parent))
    options.add_argument("--pure-math", action="store_true")
    args = options.parse_args()
    try:
        safe_path(__file__)
        directory = safe_path(args.root)
        if not directory.is_dir():
            raise UnsafePath("root-directory")
        validate_environment(directory)
        if not args.pure_math:
            validate_files(directory)
        certificate = None if args.pure_math else load_certificate(directory)
        witnesses = generate_witnesses()
        if not args.pure_math:
            validate_certificate_header(certificate, witnesses)
        counts = enumerate_box()
        if not args.pure_math and serialized(certificate["counts"]) != serialized(counts):
            raise BadCertificate("counts")
    except IncorrectMath as issue:
        print(f"math-reject:{issue}", file=sys.stderr)
        return 10
    except BadCertificate as issue:
        print(f"certificate-reject:{issue}", file=sys.stderr)
        return 11
    except UnsafePath as issue:
        print(f"guard-reject:{issue}", file=sys.stderr)
        return 12
    print(serialized({"format": 1, "counts": counts, "witnesses": witnesses}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
