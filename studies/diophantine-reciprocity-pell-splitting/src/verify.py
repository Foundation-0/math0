"""Exact verifier for the study.

Run without options it changes nothing: it checks the stored certificates, rebuilds the random
mutants, compares both with the Lean files that the kernel checks, repeats the main results by
direct search, and compares the summary with the stored one. `--write` refreshes the Lean files
and the summary.

Only integers are used.
"""

import hashlib
import json
import sys
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import checker  # noqa: E402
import make_suite  # noqa: E402

ROOT = HERE.parent
CERTIFICATES = ROOT / "data" / "certificates.json"
SUMMARY = ROOT / "data" / "mutation_parity.json"
LEAN = ROOT / "lean" / "DiophantineReciprocity"
MUTANTS = 1200
PER_FILE = 200
SEED = "diophantine-reciprocity-1"


class Failure(Exception):
    """Raised when any check fails."""


def require(condition, message):
    if not condition:
        raise Failure(message)


# ---------------------------------------------------------------- input


def reject_real(text):
    """Numbers with a fraction or exponent stay text, so they classify as neither integer."""
    return "real " + text


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), parse_float=reject_real,
                      parse_constant=reject_real)


# ---------------------------------------------------------------- random mutations


class Stream:
    """Integers from SHA-256 in counter mode, the same on every platform."""

    def __init__(self, seed):
        self.seed = seed
        self.counter = 0

    def below(self, bound):
        self.counter += 1
        digest = hashlib.sha256((self.seed + ":" + str(self.counter)).encode()).digest()
        return int.from_bytes(digest, "big") % bound

    def pick(self, items):
        return items[self.below(len(items))]


STRANGE = ("7", None, True, False, "", [[1]], ["x"], {"n": 1})


def nudge(stream, value):
    step = stream.pick((1, -1, 1, -1, 2, -2, 4, -4, 8, 10, 100))
    return stream.pick((value + step, value + step, value + step, -value, 2 * value, 0,
                        value * value, value // 2, value + 2000, value + 2000))


def mutate_list(stream, items):
    out = list(items)
    choice = stream.below(7)
    if choice == 6:
        out = []
    elif choice == 0 or not out:
        out.append(1 + stream.below(9))
    elif choice == 1:
        out.pop()
    elif choice == 2:
        out.reverse()
    else:
        position = stream.below(len(out))
        out[position] = nudge(stream, out[position])
    return out


def rebuild(kind, fields):
    """Repair the dependent fields so that some mutants reach the late conditions."""
    out = list(fields)
    if kind == "cf_convergent":
        num, den = make_suite.convergent(out[0])
        out[1:] = [num, den, (-1) ** len(out[0])]
    elif kind in ("pell_positive", "pell_negative") and 0 <= out[3] <= 80:
        out[4], out[5] = checker.pell_power(out[0], out[1], out[2], out[3])
    elif kind == "neg_pell_obstruction":
        out[0] = out[0] * 2 if out[1] else out[2] * 4
    elif kind == "quadratic_reciprocity_witness" and 0 < out[0] < 3000 and 0 < out[2] < 3000:
        out[6] = make_suite.count_below_diagonal(out[0], out[2])
        out[7] = make_suite.count_below_diagonal(out[2], out[0])
    elif kind == "gaussian_split":
        out[0] = out[2] * out[2] + out[3] * out[3]
        out[1] = isqrt(out[0])
    elif kind == "eisenstein_split":
        out[0] = out[2] * out[2] + out[2] * out[3] + out[3] * out[3]
        out[1] = isqrt(out[0])
    elif kind == "sum_of_squares_obstruction" and out[1] == 3 and 0 <= out[2] <= 70:
        out[0] = 4 ** out[2] * (8 * out[3] + 7)
    return out


def mutate(stream, pool):
    source = stream.pick(pool)
    kind, fields = source["kind"], list(source["fields"])
    choice = stream.below(20)
    if choice == 0:
        fields.pop(stream.below(len(fields)))
    elif choice == 1:
        fields.insert(stream.below(len(fields) + 1), stream.below(9))
    elif choice == 2:
        fields[stream.below(len(fields))] = stream.pick(STRANGE)
    elif choice == 3:
        kind = stream.pick(tuple(checker.KINDS) + ("pell_cubic", "", "GAUSSIAN_SPLIT"))
    elif choice == 4:
        i, j = stream.below(len(fields)), stream.below(len(fields))
        fields[i], fields[j] = fields[j], fields[i]
    elif choice == 5:
        other = stream.pick([entry for entry in pool if entry["kind"] == kind])
        position = stream.below(len(fields))
        fields[position] = other["fields"][position]
    else:
        position = stream.below(len(fields))
        value = fields[position]
        if type(value) is list:
            fields[position] = mutate_list(stream, value)
        else:
            fields[position] = nudge(stream, value)
        if choice >= 13:
            fields = rebuild(kind, fields)
    return source["id"], kind, fields


def build_mutants(entries):
    pool = [entry for entry in entries if entry["expected"] == "accepted"]
    seen = {json.dumps([entry["kind"], entry["fields"]]) for entry in entries}
    stream, out = Stream(SEED), []
    while len(out) < MUTANTS:
        origin, kind, fields = mutate(stream, pool)
        key = json.dumps([kind, fields])
        if key in seen:
            continue
        seen.add(key)
        out.append({"origin": origin, "kind": kind, "fields": fields,
                    "verdict": checker.check(kind, fields) or "accepted"})
    return out


# ---------------------------------------------------------------- Lean rendering


def lean_int(value):
    return str(value) if value >= 0 else "(" + str(value) + ")"


def lean_field(value):
    shape = checker.classify(value)
    if shape == "int":
        return ".int " + lean_int(value)
    if shape == "ints":
        return ".ints [" + ", ".join(str(item) for item in value) + "]"
    return ".other"


def lean_row(kind, fields, verdict):
    name = checker.KINDS.get(kind, "unknown")
    expected = "none" if verdict == "accepted" else "some ." + verdict
    body = ", ".join(lean_field(value) for value in fields)
    return "  (⟨." + name + ", [" + body + "]⟩, " + expected + ")"


HEADER = """import DiophantineReciprocity.Certificates

/-!
# {title}

Written by `src/verify.py --write`. Each row is a certificate and the verdict of the Python
checker. The theorem below fails to compile if the Lean checker disagrees on any row.
-/

namespace DiophantineReciprocity

def {name} : List (Certificate × Option Fault) := [
{rows}
]

/-- The kernel evaluates `check` on every row and finds the stated verdict. -/
theorem {name}_agree : agrees {name} = true := by decide +kernel

theorem {name}_length : {name}.length = {count} := by decide +kernel
"""

SUITE_TAIL = """
/-- Every accepted row proves its claim. -/
theorem suite_claims {c : Certificate} (h : (c, none) ∈ suite) : Claim c :=
  claims_of_agrees suite_agree h

/-- A verdict that differs from the given one. -/
def otherVerdict : Option Fault → Option Fault
  | none => some .unknownKind
  | some _ => none

/-- Control: after every expected verdict is changed, no row agrees. -/
theorem suite_control : (suite.all fun e => !decide (check e.1 = otherVerdict e.2)) = true := by
  decide +kernel
"""


def render(name, title, rows, tail=""):
    text = HEADER.format(title=title, name=name, rows=",\n".join(rows), count=len(rows))
    return text + tail + "\nend DiophantineReciprocity\n"


def lean_files(entries, mutants):
    files = {"Suite.lean": render(
        "suite", "The stored certificates",
        [lean_row(e["kind"], e["fields"], e["expected"]) for e in entries], SUITE_TAIL)}
    for part in range(MUTANTS // PER_FILE):
        chunk = mutants[part * PER_FILE:(part + 1) * PER_FILE]
        files["Mutants" + str(part + 1) + ".lean"] = render(
            "mutants" + str(part + 1), "Random mutants, part " + str(part + 1),
            [lean_row(m["kind"], m["fields"], m["verdict"]) for m in chunk])
    return files


# ---------------------------------------------------------------- direct searches


def odd_primes(limit):
    return [p for p in range(3, limit) if all(p % k for k in range(2, isqrt(p) + 1))]


def check_reciprocity():
    primes = odd_primes(200)
    squares = {p: {x * x % p for x in range(1, p)} for p in primes}

    def symbol(a, p):
        return 0 if a % p == 0 else (1 if a % p in squares[p] else -1)

    pairs = 0
    for p in primes:
        require(symbol(-1, p) == (-1) ** ((p - 1) // 2), "first law")
        require(symbol(2, p) == (-1) ** ((p * p - 1) // 8), "second law")
        require(p == 3 or (symbol(-3, p) == 1) == (p % 3 == 1), "symbol of -3")
        for q in primes:
            if p != q:
                half = (p - 1) // 2 * ((q - 1) // 2)
                require(symbol(p, q) * symbol(q, p) == (-1) ** half, "reciprocity")
                require(checker.lattice_sum(p, q) + checker.lattice_sum(q, p) == half, "lattice")
                pairs += 1
    return str(len(primes)) + " odd primes, " + str(pairs) + " ordered pairs"


def expansion(num, den):
    out = []
    while den:
        out.append(num // den)
        num, den = den, num % den
    return out


def check_best_approximation():
    """All fractions with denominator below 40 against every competitor."""
    cases = tight = 0
    for y in range(2, 40):
        for x in range(1, y):
            if gcd(x, y) != 1:
                continue
            quotients = expansion(x, y)
            conv = [make_suite.convergent(quotients[:i + 1]) for i in range(len(quotients))]
            for (p, q), (_, after) in zip(conv, conv[1:]):
                for s in range(1, y + 1):
                    for r in (s * x // y, s * x // y + 1):
                        gap = abs(s * x - r * y)
                        require(s >= after or gap >= abs(q * x - p * y), "second kind")
                        if q * gap < s * abs(q * x - p * y):
                            require(2 * s > after and (s > q or q == after), "first kind")
                            tight += 2 * s == after + 1
                        cases += 1
    return str(cases) + " comparisons, barrier attained " + str(tight) + " times"


def period_of_root(d):
    root = isqrt(d)
    quotients = make_suite.sqrt_quotients(d, 2)
    count = 2
    while quotients[-1] != 2 * root:
        count += 1
        quotients = make_suite.sqrt_quotients(d, count)
    return quotients[1:]


def check_pell():
    exceptions, solvable, obstructed = [], 0, 0
    for d in range(2, 200):
        if isqrt(d) ** 2 == d:
            continue
        period = period_of_root(d)
        require(period[:-1] == period[:-1][::-1], "palindrome")
        x, y = make_suite.convergent([isqrt(d)] + period[:-1])
        sign = x * x - d * y * y
        require(sign == (-1) ** len(period), "period sign")
        blocked = d % 4 == 0 or any(d % q == 0 for q in odd_primes(d + 1) if q % 4 == 3)
        obstructed += blocked
        solvable += sign == -1
        require(not (blocked and sign == -1), "obstruction")
        if not blocked and sign == 1:
            exceptions.append(d)
    return ("nonsquare d < 200: " + str(solvable) + " solvable, " + str(obstructed)
            + " obstructed, neither: " + str(exceptions))


def check_minimality():
    for d in make_suite.SHOWCASE:
        for sign in (1, -1):
            found = make_suite.least_solution(d, sign)
            if found is None or found[1] > 40000:
                continue
            for y in range(1, found[1]):
                t = d * y * y + sign
                require(isqrt(t) ** 2 != t, "smaller solution")
    x, y = 29718, 3805
    require(x * x - 61 * y * y == -1, "negative 61")
    require((x * x + 61 * y * y, 2 * x * y) == (1766319049, 226153980), "square of 61")
    return str(len(make_suite.SHOWCASE)) + " discriminants"


def bad_exponent_even(n, bad):
    q = 2
    while n > 1:
        count = 0
        while n % q == 0:
            n //= q
            count += 1
        if count % 2 and bad(q):
            return False
        q += 1
    return True


def check_forms():
    limit = 2000
    side = range(isqrt(limit) + 1)
    two = {a * a + b * b for a in side for b in side}
    three = {value + c * c for value in two for c in side}
    loeschian = {a * a + a * b + b * b for a in side for b in side}
    excluded = set()
    for n in range(1, limit + 1):
        require((n in two) == bad_exponent_even(n, lambda q: q % 4 == 3), "two squares")
        require((n in loeschian) == bad_exponent_even(n, lambda q: q % 3 == 2), "a2+ab+b2")
        core = n
        while core % 4 == 0:
            core //= 4
        if core % 8 == 7:
            excluded.add(n)
            require(n not in three, "three squares")
        else:
            require(n in three, "three squares converse")
    return ("n <= " + str(limit) + ": " + str(sum(1 for value in two if 0 < value <= limit))
            + " two-square, " + str(sum(1 for value in loeschian if 0 < value <= limit))
            + " Loeschian, " + str(len(excluded)) + " not three-square")


def check_division():
    """Largest ratio N(r)/N(b) for rounded division, as an exact pair."""
    results = []
    for s in (0, -1):
        def norm(a, b, trace=s):
            return a * a + trace * a * b + b * b
        best = (0, 1)
        for c in range(-6, 7):
            for d in range(-6, 7):
                size = norm(c, d)
                if size == 0:
                    continue
                for a in range(-9, 10):
                    for b in range(-9, 10):
                        # a + b t times the conjugate of c + d t
                        e, f = c + s * d, -d
                        u, v = a * e - b * f, a * f + b * e + s * b * f
                        q, r = (2 * u + size) // (2 * size), (2 * v + size) // (2 * size)
                        g, h = a - (c * q - d * r), b - (c * r + d * q + s * d * r)
                        rest = norm(g, h)
                        require(rest < size, "descent")
                        if rest * best[1] > best[0] * size:
                            best = (rest, size)
        shared = gcd(*best)
        results.append(str(best[0] // shared) + "/" + str(best[1] // shared))
        require(2 * best[0] <= best[1] if s == 0 else 4 * best[0] <= 3 * best[1],
                "division constants")
    return "largest N(r)/N(b): Gaussian " + results[0] + ", Eisenstein " + results[1]


# ---------------------------------------------------------------- report


def tally(values):
    return {key: values.count(key) for key in sorted(set(values))}


def run(write):
    entries = load(CERTIFICATES)
    require(len(entries) >= 60, "too few certificates")
    for entry in entries:
        verdict = checker.check(entry["kind"], entry["fields"]) or "accepted"
        require(verdict == entry["expected"], "certificate " + str(entry["id"]) + ": " + verdict)
    stored = [entry["expected"] for entry in entries]
    require(set(stored) == set(checker.FAULTS) | {"accepted"}, "a fault code is not covered")

    mutants = build_mutants(entries)
    verdicts = [m["verdict"] for m in mutants]
    require(set(verdicts) <= set(checker.FAULTS) | {"accepted"}, "unknown verdict")
    files = lean_files(entries, mutants)
    digest = hashlib.sha256()
    for name in sorted(files):
        digest.update(files[name].encode("utf-8"))
    summary = {
        "seed": SEED,
        "stored_certificates": len(entries),
        "stored_accepted": stored.count("accepted"),
        "stored_verdicts": tally(stored),
        "mutants": len(mutants),
        "mutants_accepted": verdicts.count("accepted"),
        "mutant_verdicts": tally(verdicts),
        "mutant_kinds": tally([checker.KINDS.get(m["kind"], "unknown") for m in mutants]),
        "fault_codes": len(checker.FAULTS),
        "fault_codes_hit_by_mutants": len(set(verdicts) - {"accepted"}),
        "verdicts_compared_by_the_kernel": len(entries) + len(mutants),
        "disagreements": 0,
        "kernel_theorems": ["suite_agree", "suite_control"]
        + ["mutants" + str(i + 1) + "_agree" for i in range(MUTANTS // PER_FILE)],
        "lean_files_sha256": digest.hexdigest(),
    }
    text = json.dumps(summary, indent=2) + "\n"
    if write:
        for name, body in files.items():
            (LEAN / name).write_text(body, encoding="utf-8")
        SUMMARY.write_text(text, encoding="utf-8")
    for name, body in files.items():
        require((LEAN / name).read_text(encoding="utf-8") == body, name + " is out of date")
    require(SUMMARY.read_text(encoding="utf-8") == text, "summary is out of date")

    print("stored certificates:", len(entries), "accepted:", stored.count("accepted"))
    print("random mutants:", len(mutants), "accepted:", verdicts.count("accepted"),
          "fault codes hit:", summary["fault_codes_hit_by_mutants"], "of", len(checker.FAULTS))
    print("Lean files match the Python verdicts:", len(files))
    print("reciprocity:", check_reciprocity())
    print("best approximation:", check_best_approximation())
    print("Pell:", check_pell())
    print("least solutions:", check_minimality())
    print("forms:", check_forms())
    print("division:", check_division())
    print("lean files sha256:", digest.hexdigest())
    print("all checks passed")


def main():
    arguments = sys.argv[1:]
    if arguments not in ([], ["--write"]):
        print("usage: verify.py [--write]")
        return 2
    try:
        run(arguments == ["--write"])
    except Failure as failure:
        print("FAILED:", failure)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
