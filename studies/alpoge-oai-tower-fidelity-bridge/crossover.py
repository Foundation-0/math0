"""Exact crossings for lower bounds on |p/q - r^(1/3)|. See CROSSOVER.md."""

from fractions import Fraction as Q
from itertools import islice
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PADE = HERE.parent / "stepanov"


def first_power(exponent, target, *, strict):
    """Least positive q with q^exponent > target (>= when strict is false)."""
    if (type(exponent) not in (int, Q) or type(target) not in (int, Q)
            or type(strict) is not bool or min(exponent, target) <= 0):
        raise ValueError("expected positive rational inputs and a strictness flag")
    a, b = exponent.as_integer_ratio()
    x, y = (target ** b).as_integer_ratio()
    # Passing is equivalent to q^a > limit. Subtract before dividing at a tie.
    limit = (x if strict else x - 1) // y
    # Find the floor root one bit at a time, comparing only the prefix
    # needed for the current bit. (m << i)^a = m^a << (a*i).
    bits = (limit.bit_length() + a - 1) // a
    skip = max(0, bits - a.bit_length() - 1)
    lo = 0
    for i in reversed(range(skip, bits)):
        lo *= 2
        if (lo + 1)**a <= limit >> (a * i):
            lo += 1
    if skip:
        # Finish by integer Newton iteration from the upper endpoint.
        lo = (lo + 1) << skip
        while True:
            nxt = ((a - 1) * lo + limit // lo**(a - 1)) // a
            if nxt >= lo:
                break
            lo = nxt
    hi = lo + 1
    left, right = lo ** a * y, hi ** a * y
    if not (left <= x < right if strict else left < x <= right):
        raise ArithmeticError("failed adjacent denominator check")
    return hi


def _replay_pade(checks):
    """Run the existing generator and independent Taylor checker read-only."""
    radical = run_path(str(HERE / "arithmetic.py"))["radical"]
    certificate = run_path(str(PADE / "pade.py"))["certificate"]
    results = {}
    for r, seed, inverse, exponent in (
        (2, Q(5, 4), 56623104 * 10**46, Q(609, 250)),
        (17, Q(18, 7), 88864962084864 * 10**44, Q(2201, 1000)),
    ):
        row = certificate(3, r, seed)
        checks["verify"](row)
        if Q(row["C"]) * inverse != 1 or Q(row["mu"]) != exponent:
            raise ArithmeticError("unexpected Padé constant")
        examples = []
        for p, q in islice(checks["convergents"](r, 3), 12):
            small, large = sorted((p**3, r * q**3))
            g = gcd(small, large)
            a, b, c = small // g, (large - small) // g, large // g
            if not (gcd(p, q) == 1 and r % g == 0 and a + b == c
                    and b > 0 and gcd(a, b) == 1 and c >= q**3):
                raise ArithmeticError("invalid primitive cubic triple")
            rad = radical(a, b)
            if (r * p * q * (large - small)) % rad:
                raise ArithmeticError("prime support of cubic triple")
            examples.append([p, q, a, b, c, rad])
        results[r] = (Q(row["C"]), exponent, examples)
    return results


def _exceptions(r, cap, convergents, d=2):
    """List all pairs failing the strict 2+1/d target below a proved tail."""

    def exceptional(p, q):
        # Cube the endpoints p +/- q^(-1-1/d) around q * cbrt(r).
        if d == 2:
            t = q**3
            return t * (p**3 * t + 3 * p - r * t**2)**2 <= (3 * p**2 * t + 1)**2
        if d != 3:
            raise ValueError("unsupported exponent")
        # Sign of A*x^2 + B*x + C at x^3 = q^4 via the cubic norm.
        n, delta = q**4, p**3 - r * q**3
        a = 3 * p**2
        b = 3 * p if delta < 0 else -3 * p
        c = 1 - abs(delta) * n
        return c**3 + b**3 * n + a**3 * n**2 - 3 * a * b * c * n >= 0

    def side(p, q):
        return p**3 - r * q**3

    reduced = [[p, q] for q in range(1, 2**d + 1) for p in range(1, 4 * q)
               if gcd(p, q) == 1 and exceptional(p, q)]
    u, v, p, q = 0, 1, 1, 0
    for count, (a, b) in enumerate(convergents(r, 3)):
        # Recheck the complete continued fraction prefix. One further
        # mediant crosses the root, so no partial quotient was skipped.
        k = (a - u) // p
        if not (k >= 1 and (u + k * p, v + k * q) == (a, b)
                and side(a, b) * side(u, v) > 0
                and side(a, b) * side(a + p, b + q) < 0):
            raise ArithmeticError("bad continued fraction prefix")
        if b >= cap:
            break
        if b > 2**d and exceptional(a, b):  # Legendre covers all these denominators.
            reduced.append([a, b])
        u, v, p, q = p, q, a, b
    else:
        raise ArithmeticError("continued fraction stopped before the tail")
    b_next = b
    # Multiples keep the same error and decrease the target monotonically.
    pairs = []
    for a, b in reduced:
        k = 1
        while k * b < cap and exceptional(k * a, k * b):
            pairs.append([k * a, k * b])
            k += 1
    return {"convergents_below_tail": count, "next_denominator": b_next,
            "pairs": pairs, "reduced_from": 1 + max(q for _, q in reduced),
            "all_from": 1 + max(q for _, q in pairs)}


def _abc(measures):
    # For x=p/q and alpha=r^(1/3) both <= M, the radical is at most
    # r*p*q*|p^3-r*q^3| <= 3*r*M^3*q^5*|x-alpha|.
    for r, bound, denominator in ((2, Q(3, 2), 32), (17, Q(3), 2048)):
        if not ((bound - Q(1, denominator))**3 > r
                and 3 * r * bound**3 < denominator):
            raise ArithmeticError("cubic envelope fails")
    towers = run_path(str(HERE / "towers.py"))
    multipliers = towers["hierarchy"](6, 1)
    fields = [k.fields() for k in multipliers]
    if fields != [(2, 3, 150, 1), (3, 4, 50 * 64000 * 8, 3), (2, 6, 7 * 10**15, 1)]:
        raise ArithmeticError("unexpected abc multipliers at epsilon = 1/6")
    saving = 1 / (1 + Q(1, 6))
    beta = 5 - 3 * saving
    c, mu = measures["Bennett"]
    gap = mu - beta
    if not (32 * c == 2**3 and gap > 0 and 3 / gap == 140
            and saving / gap == 40 and measures["Pade17"][1] < beta):
        raise ArithmeticError("symbolic crossover fails")
    # K >= tower 3 90. Then log10 K > 2^128 / 4, since 16 > 10.
    orders = 10**30
    if not (2**90 >= 128 and 2**4 > 10 and saving * 2**128 / 4 - orders - 58 > orders
            and 3 * orders < 2**128 // 4):
        raise ArithmeticError("insufficient separation")
    for coefficient, exponent in measures.values():
        if coefficient < Q(1, 10**58) or exponent - beta > 1:
            raise ArithmeticError("invalid uniform estimates")
    return {"epsilon": "1/6", "multipliers": fields, "power_of_K_in_denominator": str(saving),
            "mu": str(beta), "Bennett_tie_q": "2^140*K^40",
            "log10_q_at_most": orders, "log10_direct_over_abc_greater_than": orders}


def _roth():
    # Source uses a natural (floor) binary logarithm. E is the exponent
    # in the threshold log q >= 2^E (1 + log ||f||_1).
    exponents = {}
    for n in (1, 2):
        log_floor = (3 * (n + 1)).bit_length() - 1
        e = 2**64 * (n + 1)**6 * (log_floor + 2)**5
        if not (3 * 10**30 < 2**128 and 128 < e and e + 3 < 2**102):
            raise ArithmeticError("failed Roth threshold bracket")
        exponents[str(2 + Q(1, n + 1))] = e
    return exponents


def verify():
    checks = run_path(str(PADE / "padecheck.py"))
    pade = _replay_pade(checks)
    # Each entry is C, mu in C / q^mu.
    measures = {
        "Baker": (Q(1, 10**6), Q(591, 200)),
        "Easton": (Q(11, 500000000), Q(559, 200)),
        "Bennett": (Q(1, 4), Q(49, 20)),
        "Voutier": (Q(1, 4), Q(973, 400)),
        "Pade2": pade[2][:2],
        "Pade17": pade[17][:2],
    }
    crossings = {}
    for name, label, (other, nu) in (
        ("Easton", "Baker", measures["Baker"]),
        ("Voutier", "unit_5/2", (1, Q(5, 2))),
        ("Bennett", "unit_5/2", (1, Q(5, 2))),
        ("Pade17", "unit_5/2", (1, Q(5, 2))),
        ("Pade17", "unit_7/3", (1, Q(7, 3))),
        ("Pade2", "Liouville", (Q(1, 27), 3)),
        ("Pade17", "Liouville", (Q(1, 972), 3)),
    ):
        c, mu = measures[name]
        crossings[name + "_over_" + label] = first_power(nu - mu, other / c, strict=True)
    # |p^3-r*q^3| > C*q^(3-mu), so equality already excludes the given height.
    exclusions = {name: first_power(3 - mu, 1000 / c, strict=False)
                  for name, (c, mu) in measures.items()}
    if (crossings["Voutier_over_unit_5/2"] != 830629362
            or crossings["Easton_over_Baker"] != 22901200281
            or crossings["Bennett_over_unit_5/2"] != 2**40 + 1
            or exclusions["Baker"] != 10**200 or exclusions["Voutier"] != 2224551):
        raise ArithmeticError("unexpected first denominator")
    exceptions = {
        str(r): _exceptions(r, crossings[name + "_over_unit_5/2"], checks["convergents"])
        for r, name in ((2, "Voutier"), (17, "Pade17"))
    }
    if (exceptions["2"]["pairs"] != [[1, 1], [2, 1], [5, 4]]
            or exceptions["17"]["pairs"] != [[2, 1], [3, 1], [5, 2], [18, 7],
                                               [36, 14], [54, 21], [72, 28]]):
        raise ArithmeticError("unexpected exception set")
    finer = _exceptions(17, crossings["Pade17_over_unit_7/3"], checks["convergents"], d=3)
    expected = exceptions["17"]["pairs"] + [[90, 35], [108, 42], [314892, 122465]]
    if finer["pairs"] != expected:
        raise ArithmeticError("unexpected 7/3 exception set")
    return {"abc_multiplier": _abc(measures), "roth_exponents": _roth(),
            "exceptions_5/2": exceptions, "exceptions_7/3": {"17": finer},
            "measures": {name: [str(c), str(mu)] for name, (c, mu) in measures.items()},
            "first_strict": crossings, "first_excluded_for_1000": exclusions,
            "primitive_examples": {str(r): row[2] for r, row in pade.items()}}
