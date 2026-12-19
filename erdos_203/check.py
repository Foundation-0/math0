"""Recompute both sides of the certificate. Run with -I -B."""

import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import census_oracle
import controls
import distortion
import kernels
import lower
import lower_oracle
import moment_oracle
import projection
import projection_oracle


def digest(values):
    return hashlib.sha256(json.dumps(values, separators=(",", ":")).encode()).hexdigest()


def run():
    checks = cross = 0

    def check(ok, why):
        nonlocal checks
        if not ok:
            raise AssertionError(why)
        checks += 1

    def compare(x, y, why):
        nonlocal cross
        check(x == y, why)
        cross += 1

    inventory = kernels.census()
    audit = census_oracle.census()
    check(len(inventory) == len(set(p for p, _ in inventory)) == 78599, "census size")
    for left, right in zip(inventory, audit, strict=True):
        compare(left, right, "prime or index")
    pool = kernels.rows(inventory)
    forms, initial, groups = moment_oracle.reconstruct(audit)
    for left, right in zip(pool, forms, strict=True):
        compare(left, right, "normalised form")
    base, layers = distortion.layers(pool, kernels.factors)
    cost = projection.base_bound(base)
    compare(cost, projection_oracle.recheck_base(initial), "initial projection")
    charges = [v for q in sorted(layers) if (v := distortion.charge(q, layers[q]))]
    other = moment_oracle.recount(groups)
    for left, right in zip(charges, other, strict=True):
        compare(left, right, "layer")
    residual = 1 - cost - Fraction(sum(v[-1] for v in charges), distortion.SCALE)
    lower_count = -((-14000 * residual) // 1)
    check(residual > 0 and lower_count == 2137, "outsider bound")

    # The directed intervals here are much narrower than a millionth.
    small = [d for p, d in inventory if p <= 500000]
    lo = sum(10**16 // d for d in small)
    check(lo // 10**10 == (lo + len(small)) // 10**10 == 2711569, "small primes")
    weights = [0] * 5041
    for _, d in inventory:
        for n in range(d, 5041, d):
            weights[n] += n // d
    counts = Counter(d for _, d in audit if d <= 5040)
    for n in range(1, 5041):
        compare(weights[n], sum(c*(n//d) for d, c in counts.items() if n % d == 0),
                "period mass")
    check(all(weights[n] < n for n in range(1, 5040)) and weights[5040] > 5040,
          "first crossing")

    periods = {}
    for n in (2520, 5040, 55440, 110880, 720720, 1441440):
        rows = [v for v in pool if n % v[1] == 0]
        entry = {"primes": len(rows), "mass": str(sum(Fraction(1, d) for _, d, _, _ in rows))}
        if n in (5040, 720720, 1441440):
            data = projection.project(rows, n)
            compare(data, projection_oracle.recheck([v for v in forms if n % v[1] == 0], n),
                    "projection")
            check(Fraction(data["cover_bound"]) < Fraction(data["power_bound"]) < 1,
                  "positive gaps")
            entry.update(data)
        periods[str(n)] = entry

    rows = [v for v in pool if 5040 % v[1] == 0]
    slopes = Counter()
    for p, d, a, b in rows:
        label = "odd" if d % 2 else f"{a%2},{b%2}"
        slopes[label] += Fraction(1, d)
    primes = [p for p, *_ in rows]
    attained = lower.verify(primes)
    compare(attained, lower_oracle.check_swaps([v for v in forms if 5040 % v[1] == 0], lower.M),
            "partial cover")
    check(attained == (18217229, 9279) and 1000 * attained[0] > 713 * 5040**2,
          "partial coverage")
    null, extra, killed = controls.matched(kernels, distortion, moment_oracle, lower,
                                           pool, layers[7], next(v for v in other if v[0] == 7))
    check(len(set(killed)) == len(killed) >= 12, "mutation count")
    return {
        "status": "finite covering obstruction",
        "checks": checks + extra, "crosschecks": cross, "mutations_rejected": killed,
        "one_generator_mass": null, "prime_index_sha256": digest(inventory),
        "pool_size": len(inventory), "primes_above_million": sum(p > 1000000 for p, _ in inventory),
        "gcd_periods": len(kernels.periods()), "periods": periods,
        "first_mass_over_one": 5040, "mass_through_500000_millionths_floor": lo // 10**10,
        "partial_cover": {"period": 5040, "m": str(lower.M), "primes": primes,
                          "covered": attained[0], "total": 5040**2, "shifts": attained[1],
                          "parity_mass": {k: str(v) for k, v in slopes.items()}},
        "base_primes": len(base), "base_bound": str(cost), "layers": len(layers),
        "charged_layers": len(charges), "pairs": sum(v[4] for v in charges),
        "rounding_denominator": distortion.SCALE, "remaining_mass_at_least": str(residual),
        "outside_weight_denominator": 14000, "outside_primes_at_least": lower_count,
        "columns": ["q", "rows", "ordinary", "transverse", "pairs", "transverse_pairs",
                    "forced_quarters", "charge_units"],
        "charges": charges,
    }


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--emit"]):
        raise SystemExit("usage: check.py [--emit]")
    result = run()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if len(sys.argv) == 2:
        print(encoded, end="")
    else:
        if (HERE / "certificate.json").read_bytes() != encoded.encode():
            raise AssertionError("certificate mismatch")
        print("Checks", result["checks"], "crosschecks", result["crosschecks"],
              "rejected", len(result["mutations_rejected"]))
        print("Outside primes required", result["outside_primes_at_least"])
        print("SHA256", hashlib.sha256(encoded.encode()).hexdigest())
