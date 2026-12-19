"""Reproducible finite binary64 failures. No floats enter the certificates."""

from math import isfinite, prod
from sys import float_info

from algebra import multiply, require, value


def horner(p, k):
    result = 0.0
    for a in reversed(p):
        result = result * float(k) + float(a)
    require(isfinite(result), "binary64 overflow")
    return result


def witness(name, kind, k, p, exact, comparison=None):
    require(value(p, k) == exact, "integer polynomial mismatch")
    signs = [a > 0 for a in p if a]
    require(all(a != b for a, b in zip(signs, signs[1:])), "expected alternating signs")
    approx = horner(p, k)
    row = dict(graph=name, polynomial=kind, k=k, exact=exact,
               binary64=approx.hex(), error=int(approx) - exact)
    if comparison is None:
        require(approx < 0 <= exact, "missing sign or zero failure")
    else:
        require(isfinite(comparison) and approx != comparison, "missing equality failure")
        row.update(via_tutte=comparison.hex(), exact_residual=0,
                   binary64_residual=(approx - comparison).hex())
    return row


def examples(petersen):
    require((float_info.radix, float_info.mant_dig, float_info.max_exp) == (2, 53, 1024),
            "binary64 required for rounding examples")
    chi = [1]
    for root in range(101):
        chi = multiply(chi, [-root, 1])
    records = [witness("K101", "chi", 100, chi, prod(100-i for i in range(101)))]

    # Flows on subgraphs meeting at one vertex are independent. Conservation
    # at all other vertices forces it at the shared vertex in each copy.
    phi = [1]
    for _ in range(37):
        phi = multiply(phi, petersen["phi"])
    exact = value(petersen["phi"], 25)**37
    require(exact > 0, "expected a positive 25-flow count")
    records.append(witness("Petersen 37-fold vertex sum", "phi", 25, phi, exact))

    k = 10**12 + 39
    for key, degree, prefactor in (("chi", 9, -k), ("phi", 6, 1)):
        axis = [0] * (degree+1)
        for i, j, a in petersen["terms"]:
            power, other = (i, j) if key == "chi" else (j, i)
            if other == 0:
                axis[power] = a
        exact = prefactor * value(axis, 1-k)
        comparison = prefactor * horner(axis, 1-k)
        records.append(witness("Petersen", key, k, petersen[key], exact, comparison))
    return records
