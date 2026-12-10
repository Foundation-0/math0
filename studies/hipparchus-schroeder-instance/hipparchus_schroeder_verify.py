#!/usr/bin/env python3
"""Hipparchus's number 103,049 as an instance of math0's result on OEIS A281000.

Pure Python 3 standard library, whole numbers only. No floats, no true division,
no powers, no bare assert statements, no network, and no file reads except the
committed certificate in --check mode. Every check passes or raises
VerificationError.

Usage:
    python3 -I -B hipparchus_schroeder_verify.py            # same as --check
    python3 -I -B hipparchus_schroeder_verify.py --check    # recompute, compare with the committed JSON byte for byte
    python3 -I -B hipparchus_schroeder_verify.py --json     # print the canonical certificate
    python3 -I -B hipparchus_schroeder_verify.py --write    # write the certificate next to this file

Indexing: s is OEIS A001003 with s(0) = 1, as in results/oeis-a281000. The number
of ways to bracket a string of m letters is s(m - 1).

Scope: this program checks arithmetic. It does not check what Plutarch wrote or
who explained it; those statements are in README.md with their evidence labels.
Claim label for everything here: KNOWN (N0), re-verified.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
from itertools import product
from math import comb

SCHEMA = "foundation-0.math0.hipparchus-schroeder-instance.v1"
CERT_NAME = "hipparchus_schroeder_certificate.json"

# Transmitted figures. Typed in by hand from the sources named in README.md.
TRANSMITTED_FIRST = 103049            # On Stoic Self-Contradictions 1047D
TRANSMITTED_FIRST_VARIANT = 101049    # Table-Talk 732F, as printed in the edition read
TRANSMITTED_SECOND = 310952           # both passages

LETTERS = 10                          # simple propositions in Plutarch's report
INSTANCE_INDEX = 8                    # the n at which statement (1) of results/oeis-a281000 gives 103,049
STATEMENT_ROWS_CHECKED = 40           # statement (1) is recomputed for n = 0 .. this bound

LEAF = 0


class VerificationError(Exception):
    """Raised when any exact check fails."""


def req(cond: bool, label: str) -> None:
    if cond is not True:
        raise VerificationError(label)


def exact_quotient(num: int, den: int, label: str) -> int:
    quotient, remainder = divmod(num, den)
    req(remainder == 0, label)
    return quotient


# ----------------------------------------------------------------- the objects of results/oeis-a281000

def narayana(n: int, j: int) -> int:
    """N(n, j) = C(n-1, j-1) * C(n, j-1) / j, the Narayana triangle A001263, for 1 <= j <= n."""
    return exact_quotient(comb(n - 1, j - 1) * comb(n, j - 1), j, "narayana divisibility")


def schroeder_by_narayana(n: int) -> int:
    """A001003 as results/oeis-a281000 defines it: s(0) = 1, s(n) = sum over j of 2^(j-1) N(n, j)."""
    if n == 0:
        return 1
    return sum((1 << (j - 1)) * narayana(n, j) for j in range(1, n + 1))


def triangle_t(n: int, k: int) -> int:
    """A281000: T(n, k) = C(2n+1, 2k+1) * C(2n-2k, n-k) / (n+1-k) for 0 <= k <= n, and 0 for k > n."""
    if k > n:
        return 0
    return exact_quotient(comb(2 * n + 1, 2 * k + 1) * comb(2 * n - 2 * k, n - k), n + 1 - k,
                          "A281000 triangle divisibility")


def antidiagonal_sum(n: int) -> int:
    """The left side of statement (1): sum over k = 0 .. floor(n/2) of T(n-k, k)."""
    return sum(triangle_t(n - k, k) for k in range(0, n // 2 + 1))


# ----------------------------------------------------------------- independent counts

def schroeder_by_recurrence(count: int) -> list[int]:
    """s(0) .. s(count-1) by (n+1) s(n) = 3(2n-1) s(n-1) - (n-2) s(n-2)."""
    s = [1, 1]
    for n in range(2, count):
        s.append(exact_quotient(3 * (2 * n - 1) * s[n - 1] - (n - 2) * s[n - 2], n + 1,
                                "recurrence divisibility"))
    return s[:count]


def compositions(total: int, parts: int):
    """Ordered ways to write total as a sum of `parts` positive whole numbers."""
    if parts == 1:
        yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def stream_bracketings(leaves: int, table: dict):
    """Every bracketing of a row of `leaves` letters, one at a time, as nested tuples.
    A group has two or more members. `table` holds the full lists for fewer letters."""
    for parts in range(2, leaves + 1):
        for sizes in compositions(leaves, parts):
            for members in product(*(table[size] for size in sizes)):
                yield members


def list_bracketings(max_leaves: int) -> dict:
    """table[m] is the explicit list of every bracketing of m letters, for m = 1 .. max_leaves."""
    table = {1: [LEAF]}
    for leaves in range(2, max_leaves + 1):
        table[leaves] = list(stream_bracketings(leaves, table))
    return table


def bracketings_by_forest_count(limit: int) -> list[int]:
    """Number of bracketings of m letters for m = 0 .. limit, by counting ordered forests.
    Shares no formula with the recurrence, the Narayana sum or the explicit lists."""
    count = [0, 1]
    for n in range(2, limit + 1):
        ways = [[0] * (n + 1) for _ in range(n + 1)]
        ways[0][0] = 1
        for m in range(1, n + 1):
            for p in range(1, m + 1):
                total = 0
                for first in range(1, m - (p - 1) + 1):
                    if first < n:
                        total += count[first] * ways[m - first][p - 1]
                ways[m][p] = total
        count.append(sum(ways[n][p] for p in range(2, n + 1)))
    return count


def kirkman_cayley(sides: int, diagonals: int) -> int:
    """Ways to cut a convex polygon with `sides` sides by `diagonals` non-crossing diagonals."""
    return exact_quotient(comb(sides - 3, diagonals) * comb(sides + diagonals - 1, diagonals),
                          diagonals + 1, "kirkman-cayley divisibility")


def catalan(n: int) -> int:
    return exact_quotient(comb(2 * n, n), n + 1, "catalan divisibility")


# ----------------------------------------------------------------- the second number

def first_group_size(tree) -> int:
    """Size of the group whose first member is the first letter of the row."""
    node = tree
    while True:
        first = node[0]
        if not isinstance(first, tuple):
            return len(node)
        node = first


def leaf_count(tree) -> int:
    if not isinstance(tree, tuple):
        return 1
    return sum(leaf_count(member) for member in tree)


def group_count(tree) -> int:
    """Number of groups in a bracketing, the whole row included."""
    if not isinstance(tree, tuple):
        return 0
    return 1 + sum(group_count(member) for member in tree)


def unbracketed_readings(letters: int) -> tuple:
    """The two ways the model reads a negation sign followed by letters with no brackets written:
    NOT (x1 x2 ... xn), and (NOT x1) x2 ... xn."""
    whole = (LEAF, tuple(LEAF for _ in range(letters)))
    first = ((LEAF, LEAF),) + tuple(LEAF for _ in range(letters - 1))
    return (whole, first)


def beginning_constituents_total(letters: int, by_letters: list[int]) -> int:
    """Sum, over all bracketings of `letters` letters, of the number of constituents that begin
    the row. by_letters[m] is the number of bracketings of m letters. A second route to the
    model value, with no enumeration."""
    forests = {}

    def forest(total: int, parts: int) -> int:
        if parts == 0:
            return 1 if total == 0 else 0
        key = (total, parts)
        if key not in forests:
            forests[key] = sum(by_letters[a] * forest(total - a, parts - 1)
                               for a in range(1, total - parts + 2))
        return forests[key]

    path = {1: 1}
    for m in range(2, letters + 1):
        total = 0
        for parts in range(2, m + 1):
            total += forest(m, parts)
            for a in range(1, m - parts + 2):
                total += path[a] * forest(m - a, parts - 1)
        path[m] = total
    return path[letters]


def one_letter_neighbours(value: int) -> set[int]:
    """Numbers reached by replacing one Greek alphabetic numeral letter with another of the same
    rank (units, tens, hundreds, ...). A zero has no letter, so it cannot be replaced."""
    out = set()
    weight, rest = 1, value
    while rest:
        digit = rest % 10
        if digit:
            for other in range(1, 10):
                if other != digit:
                    out.add(value + (other - digit) * weight)
        rest //= 10
        weight *= 10
    return out


# ----------------------------------------------------------------- the checks

def check_instance() -> dict:
    letters = LETTERS
    target = letters - 1                                   # s(9) counts the bracketings of ten letters
    s_rec = schroeder_by_recurrence(STATEMENT_ROWS_CHECKED + 2)
    s_nar = [schroeder_by_narayana(n) for n in range(0, STATEMENT_ROWS_CHECKED + 2)]
    req(s_rec == s_nar, "recurrence and Narayana sum agree")

    # Statement (1) of results/oeis-a281000, recomputed: sum_k T(n-k, k) = s(n+1).
    sums = [antidiagonal_sum(n) for n in range(0, STATEMENT_ROWS_CHECKED + 1)]
    req(all(sums[n] == s_nar[n + 1] for n in range(0, STATEMENT_ROWS_CHECKED + 1)),
        "statement (1) holds on every row recomputed")
    req(INSTANCE_INDEX + 1 == target, "the instance index is one less than the Schroeder index")
    req(sums[INSTANCE_INDEX] == TRANSMITTED_FIRST, "statement (1) at the instance index is Hipparchus's number")
    req([n for n in range(0, STATEMENT_ROWS_CHECKED + 1) if sums[n] == TRANSMITTED_FIRST] == [INSTANCE_INDEX],
        "no other row recomputed gives that number")

    # Independent counts of the bracketings of ten letters.
    table = list_bracketings(letters)
    listed = [len(table[m]) for m in range(1, letters + 1)]
    req(len(set(table[letters])) == len(table[letters]), "the explicit list has no repeats")
    forest = bracketings_by_forest_count(letters)
    req(listed == forest[1:letters + 1], "explicit lists and forest count agree")
    req(listed == s_rec[0:letters], "explicit lists and recurrence agree")
    faces = [kirkman_cayley(letters + 1, k) for k in range(0, letters - 1)]
    req(sum(faces) == TRANSMITTED_FIRST, "dissections of the polygon with one more side than letters")
    req(faces[-1] == catalan(letters - 1), "full triangulations are a Catalan number")
    req(listed[-1] == TRANSMITTED_FIRST and s_nar[target] == TRANSMITTED_FIRST and s_rec[target] == TRANSMITTED_FIRST,
        "every count gives Hipparchus's number")
    return {
        "indexing": "s is A001003 with s(0) = 1; bracketings of m letters number s(m - 1)",
        "statement": "results/oeis-a281000 (1): sum over k = 0 .. floor(n/2) of T(n-k, k) equals s(n+1)",
        "statement_recomputed_for_n": [0, STATEMENT_ROWS_CHECKED],
        "instance_index_n": INSTANCE_INDEX,
        "instance_terms": [triangle_t(INSTANCE_INDEX - k, k) for k in range(0, INSTANCE_INDEX // 2 + 1)],
        "instance_value": sums[INSTANCE_INDEX],
        "transmitted_first_number": TRANSMITTED_FIRST,
        "instance_equals_transmitted_first_number": True,
        "counts_agreeing": ["a281000_antidiagonal_sum", "narayana_sum", "three_term_recurrence",
                            "explicit_list_of_bracketings", "forest_count", "polygon_dissections"],
        "bracketings_listed_for_1_to_10_letters": listed,
        "dissections_of_11_gon_by_number_of_diagonals": faces,
        "triangulations_of_11_gon": faces[-1],
        "little_schroeder_0_to_11": s_nar[0:12],
        "oracle": "exact",
    }


def check_second_number() -> dict:
    letters = LETTERS
    s = schroeder_by_recurrence(letters + 2)
    by_letters = [0] + s                                   # by_letters[m] = bracketings of m letters
    model = exact_quotient(s[letters - 1] + s[letters], 2, "the sum of the two Schroeder numbers is even")
    req(model == 310954, "model value")
    req(model != TRANSMITTED_SECOND and model - TRANSMITTED_SECOND == 2, "the transmitted number is two short")

    # The model on its own terms: a negation sign followed by the letters, bracketed so that the
    # group that starts with the negation sign has exactly two members.
    table = list_bracketings(letters)
    readings = unbracketed_readings(letters)
    req(len(set(readings)) == 2, "the two readings of the unbracketed row differ")
    req(all(leaf_count(tree) == letters + 1 and group_count(tree) == 2 for tree in readings),
        "each reading adds exactly one pair of brackets to the row")
    brute = []
    readings_met = 0
    for m in range(1, letters + 1):
        total = hits = 0
        for tree in stream_bracketings(m + 1, table):
            total += 1
            if first_group_size(tree) == 2:
                hits += 1
                if m == letters and tree in readings:
                    readings_met += 1
        req(total == by_letters[m + 1], "every bracketing of the longer row was visited")
        req(2 * hits == by_letters[m] + by_letters[m + 1], "explicit count equals half the sum of two Schroeder numbers")
        req(hits == beginning_constituents_total(m, by_letters), "explicit count equals the count of beginning constituents")
        brute.append(hits)
    req(brute[-1] == model, "explicit count at ten letters is the model value")

    # Candidate A: one numeral letter miscopied.
    family = {
        "negation_governs_exactly_one_constituent": model,
        "all_bracketings_of_eleven_letters": s[letters],
        "negation_on_the_whole_only": s[letters - 1],
        "negation_on_the_whole_or_the_first_letter": 2 * s[letters - 1],
        "beginning_constituents_other_than_the_whole": model - s[letters - 1],
        "eleven_letter_count_minus_ten_letter_count": s[letters] - s[letters - 1],
        "three_times_the_ten_letter_count": 3 * s[letters - 1],
        "large_schroeder_number": 2 * s[letters],
        "ten_letter_count_plus_eleven_letter_count": s[letters - 1] + s[letters],
        "twice_the_eleven_letter_count_minus_the_ten_letter_count": 2 * s[letters] - s[letters - 1],
        "eleven_letter_count_minus_twice_the_ten_letter_count": s[letters] - 2 * s[letters - 1],
    }
    neighbours = one_letter_neighbours(TRANSMITTED_SECOND)
    req(len(neighbours) == 40, "one-letter neighbours of the transmitted number")
    within = sorted(name for name, value in family.items() if value in neighbours)
    req(within == ["negation_governs_exactly_one_constituent"], "only the model is one letter away")
    req(TRANSMITTED_FIRST_VARIANT in one_letter_neighbours(TRANSMITTED_FIRST),
        "the printed variant of the first number is one letter away")
    req(TRANSMITTED_FIRST - TRANSMITTED_FIRST_VARIANT == 2000, "the variant differs by two units of one rank")

    # Candidate B: the row written with no brackets, in both of its readings, left out.
    flat_both = readings_met
    req(flat_both == 2, "both readings of the unbracketed row are counted by the model, once each")
    req(model - flat_both == TRANSMITTED_SECOND, "the model without those two readings is the transmitted number")
    return {
        "model": "half the sum of the bracketing counts for ten and for eleven letters",
        "model_value": model,
        "model_on_its_own_terms": "bracketings of a negation sign followed by ten letters in which the group "
                                  "that starts with the negation sign has exactly two members",
        "explicit_counts_for_1_to_10_letters": brute,
        "bracketings_visited_at_ten_letters": by_letters[letters + 1],
        "second_route": "number of constituents that begin the row, summed over all bracketings of ten letters",
        "transmitted_second_number": TRANSMITTED_SECOND,
        "model_minus_transmitted": model - TRANSMITTED_SECOND,
        "mismatch_is_real": True,
        "candidate_a": {
            "statement": "a copyist read the numeral letter for 4 as short for the word two",
            "standing": "the published explanation (Netz, reported by Acerbi 2003); not certified here",
            "one_letter_neighbours_of_the_transmitted_number": len(neighbours),
            "model_is_one_letter_away": True,
            "other_counting_rules_tried": len(family) - 1,
            "other_counting_rules_one_letter_away": 0,
            "printed_variant_of_the_first_number": TRANSMITTED_FIRST_VARIANT,
            "printed_variant_is_one_letter_from_the_first_number": True,
        },
        "candidate_b": {
            "statement": "the row with no inner brackets was left out; under the model it has two readings",
            "standing": "fits exactly, but Acerbi 2003 considers removing two cases and rejects it; not certified here",
            "readings_of_the_unbracketed_row": flat_both,
            "model_minus_those_readings": model - flat_both,
            "equals_the_transmitted_number": True,
            "counting_the_two_readings_once_gives": model - 1,
            "that_value_is_also_one_letter_from_the_transmitted_number": (model - 1) in neighbours,
        },
        "verdict": "open: neither candidate is certified",
        "oracle": "exact",
    }


CHECKS = (
    ("instance_of_a281000_statement_1", check_instance),
    ("second_number", check_second_number),
)


def canonical(obj) -> bytes:
    return (json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")


def no_floats(obj) -> None:
    if isinstance(obj, float):
        raise VerificationError("float in certificate")
    if isinstance(obj, dict):
        for key, value in obj.items():
            req(isinstance(key, str), "certificate keys are strings")
            no_floats(value)
    elif isinstance(obj, (list, tuple)):
        for value in obj:
            no_floats(value)


def build_certificate() -> dict:
    results = {name: fn() for name, fn in CHECKS}
    payload = {
        "schema": SCHEMA,
        "arithmetic": "python int only",
        "claim_label": "KNOWN (N0), re-verified",
        "attributions_checked_by_this_program": False,
        "transmitted_figures_typed_by_hand": {
            "first_number": TRANSMITTED_FIRST,
            "first_number_printed_variant": TRANSMITTED_FIRST_VARIANT,
            "second_number": TRANSMITTED_SECOND,
        },
        "check_count": len(results),
        "checks": results,
    }
    no_floats(payload)
    digest = hashlib.sha256(canonical(payload)).hexdigest()
    return {"payload": payload, "payload_sha256": digest}


def main(argv: list[str]) -> int:
    mode = argv[1] if len(argv) > 1 else "--check"
    if len(argv) > 2 or mode not in ("--check", "--json", "--write"):
        sys.stderr.write("usage: hipparchus_schroeder_verify.py [--check | --json | --write]\n")
        return 2
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, CERT_NAME)
    try:
        cert = build_certificate()
        data = canonical(cert)
        if mode == "--json":
            sys.stdout.write(data.decode("ascii"))
            return 0
        if mode == "--write":
            with open(path, "wb") as fh:
                fh.write(data)
            sys.stdout.write(f"WROTE {CERT_NAME} payload_sha256={cert['payload_sha256']}\n")
            return 0
        with open(path, "rb") as fh:
            on_disk = fh.read()
        if on_disk != data:
            raise VerificationError("committed certificate differs from recomputation")
    except (VerificationError, OSError, ValueError, KeyError, TypeError, ArithmeticError) as exc:
        sys.stderr.write(f"FAIL HIPPARCHUS_SCHROEDER error={type(exc).__name__}: {exc}\n")
        return 1
    sys.stdout.write(f"PASS HIPPARCHUS_SCHROEDER checks={cert['payload']['check_count']} "
                     f"payload_sha256={cert['payload_sha256']}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
