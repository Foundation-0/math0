"""Negative controls bypassing file checksums, at the certificate boundary."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q

import balance
import core
import definitions
import dividends
import permutations
from certificates import CornerCheck, check_additivity, check_balance, check_game


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return 1
    raise RuntimeError(f"accepted mutation in {function.__name__}")


def changed(source, path, value):
    result = deepcopy(source)
    target = result
    for key in path[:-1]:
        target = target[key]
    target[path[-1]] = value
    return result


def exercise(rows):
    count = 0
    # Corrupt every record, independently targeting the two primal/dual
    # objectives and the efficiency axiom. No byte-level checksum involved.
    eps = Q(1, 10**30)
    for row in rows.values():
        v = tuple(map(Q, row["v"]))
        b = row["balance"]
        count += reject(check_balance, v, changed(b, ("gap",), str(Q(b["gap"]) + eps)))
        count += reject(check_balance, v, changed(b, ("cover", 0), str(Q(b["cover"][0]) + eps)))
        bad = changed(row, ("phi", 0), str(Q(row["phi"][0]) - eps))
        count += reject(check_game, bad, Counter())
        corrupted = v[:-1] + (v[-1] + eps,)
        count += reject(definitions.check, row, corrupted)

    maj = rows["majority-3"]
    glove = rows["glove-3-1"]
    unit = rows["unanimity-3-7"]
    for row, path, value in [
        (maj, ("v", 0), "1"), (maj, ("v", 1), 0), (maj, ("phi", 0), "2/6"),
        (maj, ("phi",), ["1", "0", "0"]),  # efficient but asymmetric
        (maj, ("phi_excess", 3), "-1/3"), (maj, ("dividends", 7), "2"),
        (maj, ("balance", "weights", 3), "1/3"),
        (maj, ("balance", "weights", 0), "1"),
        (maj, ("balance", "weights", 7), "1"),
        (maj, ("balance", "weights"), ["0", "-1", "-1", "1", "-1", "1", "1", "0"]),
        (maj, ("balance", "cover"), ["0", "1", "1/2"]),
        (maj, ("balance", "core"), maj["phi"]),
        (glove, ("balance", "core"), None),  # dual equality cannot prove emptiness
        (glove, ("balance", "core"), glove["phi"]),
        (glove, ("balance", "core"), ["2", "0", "0"]),
        (glove, ("phi",), ["1", "0", "0"]),  # passes all within-game axioms
        (unit, ("supermodular",), False), (unit, ("supermodular",), 1),
        (rows["unanimity-3-1"], ("phi",), ["0", "1/2", "1/2"]),
    ]:
        count += reject(check_game, changed(row, path, value), Counter())
    for field, value in [("name", "fake"), ("family", "glove"), ("params", {"quota": 2})]:
        count += reject(definitions.check, changed(maj, (field,), value), tuple(map(Q, maj["v"])))
    v = tuple(map(Q, unit["v"]))
    count += reject(CornerCheck(v).__call__, (0, 1, 2), (1, 0, 0), 1)
    # This nonconvex marginal is prefix-tight but blocked by the other winning pair.
    count += reject(CornerCheck(tuple(map(Q, glove["v"]))).__call__, (0, 1, 2), (0, 1, 0), 1)
    count += reject(check_additivity, [(v, (1, 0, 0))], Counter())
    count += reject(core.member, v, (1, 0))
    count += reject(core.member, v, (1.0, 0, 0))
    for function in (balance.solve, dividends.decompose, permutations.average):
        count += reject(function, v[:-1])
        count += reject(function, v[:-1] + (1.0,))
    return count
