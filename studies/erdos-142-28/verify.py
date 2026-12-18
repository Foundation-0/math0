"""Recompute all finite claims. Each oracle runs as a separate process."""

import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def oracle(name):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags.extend(["-W", "error"])
    return json.loads(subprocess.check_output(
        [sys.executable, *flags, str(HERE / (name + "_oracle.py"))]))


def same(label, left, right):
    if left != right:
        raise AssertionError(label)
    return left


def main():
    fibres, horizons, moments, checks = [
        run_path(str(HERE / (name + ".py"))) for name in ("fibres", "horizons", "moments", "checks")]
    aux = same("supporting calculations", checks["verify"](), oracle("aux"))
    same("circuit", aux["clebsch"], [120, 16, 0, 11, 11])
    same("finite tests", [row[-1] > 0 for row in aux["finite"]], [False, True, True, True])
    same("minimum sets containing a class", [r[-1] for r in aux["transversal"]], [5, 21, 85, 7, 43])
    horizon = same("endpoints", horizons["verify"](), oracle("horizon"))
    shifted = {}
    for b, m, n, count in horizon:
        shifted.setdefault(b, []).append(max(h + m - j for cap, j, h, _ in horizon
                                             if cap == b and j <= m and (m-j) % 2 == 0))
    same("shift", shifted[4], [55,55,59,59,61,61,63,70,70,87,87,99,99,115,115,133])
    same("shift", shifted[5], [69,69,71,71,73,73,83,83,103])
    rows = moments["load"]()
    result = same("moment coefficients", moments["expand"](rows), oracle("moment"))
    B, D, error = moments["bound"](result)
    k = Q(1093768, 10**6)
    if not (k < B/D < 2 and error < Q(1, 10**14) and len(result[1]) == 44):
        raise AssertionError("degree-eight residual")
    thresholds = [1-(a-k)**2/b for a, b in ((6, 32), (8, 48))]
    controls = [1-(a-Q(1367141, 1250000))**2/b for a, b in ((6, 32), (8, 48))]
    if not all(x > y for x, y in zip(thresholds, controls)):
        raise AssertionError("density comparison")

    # Matched changes to mathematical inputs. Every negative test must
    # reach the stated check, without relying on interpreter assertions.
    killed = []

    def reject(name, test, reason):
        try:
            test()
        except AssertionError as exc:
            if str(exc) != reason:
                raise
            killed.append(name)
        else:
            raise AssertionError("surviving mutation " + name)

    validate = horizons["validate"]
    word = horizons["search"](13, 4)[1][0]
    validate(word, 4, 13, 115)
    for old in (17, 24, 30, 49):
        altered = sorted((set(word) - {old}) | {old+1})
        reject("shift " + str(old), lambda: validate(altered, 4, 13, 115),
               "coverage, cap or next coefficient")
    reject("extend to 116", lambda: validate(word, 4, 13, 116), "coverage, cap or next coefficient")
    reject("cap three", lambda: validate(word, 3, 13, 115), "coverage, cap or next coefficient")
    for offset in (1, 3, 4):
        reject("tail offset " + str(offset), lambda: checks["sidon"](11, offset), "Sidon interval")
    for p in (7, 11, 19, 20):
        sets = fibres["build"]()
        sets[p].remove(0)
        sets[p].add(min(set(range(1, 32))-sets[p]))
        reject("exchange in fibre " + str(p), lambda: fibres["check_set"](sets), "four distinct terms")
    # Altering the ordered input data changes the Laguerre test.
    altered = [r.copy() for r in rows]
    altered[1][0] *= -1
    reject("diagonal sign", lambda: moments["bound"](moments["expand"](altered)), "moment bound")
    reject("zero mean", lambda: moments["bound"](["0", result[1]]), "moment bound")
    reject("composite modulus", lambda: checks["finite"](169, 3), "nonprime")
    reject("excess too large", lambda: checks["finite"](173, 15), "short singleton run")
    # The order-two step in Z/4 produces two repeated sites.
    same("order two", [(2*i) % 4 for i in range(4)], [0, 2, 0, 2])

    normal = same("normal census", fibres["verify"](), oracle("normal"))
    report = dict(
        normals=normal, relaxation=checks["charge"](), normalised=horizon, unrestricted=shifted,
        auxiliary=aux, killed=killed,
        moment=dict(B=str(B), D=str(D), residual=str(error), ratio=str(B/D),
                    k=str(k), thresholds=list(map(str, thresholds)), terms=len(result[1]),
                    digest=hashlib.sha256(json.dumps(result).encode()).hexdigest()),
        oracles=["aux", "horizon", "moment", "normal"])
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
