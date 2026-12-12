"""Corrupt outputs, control decisions and internal operations one at a time."""

from fractions import Fraction as Q
from functools import partial
from unittest.mock import patch

from . import checks
from . import time_domain as time
from .matching import match
from .rational import RF, cover, image
from .systems import solve, values


def _reject(test, error=ValueError):
    try:
        test()
    except error:
        return 1
    raise RuntimeError(f"surviving mutation {test!r}")


def run(rows):
    killed = 0
    for name in ("laws", "convolutions", "fractions", "nonsplit", "odes"):
        validate = getattr(checks, name)
        for row in rows[name]:
            edits = {}
            if name == "laws":
                jets = row["jets"]
                edits["jets"] = jets[:-1] + (jets[-1] + 1,)
                edits["num"] = (row["num"][0] + 1,) + row["num"][1:]
            elif name == "convolutions":
                edits["result"] = row["result"] + ((1, 0, 0),)
            elif name == "odes":
                edits["solution"] = row["solution"] + ((1, 2, 1),)
                for field in ("initials", "jets"):
                    v = row[field]
                    edits[field] = v[:-1] + (v[-1] + 1,)
            else:
                for field in ("bibo", "fvt"):
                    edits[field] = not row[field]
                for field in ("initial", "final"):
                    edits[field] = (row[field] or 0) + 1
                for field in ("minors", "fvt_minors"):
                    v = row[field]
                    edits[field] = v[:-1] + (v[-1] + 1,) if v else (1,)
                if name == "fractions":
                    parts = row["residues"]
                    for i, (a, k, r) in enumerate(parts):
                        mutant = parts[:i] + ((a, k, r + 1),) + parts[i + 1 :]
                        killed += _reject(
                            partial(validate, dict(row, residues=mutant)), checks.Rejected
                        )
            for key, value in edits.items():
                killed += _reject(partial(validate, {**row, key: value}), checks.Rejected)

    for name, key in (("fractions", "factors"), ("fractions", "residues"), ("odes", "factors")):
        row = rows[name][0]
        duplicate = row[key] + row[key][:1]
        killed += _reject(partial(getattr(checks, name), {**row, key: duplicate}), checks.Rejected)
    for row in rows["obstructions"]:
        if row["kind"] == "binary32":
            for field in row["witness"]:
                copy = row["witness"].copy()
                copy.pop(field)
                killed += _reject(partial(checks.obstructions, dict(row, witness=copy)))
                copy[field] = "corrupt"
                killed += _reject(partial(checks.obstructions, dict(row, witness=copy)))
        else:
            for field in sorted(set(row) - {"kind", "num", "den", "omega"}):
                killed += _reject(
                    partial(checks.obstructions, {**row, field: None}), checks.Rejected
                )

    # Deliberately break one engine while the other computes the correct side.
    f = rows["laws"][1]
    for routine in ("derivative", "shift", "times_power"):
        with patch.object(time, routine, return_value=()):
            killed += _reject(lambda: checks.laws(f), checks.Rejected)
    with patch.object(time, "laplace", return_value=((1,), (1,))):
        killed += _reject(lambda: checks.laws(f), checks.Rejected)
    with patch.object(time, "convolve", return_value=()):
        killed += _reject(lambda: checks.convolutions(rows["convolutions"][0]), checks.Rejected)
    with patch.object(checks, "cover", return_value={}):
        killed += _reject(lambda: checks.fractions(rows["fractions"][0]), checks.Rejected)
    with patch.object(checks, "match", return_value={}):
        killed += _reject(lambda: checks.fractions(rows["fractions"][0]), checks.Rejected)
    with patch.object(checks, "admissible", return_value=True):
        killed += _reject(lambda: checks.obstructions(rows["obstructions"][0]), checks.Rejected)

    for invalid in (
        lambda: values(RF((2, 1), (1, 1))),
        lambda: cover((1,), (1, 1), {1: 1}),
        lambda: match((1,), (1, 1), {-1: 2}),
        lambda: cover((1, 1), (2, 1), {-2: 1}),
        lambda: match((1, 1), (2, 1), {-2: 1}),
        lambda: time.derivative((), -1),
        lambda: image(((1, Q(-1), -1),)),
        lambda: solve((1, 2, 1), (1,), {-1: 2}, (), (1,)),
        lambda: checks.cross(((0,), (0,)), RF((0,)), "zero denominator"),
    ):
        killed += _reject(invalid)
    killed += _reject(lambda: RF((1,), (0,)), ZeroDivisionError)
    for invalid in (lambda: image(((0.5, 1, 2),)), lambda: time.laplace(((1, 0.5, 2),))):
        killed += _reject(invalid, TypeError)
    return killed
