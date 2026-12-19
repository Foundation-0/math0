"""Replay the finite parts of the proofs with independent implementations."""

import ast
import hashlib
import json
import runpy
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(name):
    return runpy.run_path(str(HERE.joinpath(name + ".py")))


def audit():
    for path in sorted(HERE.glob("*.py")):
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if (isinstance(node, ast.Assert) or isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div) or
                    isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex") or
                    isinstance(node, ast.Name) and node.id in ("float", "complex")):
                raise AssertionError((path.name, node.lineno))


def mutants(a, code):
    names = []

    def reject(name, f, *args):
        try:
            f(*args)
        except AssertionError:
            names.append(name)
        else:
            raise AssertionError("Accepted " + name)

    for i in range(6):
        coeff = list(a["LP"])
        coeff[i] += 1
        reject(f"increase K_{i}", a["delsarte"], coeff)
    for i in range(4):
        basis = list(a["BASIS"])
        basis[i] ^= 1 << i
        reject(f"change generator {i}", a["local_table"], code, basis)
    for x in (-2, 1, 3, Fraction(3, 2)):
        reject(f"simplex scale {x}", a["palette"], 4, 10, x)
    reject("coincident layers", a["palette"], 4, 6, 2)
    reject("drop centre", a["shell"], a["roots"](4) - {(0,)*4}, 25)
    bad = a["roots"](8)
    bad.remove((1,)*8)
    bad.add((-1,) + (1,)*7)
    reject("odd sign", a["shell"], bad, 241)
    reject("diagonal vanishes", a["kernel"], [(0,)], [(0,), (1,)])
    reject("rainbow off diagonal", a["kernel"], [(3,), (7,)], [(0,), (1,)])
    reject("repeated control", a["rainbow"], [(0,), (1,), (2,), (5,)], a["distance"])
    reject("signed offset", a["signed"], 5, 10, 1)
    return names


def verify():
    audit()
    a = read("exact")
    comparisons = []

    def match(label, x, y):
        if x != y:
            raise AssertionError((label, x, y))
        comparisons.append(label)

    code = a["words"]()
    short = {x >> 1 for x in code if x & 1 == 0}
    h = dict(size=len(code), shortened=len(short), **a["local_table"](code))
    match("Hamming", h, read("ham_oracle")["verify_hamming"]())
    spectrum = a["character_table"](code)
    match("characters", spectrum, read("spectral_oracle")["check"]())
    lp = a["delsarte"]()
    # Fourier sums by the three-term recurrence, independent of the binomial sum.
    for i, value in enumerate(lp):
        v = [1, 15 - 2*i]
        for j in range(1, 5):
            v.append(Fraction((15 - 2*i) * v[-1] - (16-j) * v[-2], j+1))
        match(f"LP at {i}", value, 6*v[0]+6*v[1]+3*v[2]+3*v[3]+v[4]+v[5])
    geom = {"D4": a["shell"](a["roots"](4), 25), "E8": a["shell"](a["roots"](8), 241),
            "J8": a["johnson"](8), "J9": a["johnson"](9)}
    direct = read("geo_oracle")["verify_geometry"]()
    for key in geom:
        match(key, geom[key], direct[key])
    coeff = read("matching")["certificate"]()
    other = read("matching_oracle")["oracle"]()
    for label, x, y in zip("UVW", coeff, other, strict=True):
        match(label, x, y)
    kernel = a["kernel"]([(3,), (5,)], [(0,), (1,)])
    match("kernel", kernel, [-1296, 0, 0, -160000])
    rows = a["fillers"]()
    match("triangle count", rows, 35)
    palettes = 0
    for n in range(4, 33):
        s, r = comb(n, 2) - 1, n - 3
        for D in (s+r+1, 2*s, 3*s+1):
            a["palette"](n, D, Fraction(s-r, 2*r))
            palettes += 1
    examples = [a["signed"](n, d) for n, d in ((5, 10), (5, 18), (6, 15))]
    representatives = read("geo_oracle")["signed_examples"]()
    match("signed", examples, [a for a, b in representatives])
    for n in range(5, 40):
        s = comb(n, 2)-1
        for D in (s+1, 2*s, 2*s+1):
            a["signed"](n, D)
            palettes += 1
    killed = mutants(a, code)
    controls = a["controls"](code, short)
    bounds = a["bounds"]()
    # Count replayed cases once even when many assertions check the same case.
    checks = {"root_pairs": comb(25, 2)+comb(241, 2), "code_pairs": comb(len(code), 2),
              "block_quads": comb(32, 4), "block_masks": h["masks"],
              "layer_quads": geom["J8"][2]+geom["J9"][2], "fillers": rows,
              "signed_pairs": sum(count for _, count in representatives),
              "characters": sum(spectrum.values()), "polynomial_coefficients": sum(map(len, coeff)),
              "LP": len(lp), "kernel_entries": len(kernel), "palettes": palettes,
              "mutants": len(killed), "rainbow_controls": len(controls)}
    return {"checks": checks, "total": sum(checks.values()), "comparisons": comparisons,
            "hamming": h, "joint_spectrum": sorted([x, y, c] for (x, y), c in spectrum.items()),
            "geometry": geom, "signed_sizes": examples, "delsarte": lp, "bounds": bounds, "kernel": kernel,
            "controls": controls, "mutants_rejected": killed,
            "projection_sha256": hashlib.sha256(json.dumps(coeff).encode()).hexdigest()}


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True, indent=2))
