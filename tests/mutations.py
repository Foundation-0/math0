"""Single-edit arithmetic mutants on fixed inputs, compiled entirely in memory.

Only a difference in returned values counts. Compilation errors and runtime
exceptions fail the run. Within a function each mutant must give a distinct
vector of observations across all probes.
"""

import hashlib
import inspect
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import drift, families, identities, quadrature


# Freeze the probes so a regression in the unmodified implementation also fails.
BASELINES = {
    "recurrence": "ea8b55e3aea8d46cf044d3012bf01a368c267c63caccd96e7b8194b402e890a4",
    "moment": "081abc09611c4c2dabd583f332b524bee5166cd307abdfa3ae0e2a05e6519b80",
    "normalization": "36dfa38824a16faeb33c0e71e734532f82dd1315c4fdd7d8b4f419fcd7ff7f29",
    "walk_moments": "800d60a9a9072b0939688362ad70d75bff4b09df86bfd1a2fddf68e940502bb3",
    "basis": "b4f60b9ebec2a6fc63e61f193636c808fe86e1206b8c64e34c761be8730bc710",
    "ldlt": "32651c7661fb74e91bb09212981b0f6fe1d50bd98d533b090d9ac410d2466f5d",
    "cd_record": "2a19bdf1fb0fb7e3a25b2d2de78cc6fb2fa8a25372d261876cf0642f3da526c3",
    "_sign": "183f76d8b033a317567d6407223b017464a4ec29279a16f7285e5896977995b5",
    "_variations": "c37273e587168bc6b6a2222bac533ec44f3b17ded196033e7f3a236ca93df099",
    "_sturm": "1e680ccb5df6cda16025dd1b0c88cf95a0c1192b70de93a3c45d93a9552615fc",
    "_jacobi": "b7725b4b0ca4187947022088b39b2a90f81df4250f1072890c23b810b4acd5b5",
    "_moment": "7b41ee231924ab3d0a728718fb9ac6d9f579d25a656504c0b840c75d6d908baa",
    "_characteristic": "22daa164a008c2fbb4cf3745c5e6dc0c5de5a63b6551f900aa0253bca318890a",
    "_make": "41075e40c16d926cbf6b56069b4b282580d846b34d993057a298054f8f3f475f",
    "_remainder": "df1a2b7532ed8921e055daac759ddfb8d0905282388ca34e6c21718e24aeac50",
    "_shifted": "5e75e1b0d557acbe5c68697c9eeac519f435db5badf3152bc612bbc6ecb6d329",
    "_moments": "ccb8c70b869487f6d009c48c426cd3b340df456f2a3068fdb4d563e25e14d4c5",
    "_products": "f4a36b242b552d31d645d13336b633dfaf4ea4dce752fc62d45127fc14a1dc2f",
    "project": "6bfe0a37c582df9383c118a47df2744363983a7d542262bc1250bf883adc59a4",
    "clenshaw": "e22284e6a74dc3d0a323da33a7f264191da93b3221d0819fb2f5c3192e82f831",
    "_single_input": "56eb1922086edf037e7b8b8dae06ee05cddd384b738bd094d2a9f39367ed11db",
    "_fit": "1b61c3ec0b4b03f5532a8331b6aeef3c0641dceae23a05b8b341b809300dd790",
    "_gram": "fa2c24c552244a25f599dc6cab45a2c4733cb04451dee267b751e665e2738086"
}


def groups():
    """Each entry names a target, argument tuples and unique source edits."""
    fs = list(families.FAMILIES.values())
    yield families.recurrence, [(f, n) for f in fs for n in (0, 1, 5)], [
        ("return Q(2*n+1,", "return Q(2*n-1,"),
        ("Q(0), Q(n, n+1)", "Q(0), Q(n+1, n+1)"),
        ("1 if n == 0", "2 if n == 0"),
        ('"chebyshev-t" else 2', '"chebyshev-t" else 1'),
        ("int(n > 0)", "int(n > 1)"),
        ("scale = Q(2", "scale = Q(1"),
        ("scale*n", "scale*(n+1)"),
        ("Q(-1, n+1)", "Q(1, n+1)"),
        ("Q(-1, n+1), Q(2*n+1", "Q(-1, n+1), Q(2*n-1"),
        ("Q(2*n+1, n+1), Q(n, n+1)", "Q(2*n+1, n+1), Q(n, n+2)"),
        ("t = 2*n + a + b", "t = 2*n + a - b"),
        ("(t+2)/2", "(t+1)/2"),
        ("(a-b)/2", "(b-a)/2"),
        ("(n+1+a+b)", "(n+2+a+b)"),
        ("(t+1)*(t+2)*t", "(t+1)**2*t"),
        ("a*a-b*b", "a*a+b*b"),
        ("(n+a)*(n+b)", "(n+a)**2"),
    ]
    yield families.moment, [(f, n) for f in fs for n in (0, 1, 3, 6)], [
        ("return Q(factorial(k))", "return Q(factorial(k+1))"),
        ("(-1)**(k-j)", "(-1)**k"),
        ("2**j * u", "2**k * u"),
        ("f.b+j+1", "f.a+j+1"),
        ("f.a+f.b+j+2", "f.a+f.b+j+3"),
        ("if k % 2:", "if k % 2 == 0:"),
        ("Q(1, k+1)", "Q(1, k+2)"),
        ("4**m", "2**m"),
        ("m+1 if", "m+2 if"),
        ("factorial(m)*", "factorial(m+1)*"),
        ('4 if f.name == "hermite-h"', '2 if f.name == "hermite-h"'),
    ]
    bases = [families.basis(f, 4) for f in fs]
    yield families.normalization, [(f, p) for f, (ps, *_) in zip(fs, bases) for p in ps], [
        ("p[0]", "p[-1]"),
        ("p[-1]", "p[0]"),
        ("2**n", "2**(n+1)"),
        ("n+1 if", "n if"),
        ("f.a+j", "f.b+j"),
        ("sum(p)", "sum(p[::2])"),
    ]
    yield families.walk_moments, [(diag, sub) for _, _, diag, sub in bases], [
        ("2*size-1", "2*size-2"),
        ("state[0]", "state[-1]"),
        ("diag[i]*state[i]", "diag[0]*state[i]"),
        ("sub[i-1]*state[i-1]", "sub[i-1]*state[i]"),
        ("+ (state[i+1]", "- (state[i+1]"),
    ]
    yield families.basis, [(f, 4) for f in fs], [
        ("-b/a", "b/a"),
        ("c*ps[-2][-1]", "c*ps[-1][-1]"),
        ("norms[-1]*sub[-1]", "norms[0]*sub[-1]"),
        ("ps[-2][-1])**2", "ps[-2][-1])"),
        ("p[i] += b*value", "p[i] -= b*value"),
        ("p[i+1] += a*value", "p[i+1] -= a*value"),
        ("p[i] -= c*value", "p[i] += c*value"),
    ]
    moments = [families.moment(families.FAMILIES["laguerre"], k) for k in range(7)]
    yield families.ldlt, [(moments, 4)], [
        ("moments[i+j] - sum", "moments[i+j] + sum"),
        ("lower[i][k]", "lower[j][k]"),
        ("pivots[k]", "pivots[0]"),
        ("lower[j][k]", "lower[k][j]"),
        ("residual/pivots[j]", "residual*pivots[j]"),
    ]

    yield identities.cd_record, [("jacobi-a", 4), ("legendre", 5)], [
        ("ps[:size]", "ps[:n]"),
        ("u*v/norm", "u*v*norm"),
        ("u*v/norm", "u*u/norm"),
        ("u*v/norm", "u*v/h[n]"),
        ("diagonal[i+j]", "diagonal[abs(i-j)]"),
        ("diagonal[i+j] +=", "diagonal[i+j] -="),
        ("ps[n][-1]/", "ps[n+1][-1]/"),
        ("[-1]*h[n]", "[-1]*h[n-1]"),
        ("[-1]*h[n]", "[-1]/h[n]"),
    ]
    polys = [(-2, -1, 3), (2, 3, 4, -2), (1, -2, 1)]
    yield identities._sign, [(p, Q(i, 3)) for p in polys for i in range(-9, 10)], [
        ("scale *=", "scale ="),
        ("x.denominator", "x.numerator"),
        ("y*x.numerator", "y*x.denominator"),
        ("+ scale*a", "- scale*a"),
        ("y > 0", "y >= 0"),
    ]
    yield identities._variations, [([1, 0, -1, 1, 1],), ([-1, 0, -1, 0],)], [
        ("prev*s < 0", "prev*s > 0"),
        ("prev*s < 0", "prev*s <= 0"),
        ("if s:", "if s >= 0:"),
    ]
    yield identities._sturm, [(tuple(map(Q, p)),) for p in ((1, -2, 0, 1), (1, 0, 1))], [
        ("i*v", "v"),
        ("-v/abs(a[-1])", "v/abs(a[-1])"),
        ("-v/abs(a[-1])", "-v/a[-1]"),
    ]

    measures = [(rule, k) for rule in quadrature.RULES for k in (0, 1, 3, 6)]
    yield quadrature._jacobi, measures, [
        ("Q(k * k,", "Q(k * (k + 1),"),
        ("4 * k * k - 1", "4 * k * k + 1"),
        ("int(k > 0), 4", "int(k > 0), 2"),
        ("(1, 2)", "(2, 1)"),
        ("s = a + b", "s = 2 * a"),
        ("j + s + 1) * (j + a", "j + s + 2) * (j + a"),
        ("j + a + 1", "j + b + 1"),
        ("_LAST - j", "_LAST + j"),
        ("2 * j + s + 2", "2 * j + s + 3"),
        ("k + s + _LAST + 1", "k + s + _LAST"),
        ("(k + b)", "(k + a)"),
        ("2 * k + s + 1", "2 * k + s + 2"),
        ("forward(k) + back", "forward(k) - back"),
        ("forward(k - 1) * back", "forward(k) * back"),
    ]
    yield quadrature._moment, measures, [
        ("Q(1, k + 1)", "Q(1, k + 2)"),
        ("2**k", "4**k"),
        ("k // 2 + 1", "k // 2 + 2"),
        ("range(_LAST + 1)", "range(_LAST)"),
        ("len(grid)", "_LAST"),
        ("(x + 1)", "(x + 2)"),
        ("_LAST - x + 2", "_LAST - x + 1"),
        ("w * x**k", "w * x**(k+1)"),
    ]
    yield quadrature._characteristic, [(diag, (Q(0),) + sub) for _, _, diag, sub in bases], [
        ("[Q(0), *current]", "[*current, Q(0)]"),
        ("-= b * value", "+= b * value"),
        ("-= c * value", "+= c * value"),
        ("enumerate(previous)", "enumerate(current)"),
    ]
    yield quadrature._make, [(r, 3) for r in quadrature.RULES], [
        ("Q(n, 2 * n - 1)", "Q(n, 2 * n + 1)"),
        ("pairs[n][1]", "pairs[n-1][1]"),
        ("- (coupling[n]", "+ (coupling[n]"),
        ("prod(coupling[1:n])", "prod(coupling[2:n])"),
        ("diagonal[1:]", "diagonal[:-1]"),
        ("coupling[1:])", "coupling[:-1])"),
        ("diagonal[j] * v", "diagonal[0] * v"),
        ("+ (vector[j - 1]", "- (vector[j - 1]"),
        ("coupling[j + 1]", "coupling[j]"),
        ("witness[i + j] += x * y", "witness[i + j] += x + y"),
        ("witness[i] += witness[i - 2]", "witness[i] -= witness[i - 2]"),
    ]
    yield quadrature._remainder, [(list(map(Q, (2, -1, 3, 5, 7))), [Q(1), Q(3), Q(2)])], [
        ("work[-1] / divisor[-1]", "work[-1] * divisor[-1]"),
        ("-= scale * divisor[j]", "+= scale * divisor[j]"),
        ("work[offset + j]", "work[j]"),
    ]

    yield drift._shifted, [(1,), (4,), (7,)], [
        ("(-4) ** k", "4 ** k"),
        ("n * comb", "(n+1) * comb"),
        ("comb(n + k", "comb(n + k + 1"),
        ("// (n + k)", "// (n + k + 1)"),
    ]
    yield drift._moments, [(9,)], [
        ("comb(2 * j, j)", "comb(2 * j + 1, j)"),
        ("4 ** j", "2 ** j"),
    ]
    coefficients = (Q(5), Q(-2), Q(1, 3), Q(2), Q(-8))
    yield drift._products, [(coefficients, drift._moments(8))], [
        ("moments[i + j]", "moments[abs(i - j)]"),
        ("c * moments", "c + moments"),
    ]
    yield drift.project, [(coefficients,)], [
        ("mixed[0]", "2 * mixed[0]"),
        ("2 * sum", "sum"),
        ("_shifted(k)", "_shifted(k - 1)"),
    ]
    yield drift.clenshaw, [(coefficients, x) for x in (Q(1, 3), Q(-2, 5), Q(1))], [
        ("2 * Fraction(x)", "Fraction(x)"),
        ("Fraction(x) - 1", "Fraction(x) + 1"),
        ("reversed(series[1:])", "series[1:]"),
        ("2 * t * b1", "t * b1"),
        ("- b2, b1", "+ b2, b1"),
        ("- b2, b1", "- b2, b2"),
        ("+ t * b1 - b2", "+ t * b1 + b2"),
        ("Fraction(series[0])", "Fraction(series[0]) / 2"),
    ]
    yield drift._single_input, [(Q(1) + Q(3, 2**24),), (Q(1, 2**149),), (Q(3, 11),)], [
        ("exponent - 23", "exponent - 22"),
        ("max(-149", "max(-126"),
    ]
    nodes = [Q(i, 5) for i in range(5)]
    yield drift._fit, [(nodes, coefficients, drift._single_input, drift._single)], [
        ("rows[j][i] / rows[i][i]", "rows[j][i] * rows[i][i]"),
        ("rows[j][k] - rnd", "rows[j][k] + rnd"),
        ("residual - rnd", "residual + rnd"),
        ("residual / rows[i][i]", "residual * rows[i][i]"),
        ("reversed(range(size))", "range(size)"),
    ]
    yield drift._gram, [(drift._shifted(16), drift._moments(32),
                         drift._single_input, drift._single)], [
        ("cross + rnd", "cross - rnd"),
        ("mu[i + j]", "mu[abs(i - j)]"),
        ("rnd(a * b)", "rnd(a + b)"),
    ]


def _run(target, source, probes):
    # Each namespace gets its own function object and fresh decorator caches.
    namespace = vars(inspect.getmodule(target)).copy()
    exec(compile(source, "<arithmetic mutant>", "exec"), namespace)
    function = namespace[target.__name__]
    return [function(*args) for args in probes]


def main():
    # Check the reference calculations against the independent proof paths.
    for key in families.FAMILIES:
        families.verify_family(families.family_record(key))
        identities.verify_cd(identities.cd_record(key, 4))
        identities.verify_sturm(identities.sturm_record(key, 4))
    for rule in quadrature.RULES:
        quadrature.verify(quadrature._make(rule, 3))
    drift.verify(next(drift.records()))

    total = 0
    survivors = []
    for target, probes, edits in groups():
        original = inspect.getsource(target)
        expected = [target(*args) for args in probes]
        label = f"{target.__module__}.{target.__name__}"
        data = json.dumps(expected, sort_keys=True, default=str, separators=(",", ":"))
        if hashlib.sha256(data.encode("ascii")).hexdigest() != BASELINES[target.__name__]:
            raise RuntimeError(f"unmodified probe values changed in {label}")
        if not probes or _run(target, original, probes) != expected:
            raise RuntimeError(f"baseline failure in {label}")
        outcomes = []
        for before, after in edits:
            change = f"{label} {before!r} -> {after!r}"
            if original.count(before) != 1 or before == after:
                raise RuntimeError(f"missing or ambiguous source edit in {change}")
            values = _run(target, original.replace(before, after), probes)
            if values in outcomes:
                raise RuntimeError(f"duplicate mutation outcome for {change}")
            outcomes.append(values)
            if values == expected:
                survivors.append(change)
            total += 1
    if total != 140:
        raise RuntimeError(f"expected 140 source edits, found {total}")
    print(f"Source mutations killed {total - len(survivors)}/{total}")
    if survivors:
        raise RuntimeError("Survivors\n" + "\n".join(survivors))


if __name__ == "__main__":
    main()
