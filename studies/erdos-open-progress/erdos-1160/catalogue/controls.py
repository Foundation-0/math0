"""Mutate counting algorithms in memory, not the reference JSON or its checksum."""
import ast
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
EXPECTED = json.loads(HERE.joinpath("certificate.json").read_bytes())
A = [
    ("forget square data", "d * (d + 1) // 2", "d * (d - 1) // 2", 1),
    ("floor orbit count", "(top + bot - 1) // bot", "top // bot", 1),
    ("miss full-dimensional plane", "if e <= dim:", "if e < dim:", 1),
    ("wrong target action", "gl(e, 2) * gl(d, 2)", "gl(e, 2) * gl(d+1, 2)", 1),
    ("omit odd automorphism valuation", "return v\n", "return 1\n", 1),
    ("lose Frobenius", "2 * part(gl(d - 2*r, 2)", "1 * part(gl(d - 2*r, 2)", 1),
    ("misidentify scalar field", "* gl(r, 4)", "* gl(r, 2)", 1),
    ("forget top-lift choices", "2**(d * (9 - d))", "2**(9 - d)", 1),
    ("undercount center", "tor * lift * 512", "tor * lift * 256", 1),
    ("double-count core budget", "exact[512] * max", "exact[512] * 2 * max", 1),
    ("wrong Sylow order", "part(gl(10, 2), 3)", "part(gl(9, 2), 3)", 1),
    ("use previous exact endpoint", "exact[2**k] if k <= 10 else floor_supply(k)",
     "exact[2**(k-1)] if k <= 10 else floor_supply(k)", 1),
    ("drop 15 cofactors", "(3, 5, 7, 9, 15)", "(3, 5, 7, 9)", 1),
    ("discard odd alternating rank", "(1 + d // 2) * p**", "p**", 1),
    ("stop one bit early", "while n < 1 << 26:", "while n < 1 << 25:", 1),
    ("reverse missing sentinel", "if min(ns, sol) >= 0:", "if max(ns, sol) >= 0:", 1),
]
B = [
    ("change Gaussian field", "(1 << j) * prev[j]", "(1 << (j+1)) * prev[j]", 1),
    ("omit ceiling bit", "quot + int(rem != 0)", "quot", 1),
    ("lose rank-one GL factor", "(2**d-1)", "(2**d+1)", 1),
    ("omit elementary orbit", "for e in range(k):", "for e in range(1,k):", 1),
    ("ignore factorial valuation", "return z\n", "return 3**pairs\n", 1),
    ("count GL not semilinear normalizer", "max(1 + u*", "max(0 + u*", 1),
    ("ignore fixed summand", "u*(u-1)//2", "0", 1),
    ("remove moving multiplicity", "((d-u)//2)*((d-u)//2-1)", "0", 1),
    ("one fewer free generator", "(1 << (9-d))**d", "(1 << (9-d))**(d-1)", 1),
    ("substitute 1024 cores", "counts[512] * max", "counts[1024] * max", 1),
    ("use minimum core cost", "max(x[4] for x in rankdata)", "min(x[4] for x in rankdata)", 1),
    ("erase exceptional upper label", 'else "upper"', 'else "exact"', 1),
    ("wrong endpoint exponent", "k = (n-1).bit_length()", "k = (n-1).bit_length()-1", 1),
    ("omit highest ternary exponent", "range(2, 17)", "range(2, 16)", 1),
    ("treat nine as prime", "if not sieve[p]:", "if not sieve[p] and p != 9:", 1),
    ("drop nonsolvable groups", "else x + y", "else y", 1),
]


def run_one(path, body, entry):
    env = {"__name__": "isolated_oracle", "__file__": str(path)}
    exec(compile(body, str(path), "exec"), env)
    return env[entry]()


def main():
    for short, entry, changes in [("a", "certificate", A), ("b", "compute", B)]:
        file = HERE.joinpath("oracle_" + short + ".py")
        text = file.read_text("ascii")
        if run_one(file, text, entry) != EXPECTED:
            raise RuntimeError("unmutated control failed: " + short)
        for label, old, new, count in changes:
            if old not in text:
                raise RuntimeError("missing mutation site: " + label)
            altered = text.replace(old, new, count)
            try:
                output = run_one(file, altered, entry)
            except (ValueError, RuntimeError, ArithmeticError, KeyError) as error:
                print(short, label, "detected:", type(error).__name__)
                continue
            if output == EXPECTED:
                raise RuntimeError("undetected mutation: " + label)
            print(short, label, "detected: changed certificate")
    for name in ("oracle_a.py", "oracle_b.py", "odd_a.py", "odd_b.py", "controls.py"):
        for node in ast.walk(ast.parse(HERE.joinpath(name).read_text("ascii"))):
            if (isinstance(node, (ast.Assert, ast.Div)) or
                isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)) or
                isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and
                    node.func.id in ("float", "complex")):
                raise RuntimeError("noninteger core or bare assertion: " + name)
    print("NEGATIVE_CONTROLS", len(A) + len(B), "CORE_FLOATS=0 BARE_ASSERTS=0")


if __name__ == "__main__":
    main()
