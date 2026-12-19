"""Fresh regeneration, six-way parity and independent boundary checks."""

import ast
from fractions import Fraction
from pathlib import Path
from random import Random
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from support import CORPUS, DATA, NATIVE, PY, PY_CHECK, expected, require, run

sys.path.insert(0, str(Path("python").resolve()))
from core import Poly, const, exact_div, fmt, parse, ring, var


def parity():
    run(PY + ["-W", "error", "python/generate.py"], output=DATA)
    require(DATA.count(b"@ ") == 39 and DATA.count(b"\npair ") == 139
            and DATA.count(b"\nquad ") == 51, "benchmark inventory")
    for optimization in ([], ["-O"]):
        for warnings in ([], ["-W", "error"]):
            run([sys.executable, "-I", *optimization, "-B", *warnings,
                 "python/verify.py", CORPUS], output=expected(DATA))
    for cmd in NATIVE:
        run([*cmd, CORPUS], output=expected(DATA))
    print("regenerated, 4 Python modes and 2 C builds", expected(DATA).decode().strip())


def audit_sources():
    for path in Path("python").glob("*.py"):
        for node in ast.walk(ast.parse(path.read_text())):
            require(not isinstance(node, ast.Assert), f"bare assert in {path}")
            if path.name != "binary64.py":
                require(not (isinstance(node, ast.Constant)
                             and isinstance(node.value, (float, complex))), f"inexact literal {path}")
                require(not (isinstance(node, ast.Name) and node.id in ("float", "complex")),
                        f"inexact conversion {path}")


def examples():
    block = Path("FORMAT.md").read_text().split("```text\n", 1)[1].split("```", 1)[0]
    data = block.encode("ascii")
    require(data.count(b"@ ") == 3, "documented input")
    with TemporaryDirectory(dir="build") as directory:
        path = Path(directory) / "examples"
        path.write_bytes(data)
        for cmd in [PY_CHECK, *NATIVE]:
            run([*cmd, path], output=expected(data))
    print("3 documentation examples")


def c_boundaries():
    for program in ("build/arithmetic", "build/arithmetic-san"):
        run([program, "valid"], output=b"")
        for arg in ("sum", "product", "negative", "denominator", "exponent", "division",
                    "integer", "fieldzero"):
            run([program, arg], code=1, output=b"")
    print("C arithmetic 9 cases per build")


def roundtrips():
    # Generate unfixed input polynomials independently of the benchmark generator.
    rng = Random(373)
    lines = ["CERT1"]
    for idx in range(200):
        p = (0, 2, 3, 7, 65521)[idx % 5]
        n = rng.randint(1, 5)
        ring(n, p)

        def random_poly():
            return Poly({tuple(rng.randrange(4) for _ in range(n)):
                         Fraction(rng.randint(-21, 21), 1 if p else rng.randint(1, 7))
                         for _ in range(6)})

        a, b, c = random_poly(), random_poly(), random_poly()
        require(a*(b+c) == a*b+a*c and a*b == b*a and parse(fmt(a)) == a,
                "polynomial ring")
        if a:
            require(exact_div(a*b, a) == b, "exact division")
        target = a*b + c
        lines += [f"@ identity random{idx} {n} {p}", "size 2",
                  f"system {fmt(a)} {fmt(c)}", "target " + fmt(target),
                  f"cof {fmt(b)} {fmt(const(1))}", "end"]
    ring(32)
    last = fmt(var(31)**65535)
    lines += ["@ identity last 32 0", "size 1", f"system {last}", f"target {last}",
              "cof " + fmt(const(1)), "end"]
    for original in ("gb twisted_lex", "res coprime"):
        text = DATA.decode().split("@ " + original + " ", 1)[1].split("end\n", 1)[0]
        kind, name = original.split()
        lines.append(f"@ {kind} custom_{name} {text}end")
    data = ("\n".join(lines) + "\n").encode()
    with TemporaryDirectory(dir="build") as directory:
        path = Path(directory) / "cases"
        path.write_bytes(data)
        for cmd in [PY_CHECK, *NATIVE]:
            run([*cmd, path], output=expected(data))
    print("cross-language round trips", expected(data).decode().strip())


if __name__ == "__main__":
    audit_sources()
    parity()
    examples()
    c_boundaries()
    roundtrips()
