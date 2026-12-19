"""Targeted negative corpus and first-order guard mutation analysis.

A guard mutant must pass the clean corpus and accept its paired bad proof.
Compilation failures, crashes, sanitizer reports and timeouts fail the audit.
"""

import os
from pathlib import Path
import shlex
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from support import CORPUS, DATA, NATIVE, PY_CHECK, expected, require, run


def records():
    result = {}
    for block in DATA.decode()[6:].split("end\n"):
        if block:
            result[block.split()[2]] = "CERT1\n" + block + "end\n"
    return result


def mutations():
    proof = records()
    cases = {}

    def add(label, text):
        require(label not in cases, "duplicate case")
        cases[label] = text.encode("ascii")

    def change(label, name, old, new):
        source = proof[name]
        require(old in source and old != new, label)
        add(label, source.replace(old, new, 1))

    # Parser and arithmetic boundaries, including noncanonical yet equal values.
    base = proof["hyperbola_axis"]
    add("empty", "")
    add("no-records", "CERT1\n")
    add("truncated", base[:-5])
    add("duplicate-record", base + base[6:])
    add("trailing-blank", base + "\n")
    for label, old, new in [
        ("bad-version", "CERT1", "CERT2"), ("missing-lf", "end\n", "end"),
        ("crlf", "end\n", "end\r\n"), ("nul", "end", "end\0"),
        ("unknown", "@ unit", "@ unknown"), ("bad-name", "hyperbola", "$"),
        ("double-space", "@ unit", "@  unit"), ("leading-zero", " 2 0", " 02 0"),
        ("zero-arity", " 2 0", " 0 0"), ("oversize-arity", " 2 0", " 33 0"),
        ("zero-denominator", "1/1:", "1/0:"), ("unreduced", "1/1:", "2/2:"),
        ("over-127", "1/1:", f"{1<<127}/1:"), ("zero-term", "1/1:", "0/1:"),
        ("negative-zero", "1/1:", "-0/1:"), ("plus", "1/1:", "+1/1:"),
        ("short-term", "1/1:1,1", "1/1:1"), ("extra-axis", "1/1:1,1", "1/1:1,1,0"),
        ("exponent", "1/1:1,1", "1/1:65536,1"), ("negative-power", "1/1:1,1", "1/1:-1,1"),
        ("duplicate-term", "1/1:1,1", "1/1:1,1;1/1:1,1"),
        ("term-order", "1/1:1,1;-1/1:0,0", "-1/1:0,0;1/1:1,1"),
        ("unit-identity", "cof -1/1", "cof 1/1"),
    ]:
        change(label, "hyperbola_axis", old, new)
    change("out-of-field", "field5", "4/1", "9/1")
    change("non-prime", "field5", " 2 5", " 2 9")
    change("prime-bound", "field65521", " 2 65521", " 2 65537")
    change("wrong-field", "k4_f2", " 4 2", " 4 0")
    change("false-degree", "k4", "degree 4", "degree 1")
    change("dual", "k4", "dual -1/2", "dual -3/2")
    change("normalization", "c3", "dual 1/1", "dual 2/1")
    change("vertex", "moser", "system 1/1", "system 2/1")
    change("false-color", "c6", "colors 0 1", "colors 0 0")
    change("color-range", "petersen", "colors 0", "colors 3")
    change("edge-cof", "w5", "cof ", "cof 0 ")
    # Add the Koszul syzygy (f_1,-f_0) to the degree-one C3 proof.
    change("cof-degree", "c3", "cof -1/1:0,0,0 0 ",
           "cof 1/1:0,2,0;-2/1:0,0,0 -1/1:2,0,0;1/1:0,0,0 ")
    change("jet-minimal", "radical3", "jet 1/1:1,0 1/1:2,0", "jet 0 0")
    change("jet-ideal", "radical2", "jet 1/1:1,0 1/1:2,0", "jet 1/1:1,0 1/1:0,0")
    change("jet-var", "radical2", "jet 1/1:1,0", "jet 1/1:0,1")
    change("radical-power", "radical3", "power 3", "power 2")
    change("radical-identity", "radical3", "cof 1/1", "cof 2/1")

    pair = "pair 0 1 0 0 1/1:0,0,0 0"
    change("order", "twisted_lex", "order lex", "order grevlex")
    add("order-custom", cases["order"].decode().replace("twisted_lex", "custom_curve"))
    change("missing-pair", "twisted_lex", pair+"\n", "")
    change("pair-index", "twisted_lex", "pair 0 1", "pair 0 2")
    change("forward", "twisted_lex", "forward -1/1", "forward -2/1")
    change("backward", "twisted_lex", "backward -1/1", "backward 1/1")
    change("s-identity", "twisted_lex", pair, "pair 0 1 0 0 0 0")
    # True identities but forbidden product leading monomials.
    change("strict-lcm", "twisted_lex", pair, "pair 0 1 1/1:0,1,0 -1/1:1,0,0 0 0")
    change("reverse-lm", "twisted_lex", "backward -1/1:0,0,0 0 0 0",
           "backward 1/1:1,1,0;-1/1:0,0,1;-1/1:0,0,0 -1/1:2,0,0;1/1:0,1,0 0 0")
    # Drop g_3 and resize the proof consistently, exposing S(g_1,g_2).
    short = []
    for line in proof["twisted_lex"].splitlines():
        if line.startswith(("g 1/1:0,3", "forward 1/1:2,1")):
            continue
        if line.startswith("pair ") and line.split()[2] == "3":
            continue
        if line.startswith(("pair ", "backward ")):
            line = line.rsplit(" ", 1)[0]
        short.append(line.replace("sizes 2 4", "sizes 2 3"))
    add("drop-basis", "\n".join(short)+"\n")
    gb = "CERT1\n@ gb custom_x 1 0\norder lex\nsizes 1 "
    add("monic", gb + "1\nf 1/1:1\ng 2/1:1\nforward 2/1:0\nbackward 1/2:0\nend\n")
    add("reduced", gb + "2\nf 1/1:1\ng 1/1:1\ng 1/1:1\nforward 1/1:0\n"
        "forward 1/1:0\nbackward 1/1:0 0\npair 0 1 0 0\nend\n")
    change("zero-basis", "cyclic3", "g " + proof["cyclic3"].split("\ng ")[1].splitlines()[0],
           "g 0")
    change("bezout", "tangent", "bezout 1/1", "bezout 2/1")
    change("bezout-bound", "tangent", "bezout 1/1:0,0 -1/1:1,0;-1/1:0,0",
           "bezout 1/1:1,0 -1/1:2,0;-1/1:1,0;-1/1:0,2")
    change("adjugate", "common_root", "bezout -3/1:1;6/1:0 3/1:1;3/1:0", "bezout 0 0")
    change("common-root", "common_root", "root 1/1", "root 2/1")
    change("discriminant", "quartic", "disc 16/1", "disc -16/1")
    change("tangent", "tangent", "result 1/1:0,2", "result 1/1:0,1")
    change("singular", "cancel_zero", "result 0", "result -1/1:0")
    change("sign", "cancel_sign", "result 2/1", "result -16/1")
    # Res(f,g) and the two valid cofactors all multiplied by 2.
    add("determinant", proof["coprime"].replace("coprime", "custom_scale")
        .replace("result 5/1", "result 10/1")
        .replace("bezout -2/1:1;3/1:0 2/1:1;1/1:0", "bezout -4/1:1;6/1:0 4/1:1;2/1:0"))
    change("homogeneous", "proj_infinity", "homogeneous -1/1", "homogeneous -2/1")
    change("pullback", "proj_tangent", "pullback 1/1", "pullback -1/1")
    change("infinity", "proj_infinity", "point 0/1 1/1 0/1", "point 0/1 0/1 0/1")
    change("multiplicity", "proj_infinity", "point 0/1 1/1 0/1 2", "point 0/1 1/1 0/1 1")
    change("bad-point", "proj_secant", "point -2/1 4/1", "point -2/1 5/1")
    change("unsorted", "proj_secant", "point -2/1 4/1 1/1 1\npoint -1/1 1/1 1/1 1",
           "point -1/1 1/1 1/1 1\npoint -2/1 4/1 1/1 1")
    change("minor", "gr24", "minors 1/3", "minors 2/3")
    change("shuffle", "gr36", "quad 1/1", "quad -1/1")
    change("relation-count", "gr36", "quadrics 45", "quadrics 44")
    change("syzygy", "gr25", "syzygy 1/1", "syzygy 2/1")
    change("form", "gr36", "obstruction 1/1", "obstruction 0/1")
    change("value", "gr24", "values 1/1", "values 0/1")
    # Both expressions wrap to -2 if a checked builtin's flag is ignored.
    big = f"{(1 << 127)-1}/1:0"
    head = "CERT1\n@ identity overflow 1 0\n"
    add("sum-overflow", head + f"size 2\nsystem {big} {big}\ntarget -2/1:0\ncof 1/1:0 1/1:0\nend\n")
    add("product-overflow", head + f"size 1\nsystem {big}\ntarget -2/1:0\ncof 2/1:0\nend\n")
    return cases


# Each tuple selects one predicate and the bad record that exercises it.
# Keep the expressions live in C so warnings and sanitizer checks still apply.
GUARDS = [
    ("duplicate-record", "core", "main", "name not in seen",
     "strcmp(names[i], args[1]) != 0"),
    ("unreduced", "core", "core", "gcd(x, y) == 1", "c.num == a && c.den == b"),
    ("unit-identity", "systems", "systems", "sum(a*b for a, b in zip(f, g)) == target",
     "eq(sum,target)"),
    ("dual", "systems", "systems", "coefficient(value) == 0", "value.num == 0"),
    ("normalization", "systems", "systems", "functional.get((0,) * nvars()) == 1",
     "req(moment(dual,e),rat(1,1))"),
    ("cof-degree", "systems", "systems", "max(q.degree() for q in g) == d", "max_degree == bound"),
    ("false-color", "systems", "systems", "coeffs[0] == coeffs[1] == coeffs[2]", "!a.num && !b.num"),
    ("jet-minimal", "systems", "systems", "jet(h**(m-1), images, m)", "!jet_zero(power(h,m-1),images,m)"),
    ("jet-ideal", "systems", "systems", "not any(jet(a, images, m) for a in f)", "jet_zero(f[i],images,m)"),
    ("monic", "groebner", "gb", "g[lead[i]] == 1", "req(lead[i]->c, rat(1, 1))"),
    ("reduced", "groebner", "gb", "not any(_divides(d, e) for e in g)", "!divides(lead[j]->e, g[i]->t[k].e)"),
    ("forward", "groebner", "gb", "total == target", "eq(sum, target)"),
    ("strict-lcm", "groebner", "gb", "top < key(bound)", "order < 0"),
    ("reverse-lm", "groebner", "gb", "top <= key(bound)", "order <= 0"),
    ("pair-index", "groebner", "gb", "(nat(u, t-1), nat(v, t-1)) == (i, j)",
     "nat(row[0], t-1) == i && nat(row[1], t-1) == j"),
    ("bezout", "elimination", "elimination", "a*f + b*g == result", "eq(add(mul(a, f), mul(b, g)), result)"),
    ("bezout-bound", "elimination", "elimination", "xdegree(a) < xdegree(g) and xdegree(b) < xdegree(f)",
     "xdegree(a) < d && xdegree(b) < m"),
    ("determinant", "elimination", "elimination", "result == bareiss(matrix)",
     "eq(result, bareiss(matrix, size))"),
    ("discriminant", "elimination", "elimination", "delta == sign * result and delta == discriminant(name)",
     "eq(delta, signed_result) && eq(delta, discriminant())"),
    ("multiplicity", "elimination", "elimination", "total == 0 and factors == h", "total == 0 && eq(factors, h)"),
    ("bad-point", "elimination", "elimination", "z == 1 and y == x*x",
     "req(pz, rat(1, 1)) && req(py, rmul(px, px))"),
    ("infinity", "elimination", "elimination", "x == 0 and y == 1", "!px.num && req(py, rat(1, 1))"),
    ("unsorted", "elimination", "elimination", "previous is None or x > previous",
     "i == 0 || rsub(px, previous).num > 0"),
    ("syzygy", "plucker", "plucker", "not relation", "!sum->len"),
    ("value", "plucker", "plucker", "any(values) and values == [_evaluate(q, witness) for q in quadrics]",
     "eq(value, scale(one(), rational(values[i])))"),
]


C_GUARDS = GUARDS + [
    ("sum-overflow", None, "core", None, "!__builtin_add_overflow(a, b, &c) && c >= -IMAX"),
    ("product-overflow", None, "core", None, "!__builtin_mul_overflow(a, b, &c) && c >= -IMAX"),
]


def weaken(path, expr, label):
    s = path.read_text()
    require(s.count(expr) == 1, f"{label} needs a unique guard in {path}")
    if label == "strict-lcm":
        replacement = expr.replace(" < ", " <= ")
    elif path.suffix == ".py":
        replacement = f"(({expr}) or True)"
    else:
        replacement = f"(({expr}) || 1)"
    return s.replace(expr, replacement, 1)


def witness(command, path, case):
    # A passing build must still accept the genuine corpus as well.
    run([*command, CORPUS], output=expected(DATA))
    path.write_bytes(case)
    run([*command, path], output=expected(case))


def python_mutants(root, path, cases):
    folder = root / "python"
    shutil.copytree("python", folder)
    for label, module, _, expr, _ in GUARDS:
        src = Path("python") / f"{module}.py"
        changed = folder / src.name
        changed.write_text(weaken(src, expr, label))
        witness([*PY_CHECK[:-1], folder / "verify.py"], path, cases[label])
        shutil.copyfile(src, changed)


def native_mutants(root, path, cases, flags):
    cc = shlex.split(os.environ.get("CC", "cc")) + shlex.split(os.environ[flags])
    # Only the translation unit with the weakened predicate changes.
    objects = {}
    for src in sorted(Path("c").glob("*.c")):
        obj = root / (src.stem + ".o")
        run([*cc, "-c", src, "-o", obj])
        objects[src.stem] = obj
    for label, _, module, _, expr in C_GUARDS:
        changed = root / "mutant.c"
        changed.write_text(weaken(Path("c") / f"{module}.c", expr, label))
        exe = root / "mutant"
        rest = [o for k, o in objects.items() if k != module]
        run([*cc, "-Ic", changed, *rest, "-o", exe])
        witness([exe], path, cases[label])


def main():
    cases = mutations()
    with TemporaryDirectory(dir="build") as d:
        root = Path(d)
        path = root / "bad.cert"
        for label, case in cases.items():
            path.write_bytes(case)
            for cmd in [PY_CHECK, *NATIVE]:
                try:
                    run([*cmd, path], code=1, output=b"")
                except RuntimeError as error:
                    raise RuntimeError(f"{label} failed") from error
        print(f"records killed {len(cases)}/{len(cases)} in Python, C11 and sanitized C11", flush=True)
        python_mutants(root, path, cases)
        print(f"Python guards killed {len(GUARDS)}/{len(GUARDS)}", flush=True)
        for flags in ("FAST", "SAN"):
            native_mutants(root, path, cases, flags)
            print(f"C11 {flags} guards killed {len(C_GUARDS)}/{len(C_GUARDS)}", flush=True)
        total = len(cases) + len(GUARDS) + len(C_GUARDS)
        print(f"distinct mutants killed {total}/{total} (100%)")


if __name__ == "__main__":
    main()
