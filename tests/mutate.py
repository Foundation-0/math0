"""Paired source mutations, applied only to disposable builds.

One selector activates one change at a time. Zero is the unmutated
control. The two implementations have different formulas and layouts.
"""

from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))

# (control name, Python module, old, new, C file, old, new)
CHANGES = (
    ("fourier", "matrix", "sign = -sign", "sign = sign",
     "exact.h", "parity = -parity", "parity = parity"),
    ("shears", "matrix", "dot(a, b) ** 2", "-dot(a, b) ** 2",
     "symplectic_cert.c", "Q gram = sub(", "Q gram = add("),
    ("single_at", "spectrum", "(-1) ** i * x", "x",
     "quantum.h", "divq(neg(total), integer(k))", "divq(total, integer(k))"),
    ("coherent", "spectrum", "_variations(chain, b, -1)", "_variations(chain, b, 1)",
     "quantum.h", "mul(hi, hi), -1", "mul(hi, hi), 1"),
    ("coherent", "quantum", "if d < 0:", "if d <= 0:",
     "quantum.h", "signq(pivot) < 0", "signq(pivot) <= 0"),
    ("single_at", "quantum", "i - j == n else 0, 2", "i - j == n else 0, 1",
     "quantum.h", "frac(-1, 2)", "frac(-1, 1)"),
    ("squeeze_2", "quantum", "(i == 3) != (j == 3)", "False",
     "quantum.h", "i < 3; ++i", "i < 0; ++i"),
    ("squeeze_5", "quantum", "return re\n", "return -re\n",
     "quantum.h", "signq(value) < 0", "signq(value) > 0"),
    ("squeeze_7", "quantum", "2 * a * b / d", "-2 * a * b / d",
     "quantum.h", "divq(mul(a, b), diff)", "neg(divq(mul(a, b), diff))"),
    ("euler_single", "flow", "scale(-h, k)", "scale(h, k)",
     "flow.h", "mscale(h, mm(form(2 * n), m))", "mscale(neg(h), mm(form(2 * n), m))"),
    ("verlet_edge", "flow", "scale(-h*h/4, k)", "scale(-h*h/2, k)",
     "flow.h", "mul(h2, frac(-1, 4))", "mul(h2, frac(-1, 2))"),
    ("midpoint_outside", "flow", "scale(h*h/4, k)", "scale(h*h/2, k)",
     "flow.h", "mul(h, frac(1, 2))", "mul(h, frac(1, 3))"),
    ("fourth_single", "flow", "Q(x, 6)", "Q(x, 7)",
     "flow.h", "small = frac(1, 6)", "small = frac(1, 7)"),
    ("yoshida_full", "flow", "b = add(i, scale(-2, a))", "b = add(i, scale(-1, a))",
     "flow.h", "{{integer(0), integer(-1), integer(0)}}", "{{integer(0), integer(1), integer(0)}}"),
    ("yoshida_coupled", "flow", "blocks(scale(2, w), w, w, scale(2, w))",
     "blocks(scale(2, w), z, z, scale(2, w))",
     "flow.h", "i == 0 ? 1 : 3", "i == 0 ? 1 : 2"),
    ("midpoint_fractional", "flow", "range(steps):", "range(steps-1):",
     "flow.h", "step < steps;", "step < steps-1;"),
)


def replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise RuntimeError(f"expected a unique mutation site for {old!r} in {path}")
    path.write_text(text.replace(old, new))


def instrument(tmp):
    py, c = tmp / "symplectic", tmp / "csrc"
    shutil.copytree(ROOT / "symplectic", py)
    shutil.copytree(ROOT / "csrc", c)
    shutil.copy(ROOT / "Makefile", tmp)
    (py / "fault.py").write_text("selected = 0\n")
    for name in ("matrix", "verify", "spectrum", "quantum", "flow"):
        path = py / (name + ".py")
        replace(path, "from fractions import", "from . import fault\nfrom fractions import")
    driver = c / "symplectic_cert.c"
    replace(driver, "static int line_no;", "static int line_no, selected, field;")
    replace(driver, "(void)argv;", '(void)argv; selected = atoi(getenv("SC_MUTATION"));')

    # Delete a specific tensor contraction term (i,j,k). All 6^3 terms
    # are nonzero in the outer product of the dense symplectic test.
    replace(py / "matrix.py", "return tuple(tuple(_dot(row, col) for col in bt) for row in a)",
            """return tuple(tuple(sum((x*y for k,(x,y) in enumerate(zip(row,col))
                        if fault.selected != 1 + 36*i + 6*j + k), Q(0))
                        for j,col in enumerate(bt)) for i,row in enumerate(a))""")
    replace(c / "exact.h", "r.a[i][j] = add(r.a[i][j], mul(a.a[i][k], b.a[k][j]));",
            "if (selected != 1+36*i+6*j+k) r.a[i][j] = add(r.a[i][j], mul(a.a[i][k], b.a[k][j]));")

    # For the remaining algorithm mutants, select the changed expression
    # at the exact statement. No modification to the control input.
    for index, (_, module, old, new, filename, before, after) in enumerate(CHANGES, 301):
        for path, match, changed, condition in (
                (py / (module + ".py"), old, new, f"fault.selected == {index}"),
                (c / filename, before, after, f"selected == {index}")):
            source = path.read_text()
            lines = [line for line in source.splitlines() if match.rstrip("\n") in line]
            if len(lines) != 1:
                raise RuntimeError(f"nonunique line for {match}: {lines}")
            line = lines[0]
            alt = line.replace(match.rstrip("\n"), changed.rstrip("\n"))
            space = line[:len(line)-len(line.lstrip())]
            if path.suffix == ".py":
                if "if d < 0" in line:
                    repl = space + f"if d < 0 or ({condition} and d == 0):"
                elif index == 306:
                    repl = line.replace("else 0, 2", f"else 0, (1 if {condition} else 2)")
                elif index == 307:
                    repl = line.replace(old, f"(False if {condition} else {old})")
                elif line.strip().startswith("for _ in range"):
                    repl = space + f"for _ in range(steps - int({condition})):"
                else:
                    repl = f"{space}if {condition}:\n    {alt}\n{space}else:\n    {line}"
            else:
                # Replace expressions, keeping declaration scope unchanged.
                a, b = before, after
                if index == 301:
                    a, b = "-parity", "parity"
                elif index == 302:
                    a, b = line.split(" = ")[1][:-1], alt.split(" = ")[1][:-1]
                elif index == 304:
                    a, b = "variations(s, mul(hi, hi), -1)", "variations(s, mul(hi, hi), 1)"
                elif index in (307, 316):
                    a, b = before.split(";")[0], after.split(";")[0]
                elif index == 313:
                    a, b = "frac(1, 6)", "frac(1, 7)"
                elif index == 314:
                    a, b = "(Cubic)" + a, "(Cubic)" + b
                repl = line.replace(a, f"({condition} ? ({b}) : ({a}))")
            if repl == line:
                raise RuntimeError(f"missing change at {index}")
            replace(path, line + "\n", repl + "\n")

    # Suppress only the comparison at one scalar position, still parsing
    # the field and requiring every other claim to pass.
    reader = py / "verify.py"
    replace(reader, "self.tokens = iter(tokens)", "self.tokens = iter(tokens)\n        self.field = 0")
    replace(reader, 'text = next(self.tokens, "")', 'self.field += 1\n        text = next(self.tokens, "")')
    replace(reader, "self.scalar() == x,", "self.scalar() == x or fault.selected == 1000+self.field,")
    replace(driver, "const char *p = token();", "++field; const char *p = token();")
    replace(driver, "switch (*kind)", "field = 0; switch (*kind)")
    replace(driver, "check(eq(readq(), x),",
            "Q got = readq(); check(eq(got, x) || selected == 1000+field,")
    replace(driver, 'check(same(readmat(x.n), x), "incorrect matrix");',
            "for(int i=0;i<x.n;++i) for(int j=0;j<x.n;++j) expectq(x.a[i][j]);")


def check_engines(verify, fault, binaries, index, payload, accept):
    fault.selected = index
    try:
        result = verify(payload)
    except (ValueError, ArithmeticError):
        if accept:
            raise
        result = b""
    if bool(result) != accept:
        raise RuntimeError(f"Python mutant {index} gave wrong decision on {payload[:60]}")
    for binary in binaries:
        proc = subprocess.run([binary], input=payload, capture_output=True, timeout=30,
                              env=dict(os.environ, SC_MUTATION=str(index)))
        diagnostic = b"" if accept else rb"line [0-9]+: [^\n]+\n"
        if (proc.returncode != int(not accept) or proc.stdout != result or
                not re.fullmatch(diagnostic, proc.stderr)):
            raise RuntimeError(f"C mutant {index} on {payload[:60]}: {proc!r}")


def run(tmp):
    instrument(tmp)
    for path in (tmp / "symplectic").glob("*.py"):
        compile(path.read_bytes(), str(path), "exec")
    subprocess.run(["make", "-s", "all"], cwd=tmp, check=True)
    sys.path.insert(0, str(tmp))
    from symplectic import fault
    from symplectic.verify import verify
    import tamper
    binaries = [tmp / "build" / name for name in ("verify", "sanitize")]
    rows = {row.split()[1]: row for row in tamper.controls()}
    digest = sha256()

    def exercise(index, data, expected):
        check_engines(verify, fault, binaries, index, data, expected)
        digest.update(str(index).encode() + b" " + data)

    exercise(0, tamper.stream(*rows.values()), True)
    for index in range(1, 217):
        exercise(index, tamper.stream(rows["dense"]), False)
    for index, (name, *_) in enumerate(CHANGES, 301):
        exercise(index, tamper.stream(rows[name]), False)
    isolated = 0
    for payload in tamper.semantic_cases(list(rows.values())):
        changed = payload.decode().splitlines()[1].split()
        kind, label = changed[:2]
        control = rows[label].split()
        offset, = [i for i, v in enumerate(changed) if v != control[i]]
        # Direct eigenvalue and final-state checks are outside expectq.
        if kind == "W" and offset >= 4 + int(control[2])**2 + int(control[2]):
            continue
        if kind == "F" and 8 + 9*int(control[3])**2 < offset < len(control)-2:
            continue
        exercise(0, payload, False)
        exercise(1000 + offset - 1, payload, True)
        isolated += 1
    if isolated < 120:
        raise RuntimeError("insufficient isolated comparisons")
    total = 216 + len(CHANGES)
    print(f"source={total}/{total} contraction=216 algorithms={len(CHANGES)}",
          f"isolated={isolated} engines=3 sha256={digest.hexdigest()}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder))
