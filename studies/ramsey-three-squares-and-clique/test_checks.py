"""Exercise both standalone oracles in isolated interpreters and the C++ checker."""
import ast
from pathlib import Path
import subprocess
import sys


def ensure(ok, detail):
    if not ok:
        raise SystemExit(detail)


directory = Path(sys.argv[1])
original = Path("colouring.txt").read_bytes()
clean = "edges 84 84 84 378 violations 0 0 0 0\n"
cpp_prefix = "four-sets 58905 square-colour tests 530145 violations "


def changed(i, j, c, both=True):
    data = bytearray(original)
    data[37 * i + j] = ord(c)
    if both:
        data[37 * j + i] = ord(c)
    return bytes(data)


# Expected counts are red, green, blue and black respectively.
cases = {
    "red": (changed(0, 1, "0"), "3 0 0 0"),
    "green": (changed(0, 1, "1"), "0 3 0 0"),
    "blue": (changed(0, 2, "2"), "0 0 3 0"),
    "black": (changed(0, 1, "3"), "0 0 0 109"),
    "alternate": (changed(0, 9, "1"), "different"),
    "asymmetry": (changed(0, 1, "0", False), "malformed"),
    "symbol": (changed(0, 1, "4"), "malformed"),
    "loop": (changed(1, 1, "0"), "malformed"),
    "trailer": (original + b"\n", "malformed"),
    "truncated": (original[:-1], "malformed"),
}
for label, (data, _) in cases.items():
    (directory / label).write_bytes(data)

checker = [str(directory / "check")]


def execute(program, data, path):
    if program == checker:
        return subprocess.run(program, input=data, capture_output=True, check=False)
    return subprocess.run(program + [str(path)], capture_output=True, check=False)


programs = [checker]
for file in ("oracle_a.py", "oracle_b.py"):
    tree = ast.parse(Path(file).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        ensure(not isinstance(node, ast.Assert), "assertion in " + file)
        if isinstance(node, ast.Constant):
            ensure(not isinstance(node.value, float), "float in " + file)
    for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        programs.append(["python3", *flags, file])

for program in programs:
    result = execute(program, original, "colouring.txt")
    expected = cpp_prefix + "0 0 0 0\n" if program == checker else clean
    ensure(result.returncode == 0 and not result.stderr and result.stdout == expected.encode(),
           f"positive test failed for {program} {result}")
    for key, (data, kind) in cases.items():
        result = execute(program, data, directory / key)
        error = result.stderr.decode()
        context = f"{program} {key} {result}"
        ensure(result.returncode > 0 and "Traceback" not in error, context)
        if kind in {"malformed", "different"}:
            ensure(error.startswith(kind), context)
        elif program == checker:
            ensure(error == "forbidden subgraph\n", context)
            ensure(result.stdout.decode() == cpp_prefix + kind + "\n", context)
        else:
            ensure(error == "forbidden counts " + kind + "\n", context)
    print(" ".join(program) if program != checker else "C++", "passed and rejected", len(cases))
print(clean, end="")
