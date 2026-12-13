"""Run source mutations in a private build directory. Never change the originals."""

import json
import runpy
import shlex
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def change(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"mutation site not unique: {old}")
    return source.replace(old, new)


def python_faults(tmp):
    exact = runpy.run_path("verify.py")
    ieee = runpy.run_path("verify_ieee.py")
    mutations = (
        ("generate.py", "xstar[i] -=", "xstar[i] +=", "gs"),
        ("generate.py", "factor = F(2)", "factor = F(3)", "reflection"),
        ("generate.py", "q, r = multiply(q, h)", "q, r = multiply(h, q)", "householder"),
        ("generate.py", "rotate(qt, i, j, c, s)", "rotate(qt, i, j, c, -s)", "givens"),
        ("obstructions.py", "32: single", "32: float", "lauchli"),
        ("obstructions.py", 'if method == "mgs"', 'if method == "cgs"', "lauchli"),
        ("obstructions.py", "range(2 if method", "range(1 if method", "lauchli"),
        ("obstructions.py", "2.0 / self.dot(v, v)", "1.0 / self.dot(v, v)", "lauchli"),
    )
    for name, old, new, kind in mutations:
        path = tmp / name
        path.write_text(change(Path(name).read_text(), old, new))
        mutant = runpy.run_path(str(path))
        if kind == "lauchli":
            record = next(mutant["cases"]())
            try:
                ieee["inspect"](record, 32, kind, 13)
            except ieee["Rejected"]:
                continue
        else:
            record = next(c for c in mutant["examples"]() if c["kind"] == kind)
            encoded = json.loads(json.dumps(record, default=str))
            try:
                exact["check_exact"](encoded)
            except exact["Rejected"]:
                continue
        raise RuntimeError(f"surviving Python fault: {new}")
    print(f"Python source mutants rejected={len(mutations)}")


def native_faults(tmp, compiler, flags):
    cc = shlex.split(compiler) + flags
    exe = str(tmp / "mutant")
    src = tmp / "kernels.c"
    main = tmp / "test.o"
    subprocess.run([*cc, "-c", "native/verify.c", "-o", main], check=True)
    good = Path("native/kernels.c").read_text()
    template = Path("native/vector.h").read_text()
    log = subprocess.check_output(["build/native"], text=True)
    backends = [line.split(":")[0] for line in log.splitlines() if "0 differing bits" in line]
    if not backends or backends[0] != "scalar":
        raise RuntimeError("missing scalar result")
    scalar = (("2 * t * a->v", "t * a->v"),
              ("s += a->q[i][r][k] * a->q", "s -= a->q[i][r][k] * a->q"),
              ("s += a->q[i][r][k] * a->x", "s -= a->q[i][r][k] * a->x"))
    vector = (("SUB(dx, tv)", "ADD(dx, tv)"),
              ("ADD(s, MUL(u, v))", "SUB(s, MUL(u, v))"),
              ("ADD(s, MUL(q, x))", "SUB(s, MUL(q, x))"))
    for backend in backends:
        for old, new in scalar if backend == "scalar" else vector:
            if backend == "scalar":
                src.write_text(change(good, old, new))
            else:
                (tmp / "changed.h").write_text(change(template, old, new))
                marker = '#include "vector.h"'
                sections = good.split(marker)
                names = ['#include "changed.h"' if backend == b else marker
                         for b in ("AVX2", "AVX-512F")]
                src.write_text(sections[0]+names[0]+sections[1]+names[1]+sections[2])
            subprocess.run([*cc, "-Inative", src, main, "-o", exe], check=True)
            test = subprocess.run([exe], capture_output=True, text=True)
            if test.returncode != 1 or test.stderr.strip() != f"native check failed: {backend}":
                raise RuntimeError(f"expected detection at {backend} for {new}: {test.stderr}")
    print(f"C source mutants rejected={3*len(backends)}")


if __name__ == "__main__":
    with TemporaryDirectory(dir="build") as directory:
        if len(sys.argv) == 1:
            python_faults(Path(directory))
        else:
            native_faults(Path(directory), sys.argv[1], sys.argv[2:])
