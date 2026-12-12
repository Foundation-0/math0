"""Check small long models by enumeration and compare both group bases."""

from itertools import product
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from elliptic.finite import _character_count, _Group
from elliptic.models import invariants, require


# Exercise the actual static C functions without adding a test mode to the reader.
_HARNESS = r"""
#define main certificate_entry
#include "elliptic_cert.c"
#undef main

static const struct { Model a; int p; } examples[] = {
    TEST_CASES
};

int main(void)
{
    for (size_t i = 0; i < LENGTH(examples); ++i) {
        Model a = examples[i].a;
        int p = examples[i].p;
        Inv b = invariants(a);
        check(f_prime(p) && p >= 5 && p < F_LIMIT && b.delta%p, "test domain");
        FGenerator P, Q;
        int n = f_basis(a, b, p, &P, &Q);
        check(n == f_character_count(a, p), "test count");
        printf("%d %d %d %d %d %d %d\n", n, Q.order, P.order, P.original.x,
               P.original.y, Q.original.x, Q.original.y);
    }
    return 0;
}
"""


def _examples():
    for a in product(range(-1, 2), repeat=5):
        try:
            delta = invariants(a).delta
        except ValueError as exc:
            if str(exc) != "singular model":
                raise
            continue
        for p in (5, 7, 11, 13, 17, 23, 31, 43):
            if delta % p:
                yield a, p


def _c_bases(examples):
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    cases = ",\n    ".join("{{" + ",".join(map(str, a)) + "}," + str(p) + "}"
                           for a, p in examples)
    with TemporaryDirectory(dir=build, prefix="finite-") as tmp:
        harness = Path(tmp) / "extra.c"
        program = Path(tmp) / "extra"
        harness.write_text(_HARNESS.replace("TEST_CASES", cases), encoding="ascii")
        cc = shlex.split(os.environ.get("CC", "cc"))
        subprocess.run([*cc, "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror",
                        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                        "-fno-omit-frame-pointer", "-no-pie", "-I", ROOT / "csrc",
                        harness, "-o", program], check=True)
        return subprocess.check_output([program], text=True).splitlines()


def test():
    examples = list(_examples())
    require(len(examples) == 1658, "finite test coverage")
    results = _c_bases(examples)
    for (a, p), row in zip(examples, results, strict=True):
        a1, a2, a3, a4, a6 = a
        count = 1 + sum((y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6) % p == 0
                        for x, y in product(range(p), repeat=2))
        basis = _Group(a, p).certify()
        require(count == _character_count(a, p) == basis[0], f"count for {a} at {p}")
        require(tuple(map(int, row.split())) == basis, f"basis for {a} at {p}")
    print(f"{len(examples)} additional reductions agree by enumeration and both readers")


if __name__ == "__main__":
    test()
