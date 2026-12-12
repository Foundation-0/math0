"""First-order omission mutants of the actual submodularity loops.

One mutation removes every inequality on one fixed pair of labels at
one conditioning-set size. Use mutant schemata to compile the C loop
once per build. The 126 distinct mutants have distinct acceptance sets.
"""

from inspect import getsource
from itertools import combinations
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from matroid_certs import axioms


def square_cases():
    """Only the two sides of the selected square get their rank lowered."""
    bits = [1 << i for i in range(7)]
    for i, j in combinations(bits, 2):
        other = [b for b in bits if b not in (i, j)]
        for k in range(6):
            s = sum(other[:k])
            table = [min(k+1, mask.bit_count()) for mask in range(128)]
            table[s | i] -= 1
            table[s | j] -= 1
            yield i | j, k, tuple(table)


def edit_once(source, needle, replacement):
    if source.count(needle) != 1:
        raise ValueError("mutation site changed")
    return source.replace(needle, replacement)


def generate_c():
    source = (ROOT / "csrc/core.h").read_text()
    loop = source[source.index("static int cm_card"):source.index("typedef struct")]
    marker = 'require(d >= r[s|x|y]-r[s|y], "rank submodularity");'
    mutated = edit_once(loop, marker,
                        "if ((x|y) == pair && cm_card(s) == level) continue;\n"
                        "                " + marker)
    print(r"""
#include <stdio.h>
#include <setjmp.h>
enum { CM_N = 14 };
static jmp_buf failure;
static int pair, level;
static void require(int ok, const char *unused) {
    (void)unused;
    if (!ok) longjmp(failure,1);
}
""")
    print(mutated)
    print(r"""
static int verdict(const int *r) {
    if (setjmp(failure)) return 0;
    check_ranks(7,r);
    return 1;
}
int main(void) {
    int r[128];
    while (scanf("%d",r) == 1) {
        for (int j = 1; j < 128; ++j) if (scanf("%d",r+j) != 1) return 2;
        pair = level = -1;
        putchar('0'+verdict(r));
        for (int x = 1; x < 128; x *= 2)
            for (int y = 2*x; y < 128; y *= 2)
                for (level = 0; level < 6; ++level) {
                    pair = x|y;
                    putchar('0'+verdict(r));
                }
        putchar('\n');
    }
    return ferror(stdin) || ferror(stdout);
}
""")


def python_mutant(pair, level):
    marker = "for j in _bits(rest):"
    changed = edit_once(getsource(axioms.check_ranks), marker, marker +
                        f"\n                if (i | j) == {pair} and mask.bit_count() == {level}:"
                        "\n                    continue")
    namespace = vars(axioms).copy()
    exec(compile(changed, "<rank mutant>", "exec"), namespace)
    return namespace["check_ranks"]


def accepts(check, ranks):
    try:
        check(ranks)
    except ValueError:
        return "0"
    return "1"


def test():
    cases = list(square_cases())
    if len(set(r for _, _, r in cases)) != 126:
        raise ValueError("expected 126 distinct counterexamples")
    checkers = [axioms.check_ranks] + [python_mutant(p, k) for p, k, _ in cases]
    rows, oracle = [], []
    for index, (_, _, ranks) in enumerate(cases, 1):
        rows.append(ranks)
        oracle.append("0"*index + "1" + "0"*(126-index))
    for k in range(8):
        rows.append(tuple(min(k, s.bit_count()) for s in range(128)))
        oracle.append("1"*127)
    for r, expected in zip(rows, oracle):
        if "".join(accepts(f, r) for f in checkers) != expected:
            raise ValueError("Python omission mutant survived or cross-reacted")
    payload = "".join(" ".join(map(str, r)) + "\n" for r in rows).encode()
    for name in ("faults", "faults-san"):
        result = subprocess.run([ROOT / "build" / name], input=payload,
                                capture_output=True, check=True)
        if result.stderr or result.stdout != ("\n".join(oracle)+"\n").encode():
            raise ValueError(f"{name} mutation matrix mismatch {result.stderr!r}")
    print("126/126 omission mutants killed in each engine, diagonal response, 8 controls")


if __name__ == "__main__":
    if sys.argv[1:] == ["generate"]:
        generate_c()
    else:
        test()
