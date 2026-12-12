"""Compile one arithmetic fault at a time and require the right diagnostic."""

from pathlib import Path
import subprocess
import sys
import tempfile


SCALAR = [
    ("matrix", "j <= k", "j < k"),
    ("Touchard", "lhs[i] < sum", "lhs[i] <= sum"),
    ("Harper", "square[j] > neighbours[j]", "square[j] >= neighbours[j]"),
]
VECTOR = [
    ("matrix", "SHR(cross, 29)", "SHR(cross, 30)"),
    ("Touchard", "FN(reduce)(FN(reduce)(v, m), m)", "FN(reduce)(v, m)"),
    ("Harper", "FN(carry)(t0)", "FN(carry)(AND(t0, SPLAT(0)))"),
]


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise RuntimeError(f"ambiguous mutation site {before!r}")
    return source.replace(before, after)


def main():
    corpus, *compiler = sys.argv[1:]
    src = Path(__file__).resolve().parent / "native"
    common = [str(src / name) for name in ("verify.c", "corpus.c", "bench.c")]
    kernels = (src / "kernels.c").read_text()
    vector = (src / "kernels.inc").read_text()
    killed = 0
    with tempfile.TemporaryDirectory(dir=Path(corpus).parent) as tmp:
        folder = Path(tmp)
        mutant = folder / "kernels.c"
        exe = folder / "test"
        for name, lanes in (("scalar", 0), ("AVX2", 4), ("AVX-512F", 8)):
            for group, before, after in (VECTOR if lanes else SCALAR):
                if lanes:
                    (folder / "fault.inc").write_text(replace_once(vector, before, after))
                    prefix = f"#define LANES {lanes}\n#include "
                    source = replace_once(kernels, prefix + '"kernels.inc"', prefix + '"fault.inc"')
                else:
                    source = replace_once(kernels, before, after)
                mutant.write_text(source)
                subprocess.run([*compiler, "-I", str(src), str(mutant), *common, "-o", str(exe)],
                               check=True)
                with open(corpus, "rb") as stream:
                    run = subprocess.run([str(exe)], stdin=stream, capture_output=True, text=True)
                if (run.returncode != 1 or not run.stderr.startswith(f"{name} {group} differs at word ")
                        or not run.stderr.endswith("error: arithmetic disagreement\n")):
                    raise RuntimeError(f"{name} {group} mutant escaped or crashed: {run.stderr}")
                killed += 1
    print(f"Compiled arithmetic mutations killed: {killed}/{len(SCALAR) + 2 * len(VECTOR)}")


if __name__ == "__main__":
    main()
