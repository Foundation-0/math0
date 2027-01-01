"""Exercise the C counts away from zero. Independent witness checks live at the root."""

from math import comb
import subprocess
import sys


def main(binary):
    inputs = []
    expected = []
    for n in (6, 9, 25, 65):
        rows = ["1" * i + "0" + "1" * (n - i - 1) for i in range(n)]
        for kind, count in (
            ("C4", 3 * comb(n, 4)),
            ("C6", 60 * comb(n, 6)),
            ("K23", 10 * comb(n, 5)),
            ("K33", 10 * comb(n, 6)),
        ):
            inputs.append(f"{kind} {n} 0 61 " + " ".join(rows) + "\n")
            expected.append((kind, n, comb(n, 2), count))
    run = subprocess.run(
        [binary], input="".join(inputs), text=True, stdout=subprocess.PIPE, check=True
    )
    results = run.stdout.splitlines()
    if len(results) != len(expected):
        raise ValueError("incomplete count")
    for result, reference in zip(results, expected):
        kind, n, m, bad, *_ = result.split()
        got = kind, int(n), int(m), int(bad)
        if got != reference:
            raise ValueError((got, reference))
    print("complete-graph counts passed", len(expected))


if __name__ == "__main__":
    main(sys.argv[1])
