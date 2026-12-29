"""Small independent differential tests for the C search machinery."""

from itertools import combinations, product
import json
from math import comb
import random
import re
import subprocess
import sys


def execute(binary, mode, n, b, sizes, rows):
    args = [binary, mode, str(n), str(b), "0", "1", *map(str, sizes)]
    r = subprocess.run(args, input="\n".join(rows), capture_output=True, text=True)
    if r.returncode not in (0, 1) or (r.returncode == 0) != bool(r.stdout):
        raise RuntimeError((args, r.stdout, r.stderr))
    if r.stdout and json.loads(r.stdout)["sizes"] != list(sizes):
        raise ValueError("output shape")
    return r.stderr


def check_counter(binary):
    rng = random.Random(961)
    count = 0
    for n in range(3, 16):
        for ks in [(3, 4), (4, 5), (3, 3, 4), (3, 3, 3, 3), (3, 10), (5, 6)]:
            colors = {(i, j): rng.randrange(len(ks)) for i, j in combinations(range(n), 2)}
            rows = [
                "".join("-" if i == j else str(colors[min(i, j), max(i, j)]) for j in range(n))
                for i in range(n)
            ]
            exact = [
                sum(
                    all(colors[e] == c for e in combinations(S, 2))
                    for S in combinations(range(n), k)
                )
                for c, k in enumerate(ks)
            ]
            stderr = execute(binary, "count", n, 1, ks, rows)
            found = [int(z) for z in stderr.split("per_color=")[1].split(",")]
            if found != exact:
                raise ValueError((ks, n, exact, found))
            count += 1
    for k in range(3, 13):
        rows = ["0" * i + "-" + "0" * (15 - i) for i in range(16)]
        stderr = execute(binary, "count", 16, 1, [k, 3], rows)
        if f"per_color={comb(16, k)},0\n" not in stderr:
            raise ValueError((k, stderr))
        count += 1
    return count


def check_cyclic(binary):
    tested = 0
    for n in range(5, 11):
        for ks in [(3, 3), (3, 4), (3, 3, 4)]:
            count = 0
            for colors in product(range(len(ks)), repeat=n // 2):

                def forbidden(c, k):
                    return any(
                        all(colors[min(j - i, n - j + i) - 1] == c for i, j in combinations(S, 2))
                        for S in combinations(range(n), k)
                    )

                if not any(forbidden(c, k) for c, k in enumerate(ks)):
                    count += 1
            err = execute(binary, "all", n, n, ks, [])
            if int(re.search("solutions=([0-9]+)", err).group(1)) != count:
                raise ValueError((n, ks, count, err))
            tested += 1
    return tested


def check_two_layers(binary):
    tested = 0
    for h in range(3, 9):
        rows = [" ".join(str((x + y) % h) for y in range(h)) for x in range(h)]
        for ks in [(3, 3), (3, 4), (3, 5), (4, 4)]:
            for fixed, raw, normalized in [(0, "group", "bi"), (1, "split", "normalized")]:
                decisions = [
                    ("solutions=0" not in execute(binary, mode, 2 * h + fixed, h, ks, rows))
                    for mode in (raw, normalized)
                ]
                if decisions[0] != decisions[1]:
                    raise ValueError((h, ks, fixed, decisions))
                tested += 1
    return tested


if __name__ == "__main__":
    binary_path = sys.argv[1]
    print(
        "C checks passed",
        check_counter(binary_path),
        "clique counts,",
        check_cyclic(binary_path),
        "cyclic counts,",
        check_two_layers(binary_path),
        "normalized vs unrestricted decisions on the same orbit class",
    )
