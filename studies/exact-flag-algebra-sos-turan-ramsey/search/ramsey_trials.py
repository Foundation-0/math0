"""Run C integer tabu/annealing attempts independently from the source import."""

import json
from pathlib import Path
import subprocess
import sys


def main(binary):
    files = (Path(__file__).resolve().parents[1] / "witnesses").glob("ramsey_*.json")
    for p in sorted(files):
        obj = json.loads(p.read_text(encoding="ascii"))
        n, ks = obj["n"], obj["sizes"]
        matrix = "\n".join(obj["matrix"])
        args = [binary, "count", str(n), "1", "0", "1", *map(str, ks)]
        result = subprocess.run(args, input=matrix, capture_output=True, text=True, check=True)
        if json.loads(result.stdout) != obj:
            raise ValueError("matrix round-trip")
        print(tuple(ks), result.stderr.strip(), flush=True)
        if ks == [3, 3, 4]:
            continue
        steps = {
            39: 75000,
            46: 22000,
            52: 12000,
            50: 2000000,
            35: 800000,
            48: 240000,
            42: 500000,
            58: 100000,
        }[n]
        for mode, block, trials in [("extend", 1, steps)] + {
            39: [("block", 5, 7000), ("block", 2, 10000)],
            35: [("block", 6, 50000)],
            50: [("block", 3, 60000)],
        }.get(n, []):
            seed = 611070 + n
            args = [binary, mode, str(n + 1), str(block), str(trials), str(seed), *map(str, ks)]
            r = subprocess.run(
                args, input=matrix if mode == "extend" else None, text=True, capture_output=True
            )
            print(tuple(ks), mode, block, trials, seed, r.stderr.strip(), flush=True)
            if r.returncode != 1 or r.stdout:
                raise RuntimeError((args, r.stdout, r.stderr))
        if ks in ([3, 10], [5, 5]):
            for seed in range(6141, 6151):
                args = [binary, "extend", str(n + 1), "1", str(steps), str(seed), *map(str, ks)]
                r = subprocess.run(args, input=matrix, text=True, capture_output=True)
                print(tuple(ks), "extend", 1, steps, seed, r.stderr.strip(), flush=True)
                if r.returncode != 1 or r.stdout:
                    raise RuntimeError((args, r.stdout, r.stderr))


if __name__ == "__main__":
    main(sys.argv[1])
