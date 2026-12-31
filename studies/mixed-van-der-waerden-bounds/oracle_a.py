"""Check each legal start and positive step for each colour."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent / "witnesses"
LENGTH = {"445": 312, "455": 409, "3344": 201, "3444": 330,
          "33334": 197, "33344": 311, "33444": 427, "34444": 1086}


def scan(key, path):
    n = LENGTH[key]
    raw = path.read_bytes()
    if len(raw) != n + 1 or raw[-1:] != b"\n":
        raise SystemExit("length")
    word = raw[:-1]
    if any(x < 48 or x >= 48 + len(key) for x in word):
        raise SystemExit("alphabet")
    total = 0
    for colour, size in enumerate(map(int, key)):
        for a in range(n):
            for d in range(1, (n - 1 - a) // (size - 1) + 1):
                total += 1
                for j in range(size):
                    if word[a + j*d] != colour + 48:
                        break
                else:
                    raise SystemExit(f"AP {key} {colour} {a} {d}")
    print(key, n, total)
    return total


if __name__ == "__main__":
    if len(sys.argv) == 3:
        scan(sys.argv[1], Path(sys.argv[2]))
    elif len(sys.argv) == 1:
        if {p.name for p in ROOT.iterdir()} != {k + ".txt" for k in LENGTH}:
            raise SystemExit("inventory")
        print("total", sum(scan(k, ROOT / (k + ".txt")) for k in LENGTH))
    else:
        raise SystemExit("expected no arguments or a tuple code and path")
