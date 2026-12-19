"""Build canonical JSON Lines with an exact primal or dual for each game."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

import balance
import dividends
import drift
import games
import nucleolus


def elementary_test(v):
    """Increasing differences on each two-dimensional face of the cube."""
    for s in range(len(v)):
        outside = [1 << i for i in range((len(v) - 1).bit_length()) if not s >> i & 1]
        for j, a in enumerate(outside):
            for b in outside[:j]:
                if v[s | a | b] + v[s] < v[s | a] + v[s | b]:
                    return False
    return True


def game_certificate(name, family, params, v):
    terms, phi = dividends.decompose(v)
    excess = [value - sum(x for i, x in enumerate(phi) if s & (1 << i))
              for s, value in enumerate(v)]
    return {"name": name, "family": family, "params": params,
            "v": list(map(str, v)), "dividends": list(map(str, terms)),
            "phi": list(map(str, phi)), "phi_excess": list(map(str, excess)),
            "supermodular": elementary_test(v), "balance": balance.solve(v)}


def datasets():
    values, solutions = [], []
    for name, family, params, v, lex in games.games():
        values.append(game_certificate(name, family, params, v))
        if lex:
            solutions.append({"name": name, "certificate": nucleolus.compute(v)})
    return {"games": values, "nucleoli": solutions, "drift": drift.generate()}


def render():
    files = {}
    for key, rows in datasets().items():
        content = "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                          for row in rows)
        files[f"data/{key}.jsonl"] = content.encode("ascii")
    files["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(files[path]).hexdigest()}  {path}\n" for path in sorted(files)
    ).encode("ascii")
    return files


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: generate.py [--check]")
    for filename, payload in render().items():
        target = ROOT / filename
        if sys.argv[1:]:
            if target.read_bytes() != payload:
                raise SystemExit(f"regeneration mismatch in {filename}")
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(payload)
        print(f"{filename} {len(payload)} bytes")
