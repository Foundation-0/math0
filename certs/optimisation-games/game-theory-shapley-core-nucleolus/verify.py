"""Run the complete exact verification suite, including semantic mutations."""

import hashlib
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

import certificates
import core
import definitions
import drift
import examples
import mutations
import nucleolus
from certificates import require, vector


def load():
    result = {}
    manifest = ""
    keys = ("drift", "games", "nucleoli")
    require({p.stem for p in (ROOT / "data").glob("*.jsonl")} == set(keys), "dataset inventory")
    for key in keys:
        path = f"data/{key}.jsonl"
        content = (ROOT / path).read_bytes()
        manifest += f"{hashlib.sha256(content).hexdigest()}  {path}\n"
        rows = []
        for line in content.decode("ascii").splitlines(keepends=True):
            row = json.loads(line)
            canonical = json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
            require(line == canonical + "\n", "noncanonical JSON line or duplicate key")
            rows.append(row)
        result[key] = rows
    require((ROOT / "SHA256SUMS").read_bytes() == manifest.encode("ascii"), "dataset checksum")
    return result


def indexed(rows, names):
    table = {}
    for row in rows:
        require(type(row) is dict and type(row.get("name")) is str, "missing name")
        name = row["name"]
        require(name not in table, f"duplicate {name}")
        table[name] = row
    require(table.keys() == set(names), "incomplete or unexpected records")
    return table


def main():
    data = load()
    counts = Counter()
    groups = defaultdict(list)
    games = indexed(data["games"], definitions.names())
    expected = examples.known_nucleoli()
    solutions = indexed(data["nucleoli"], expected)
    for name, row in games.items():
        try:
            v, phi, x = certificates.check_game(row, counts)
            definitions.check(row, v)
            examples.check(row, v, phi, x)
            groups[len(v)].append((v, phi))
            if name in solutions:
                require(set(solutions[name]) == {"name", "certificate"}, "solution fields")
                cert = solutions[name]["certificate"]
                nucleolus.verify(v, cert)
                point = vector(cert["x"], len(phi))
                require(point == expected[name], "unexpected nucleolus")
                require(core.member(v, point) == (x is not None), "nucleolus core status")
                counts["nucleoli"] += 1
                counts["thresholds"] += len(cert["levels"])
                counts["mutations_killed"] += nucleolus.test_mutations(v, cert)
        except ValueError as exc:
            raise ValueError(f"{name}: {exc}") from exc
    for group in groups.values():
        certificates.check_additivity(group, counts)
    counts["mutations_killed"] += mutations.exercise(games)
    drift.verify(data["drift"])
    counts["binary32"] = len(data["drift"])
    counts["mutations_killed"] += drift.test_mutations(data["drift"])
    print("exact PASS", " ".join(f"{k}={a}" for k, a in sorted(counts.items())),
          "residual=0 corner_violations=0")


if __name__ == "__main__":
    main()
