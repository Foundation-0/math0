"""Verify certificates directly, run corruption tests and optionally export C inputs."""

import argparse
import hashlib
import json
import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GROUPS = {
    "impartial": ("graphs", "periods"),
    "wythoff": ("drift", "fibonacci", "wythoff", "board"),
    "partisan": ("misere", "stalks", "sums"),
}
MASK = (1 << 64) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_types(x):
    if type(x) is dict:
        for child in x.values():
            validate_types(child)
    elif type(x) is list:
        for child in x:
            validate_types(child)
    elif x is not None and type(x) not in (str, int):
        raise ValueError("inexact number or boolean")


def decode(line):
    row = json.loads(line)
    require(type(row) is dict, "expected JSON object")
    validate_types(row)
    # Canonical comparison also rejects duplicate keys, non-ASCII and missing LF.
    encoded = json.dumps(row, separators=(",", ":"), sort_keys=True).encode("ascii")
    require(line == encoded + b"\n", "noncanonical JSON line")
    return row


def load():
    paths = {f"{name}.jsonl" for group in GROUPS.values() for name in group}
    paths.add("words.jsonl")
    folder = ROOT / "data"
    require(not folder.is_symlink() and {p.name for p in folder.iterdir()} == paths,
            "unexpected data inventory")
    records = {}
    manifest = bytearray()
    for name in sorted(paths):
        path = folder / name
        require(not path.is_symlink() and path.is_file(), "expected regular file")
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        manifest.extend(f"{digest}  data/{name}\n".encode("ascii"))
        records[name] = [decode(line) for line in raw.splitlines(keepends=True)]
    stored = ROOT / "SHA256SUMS"
    require(not stored.is_symlink() and manifest == stored.read_bytes(), "SHA256SUMS")
    return records


def check_words(rows):
    require(len(rows) == 1105, "word coverage")
    for number, row in enumerate(rows):
        heaps, mask = row["heaps"], row["mask"]
        require(set(row) == {"heaps", "mask", "move", "xor", "mex"}, "word schema")
        require(len(heaps) == number // 17 and all(0 <= h <= MASK for h in heaps)
                and 0 <= mask <= MASK, "uint64 bounds")
        # Reconstruct each sum bit by parity. Its top set bit selects the heap.
        x = sum((sum((h >> b) & 1 for h in heaps) % 2) << b for b in range(64))
        require(x == row["xor"], "wrong XOR")
        if x:
            bit = 1 << (x.bit_length() - 1)
            j = next(i for i, h in enumerate(heaps) if h & bit)
            y = 0
            for i, h in enumerate(heaps):
                if i != j:
                    y ^= h
            require(y < heaps[j] and row["move"] == [j, y], "first move")
        else:
            require(row["move"] is None, "move from zero")
        missing = next(i for i in range(65) if not (mask >> i) & 1)
        require(missing == row["mex"] == (number // 17 + number % 17) % 65, "mask mex")


def reject(check, data, label):
    try:
        check(data)
    except ValueError:
        return
    raise ValueError(f"undetected mutation {label}")


def fault_tests(rows):
    malformed = [b'{"a":true}\n', b'{"a":0.0}\n', b'{"a":NaN}\n',
                 b'{"b":1,"b":1}\n', b'{"a":2}', b'{}\r\n', b'[]\n']
    for raw in malformed:
        reject(decode, raw, raw)
    faults = [(0, "move", [0, 0]), (0, "xor", 1), (1, "mask", -1),
              (1, "mex", 0), (18, "heaps", [1 << 64]), (18, "move", None),
              (52, "move", [1, 0]), (53, "move", [2, 1])]
    for i, key, corrupt in faults:
        bad = rows.copy()
        bad[i] = {**bad[i], key: corrupt}
        reject(check_words, bad, (i, key))
    return len(malformed) + len(faults)


def export(data, destination):
    # Marshal only checked records. The C program recomputes all answers.
    graphs = {}
    for row in data["graphs.jsonl"]:
        graphs.setdefault(row["graph"], {})[row["id"]] = row
    with destination.open("w", encoding="ascii", newline="\n") as out:
        for row in data["words.jsonl"]:
            heaps = row["heaps"]
            move = row["move"] or (len(heaps), 0)
            print("N", len(heaps), *heaps, row["xor"], *move, file=out)
        for name in ("nim3", "nim4"):
            table = graphs[name]
            for row in table.values():
                heaps = row["state"]
                move = (len(heaps), 0)
                if row["g"]:
                    after = table[row["w"][0]]["state"]
                    (move,) = [(j, y) for j, y in enumerate(after) if y != heaps[j]]
                print("N", len(heaps), *heaps, row["g"], *move, file=out)
        for table in graphs.values():
            for row in table.values():
                mask = 0
                for target in row["edges"]:
                    mask |= 1 << table[target]["g"]
                print("M", mask, row["g"], file=out)
        for row in data["words.jsonl"]:
            print("M", row["mask"], row["mex"], file=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write independently checked native inputs")
    args = parser.parse_args()
    data = load()
    words = data["words.jsonl"]
    check_words(words)
    faults = fault_tests(words)
    for family, names in GROUPS.items():
        module = runpy.run_path(str(ROOT / f"check_{family}.py"))
        group = {name + ".jsonl": data[name + ".jsonl"] for name in names}
        stats = module["check"](group)
        print(family, *(f"{k}={v}" for k, v in stats.items()))
        for label, bad in module["mutations"](group):
            reject(module["check"], bad, label)
            faults += 1
    if args.export:
        export(data, args.export)
    print(f"PASS files={len(data)} records={sum(map(len, data.values()))} "
          f"words={len(words)} mutations_rejected={faults}")


if __name__ == "__main__":
    main()
