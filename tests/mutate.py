"""Semantic fault injection with the digest gate bypassed, plus on-disk tests."""

from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
api = runpy.run_path(str(ROOT / "verify.py"))
REJECTED = api["Rejected"]


def reject(label, fn, *args):
    try:
        fn(*args)
    except REJECTED:
        return 1
    raise ValueError(f"accepted corruption in {label}")


def alter(row, path, value):
    changed = deepcopy(row)
    part = changed
    for key in path[:-1]:
        part = part[key]
    part[path[-1]] = value
    return changed


def disk():
    killed = 0
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        target = root / "data"
        target.mkdir()
        files = ["SHA256SUMS"] + [f"data/{n}" for n in api["FILES"]]
        for key in files:
            (root / key).write_bytes((ROOT / key).read_bytes())
        api["load"](target)
        for key in files:
            path = root / key
            original = path.read_bytes()
            path.write_bytes(bytes([original[0] ^ 1]) + original[1:])
            killed += reject(key, api["load"], target)
            path.write_bytes(original)
        (target / "extra.jsonl").touch()
        killed += reject("extra", api["load"], target)
    return killed


def semantic(data):
    killed = 0
    trees = data["trees.jsonl"]
    functions = {}
    for i, row in enumerate(trees):
        for key in ("gamma", "sigma", "tree", "order"):
            changed = alter(trees, (i, key), row[key] + ("()" if key == "tree" else 1))
            killed += reject(key, api["verify"], {**data, "trees.jsonl": changed})
    for row in data["methods.jsonl"]:
        name = row["name"]
        functions[name] = tuple(list(map(F, row[k])) for k in ("P", "Q"))
        faults = [
            (("name",), "other"), (("p",), row["p"] + 1),
            (("A", 0, 0), "-7"), (("b", 0), "0/1"), (("c", 0), "-3"),
            (("M", 0, 0), "2"), (("P", 0), "0"), (("Q", 0), "-1"),
            (("E", 0), "1"), (("limit",), "2"), (("phi",), {}),
        ]
        # Include one first-order equality and one failed next-order condition.
        failed = next(t["tree"] for t in trees if t["order"] == row["p"] + 1 and
                      row["phi"][t["tree"]] != str(F(1, t["gamma"])))
        faults += [(("phi", "()"), "0"), (("phi", failed), "7")]
        if name == "gauss2":
            faults += [(("A", 0, 1, 1), "1/6"), (("c", 1, 1), "-1/6")]
        if name == "forward_euler":
            faults += [(("A",), ["0"]), (("A",), "0"), (("b",), "1"), (("c",), "0")]
        if name == "dopri5":
            # Exchanging C A^2 c and A C A c changes both densities.
            faults += [(("phi", "(((()))())"), "1/40"), (("phi", "(((())()))"), "1/30")]
        for path, value in faults:
            killed += reject(path, api["method"], alter(row, path, value), name, trees)
    for i, row in enumerate(data["stiff.jsonl"]):
        for key, value in (("r", "-999/1001" if row["z"] == -1000 else "-499/501"),
                           ("bits", "00000000"), ("trajectory", row["trajectory"][:-1])):
            bad = alter(data["stiff.jsonl"], (i, key), value)
            killed += reject(key, api["check_stiff"], bad, functions)
    killed += reject("method count", api["verify"], {**data, "methods.jsonl": []})
    killed += reject("rotation", api["rotation"], [1, F(1, 3)], [1, F(-1, 2)])
    return killed


def rounding():
    cases = ((F(1) + F(1, 2**24), 0x3f800000), (F(1) + F(3, 2**24), 0x3f800002),
             (F(-1, 2**150), 0x80000000), (F(3, 2**150), 2),
             (F(2**128 - 2**103), 0x7f800000), (F(2**128 - 2**104), 0x7f7fffff))
    for x, bits in cases:
        if api["binary32"](x)[0] != bits:
            raise ValueError("binary32 rounding")


if __name__ == "__main__":
    rounding()
    records = api["load"](ROOT / "data")
    api["verify"](records)
    print(f"mutations rejected disk={disk()} semantic={semantic(records)} rounding_edges=6")
