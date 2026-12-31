"""Adversarial input tests. Only an explicit verifier rejection kills a mutant."""
from pathlib import Path
import json
import runpy

ROOT = Path(__file__).resolve().parent
V = runpy.run_path(str(ROOT / "verify_quantum_codes.py"))


def encode(doc):
    return json.dumps(doc, separators=(",", ":"), sort_keys=True).encode()


def change(doc, path, value):
    node = doc
    for key in path[:-1]:
        node = node[key]
    key = path[-1]
    old = node[key]
    node[key] = value
    data = encode(doc)
    node[key] = old
    return data


def variants(raw):
    doc = json.loads(raw)
    for key in doc:
        yield "missing", encode({k: v for k, v in doc.items() if k != key})
    for path, obj in [((), doc), (("dual",), doc["dual"]), (("theorem",), doc["theorem"]),
                      (("blocks", 0), doc["blocks"][0])]:
        altered = obj | {"unrecognized": 0}
        yield "extra", change(doc, path, altered) if path else encode(altered)
        key = sorted(obj)[0]
        # Identical repeated values would pass even theorem binding without the hook.
        prefix = encode({key: obj[key]})[1:-1]
        yield "duplicate", raw.replace(encode(obj), b"{"+prefix+b","+encode(obj)[1:], 1)
    yield "schema", change(doc, ("schema",), "QEC-v2")
    yield "method", change(doc, ("method",), "other")
    yield "scope", change(doc, ("theorem", "scope"), "stabilizer")
    for key in ("n", "K", "d", "q"):
        old = doc["theorem"][key]
        for value in (old+1, True, str(old)):
            yield "header", change(doc, ("theorem", key), value)
    yield "tighten", change(doc, ("U",), [doc["U"][0]-1, 1])
    yield "gap", change(doc, ("gap",), [0, 1])
    for key in ("gap", "U"):
        for v in ([1, -1], [1, 0], [True, 1], [1, True], [2, 2], [1], [1, 1, 1]):
            yield "rational", change(doc, (key,), v)
    for token in (b"1.0", b"1e0", b"NaN", b"Infinity", b"-Infinity"):
        yield "number", raw.replace(b'"U":[', b'"U":['+token+b",", 1)
    for key, (a, b) in doc["dual"].items():
        yield "sign", change(doc, ("dual", key), [-max(a, 1), b])
        yield "dual-bool", change(doc, ("dual", key, 1), True)
        yield "dual-den", change(doc, ("dual", key, 1), 0)
    blocks = doc["blocks"]
    yield "missing-block", change(doc, ("blocks",), blocks[:-1])
    yield "extra-block", change(doc, ("blocks",), blocks+blocks[:1])
    for i, obj in enumerate(blocks):
        for index in (bool(i), i+1):
            yield "index", change(doc, ("blocks", i, "index"), index)
        mat = obj["gram"]
        size = len(mat)
        path = ("blocks", i, "gram")
        yield "shape", change(doc, path, mat[:-1])
        yield "gram-bool", change(doc, path+(0, 0, 1), True)
        yield "gram-den", change(doc, path+(0, 0, 1), -1)
        yield "asymmetry", change(doc, path+(0, 1), [mat[0][1][0]+mat[0][1][1], mat[0][1][1]])
        for label, aa, ab, bb in (("negative", -1, 0, 1), ("zero-pivot", 0, 1, 1),
                                  ("indefinite", 1, 2, 1), ("forged-psd", 2, 0, 3)):
            test = [[[int(x == y), 1] for y in range(size)] for x in range(size)]
            test[0][0], test[0][1], test[1][0], test[1][1] = [aa, 1], [ab, 1], [ab, 1], [bb, 1]
            yield label, change(doc, path, test)


def main():
    V["audit"]()
    V["algebra"]()
    actual = {f.name for f in (ROOT / "certificates").glob("*.json")}
    if actual != {name+".json" for name in V["TARGETS"]}:
        raise RuntimeError("portfolio membership")
    counts = {}
    for name in V["TARGETS"]:
        raw = V["read"](name)
        V["verify"](name, raw)
        if encode(json.loads(raw))+b"\n" != raw:
            raise RuntimeError("unexpected generator encoding")
        local = 0
        for label, mutant in variants(raw):
            if raw.strip() == mutant.strip():
                raise RuntimeError((name, label, "no change"))
            try:
                V["verify"](name, mutant)
            except V["Invalid"]:
                counts[label] = counts.get(label, 0)+1
                local += 1
            else:
                raise RuntimeError((name, label, "survivor"))
        print(name, "killed", local, "survivors 0")
    print("By category", json.dumps(counts, sort_keys=True))
    print("TOTAL", sum(counts.values()), "killed", sum(counts.values()), "survivors 0 rate 100%")


if __name__ == "__main__":
    main()
