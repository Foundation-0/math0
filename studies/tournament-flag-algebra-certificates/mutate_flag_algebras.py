"""Read-only mutation tests against the actual verifier in isolated mode."""

import json
import math
import runpy
from fractions import Fraction
from pathlib import Path

v = runpy.run_path(str(Path(__file__).with_name("verify_flag_algebras.py")))
Rejected = v["Rejected"]


def cases(doc):
    yield "extra", ("bogus",), 0, "object keys"
    yield "wrong_name", ("name",), "", "identity"
    yield "bool_version", ("version",), True, "integer required"
    yield "family", ("family",), "invalid", "family or order"
    yield "order", ("N",), doc["N"] + 1, "family or order"
    yield "bool_N", ("N",), True, "integer required"
    yield "D_zero", ("D",), 0, "matrix denominator"
    yield "D_neg", ("D",), -1, "matrix denominator"
    yield "D_bool", ("D",), True, "integer required"
    yield "U_bool", ("U", 0), True, "integer required"
    yield "U_zero", ("U", 1), 0, "fraction"
    yield "U_neg", ("U", 1), -1, "fraction"
    yield "U_scale", ("U",), [2 * x for x in doc["U"]], "fraction"
    u = Fraction(*doc["U"]) - Fraction(2, doc["D"] * math.factorial(doc["N"]))
    yield "U_tighter", ("U",), [u.numerator, u.denominator], "inequality"
    yield "missing_H", ("H",), doc["H"][:-1], "array size"
    yield "bad_H", ("H", 0, "n"), 0, "pattern size"
    yield "extra_H_field", ("H", 0, "junk"), 1, "object keys"
    yield "bool_vertex", ("H", 0, "edges", 0, 0), False, "integer required"
    yield "negative_vertex", ("H", 0, "edges", 0, 0), -1, "vertex range"
    yield "large_vertex", ("H", 0, "edges", 0, 0), doc["N"], "vertex range"
    e = doc["H"][0]["edges"]
    yield "duplicate_edge", ("H", 0, "edges"), e + [e[0]], "invalid edge"
    if doc["family"] == "tournament":
        yield "reorient", ("H", 0, "edges", 0), e[0][::-1], "target mismatch"
        yield "delete_arc", ("H", 0, "edges"), e[:-1], "incomplete tournament"
    else:
        yield "delete_edge", ("H", 0, "edges"), e[:-1], "target mismatch"
    yield "forbidden_count", ("F",), doc["F"] + [doc["H"][0]], "array size"
    if doc["F"]:
        yield "weaken_F", ("F", 0, "edges"), [], "forbidden mismatch"
    yield "models_omitted", ("models",), doc["models"][:-1], "array size"
    yield "repeated_model", ("models", 1), doc["models"][0], "model mismatch"
    yield "bool_model", ("models", 0, 0), False, "integer required"
    yield "bad_aut", ("models", 0, 1), 0, "model mismatch"
    yield "bad_slack", ("models", 0, 2), doc["models"][0][2] + 1, "slack mismatch"
    yield "missing_block", ("blocks",), doc["blocks"][:-1], "array size"
    yield "extra_block_key", ("blocks", 0, "spare"), 1, "object keys"
    yield "extra_type_key", ("blocks", 0, "type", "spare"), 1, "object keys"
    for i, block in enumerate(doc["blocks"]):
        base = ("blocks", i)
        q = block["Q"]
        yield "type_order", base + ("type", "n"), 0, "pattern size"
        yield "missing_row", base + ("Q",), q[:-1], "array size"
        yield "short_row", base + ("Q", 0), q[0][:-1], "array size"
        yield "bool_entry", base + ("Q", 0, 0), True, "integer required"
        yield "asymmetry", base + ("Q", 0, 1), q[0][1] + 1, "asymmetric matrix"
        yield "negative", base + ("Q", 0, 0), -1, "negative pivot"
        zero = [r[:] for r in q]
        zero[0][0] = 0
        zero[0][1] = zero[1][0] = 1
        yield "zero_pivot", base + ("Q",), zero, "zero pivot with live row"
        bad = [r[:] for r in q]
        bad[0][0] = bad[1][1] = 1
        bad[0][1] = bad[1][0] = 2
        yield "indefinite_minor", base + ("Q",), bad, "negative pivot"


def corruptions(raw):
    yield "duplicate", b'{"N":0,' + raw[1:], "duplicate key"
    yield "nested_duplicate", raw.replace(b'"Q":', b'"Q":0,"Q":', 1), "duplicate key"
    for text in (b"1.0", b"1e-2", b"NaN", b"Infinity", b"-Infinity"):
        yield "noninteger", b'{"junk":' + text + b"," + raw[1:], "noninteger number"
    doc = v["parse"](raw)
    for label, path, value, reason in cases(doc):
        parent = doc
        for index in path[:-1]:
            parent = parent[index]
        key = path[-1]
        added = isinstance(parent, dict) and key not in parent
        if not added:
            old = parent[key]
        parent[key] = value
        yield label, json.dumps(doc, separators=(",", ":")), reason
        if added:
            del parent[key]
        else:
            parent[key] = old


def main():
    v["audit"]()
    total = 0
    for name in v["NAMES"]:
        raw = v["read"](name)
        v["verify"](name, v["parse"](raw))
        count = 0
        for label, mutated, expected in corruptions(raw.strip()):
            try:
                v["verify"](name, v["parse"](mutated))
            except Rejected as err:
                if str(err) != expected:
                    raise RuntimeError((name, label, "wrong rejection", err)) from err
            else:
                raise RuntimeError((name, label, "survived"))
            count += 1
        total += count
        print(name, "killed", count, "survivors 0")
    print("PASS killed", total, "survivors 0 rate 100%")


if __name__ == "__main__":
    main()
