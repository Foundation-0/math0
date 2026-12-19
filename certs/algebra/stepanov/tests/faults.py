"""Each negative case starts from an accepted record or its wire representation."""

from copy import deepcopy

from stepanov import curves, kakeya, slice_rank
from stepanov.codec import encode
from stepanov.algebra import check


def wire(raw):
    for label, value in (
        ("empty", b""), ("truncated", raw[:-2]), ("trailing-object", raw + b"{}"),
        ("embedded-nul", raw + b"\0"), ("array-root", b"[" + raw + b"]"),
        ("duplicate", b'{"p":5,' + raw[1:]),
        ("duplicate-nested", raw.replace(b'"factor":1', b'"factor":1,"factor":1', 1)),
        ("extra", b'{"untrusted":0,' + raw[1:]),
        ("escaped-key", raw.replace(b'"p"', b'"\\u0070"', 1)),
        ("trailing-comma", raw[:-2] + b",}"),
        ("nonascii", raw.replace(b'"curve"', b'"cur\xffve"')),
        ("deep", b"["*25 + b"0" + b"]"*25),
        ("long-key", b'{"' + b'a'*65 + b'":1}'),
        ("huge", b" " * 2097152 + raw),
        ("node-budget", b"[0" + b",0"*249999 + b"]"),
    ):
        yield label, value
    for i, token in enumerate((b"true", b"null", b"-0", b"01", b"5.0", b"5e0",
                               b"NaN", b"Infinity", b"2147483648", b"1"*90, b'"5"', b"{}")):
        yield f"number-{i}", raw.replace(b'"p":5', b'"p":' + token, 1)


def altered(source, path, new_value):
    result = deepcopy(source)
    obj = result
    for k in path[:-1]:
        obj = obj[k]
    obj[path[-1]] = new_value
    return result


def curve_faults(records):
    r = records["jets-25-g2-m4"]
    t, other = r["twists"]
    terms = t["terms"]
    for index, (key, bad) in enumerate((
        ("kind", "fiction"), ("family", "as"), ("p", 4), ("p", 2),
        ("modulus", []), ("modulus", [1, 0]), ("modulus", [5, 0]),
        ("modulus", [0]*9), ("modulus", [1]*4),
        ("c", 1), ("f", [0, 0, 0, 0, 0, 1]), ("f", [1, 0, 0, 0, 1]),
        ("f", [0, 1, 0, 0, 0, 0]), ("f", [0, 25, 0, 0, 0, 1]),
        ("m", 0), ("m", 26), ("m", 65), ("m", 5), ("m", 3),
        ("base", 2), ("genus", 1), ("twists", [t]), ("twists", [other, t]),
        ("twists", [t, t]), ("additive2", [0, 0]),
    )):
        yield f"model-{key}-{index}", {**r, key: bad}
    yield "missing-m", {k: v for k, v in r.items() if k != "m"}
    for key in ("actual", "total", "pole", "order", "degree", "upper", "lower", "weil",
                "gap", "delta"):
        yield "wrong-" + key, altered(r, ("twists", 0, key), t[key]+1)
    for label, key, value in (
        ("scale", "factor", 2), ("shift", "shift", 1), ("zero", "terms", []),
        ("collision", "terms", [terms[0], *terms]),
        ("reversed-support", "terms", terms[::-1]), ("short", "terms", terms[1:]),
        ("zero-norm", "norm", [0]*len(t["norm"])), ("short-norm", "norm", t["norm"][:-1]),
        ("norm-head", "norm", [1, *t["norm"][1:]]),
        ("norm-tail", "norm", [*t["norm"][:-1], 0]),
        ("long-norm", "norm", t["norm"]+[0]),
    ):
        yield label, altered(r, ("twists", 0, key), value)
    for label, i, j, value in (
        ("negative", 0, 0, -1), ("low-weight", 0, 0, 13), ("low-y", 0, 1, 2),
        ("high-x", 0, 2, 4096), ("high-y", 0, 3, 2),
        ("zero-coeff", 0, 4, 0), ("field-range", 0, 4, 25),
        ("nonmonic", -1, 4, 3), ("coefficient", 1, 4, 4),
    ):
        yield label, altered(r, ("twists", 0, "terms", i, j), value)
    yield "short-tuple", altered(r, ("twists", 0, "terms", 0), [1, 0, 0, 0])
    yield "square-twist", altered(r, ("twists", 1, "factor"), 4)
    yield "false-twist-count", altered(r, ("twists", 1, "actual"), 7)
    yield "twist-extra", {**r, "twists": [t, {**other, "extra": 0}]}
    yield "wrong-tag", {**r, "kind": "slice"}

    a = records["additive-16"]
    for path, value in (
        (("p",), 7), (("f",), [1, 0, 1]), (("modulus",), [1, 0, 1, 0]),
        (("twists", 1, "shift"), 1), (("twists", 0, "factor"), 3),
        (("twists", 0, "shift"), 1), (("additive2", 0), 0), (("additive2", 1), 1),
    ):
        yield "as-" + str(path), altered(a, path, value)
    k = records["kloosterman-25-c1"]
    for i, v in enumerate(k["additive2"]):
        yield f"radical-{i}", altered(k, ("additive2", i), v+1)
    for path, value in (
        (("c",), 0), (("c",), 2), (("base",), 1), (("f",), [0, 1, 1]),
        (("twists", 0, "order"), 0), (("twists", 0, "order"), -5),
        (("twists", 4, "shift"), 0), (("twists", 2, "lower"), 1),
    ):
        yield "pole-" + str(path) + str(value), altered(k, path, value)

    # Recompute the entire norm after adding (X^q-X)^e. The term changes
    # precisely jet e first and cannot alter any of the three degree claims.
    for e in (1, 2):
        bad = deepcopy(a)
        tw = bad["twists"][0]
        C = curves.Curve(bad, 1, 0)
        data = {tuple(row[:4]): row[4] for row in tw["terms"]}
        for key in ((e, 0, 0, 0), (0, 0, e, 0)):
            data[key] = C.F.add[data.get(key, 0)][1]
        tw["terms"] = [[*key, data[key]] for key in sorted(data, key=C.weight) if data[key]]
        phi = C.auxiliary(tw["terms"])
        tw["order"], tw["norm"] = C.norm(phi)
        check(len(tw["norm"]) == tw["degree"]+1, "changed degree")
        check(curves.local_check(C, phi, e), "missing test points")
        yield f"coherent-jet-{e}", bad


def all_faults(records):
    for name, raw in wire(encode(records["jets-25-g2-m4"])):
        yield "wire", name, raw
    for name, obj in curve_faults(records):
        yield "curve", name, encode(obj)
    for p, n in ((3, 5), (5, 4), (7, 4)):
        for name, obj in kakeya.mutants(records[f"kakeya-{p}-{n}-m4"]):
            yield "kakeya", f"{p}-{name}", encode(obj)
    for key in ("slice-3-3", "slice-5-2"):
        for name, obj in slice_rank.mutants(records[key]):
            yield "slice", name, encode(obj)
