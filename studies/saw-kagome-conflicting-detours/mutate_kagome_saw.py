"""Arithmetic audit and semantic negative controls for verify_kagome_saw.py.

Does not modify any file. Every fault is injected in memory or into a
source string that is re-executed; a test passes only when the verifier
rejects with the expected message. Zero survivors are tolerated.
"""
import ast
import json
import math


DIR = __file__.rsplit("/", 1)[0] + "/" if "/" in __file__ else ""
FILE = DIR + "verify_kagome_saw.py"


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def audit(source, verifier):
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, (ast.Div, ast.Assert)):
            raise ValueError("forbidden operator")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise ValueError("inexact constant")
        if isinstance(node, (ast.Name, ast.Attribute)):
            identifier = node.id if isinstance(node, ast.Name) else node.attr
            if identifier in ("float", "complex", "truediv", "__truediv__", "pow"):
                raise ValueError("inexact builtin")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            e = node.right
            literal = isinstance(e, ast.Constant) and type(e.value) is int and e.value >= 0
            if not literal and ast.unparse(e) not in ("r", "r - 1", "2 * r", "r * c", "2 * r * c"):
                raise ValueError("unchecked exponent")
        if verifier and isinstance(node, (ast.ImportFrom, ast.Import)):
            names = [node.module] if isinstance(node, ast.ImportFrom) else [a.name for a in node.names]
            if any(n not in ("fractions", "json", "hashlib", "sys", "math") for n in names):
                raise ValueError("unexpected import")


SOURCE = read(FILE)


def load(source):
    env = {"__file__": FILE, "__name__": "checker"}
    exec(compile(source, FILE, "exec"), env)
    return env


def changed(old, new, occurrences=1):
    if SOURCE.count(old) != occurrences or old == new:
        raise RuntimeError("mutation anchor mismatch " + old)
    return load(SOURCE.replace(old, new))


tried = set()
killed = {}
survivors = []


def reject(category, label, expected, func, *args):
    key = category + " " + label
    if key in tried:
        raise RuntimeError("duplicate test " + key)
    tried.add(key)
    try:
        func(*args)
    except ValueError as exc:
        if str(exc) not in expected.split("|"):
            raise RuntimeError("unexpected rejection for " + key + ": " + str(exc)) from exc
        killed[category] = killed.get(category, 0) + 1
    else:
        survivors.append(key)


def arithmetic():
    audit(SOURCE, True)
    audit(read(__file__), False)
    for snippet, reason in (("x = 2 / 3", "forbidden operator"),
                            ("x /= 2", "forbidden operator"),
                            ("assert ok", "forbidden operator"),
                            ("x = 0.0", "inexact constant"),
                            ("x = 2j", "inexact constant"),
                            ("float(2)", "inexact builtin"),
                            ("x = 2 ** -1", "unchecked exponent"),
                            ("x = 2 ** y", "unchecked exponent"),
                            ("import numpy", "unexpected import")):
        reject("AST", snippet, reason, audit, snippet, True)


def parameters(check, data):
    h, t = data["honeycomb"], data["kagome"]
    for name in data:
        for field, value, why in (("p", 0, "positive integers"),
                                  ("q", 0, "positive integers"),
                                  ("states", -1, "positive integers"),
                                  ("edges", True, "positive integers"),
                                  ("k", 33, "packing radius"),
                                  ("k", 1, "packing radius")):
            bad = dict(data)
            bad[name] = dict(data[name], **{field: value})
            reject("parameters", name + " " + field + "=" + str(value), why,
                   check["validate"], bad)
    bad = dict(data)
    bad["honeycomb"] = dict(h)
    del bad["honeycomb"]["above"]
    reject("parameters", "missing field", "parameter list", check["validate"], bad)
    bad = dict(data)
    bad["honeycomb"] = dict(h, extra=1)
    reject("parameters", "extra field", "parameter list", check["validate"], bad)
    bad = dict(data)
    bad["square"] = dict(h)
    reject("parameters", "extra lattice", "lattice list", check["validate"], bad)
    for key in ("1.0", "1e3", "NaN", "Infinity", "-Infinity"):
        reject("JSON", key, "noninteger input",
               lambda s: json.loads(s, parse_float=check["bad_number"],
                                    parse_constant=check["bad_number"]), key)
    reject("JSON", "duplicate", "duplicate key", check["unique"], [("p", 1), ("p", 2)])
    reject("JSON", "bool", "positive integers", check["validate"],
           dict(data, honeycomb=dict(h, p=True)))
    reject("JSON", "string", "positive integers", check["validate"],
           dict(data, honeycomb=dict(h, p="1")))
    for pair in ((1, 2), (1, 1), (h["below"], h["den"]), (0, 1)):
        reject("radical", "upper " + str(pair), "honeycomb upper", check["above_h"], *pair)
    for pair in ((2, 1), (h["above"], h["den"]), (1, 2)):
        reject("radical", "lower " + str(pair), "honeycomb lower", check["below_h"], *pair)
    for field, value, why in (("b", 1, "contact penalty"),
                              ("B", 2*t["B"], "contact penalty"),
                              ("P", 2*t["P"], "moment convergence"),
                              ("Q", 1, "moment convergence"),
                              ("r", 1, "moment parameters"),
                              ("r", 129, "moment parameters"),
                              ("b", t["B"], "moment parameters"),
                              ("states", 1, "shared spine")):
        bad = dict(data, kagome=dict(t, **{field: value}))
        reject("spine", field + "=" + str(value), why, check["validate"], bad)
    bad = dict(data, honeycomb=dict(h, edges=h["edges"]+1))
    reject("spine", "honeycomb edges", "shared spine", check["validate"], bad)
    bad = dict(data, honeycomb=dict(h, k=h["k"]-1))
    reject("spine", "honeycomb k", "shared spine", check["validate"], bad)
    for label, old, new, why in (
            ("upper flip", "u*u > 2*q**4, \"honeycomb upper\"",
             "u*u < 2*q**4, \"honeycomb upper\"", "honeycomb upper"),
            ("lower flip", "u*u < 2*q**4, \"honeycomb lower\"",
             "u*u > 2*q**4, \"honeycomb lower\"", "honeycomb lower"),
            ("moment flip", "require(left < right, \"moment convergence\")",
             "require(left >= right, \"moment convergence\")", "moment convergence"),
            ("contact radical", "t[\"B\"] * (p*(p+2*q))**r <= t[\"b\"]",
             "t[\"B\"] * (p*(p+3*q))**r <= t[\"b\"]", "contact penalty"),
            ("g(h) comparison flip",
             "require(p*p*h[\"den\"] < h[\"below\"]*q*(p+q), \"g(h) comparison\")",
             "require(p*p*h[\"den\"] >= h[\"below\"]*q*(p+q), \"g(h) comparison\")",
             "g(h) comparison"),
            ("g(h) gap bracket", "a, b = 25674465, 10**7", "a, b = 25654116, 10**7", "g(h) gap"),
            ("g(h) upper bracket", "a, b = 25674465, 10**7", "a, b = 25674466, 10**7", "g(h) bracket")):
        reject("source", label, why, changed(old, new)["validate"], data)


def weight_faults(name, vec, run, *args):
    for i, replacement in ((0, 0), (1, -1), (4, 0), (8, -7)):
        prev = vec[i]
        vec[i] = replacement
        reject("sign", name + str(i), "nonpositive row weight", run, *args)
        vec[i] = prev
    for i in (0, 1, 2, 4, 7, 12, 21, 34):
        prev = vec[i]
        if prev < 2:
            raise RuntimeError("need a positive perturbation")
        vec[i] = prev//2
        reject("one-entry", name + str(i), "Collatz-Wielandt", run, *args)
        vec[i] = prev
    old = vec[1]
    vec[1] = old*2
    reject("one-entry", name + " increase", "Collatz-Wielandt", run, *args)
    vec[1] = old


def controls(check, data):
    h, t = data["honeycomb"], data["kagome"]
    v = check["vector"]("honeycomb", h)
    w = check["vector"]("kagome", t)
    run = check["honey"]

    # Vector length faults.
    reject("vector", "honeycomb states+1", "weight count", check["vector"],
           "honeycomb", dict(h, states=h["states"]+1))
    reject("vector", "honeycomb states-1", "weight count", check["vector"],
           "honeycomb", dict(h, states=h["states"]-1))
    reject("vector", "kagome states+1", "weight count", check["vector"],
           "kagome", dict(t, states=t["states"]+1))

    # Weight and row faults on both vectors.
    weight_faults("honeycomb", v, lambda: run(h, t, v, w))
    weight_faults("kagome", w, lambda: run(h, t, v, w))

    # Threshold tightening, including 10^-20 below the exact optimum (F7).
    reject("tighten", "honeycomb p=q", "Collatz-Wielandt", run, dict(h, p=h["q"]), t, v, w)
    reject("tighten", "weighted P=Q", "Collatz-Wielandt", run, h, dict(t, P=t["Q"]), v, w)

    # Positive control: the unmutated verifier must accept, and it yields the
    # exact optimum row ratios used by the F7 tests below.
    res = run(h, t, v, w)
    bn, bd, bi = res[4]
    cn, cd, ci = res[5]
    scale = 10**20
    reject("tighten", "honeycomb optimum-1e-20", "Collatz-Wielandt", run,
           dict(h, p=bn*scale - bd, q=bd*scale), t, v, w)
    reject("tighten", "weighted optimum-1e-20", "Collatz-Wielandt", run,
           h, dict(t, P=cn*scale - cd, Q=cd*scale), v, w)

    # Graph shape faults.
    reject("graph", "extended vector", "graph size", run, h, t, v + [12345], w)
    reject("graph", "edges+1", "spine size", run, dict(h, edges=h["edges"]+1), t, v, w)
    reject("graph", "truncated vector", "unlisted state", run, h, t, v[:-1], w)

    # Capacity guard, exercised directly with a crafted over-long child.
    steps, tables = check["geometry"]()
    reject("capacity", "crafted long child", "memory capacity", check["spine_child"],
           bytes(30), [0]*31, 1, b"\x00", 28, {1: 0}, tables)

    # Source mutations: contact weights and counting faults (F4, F5).
    mutant = changed("factor = (B, b, (b*b+B-1)//B)", "factor = (B, 0, (b*b+B-1)//B)")
    reject("source", "zero contact factor c=1", "contact weight definition",
           mutant["honey"], h, t, v, w)
    mutant = changed("factor = (B, b, (b*b+B-1)//B)", "factor = (B, b, 0)")
    reject("source", "zero contact factor c=2", "contact weight definition",
           mutant["honey"], h, t, v, w)
    mutant = changed("contacts = (others[0] in pos) + (others[1] in pos)", "contacts = 0")
    reject("source", "erase contact", "Collatz-Wielandt", mutant["honey"], h, t, v, w)
    mutant = changed("contacts = (others[0] in pos) + (others[1] in pos)",
                     "contacts = min(1, (others[0] in pos) + (others[1] in pos))")
    reject("source", "cap contacts at 1", "path sum known answer|row sum regression",
           mutant["honey"], h, t, v, w)
    mutant = changed("total += v[j]", "total += 0")
    reject("source", "under-count row total", "row sum regression", mutant["honey"], h, t, v, w)
    mutant = changed("tilted += factor[contacts]*w[j]", "tilted += 0")
    reject("source", "under-count tilted total", "row sum regression", mutant["honey"], h, t, v, w)
    mutant = changed("row.append((j, contacts))", "row.append((j, 0))")
    reject("source", "under-counted path sums", "path sum known answer", mutant["honey"], h, t, v, w)
    mutant = changed("nxt[j] += c*factor[contacts]", "nxt[j] += c")
    reject("source", "unweighted path sums", "path sum known answer", mutant["honey"], h, t, v, w)

    # Source mutations: graph reconstruction and short-count faults (F5).
    mutant = changed("if d in pos:", "if False and d in pos:")
    reject("source", "allow revisits", "Collatz-Wielandt|unlisted state|graph size",
           mutant["honey"], h, t, v, w)
    mutant = changed("tilted += factor[contacts]*w[j]", "tilted += 2*factor[contacts]*w[j]")
    reject("source", "edge duplication", "Collatz-Wielandt", mutant["honey"], h, t, v, w)
    mutant = changed("steps = HEX", "steps = HEX[:-1]")
    reject("source", "missing direction", "degree", mutant["geometry"])
    mutant = changed("for s in (1, -1)]", "for s in (1,)]")
    reject("source", "missing symmetry", "group order", mutant["geometry"])
    mutant = changed("return min(word.translate(maps[0]), word.translate(maps[1]))",
                     "return max(word.translate(maps[0]), word.translate(maps[1]))")
    reject("source", "max-map canonical", "Collatz-Wielandt|unlisted state|graph size",
           mutant["honey"], h, t, v, w)
    mutant = changed("while m+1+dist[d-pos[m]] > k:", "while m+2+dist[d-pos[m]] > k:")
    reject("source", "retention off by one", "Collatz-Wielandt|unlisted state|graph size",
           mutant["honey"], h, t, v, w)
    mutant = changed("for a in edge:", "for a in edge[:1]:")
    reject("source", "half Kagome", "short SAW counts", mutant["honey"], h, t, v, w)
    mutant = changed("if y not in seen:", "if y in seen:")
    reject("source", "reversed avoidance", "short SAW counts", mutant["honey"], h, t, v, w)
    mutant = changed("if third != out and third not in edges:", "if third != out:")
    reject("source", "reused detour", "Kagome lift", mutant["honey"], h, t, v, w)


def main():
    arithmetic()
    check = load(SOURCE)
    data = check["spec"]()
    parameters(check, data)
    controls(check, data)
    print("AST audit passed")
    for name in sorted(killed):
        print(name, killed[name])
    print("attempts", len(tried), "killed", sum(killed.values()), "survivors", len(survivors))
    if survivors or len(tried) < 60 or sum(killed.values()) != len(tried):
        raise RuntimeError(str(survivors))
    print("PASS")


if __name__ == "__main__":
    main()
