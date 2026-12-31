"""Exercise mathematical source mutations, certificate tampering and crash controls."""

import argparse
import ast
import json
from pathlib import Path
from types import ModuleType


PRIMARY = "verify_ore_strong.py"
ORACLE = "independent_oracle.py"


# Each row alters one site in each checker. Most rows change the same mathematical
# operation in both implementations, but some change related yet different tests.
# A live verification run must reject every alteration with a mathematical exception.
SEMANTIC_MUTANTS = (
    ("drop anchor correction",
     ("normalize", "^ matrix[0][0]", "^ 0"),
     ("gauge", "(bit + row[0]) % 2", "bit")),
    ("drop column normalization",
     ("normalize", "^ matrix[0][j]", "^ 0"),
     ("gauge", "(bit + col[0]) % 2", "bit")),
    ("omit left switching",
     ("switch", "entry ^ left[i] ^ right[j]", "entry ^ right[j]"),
     ("test_switch", "bit + flips[i] + flips[p + j]", "bit + flips[p + j]")),
    ("omit right switching",
     ("switch", "entry ^ left[i] ^ right[j]", "entry ^ left[i]"),
     ("test_switch", "bit + flips[i] + flips[p + j]", "bit + flips[i]")),
    ("omit left relabelling",
     ("switch_check", "u ^ switches[u // 2]", "u"),
     ("test_switch", "(perm[u], perm[v])", "(u, perm[v])")),
    ("omit right relabelling",
     ("switch_check", "v ^ switches[v // 2]", "v"),
     ("test_switch", "(perm[u], perm[v])", "(perm[u], v)")),
    ("ignore the last row in rank",
     ("binary_rank", "range(pivot, len(work))", "range(pivot, len(work) - 1)"),
     ("rank_by_span", "for row in matrix:", "for row in matrix[:-1]:")),
    ("ignore the last column in rank",
     ("binary_rank", "range(len(work[0]))", "range(len(work[0]) - 1)"),
     ("rank_by_span", "enumerate(row)", "enumerate(row[:-1])")),
    ("rank off by one",
     ("binary_rank", "return pivot", "return pivot + 1"),
     ("rank_by_span", "len(span).bit_length() - 1", "len(span).bit_length()")),
    ("use union in binary addition",
     ("binary_rank", "[x ^ y for", "[x | y for"),
     ("rank_by_span", "{old ^ word for", "{old | word for")),
    ("drop one sheet",
     ("lift_complete", "(0, 1)", "(0,)"),
     ("complete_edges", "if (s + t) % 2 == matrix[i][j]:",
      "if s == 0 and (s + t) % 2 == matrix[i][j]:")),
    ("ignore edge signs",
     ("lift_complete", "(s ^ matrix[i][j])", "s"),
     ("complete_edges", "(s + t) % 2 == matrix[i][j]", "s == t")),
    ("reverse right fibres",
     ("lift_complete", "offset + 2 * j", "offset + 2 * (q - 1 - j)"),
     ("complete_edges", "2 * (i * q + j) + s, left, right",
      "2 * (i * q + q - 1 - j) + s, left, right")),
    ("accept shared endpoints",
     ("conflict", "u == v or graph[u][v] for u in first for v in second",
      "graph[u][v] for u in first for v in second if u not in second and v not in first"),
     ("line_square", "ball = neighbors | (1 << k)", "ball = 1 << k")),
    ("ignore bridge edges",
     ("conflict", "u == v or graph[u][v]", "u == v"),
     ("line_square", "ball |= line[j]", "ball |= 0")),
    ("introduce spurious conflicts",
     ("conflict", "u == v or graph[u][v]", "u == v or not graph[u][v]"),
     ("line_square", "ball = neighbors | (1 << k)", "ball = (1 << len(edges)) - 1")),
    ("accept a partial colouring",
     ("check_coloring", "len(colors) == len(edges)", "len(colors) <= len(edges)"),
     ("validate_colors", "len(colors) == len(square)", "len(colors) <= len(square)")),
    ("accept the upper endpoint of the palette",
     ("check_coloring", "c < budget", "c <= budget"),
     ("validate_colors", "color < budget", "color <= budget")),
    ("accept negative colours",
     ("check_coloring", "0 <= c < budget", "-1 <= c < budget"),
     ("validate_colors", "0 <= color < budget", "-1 <= color < budget")),
    ("accept truth values as colour integers",
     ("check_coloring", "type(c) is int", "isinstance(c, int)"),
     ("validate_colors", "type(color) is int", "isinstance(color, int)")),
    ("accept an unused palette entry",
     ("check_coloring", "len(groups) == budget", "len(groups) <= budget"),
     ("validate_colors", "len(occupied) == budget", "len(occupied) <= budget")),
    ("lose the selected matching edge in recursion",
     ("max_induced_matching", "1 + extend(possible)", "extend(possible)"),
     ("maximum_clique", "1 + clique(remainder & compatible[k])",
      "clique(remainder & compatible[k])")),
    ("admit incompatible diagonal entries",
     ("diagonal_sheets", "b[0][1] ^ b[1][2] ^ b[2][0] != 1",
      "b[0][1] ^ b[1][2] ^ b[2][0] != 0"),
     ("triangles", "later & compatible[b] &", "later &")),
    ("miss all diagonal triples",
     ("diagonal_sheets", "return (0, 1 ^ b[0][1], 1 ^ b[0][2])", "return None"),
     ("triangles", "return witnesses", "return {}")),
    ("choose an incompatible lift for one cell",
     ("diagonal_sheets", "return (0, 1 ^ b[0][1], 1 ^ b[0][2])",
      "return (0, b[0][1], 1 ^ b[0][2])"),
     ("triangles", "witnesses.setdefault(triple, (a, b, c))",
      "witnesses.setdefault(triple, (a ^ 1, b, c))")),
    ("fail to take both sheet choices",
     ("construct_coloring", "colors[k + (sheet ^ 1)]", "colors[k + sheet]"),
     ("palette", "second = {k ^ 1 for k in first}", "second = set(first)")),
    ("give a triple only one fresh colour",
     ("construct_coloring", "next_color += 2", "next_color += 1"),
     ("palette", "classes.extend((first, second))", "classes.append(first | second)")),
    ("break the residual edge pair",
     ("construct_coloring", "[next_color, next_color]", "[next_color, next_color + 1]"),
     ("palette", "classes.append({k, k + 1})", "classes.append({k})")),
    ("drop the first greedy candidate",
     ("greedy_packing", "for triple in triples:", "for triple in tuple(triples)[1:]:"),
     ("greedy_diagonals", "for triple in sorted(witnesses):", "for triple in sorted(witnesses)[1:]:")),
    ("choose greedily in the exact packing search",
     ("exact_packing", "return take if len(take) >= len(skip) else skip", "return take"),
     ("largest_packing", "return max(unions.values(), key=len)", "return greedy_diagonals(witnesses, q)")),
    ("omit the last normalized matrix",
     ("normalized_matrices", "in product((0, 1), repeat=(p - 1) * (q - 1)):",
      "in tuple(product((0, 1), repeat=(p - 1) * (q - 1)))[:-1]:"),
     ("enumerated_matrices", "range(1 << total)", "range((1 << total) - 1)")),
    ("repeat the first interior row in the enumeration",
     ("normalized_matrices", "word[i * (q - 1):(i + 1) * (q - 1)]", "word[:q - 1]"),
     ("enumerated_matrices", "(i - 1) * (q - 1) + j - 1", "j - 1")),
    ("invert the odd cycle edge signs",
     ("odd_cycle_check", "flips[u] ^ flips[v] for", "1 ^ flips[u] ^ flips[v] for"),
     ("odd_cycle_case", "(sheet + flips[u] + flips[v]) % 2", "(1 + sheet + flips[u] + flips[v]) % 2")),
    ("repeat a vertex in the odd cycle",
     ("odd_cycle_check", "2 * i + flips[i] for i in range(5)", "2 * (i % 4) + flips[i % 4] for i in range(5)"),
     ("odd_cycle_case", "cycle = (1, 2, 5, 6, 8)", "cycle = (1, 2, 5, 6, 6)")),
)


EXCEPTIONS = ("ValueError", "TypeError", "KeyError", "RuntimeError", "ZeroDivisionError", "OSError")

# Crash injection sites per checker: the colouring validator plus the rank, lift and
# diagonal code, so no single function carries all the controls.
PRIMARY_CRASH_SITES = (
    ("check_coloring", "    groups = {}"),
    ("binary_rank", "    work = [list(row) for row in matrix]"),
    ("lift_complete", "    offset = 2 * p"),
    ("diagonal_sheets", "    if len(triple) != 3"),
)
ORACLE_CRASH_SITES = (
    ("validate_colors", "    occupied = {}"),
    ("rank_by_span", "    span = {0}"),
    ("complete_edges", "    edges = []"),
    ("triangles", "    witnesses = {}"),
)


class AuditFailure(Exception):
    """An injection survived, crashed unexpectedly or used a stale source anchor."""


def load_module(path, source=None):
    module = ModuleType(path.stem)
    module.__file__ = str(path)
    contents = path.read_bytes() if source is None else source
    exec(compile(contents, str(path), "exec"), vars(module))
    return module


def replace_in_function(source, edit):
    name, original, replacement = edit
    matches = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)
               and node.name == name]
    if len(matches) != 1:
        raise AuditFailure(f"missing or ambiguous source function {name}")
    node = matches[0]
    lines = source.splitlines(keepends=True)
    start, stop = node.lineno - 1, node.end_lineno
    body = "".join(lines[start:stop])
    if body.count(original) != 1:
        raise AuditFailure(f"missing or ambiguous source fragment in {name}: {original}")
    return "".join(lines[:start]) + body.replace(original, replacement, 1) + "".join(lines[stop:])


def outcome(path, source):
    module = None
    try:
        module = load_module(path, source)
        # Calls the complete mathematical verifier without touching certificate code.
        module.verify()
    except Exception as error:
        if module is not None and type(error) is module.MathRejection:
            return "mathematical rejection", str(error)
        return "crash", type(error).__name__
    return "accepted", ""


def replace_item(container, key, value):
    container[key] = value


def certificate_mutants(contents, encode):
    yield "CRLF", contents.replace(b"\n", b"\r\n")
    edits = (
        ("change format version", lambda data: data.update(format=2)),
        ("drop a normalized matrix", lambda data: data["exhaustive"][-1]["records"].pop()),
        ("change rank", lambda data: data["exhaustive"][0]["records"][0].update(rank=1)),
        ("change matching maximum", lambda data: data["exhaustive"][0]["records"][0]
         .update(maximum_induced_matching=3)),
        ("replace a witness with repeated cells", lambda data: replace_item(
            data["structured"][0]["packing"][0], 1, [0, 0])),
        ("overlap two valid witnesses", lambda data: replace_item(
            data["structured"][1]["packing"], 1, data["structured"][1]["packing"][0])),
        ("assign a forbidden monochromatic pair", lambda data: replace_item(
            data["structured"][0]["colors"], 0, data["structured"][0]["colors"][2])),
        ("omit a colour", lambda data: data["structured"][0]["colors"].pop()),
        ("replace an integer with a truth value", lambda data: replace_item(
            data["exhaustive"][0]["records"][0]["colors"], 0, False)),
    )
    for name, edit in edits:
        document = json.loads(contents)
        edit(document)
        yield name, encode(document)


def expect_certificate_refusal(function, expected_exception, args, name):
    try:
        function(*args)
    except expected_exception as error:
        return str(error)
    raise AuditFailure(f"certificate tampering survived: {name}")


def audit(root, primary, oracle, contents, oracle_cases):
    paths = (root.joinpath(PRIMARY), root.joinpath(ORACLE))
    sources = tuple(path.read_bytes().decode("utf-8") for path in paths)
    semantic_results = {}
    for name, *edits in SEMANTIC_MUTANTS:
        paired = {}
        for path, source, edit in zip(paths, sources, edits):
            kind, reason = outcome(path, replace_in_function(source, edit))
            if kind != "mathematical rejection":
                raise AuditFailure(f"{name} in {path.name}: {kind} {reason}")
            paired[path.name] = reason
        semantic_results[name] = paired

    crash_controls = {}
    for exception in EXCEPTIONS:
        for path, source, sites in zip(paths, sources, (PRIMARY_CRASH_SITES, ORACLE_CRASH_SITES)):
            for name, anchor in sites:
                injection = f"    raise {exception}('crash control')\n{anchor}"
                kind, reason = outcome(path, replace_in_function(source, (name, anchor, injection)))
                if (kind, reason) != ("crash", exception):
                    raise AuditFailure(f"misclassified crash control in {path.name}:{name}: "
                                        f"{exception}: {kind} {reason}")
                crash_controls.setdefault(exception, []).append(f"{path.name}:{name}")

    # The primary refuses any byte difference from its own live construction, so its
    # refusals are guaranteed once an injection changes a byte. The oracle column is
    # the evidence that revalidates the mathematics of each tampered certificate.
    certificate_results = {}
    for name, tampered in certificate_mutants(contents, primary.encode):
        if tampered == contents:
            raise AuditFailure(f"certificate injection had no effect: {name}")
        certificate_results[name] = {
            PRIMARY: expect_certificate_refusal(primary.check_certificate, primary.CertificateRejection,
                                                (contents, tampered), name),
            ORACLE: expect_certificate_refusal(oracle.audit_certificate, oracle.CertificateRejection,
                                               (tampered, oracle_cases), name),
        }
    return {"semantic_mutants": len(semantic_results), "certificate_mutants": len(certificate_results),
            "crash_controls": len(crash_controls),
            "crash_injections": sum(map(len, crash_controls.values())),
            "certificate_refusal_basis": {
                PRIMARY: "byte inequality with the live construction",
                ORACLE: "independent mathematical revalidation of the tampered bytes"},
            "semantic_rejections": semantic_results, "certificate_refusals": certificate_results,
            "crash_exceptions": crash_controls}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    root = Path(__file__).parent
    primary, oracle = (load_module(root.joinpath(name)) for name in (PRIMARY, ORACLE))
    try:
        document, _ = primary.verify()
        cases, _ = oracle.verify()
        contents = (root.joinpath("CERTIFICATES.json")).read_bytes()
        primary.check_certificate(primary.encode(document), contents)
        oracle.audit_certificate(contents, cases)
        print(json.dumps(audit(root, primary, oracle, contents, cases), sort_keys=True))
    except (AuditFailure, primary.MathRejection, primary.CertificateRejection,
            oracle.MathRejection, oracle.CertificateRejection, OSError) as error:
        parser.exit(1, f"mutation audit rejected: {error}\n")


if __name__ == "__main__":
    main()
