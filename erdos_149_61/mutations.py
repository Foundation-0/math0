"""Run single source substitutions in memory against the checked outputs."""

# Each change is made separately. Compilation errors and unexpected exceptions
# are test failures. A kill requires changed mathematics or an explicit rejection.
GROUPS = {
    ("edges", "compute"): [
        ("if n == 3:", "if n == 4:"),
        ("cells = n * (n - 2)", "cells = n * (n - 1)"),
        ("cells // 2", "(cells + 1) // 2"),
        ("(large - 2) // 2", "(large - 1) // 2"),
        ("size - 1, minimum", "size, minimum"),
        ("2 if x < y", "2 if x <= y"),
        ("v + e - min(left)", "v + e + min(left)"),
        ("min(x * e, y * c)", "max(x * e, y * c)"),
        ("a[j] * b[i]", "a[i] * b[j]"),
        ("base - sum(savings)", "base - sum(doubled)"),
        ("k >= 105", "k >= 107"),
    ],
    ("edges", "balanced"): [
        ("max(r * s, e * (r + s))", "min(r * s, e * (r + s))"),
        ("(left + right).count(3)", "(left + right).count(5)"),
    ],
    ("edges", "two_links"): [
        ("e * (x + w) + y * z", "e * x + w + y * z"),
        ("left[1] + c", "left[1] + b"),
        ("intersection &= col", "intersection |= col"),
    ],
    ("quotients", "compute"): [
        ("for b in (5, 7):", "for b in (5,):"),
        ("range(9 - b)", "range(8 - b)"),
        ("len(stable)) < n", "len(stable)) <= n"),
        ("min(point) > 0", "min(point) > 1"),
        ("Fraction(1, 6): 125", "Fraction(1, 6): 124"),
        ("Fraction(1, 12): 56", "Fraction(1, 12): 55"),
    ],
    ("paley", "check_graph"): [
        ("length == 6", "length == 5"),
        ("path[1:-1]", "path[2:-1]"),
    ],
    ("paley", "face"): [
        ("common.bit_count() < size - 3", "common.bit_count() < size - 2"),
        ("common | code", "common"),
    ],
    ("paley", "powers"): [
        ("len(s) >= 9", "len(s) >= 10"),
        ("if adjacent(i, j):", "if not adjacent(i, j):"),
        ("(1,) * size, 3", "(1,) * size, 4"),
        ("** 7 >= t**9", "** 7 >= t**8"),
    ],
}


def test(root, colours, quotients, paths, face, sums):
    results = {
        "edges": colours,
        "quotients": {"compute": quotients},
        "paley": {"check_graph": paths, "face": face, "powers": sums},
    }
    killed = 0
    for (module, function), changes in GROUPS.items():
        source = root.joinpath(module + ".py").read_text(encoding="utf-8")
        reference = results[module][function]
        args = (face,) if function == "powers" else ()
        for old, new in changes:
            if source.count(old) != 1:
                raise RuntimeError(f"mutation site changed in {module}: {old}")
            namespace = {"__name__": "variant"}
            exec(compile(source.replace(old, new), module + ".py", "exec"), namespace)  # noqa: S102 - only the fixed local source variants above
            try:
                changed = namespace[function](*args) != reference
            except (ValueError, ArithmeticError):
                changed = True
            if not changed:
                raise RuntimeError(f"surviving mutation in {module}: {old} -> {new}")
            killed += 1
    return killed
