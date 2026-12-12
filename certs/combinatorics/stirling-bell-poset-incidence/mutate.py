"""Try invalid evidence directly against the mathematical checks."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cancellation
import certificates
import lattices
import stirling
from verify import check


def rejected(validate, data, label):
    try:
        validate(data)
    except ValueError:
        return 1
    raise RuntimeError(f"surviving mutation {label}")


def change(validate, data, path, new):
    parent = data
    for key in path[:-1]:
        parent = parent[key]
    key = path[-1]
    original = parent[key]
    parent[key] = new
    try:
        return rejected(validate, data, path)
    finally:
        parent[key] = original


def generator_faults(tables):
    """Run changed generators in temporary modules against the original verifier."""
    faults = (
        (stirling, "a[k - 1] - (n - 1)", "a[k - 1] + (n - 1)"),
        (stirling, "k * b[k]", "(k + 1) * b[k]"),
        (stirling, "map(abs, row)", "map(int, row)"),
        (stirling, "map(sum, S)", "map(sum, c)"),
        (stirling, "row[k] ** 2 -", "row[k] ** 2 +"),
        (stirling, "residues(m, 1)", "residues(m, 0)"),
        (lattices, "int(a & b == a)", "int(a & b == b)"),
        (lattices, "mu[i][j] -= mu[k][j]", "mu[i][j] += mu[k][j]"),
        (cancellation, "and quotient % 2", "and not quotient % 2"),
        (cancellation, "_round(x * y)", "_round(a * b)"),
    )
    killed = 0
    with TemporaryDirectory() as folder:
        for i, (module, before, after) in enumerate(faults):
            source = Path(module.__file__).read_text(encoding="utf-8")
            if source.count(before) != 1:
                raise RuntimeError(f"ambiguous mutation site {before!r}")
            path = Path(folder) / f"mutant_{i}.py"
            path.write_text(source.replace(before, after), encoding="utf-8")
            spec = spec_from_file_location(path.stem, path)
            mutant = module_from_spec(spec)
            spec.loader.exec_module(mutant)
            args = (tables,) if module is cancellation else ()
            bad = mutant.generate(*args)
            killed += rejected(lambda data: module.verify(data, *args), bad, before)
    return killed


def main():
    tables, orders, cases = certificates.read()
    check(tables, orders, cases)
    faults = [
        (("s", 0, 0), True), (("s", 20, 1), -tables["s"][20][1]),
        (("S", 25, 12), 0), (("S", 18), []), (("c", 25, 1), 1),
        (("bell", 0), 0), (("bell", 25), tables["bell"][25] + 1),
        (("margins", 0, 2), 0), (("margins", -1, 3), 1),
        (("margins", 100, 1), 0), (("valleys", 0, 2, 0), 1),
        (("valleys", -1, 2, 2), -1), (("valleys", 2, 0), "c"),
        (("touchard", 0, 1), 1), (("touchard", -1, 0), 12),
        (("touchard",), tables["touchard"][:-1]),
    ]
    for i in range(len(stirling.PRIMES)):
        faults.append((("touchard", 13 * i + 12, 3), -1))
    for i in range(len(stirling.COMPOSITES)):
        faults.append((("composite", i, 2), tables["composite"][i][3]))
    counts = [sum(change(stirling.verify, tables, path, value) for path, value in faults)]

    killed = 0
    for i, order in enumerate(orders):
        faults = [(("n",), 0), (("elements",), order["elements"][:-1]),
                  (("zeta", 0, -1), 0), (("mu", 0, -1), 0),
                  (("mu", 0, 0), True), (("zeta", -1), [])]
        if len(order["elements"]) > 1:
            faults.extend([(("elements", 1), order["elements"][0]),
                           (("mu", -1, 0), 1)])
        for path, value in faults:
            killed += change(lattices.verify, orders, (i, *path), value)
    counts.append(killed)

    def verify_trace(data):
        cancellation.verify(data, tables)

    killed = 0
    for i, case in enumerate(cases):
        for field in ("n", "k", "residual", "largest"):
            killed += change(verify_trace, cases, (i, field), case[field] + 1)
        for j in range(6):
            killed += change(verify_trace, cases, (i, "steps", 0, j), case["steps"][0][j] + 1)
        killed += change(verify_trace, cases, (i, "steps"), case["steps"][:-1])
    counts.append(killed)
    counts.append(sum(rejected(certificates.decode, raw, raw) for raw in
                      (b'{"x":0,"x":1}', b'1.0', b'1e0', b'NaN', b'Infinity', b'-Infinity')))
    check(tables, orders, cases)
    counts.append(generator_faults(tables))
    total = sum(counts)
    print(f"Python mutations killed: {total}/{total} (tables, lattices, traces, format, generators: {counts})")


if __name__ == "__main__":
    main()
