"""First-order source mutations, compiled as a selectable family.

Each (operator, index) selects one fault in a temporary copy of the
verifier. The controls run with all faults off. Production sources contain
no mutation switches. A crash or diagnostic never counts as a kill.
"""

import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from errorcodes import catalog
from errorcodes.common import require


def substitute(source, old, new):
    require(source.count(old) == 1, f"mutation site changed: {old!r}")
    return source.replace(old, new)


def python_family():
    # Recompile real verifier expressions in fresh module namespaces.
    def compile_module(name, edits, **bindings):
        path = ROOT / "errorcodes" / (name + ".py")
        source = path.read_text()
        for old, new in edits:
            source = substitute(source, old, new)
        namespace = {"__package__": "errorcodes", "fault": fault}
        exec(compile(source, str(path), "exec"), namespace)
        namespace.update(bindings)
        return namespace

    def fault(op, pos):
        return active == (op, pos)

    transform = compile_module("common", [
        ("a * krawtchouk(i, j, n, q)",
         "(-a if (j == 0 and fault(4, i)) or (j == n and fault(5, i)) else a)"
         " * krawtchouk(i, j, n, q)"),
    ])["macwilliams"]
    classical = compile_module("classical", [
        ("primal[i] == data[end + i]", "fault(1, i) or primal[i] == data[end + i]"),
        ("dual[i] == data[end + n + 1 + i]",
         "fault(2, i) or dual[i] == data[end + n + 1 + i]"),
        ("x * y for x, y in zip(u, v)",
         "x * y for t, (x, y) in enumerate(zip(u, v)) if not fault(3, t)"),
    ], macwilliams=transform)
    quantum = compile_module("quantum", [
        ("(_swap(p, n) & q).bit_count()",
         "(_swap(p, n) & q & site_mask(n)).bit_count()"),
    ], site_mask=lambda n: ~(1 << (n + active[1])) if active[0] == 6 else -1)
    bounds = compile_module("bounds", [
        ("for i, a in enumerate(dual)", "for i, a in enumerate(dual) if not fault(7, i)"),
    ])

    def run(op, pos, line):
        nonlocal active
        active = (op, pos)
        tag, v = catalog.parse(line)
        try:
            if tag == "C":
                classical["verify"](v)
            elif tag == "Q":
                quantum["verify"](v)
            else:
                bounds["verify"](v, catalog.EXTRA.get(tuple(v[:4]), "attained"))
        except ValueError:
            return False
        return True

    active = (0, 0)
    return run


def instrument(directory):
    directory.mkdir(parents=True, exist_ok=True)
    source = (ROOT / "csrc/error_codes_cert.c").read_text()
    header = (ROOT / "csrc/quantum.h").read_text()
    for old, new in [
        ("primal[i] != a[i] || dual[i] != b[i]",
         "(!fault(1, i) && primal[i] != a[i]) || (!fault(2, i) && dual[i] != b[i])"),
        ("product += a[i * n + t]", "if (!fault(3, t)) product += a[i * n + t]"),
        ("transformed[i] += a[j] * coeff[i]",
         "transformed[i] += a[j] * coeff[i] * "
         "((j == 0 && fault(4, i)) || (j == n && fault(5, i)) ? -1 : 1)"),
        ("value += col[i] * a[i]", "if (!fault(7, i)) value += col[i] * a[i]"),
        ("int main(int argc", "int original_main(int argc"),
    ]:
        source = substitute(source, old, new)
    header = substitute(header, "p & eq->row[i]",
                        "p & eq->row[i] & (op == 6 ? ~(UINT64_C(1) << pos) : UINT64_MAX)")
    prefix = """
static int op, pos;
static int fault(int id, int index) { return op == id && pos == index; }
"""
    harness = """
int main(void) {
    Record r;
    while (scanf("%d %d ", &op, &pos) == 2) {
        if (op < 0 || op > 7 || pos < 0 || pos > 24 || read_record(stdin, &r) != 1)
            return 2;
        puts(check(&r, -1) ? "OK" : "REJECT");
    }
    return !feof(stdin) || ferror(stdin);
}
"""
    (directory / "quantum.h").write_text(header)
    (directory / "family.c").write_text(prefix + source + harness)


def probes():
    lines = (ROOT / "certs/catalog.txt").read_bytes().splitlines(keepends=True)
    c24 = next(row for row in lines if row.startswith(b"C 2 24 "))
    q23 = next(row for row in lines if row.startswith(b"Q 23 "))
    # Omit one scalar evidence comparison. Only its corresponding false
    # coefficient changes. Both complete spectra are still recomputed.
    for op in (1, 2):
        for i in range(25):
            tag, v = catalog.parse(c24)
            v[-25 * (3 - op) + i] += 1
            yield op, i, catalog.encode(tag, v), False
    # Drop each Gram coordinate, then negate the identity or antipodal
    # input term separately in each output coefficient of the transform.
    for op, length in ((3, 24), (4, 25), (5, 25), (6, 23)):
        for i in range(length):
            yield op, i, q23 if op == 6 else c24, True
    # Drop a nonzero coefficient of the dual polynomial. Select the first
    # witness exercising each degree, independently of the resulting verdict.
    seen = set()
    for line in lines:
        if line.startswith(b"L "):
            _, v = catalog.parse(line)
            for i, coefficient in enumerate(v[15 + v[1]:]):
                if coefficient and i not in seen:
                    seen.add(i)
                    yield 7, i, line, True


def test(executables):
    require(len(executables) == 2, "need both compiled mutation families")
    mutants = list(probes())
    keys = {(op, i) for op, i, _, _ in mutants}
    require(len(keys) == len(mutants) >= 120, "incomplete or duplicate source mutations")
    controls = list(dict.fromkeys((0, 0, line, valid) for _, _, line, valid in mutants))
    trials = controls + [(op, i, line, not valid) for op, i, line, valid in mutants]
    run = python_family()
    for op, i, line, verdict in trials:
        require(run(op, i, line) == verdict, f"Python control or mutant failed {(op, i)}")
    payload = b"".join(f"{op} {i} ".encode() + line for op, i, line, _ in trials)
    for exe in executables:
        p = subprocess.run([exe], input=payload, capture_output=True)
        require(p.returncode == 0 and not p.stderr, f"{exe} failed: {p.stderr!r}")
        answers = p.stdout.splitlines(keepends=True)
        require(len(answers) == len(trials), "mutant verdict count")
        for got, (op, i, _, verdict) in zip(answers, trials):
            want = b"OK\n" if verdict else b"REJECT\n"
            require(got == want, f"{exe} control or mutant failed {(op, i)}")
    counts = Counter(op for op, _ in keys)
    print(f"Source mutants killed in each verifier {len(keys)}/{len(keys)}, "
          f"controls={len(controls)}, by operator={[counts[i] for i in sorted(counts)]}")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--instrument":
        instrument(Path(sys.argv[2]))
    else:
        test(sys.argv[1:])
