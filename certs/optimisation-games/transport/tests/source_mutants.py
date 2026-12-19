"""Matched source mutations for pointwise transport constraints.

One selector suppresses one constraint in the verifier loop. The generated
sources and their selectors exist only in a temporary test directory. Each
witness distinguishes its own omission from all the others by construction.
"""

import os
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from transport_certs.verify import Invalid, verify


_ROOT = Path(__file__).resolve().parents[1]
# Family, matrix order, rejection reason in each verifier.
_FAMILIES = (
    ("mass", 9, "negative mass", "negative mass"),
    ("dual", 9, "dual infeasible", "dual infeasible"),
    ("line1", 4, "incorrect line cost", "line cost"),
    ("line2", 4, "incorrect line cost", "line cost"),
)
_C_SELECTOR = """
static bool omitted(const char *family, int i, int j)
{
    char name[64];
    snprintf(name, sizeof name, "%s-%d-%d", family, i, j);
    const char *selected = getenv("OMIT_CONSTRAINT");
    return selected != NULL && strcmp(selected, name) == 0;
}

"""


def _replace_once(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"expected a unique mutation site for {old!r}")
    return source.replace(old, new)


def _instrument(directory):
    py = (_ROOT / "transport_certs" / "verify.py").read_text(encoding="utf-8")
    c = (_ROOT / "csrc" / "transport_cert.c").read_text(encoding="utf-8")
    marker = "static const char *path;"
    c = _replace_once(c, marker, _C_SELECTOR + marker)
    for family, predicate in (
        ('"mass"', 'mass >= 0, "negative mass"'),
        ('"dual"', 'f[i] + g[j] <= cost[i][j], "dual infeasible"'),
        ('kind', 'c == (d if kind == "line1" else d * d), "incorrect line cost"'),
    ):
        py = _replace_once(py, f"require({predicate})",
                           f"require(omission == ({family}, i, j) or {predicate})")
    for family, predicate in (
        ('"mass"', 'mass.num >= 0, "negative mass"'),
        ('"dual"', '!less(p->cost[cell], dual), "dual infeasible"'),
        ('power == 1 ? "line1" : "line2"',
         'same(c, power == 1 ? distance : square(distance)), "line cost"'),
    ):
        c = _replace_once(c, f"require({predicate})",
                          f"require(omitted({family}, i, j) || {predicate})")

    py_path = directory / "mutant.py"
    py_path.write_text(py, encoding="utf-8")
    c_path = directory / "mutant.c"
    c_path.write_text(c, encoding="utf-8")
    namespace = {"__name__": "transport_certs.verify", "__package__": "transport_certs"}
    exec(compile(py_path.read_bytes(), str(py_path), "exec"), namespace)
    return namespace, c_path


def _witness(family, n, i, j):
    uniform = [Q(1, n)] * n
    zeros = [0] * n
    kind = "general"
    suffix = []
    if family == "mass":
        # Start at the barycentre. Two circulations of size 2/243
        # overlap only at (i,j), whose new mass is -1/243.
        units = [3] * (n * n)
        for step in (1, 2):
            a, b = (i + step) % n, (j + step) % n
            units[i * n + j] -= 2
            units[a * n + b] -= 2
            units[i * n + b] += 2
            units[a * n + j] += 2
        plan = [Q(u, 243) for u in units]
        cost = [0] * (n * n)
    else:
        plan = [Q(1, n) if a == b else 0 for a in range(n) for b in range(n)]
        if family == "dual":
            # One negative edge violates dual feasibility. Each simple
            # cycle using it must also pay for at least one +2 edge.
            cost = [0 if a == b else 2 for a in range(n) for b in range(n)]
            cost[i * n + j] = -1
        else:
            # Changing one inactive entry preserves the dual and both
            # costs but contradicts the coordinate-derived distance.
            kind = family
            axis = range(0, 2 * n, 2)
            power = 1 if kind == "line1" else 2
            cost = [abs(a - b)**power for a in axis for b in axis]
            cost[i * n + j] += 1
            suffix = [["x", *axis], ["y", *axis], ["northwest", *plan], ["reference", 0]]
    rows = [
        ["OT1", kind, n, n], ["mu", *uniform], ["nu", *uniform], ["cost", *cost],
        ["plan", *plan], ["f", *zeros], ["g", *zeros], ["value", 0], *suffix,
    ]
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")


def _check_python(check, error, path, *, rejection=None, success=None):
    try:
        result = check(path.read_bytes())
    except error as exc:
        if str(exc) != rejection:
            raise RuntimeError(f"unexpected rejection of {path.name}: {exc}") from exc
    else:
        if rejection is not None or result != success:
            raise RuntimeError(f"unexpected acceptance of {path.name}: {result!r}")


def _check_c(binary, path, selector="", *, rejection=None, success=None):
    result = subprocess.run(
        [binary, path], capture_output=True, env={**os.environ, "OMIT_CONSTRAINT": selector},
    )
    # Exact stderr matching also disallows sanitizer diagnostics, even
    # from a recoverable fault that left the exit code unchanged.
    if rejection is None:
        expected = (0, success.encode("ascii") + b"\n", b"")
    else:
        expected = (1, b"", os.fsencode(path) + b": " + rejection.encode("ascii") + b"\n")
    if (result.returncode, result.stdout, result.stderr) != expected:
        raise RuntimeError(f"unexpected result for selector {selector!r}: {result!r}")


def run(directory: Path, binaries: dict[str, Path], compile_c) -> int:
    """Check originals, targeted omissions and nearby negative controls."""
    if set(binaries) != {"release", "sanitize"}:
        raise ValueError("both C builds are required")
    namespace, source = _instrument(directory)
    mutants = {}
    for mode in binaries:
        mutants[mode] = directory / f"mutant-{mode}"
        compile_c(source, mutants[mode], mode)

    distinct = set()
    for family, n, py_error, c_error in _FAMILIES:
        probes = {}
        for i in range(n):
            for j in range(n):
                if family != "mass" and i == j:
                    continue
                data = _witness(family, n, i, j)
                if data in distinct:
                    raise RuntimeError("duplicate mutation probe")
                distinct.add(data)
                path = directory / f"{family}-{i}-{j}.ot"
                path.write_bytes(data)
                probes[family, i, j] = path

        kind = family if family.startswith("line") else "general"
        success = f"OK {kind} 0"
        paths = list(probes.values())
        for site, other in zip(probes, paths[1:] + paths[:1]):
            path = probes[site]
            namespace["omission"] = site
            _check_python(verify, Invalid, path, rejection=py_error)
            _check_python(namespace["verify"], namespace["Invalid"], path, success=success)
            _check_python(namespace["verify"], namespace["Invalid"], other, rejection=py_error)
            for mode, binary in binaries.items():
                _check_c(binary, path, rejection=c_error)
                _check_c(mutants[mode], path, path.stem, success=success)
                _check_c(mutants[mode], other, path.stem, rejection=c_error)
    if len(distinct) != 177:
        raise RuntimeError("wrong source mutation count")
    return len(distinct)
