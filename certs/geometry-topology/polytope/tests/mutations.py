"""Live single-fault tests on temporary sources, plus production input tests."""

from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import shutil
from subprocess import PIPE, run
import sys
from tempfile import TemporaryDirectory
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from polytope import certificate, geometry, lattice
from polytope.core import Invalid, require


@dataclass(frozen=True)
class Fault:
    family: str
    case: str
    index: int
    python_error: str
    c_error: str

    @property
    def key(self):
        return f"{self.family}.{self.case}.{self.index}"


def faults():
    for name, points in geometry.cases():
        yield Fault("offset", name, 0, "negative slack", "slack >= 0 &&")
        if name not in {"cube", "dodecahedron", "pyramid", "cube4", "cell24"}:
            d = len(points[0])
            for k in range(d+1):
                if 2*k != d:
                    yield Fault("h", name, k, "Dehn-Sommerville", "h[k+1] == h[d-k+1]")
    for name in lattice.POLYGONS:
        yield Fault("edge", name, 0, "boundary count", "steps == edge")
        yield Fault("inside", name, 0, "Pick identity", "twice_area + 2 ==")
    for name, _, d, _ in lattice_cases():
        for t in range(1, 6):
            yield Fault("closed", name, t, "volume" if t <= d else "closed",
                        "h[i] >= 0|sum == volumes" if t <= d else "lat_eval(coeff, d, t)")
            yield Fault("interior", name, t, "h*" if t == 1 else "reciprocity",
                        "h[d] == interior" if t == 1 else "lat_eval(coeff, d, -t)")
    for d in range(3, 7):
        for step in range(1 << d):
            yield Fault("price", str(d), step, "reduced cost", "gain == reduced[j]")


def lattice_cases():
    for d in range(2, 5):
        for family in ("simplex", "cube", "cross"):
            yield family + str(d), family, d, 1
    for r in (1, 2, 3, 5, 7):
        yield "reeve" + str(r), "reeve", 3, r


# Replace one unique anchor at a time. The unselected computation is unchanged.
PY_EDITS = {
    "geometry": [
        ("    active, masks = incidence(v, rows)", """    if fault("offset", name, 0):
        rows = ((*rows[0][:-1], rows[0][-1] - 1), *rows[1:])
    active, masks = incidence(v, rows)"""),
        ("    h = h_vector(f)", """    h = tuple(a + fault("h", name, i)
              for i, a in enumerate(h_vector(f)))"""),
    ],
    "lattice": [
        ("    require(boundary == sum(steps)", """    key = next(k for k, v in POLYGONS.items() if vertices == v)
    boundary += fault("edge", key, 0)
    interior += fault("inside", key, 0)
    require(boundary == sum(steps)"""),
        ("    return closed, interior", """    name = family + str(r if family == "reeve" else d)
    return closed + fault("closed", name, t), interior + fault("interior", name, t)"""),
    ],
    "lp": [
        ("        # Slack columns", """        reduced[step % (2*d)] += fault("price", str(d), step)
        # Slack columns"""),
    ],
}

C_EDITS = {
    "geometry": [
        ("        const geo_row *facet = &p->a[j];", """        if (fault("offset", p->spec->name, j)) --p->a[j].c[d];
        const geo_row *facet = &p->a[j];"""),
        ("    if (simplicial) {", """    for (int k = 0; k <= d; ++k)
        h[k+1] += fault("h", p->spec->name, k);
    if (simplicial) {"""),
    ],
    "lattice": [
        ("    CHECK(steps == edge", """    edge += fault("edge", name+5, 0);
    interior += fault("inside", name+5, 0);
    CHECK(steps == edge"""),
        ("        lat_count(family, d, r, t, &closed[t], &interior[t]);",
         """        lat_count(family, d, r, t, &closed[t], &interior[t]);
        closed[t] += fault("closed", name, t);
        interior[t] += fault("interior", name, t);"""),
    ],
    "lp": [
        ("        lp_price(&p, &v, reduced);", """        lp_price(&p, &v, reduced);
        char dim[8];
        snprintf(dim, sizeof dim, "%d", d);
        reduced[step % (2*d)] += fault("price", dim, step);"""),
    ],
}

DISPATCH = """
static int fault(const char *family, const char *name, int index) {
    char id[96];
    const char *target = getenv("POLY_FAULT");
    CHECK(snprintf(id, sizeof id, "%s.%s.%d", family, name, index) < (int)sizeof id);
    if (!target || strcmp(id, target)) return 0;
    fprintf(stderr, "activated %s\\n", id);
    return 1;
}
"""


def edited(path, changes):
    source = path.read_text(encoding="utf-8")
    for before, after in changes:
        require(source.count(before) == 1, f"stale mutation anchor in {path.name}")
        source = source.replace(before, after)
    return source


def python_mutants(plan, original):
    modules = {}
    selected = None
    fired = []

    def fault(family, name, index):
        if selected == f"{family}.{name}.{index}":
            fired.append(selected)
            return 1
        return 0

    for name, edits in PY_EDITS.items():
        src = ROOT / "polytope" / (name + ".py")
        mod = ModuleType("polytope." + name)
        mod.__package__ = "polytope"
        mod.fault = fault
        exec(compile(edited(src, edits), src.name, "exec"), vars(mod))
        modules[name] = mod
    # A neutral run must still construct the complete valid witness.
    control = BytesIO()

    def save(key, *values):
        print_line = " ".join((key, *map(str, values))) + "\n"
        control.write(print_line.encode("ascii"))

    for mod in modules.values():
        mod.certify(save)
    require(control.getvalue() == original and not fired, "neutral Python control")
    shapes = dict(geometry.cases())
    args = {name: (f, d, r) for name, f, d, r in lattice_cases()}

    def skip_output(*_):
        pass

    for item in plan:
        selected = item.key
        fired.clear()
        try:
            if item.family in ("offset", "h"):
                modules["geometry"].certify_case(skip_output, item.case, shapes[item.case])
            elif item.family in ("edge", "inside"):
                modules["lattice"].pick(lattice.POLYGONS[item.case])
            elif item.family == "price":
                modules["lp"]._walk(int(item.case), skip_output)
            else:
                modules["lattice"].ehrhart(skip_output, *args[item.case])
        except Invalid as exc:
            require(fired == [selected] and item.python_error in str(exc),
                    f"{selected} wrong rejection {exc}")
        else:
            raise RuntimeError(f"{selected} survived Python")


def execute(binary, payload=None, target=""):
    env = dict(os.environ, POLY_FAULT=target)
    option = "--generate" if payload is None else "-"
    return run([binary, option], input=payload, env=env, stdout=PIPE, stderr=PIPE, timeout=30)


def c_mutants(plan, original, directory):
    src = directory / "csrc"
    shutil.copytree(ROOT / "csrc", src)
    for name, changes in C_EDITS.items():
        path = src / (name + ".h")
        path.write_text(edited(path, changes), encoding="utf-8")
    main = src / "polytope_cert.c"
    anchor = '#include "geometry.h"'
    main.write_text(edited(main, [(anchor, DISPATCH + anchor)]), encoding="utf-8")
    for label in ("polytope_cert", "sanitized"):
        run(["make", "-s", "-C", str(ROOT), str(directory / label), "SRC=" + str(main),
             "OUT=" + str(directory)], check=True)
        binary = directory / label
        control = execute(binary)
        require((control.returncode, control.stdout, control.stderr) == (0, original, b""),
                f"neutral {label} control {control.stderr!r}")
        for item in plan:
            result = execute(binary, target=item.key)
            lines = result.stderr.decode("ascii").splitlines()
            require(result.returncode == 2 and result.stdout == b"" and len(lines) == 2
                    and lines[0] == "activated " + item.key
                    and any(lines[1].startswith("invariant: " + error)
                            for error in item.c_error.split("|")),
                    f"{label} {item.key} wrong outcome {result.returncode} {lines}")
        print(f"{label} computations {len(plan)}/{len(plan)}", flush=True)


def payloads(original):
    """Change a numeric field of 64 distinct records from each domain."""
    lines = original.splitlines(keepends=True)
    for prefix in (b"geo.", b"lattice.", b"lp."):
        indices = [i for i, line in enumerate(lines) if line.startswith(prefix)]
        for n in range(64):
            i = indices[n*(len(indices)-1)//63]
            fields = lines[i].split()
            j = 1 + n % (len(fields) - 1)
            fields[j] = str(int(fields[j]) + (-1)**n).encode("ascii")
            yield b"".join(lines[:i] + [b" ".join(fields) + b"\n"] + lines[i+1:])
    for i in (0, len(lines)//2, len(lines)-1):
        yield b"".join(lines[:i] + lines[i+1:])
        yield b"".join(lines[:i] + [lines[i]] + lines[i:])
    for token in (b"+3", b"03", b"3.0", b" 3", b"\t3", b"5", b"05", b"false", b"3\0"):
        yield original.replace(b" 3 ", b" " + token + b" ", 1)
    yield from (b"", b"\n", b" ", original[:-1], original + b"\0", original + b"\n",
                original.replace(b"\n", b"\r\n"), b"\xff" + original, original[::-1])


def witness_mutants(original):
    expected = certificate.generate()
    certificate.check(BytesIO(original), expected)
    seen = set()
    for payload in payloads(original):
        signature = sha256(payload).digest()
        require(payload != original and signature not in seen, "duplicate input mutation")
        seen.add(signature)
        try:
            certificate.check(BytesIO(payload), expected)
        except Invalid as exc:
            require(str(exc) == "certificate", "unexpected validator error")
        else:
            raise RuntimeError("invalid certificate passed Python")
        for name in ("polytope_cert", "sanitized"):
            result = execute(ROOT / "build" / name, payload)
            require((result.returncode, result.stdout, result.stderr) ==
                    (1, b"", b"REJECT certificate\n"), f"{name} {signature.hex()} {result}")
    print(f"certificate mutations {len(seen)}/{len(seen)} in all three engines")


def main():
    plan = list(faults())
    require(len(plan) == len({item.key for item in plan}) >= 120, "mutation plan")
    original = (ROOT / "certificates/polytope.txt").read_bytes()
    python_mutants(plan, original)
    print(f"Python computations {len(plan)}/{len(plan)}", flush=True)
    with TemporaryDirectory() as tmp:
        c_mutants(plan, original, Path(tmp))
    witness_mutants(original)


if __name__ == "__main__":
    main()
