#!/usr/bin/env python3
"""Paired source mutation tests with one active arithmetic fault per run.

Each @...@ span marks an operand, in two independent implementations.
Temporary copies contain conditional multipliers. A multiplier of one must
preserve the entire catalogue. Each other multiplier must cause a specific
mathematical rejection on an unchanged, previously accepted certificate.
"""

import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from spectral_flow import certificate as reference
from spectral_flow.core import require

# The last field selects a typed operand wrapper where needed. A slash
# separates different Python and C diagnostics for the same invariant.
SITES = [
    ("transport", "k3", "t, @4@ - len(neighbors)", "forman = @4@ - g->deg[u]",
     "augmented Forman curvature"),
    ("transport", "path", "- @len(neighbors)@ - len(g[v])", "- @g->deg[u]@ - g->deg[v]",
     "augmented Forman curvature"),
    ("transport", "path", "- @len(g[v])@ + 3", "- @g->deg[v]@ + 3",
     "augmented Forman curvature"),
    ("transport", "k3", "+ @3@ * t", "+ @3@*t", "augmented Forman curvature"),
    ("transport", "k3", "Fraction(@1@, (1 + int(lazy))", "q(@g->adj[center][x]@,",
     "source marginal/row marginal"),
    ("transport", "k3", "weights[center] = Fraction(@1@, 2)", "return q(@1@, 2)",
     "source marginal/row marginal"),
    ("transport", "k3", "row += @p@", "row = add(row, @p@)",
     "source marginal/row marginal", "q"),
    ("transport", "k3", "cols[y] += @p@", "column[y] = add(column[y], @p@)",
     "destination marginal/column marginal", "q"),
    ("transport", "k3", "primal += p * @d[x][y]@", "mul(p, @distance@)",
     "transport duality gap/transport optimum", "q"),
    ("transport", "k3", "dual = (sum(@m@ * phi[x]", "sub(@mu[x]@, nu[x])",
     "transport duality gap/transport optimum", "q"),
    ("transport", "k3", "- sum(@m@ * phi[y]", "sub(mu[x], @nu[x]@)",
     "transport duality gap/transport optimum", "q"),
    ("transport", "k3", "kappa == @1@ - w", "sub(qi(@1@), w)", "Ollivier curvature"),
    ("transport", "q3", "bound = @2@ * _verify_lp", "scaled = mul(qi(@2@), tr_verify_lp",
     "idleness concavity|curvature gap inequality/idleness concavity|Sturm variations"),
    ("bochner", "weighted_solid", "scalars = @w[:a]@", "down[k][j]), @w[k]@",
     "weighted Laplacian", "weights"),
    ("bochner", "weighted_solid", "[@1@/x for x in w[a+n:]]",
     "qi(@up[i][k]*up[j][k]@)", "weighted Laplacian"),
    ("bochner", "weighted_solid", "d[i]*d[i]*@row[i]@", "mul(product, @v@)",
     "radical term", "q"),
    ("bochner", "weighted_solid", "-@d[i]@*v) for k, v in degree",
     "neg(mul(@d[i]@, v))", "radical term", "q"),
    ("bochner", "weighted_solid", "degree = _form((d[i]*d[j], @abs(v)@)",
     "&nd, product, @v@", "radical term", "q"),
    ("bochner", "weighted_solid", "F(@1@, x.denominator)", "q(@scale@, weight.d)",
     "radical term"),
    ("bochner", "weighted_square", "c *= @p@", "scale *= @f@", "radical term"),
    ("spectrum", "c10", "vol += change * @degree@", "vol += @g->deg[i]@",
     "optimal cut witness"),
    ("spectrum", "c10", "boundary += @change@ *", "cut += @g->adj[i][j]@",
     "optimal cut witness"),
    ("spectrum", "k3", "(@x@ - 1) * len(row)", "(@x@-1)*g->deg[i]",
     "characteristic polynomial/determinant mismatch"),
    ("spectrum", "k3", "(x - @1@) * len(row)", "(x-@1@)*g->deg[i]",
     "characteristic polynomial/determinant mismatch"),
    ("spectrum", "k3", "else @int(j in row)@", ": @g->adj[i][j]@;",
     "characteristic polynomial/determinant mismatch"),
    ("hodge", "tetra", "chi = dims[0] - @dims[1]@", "chi = n - @m@ +",
     "Euler data/Euler characteristic"),
    ("hodge", "tetra", "tuple(@size@ - ranks[k]", "beta = @dims[k]@ - r[k]",
     "Betti data"),
    ("hodge", "tetra", "size - @ranks[k]@ -", "dims[k] - @r[k]@ -", "Betti data"),
    ("hodge", "tetra", "- @ranks[k + 1]@ for k", "- @r[k+1]@;", "Betti data"),
    ("hodge", "tetra", "Fraction(@len(graph[i])@, 6)", "q(6 - @deg[i]@, 6)",
     "angle defects/angle defect"),
    ("hodge", "tetra", "@_product(_transpose(down), down)@", "@down[k][i]@*down[k][j]",
     "Hodge Laplacian", "matrix"),
    ("hodge", "tetra", "@_product(up, _transpose(up))@", "@up[i][k]@*up[j][k]",
     "Hodge Laplacian", "matrix"),
    ("hodge", "tetra", "== @rank@ * den", "== @ranks[t]@*den[t]",
     "projector trace/projector scale or trace"),
    ("hodge", "tetra", "_scale(down, @den@)", "@den[0]@*down[j][i]", "exact image"),
    ("hodge", "tetra", "_scale(up, @den@)", "@den[1]@*up[i][j]", "coexact image"),
    ("hodge", "tetra", "_scale(p, @den@)", "@den[t]@*p[t][i][j]",
     "projector idempotence/projector products"),
    ("hodge", "tetra", "_scale(p, @common@)", "sum += @p[t][i][j]@ * den",
     "resolution of identity/resolution"),
    ("hodge", "rp2", "[@2@ * x for x in z]", "== @2@*z[i]", "double boundary"),
]


def instrument(folder, language):
    """Match unique original expressions, then edit disjoint operand spans."""
    py = language == "py"
    changes = {}
    for i, (module, _, p, c, _, *style) in enumerate(SITES, 1):
        path = folder / (module + (".py" if py else ".h"))
        source = path.read_text()
        left, expr, right = (p if py else c).split("@")
        context = left + expr + right
        require(source.count(context) == 1, f"ambiguous source site {i} in {path.name}")
        start = source.index(context) + len(left)
        factor = f"coefficient({i})"
        replacement = f"({factor} * ({expr}))"
        if py and style == ["matrix"]:
            replacement = f"_scale({expr}, {factor})"
        if py and style == ["weights"]:
            replacement = f"[v * {factor} for v in {expr}]"
        if not py and style in (["q"], ["weights"]):
            replacement = f"mul(qi({factor}), {expr})"
        changes.setdefault(path, []).append((start, start + len(expr), replacement))

    for path, edits in changes.items():
        data = path.read_text()
        ceiling = len(data)
        for start, end, patch in sorted(edits, reverse=True):
            require(end <= ceiling, "overlapping operand edits")
            data = data[:start] + patch + data[end:]
            ceiling = start
        if py:
            data += "\nfrom .selector import coefficient\n"
        path.write_text(data)


def prepare(tmp):
    pkg = tmp / "mutated"
    src = tmp / "csrc"
    shutil.copytree(ROOT / "spectral_flow", pkg, ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(ROOT / "csrc", src)
    instrument(pkg, "py")
    instrument(src, "c")
    (pkg / "selector.py").write_text(
        "site = 0\nfactor = 1\ndef coefficient(i):\n    return factor if i == site else 1\n")
    main = src / "spectral_flow_cert.c"
    code = main.read_text()
    entry = "int main(int argc, char **argv) {"
    require(code.count(entry) == 1, "C entry point")
    main.write_text("""
static int site, factor;
static int coefficient(int i) { return site == i ? factor : 1; }
""" + code.replace(entry, entry + """
    if (argc < 4) return 2;
    site = atoi(argv[1]);
    factor = atoi(argv[2]);
    argc -= 2;
    argv += 2;
"""))
    return main


def experiments():
    for i, (module, name, _, _, diagnostic, *_) in enumerate(SITES, 1):
        # Preserve positive counts and nonnegative field residues in cut
        # scans and modular determinants. Elsewhere include a sign error.
        factors = (2, 3, 4, 5) if module == "spectrum" else (-1, 2, 3, 5)
        py, _, c = diagnostic.partition("/")
        for factor in factors:
            yield i, factor, name, py.split("|"), (c or py).split("|")


def run(tmp):
    source = prepare(tmp)
    sys.path.insert(0, str(tmp))
    from mutated import certificate, selector
    from mutated.core import Invalid

    paths = sorted((ROOT / "certs").glob("*.cert"))
    data = {p.stem: p.read_text("ascii") for p in paths}
    baseline = [reference.verify(x) for x in data.values()]
    require([certificate.verify(x) for x in data.values()] == baseline, "Python control")
    expected = ("\n".join(baseline) + "\n").encode("ascii")
    cases = list(experiments())
    count = len(cases)
    require(count >= 120 and len({(i, k) for i, k, *_ in cases}) == count,
            "insufficient distinct source mutations")
    for i, factor, name, errors, _ in cases:
        selector.site, selector.factor = i, factor
        try:
            certificate.verify(data[name])
        except Invalid as exc:
            require(str(exc) in errors, f"Python {i}/{factor} wrong rejection {exc}")
        else:
            raise RuntimeError(f"Python survivor {i}/{factor}")

    for mode, flags in [
        ("optimized", ["-O3"]),
        ("sanitized", ["-O1", "-no-pie", "-fsanitize=address,undefined",
                       "-fno-sanitize-recover=all"]),
    ]:
        exe = tmp / mode
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra",
                        "-Werror", *flags, str(source), "-o", str(exe)], check=True)
        control = subprocess.run([exe, "0", "1", *paths], capture_output=True, check=True)
        require(control.stdout == expected and not control.stderr, f"{mode} control")
        for i, factor, name, _, errors in cases:
            path = ROOT / "certs" / (name + ".cert")
            trial = subprocess.run([exe, str(i), str(factor), path], capture_output=True)
            messages = [f"invalid: {msg}\n".encode("ascii") for msg in errors]
            require(trial.returncode == 1 and not trial.stdout and trial.stderr in messages,
                    f"{mode} {i}/{factor} returned {trial.returncode} {trial.stderr!r}")
    print(f"source sites {len(SITES)}  Python {count}/{count}  "
          f"C -O3 {count}/{count}  ASan/UBSan {count}/{count}")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        run(Path(directory))
