"""First-order internal faults. Only temporary source copies are instrumented.

Each key selects one operation and one logical coordinate. Inactive and active
runs receive the very same certificate bytes. An independent hit stream must
match the complete list of coordinates. No certificate can request mutations
from either production binary.
"""
from pathlib import Path
from shutil import copytree

from corpus import degrees, examples
from plants import plants


def trials():
    """Triples of mutant key, certificate and original expected acceptance."""
    for n in range(1, 11):
        ct, dt = degrees(n)
        for i in range(n + 1):
            yield f"routh.{n}.{i}", ct, True
        for k in range(1, n + 1, 2):
            yield f"minor.{n}.{k}", ct, True
        for d in range(n, 0, -1):
            yield f"jury.{n}.{d}", dt, True
    for n in (3, 4, 5):
        box = next(s for s in examples() if s.startswith(f"BOX {n} "))
        for j in range(4):
            yield f"corner.{n}.{j}", box, True
    for n in range(1, 6):
        for tag, kind in (("SYS", "pbh"), ("PLACE", "gain"), ("DARE", "pivot"),
                          ("BRL", "residual")):
            case = next(s for s in plants() if s.startswith(f"{tag} {n} "))
            for i in range(n):
                yield f"{kind}.{n}.{i}", case, True
    # Guard deletions. The corresponding false claim must now be accepted.
    for key, bad in (
        ("claim", "CT 1 1 1 0"),
        ("extra", "DT 1 0 1 1 0"),
        ("count", "BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 16 3 1"),
        ("gamma", "BRL 1 1 1 -2 1 1 -1 1 1 2"),
        ("mode", "OBSTRUCT 1 1 -1 0 -1 1"),
        ("zero", "OBSTRUCT 1 1 1 0 1 0"),
        ("spectrum", "SYS 1 1 1 0 1 1 1 1 1 1 1"),
        ("cost", "CARE 1 1 0 1 2 1 1 1 1"),
    ):
        yield f"{key}.0.0", bad, False


def replace(path, old, new):
    original = path.read_text()
    if original.count(old) != 1:
        raise RuntimeError(f"unresolved mutation site {path.name}: {old}")
    path.write_text(original.replace(old, new))


def instrument(root: Path, out: Path):
    py, c = out / "control_certs", out / "csrc"
    copytree(root / py.name, py)
    copytree(root / c.name, c)
    for name in ("polynomial", "state", "interval", "records"):
        file = py / f"{name}.py"
        file.write_text("from probe import hit\n" + file.read_text())
    (out / "probe.py").write_text('''import sys
target = ""
def hit(name, n=0, index=0):
    key = f"{name}.{n}.{index}"
    if key != target:
        return False
    print(key, file=sys.stderr)
    return True
''')
    (out / "inject.py").write_text('''import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import probe
from control_certs import verify_line

failed = False
for row in sys.stdin.buffer:
    name, record = row.split(b" ", 1)
    probe.target = name.decode("ascii")
    try:
        verify_line(record)
    except ValueError:
        failed = True
        print("NO")
    except ArithmeticError as error:
        if str(error) not in ("continuous-time decisions disagree", "discrete-time decisions disagree"):
            raise
        failed = True
        print("NO")
    else:
        print("OK")
sys.exit(int(failed))
''')
    driver = c / "control_cert.c"
    replace(driver, '#include "poly.h"', r'''static const char *target;
static int hit(const char *name, int n, int index)
{
    char key[64];
    snprintf(key, sizeof key, "%s.%d.%d", name, n, index);
    if (strcmp(target, key))
        return 0;
    fprintf(stderr, "%s\n", key);
    return 1;
}

#include "poly.h"''')
    replace(driver, "cursor = line;", "cursor = line; target = token();")
    polynomial, poly = py / "polynomial.py", c / "poly.h"
    replace(polynomial, "row[0] > 0 for row in rows",
            '(-row[0] if hit("routh", len(rows)-1, i) else row[0]) > 0 for i,row in enumerate(rows)')
    replace(poly, "signq(row[i][0]) <= 0",
            'signq(hit("routh", n, i) ? neg(row[i][0]) : row[i][0]) <= 0')
    replace(polynomial, "det > 0 for det in determinants",
            '(-det if hit("minor", len(a)-1, 2*i+1) else det) > 0 for i,det in enumerate(determinants)')
    replace(poly, "signq(po_minor(c, n, k))", '(hit("minor", n, k) ? -1 : 1) * signq(po_minor(c, n, k))')
    replace(polynomial, "abs(row[0]) < abs(row[-1]) for row in rows",
            'abs(row[-1] if hit("jury", len(rows), len(row)-1) else row[0]) < abs(row[-1]) for row in rows')
    replace(poly, "Q r = row[0];", 'Q r = hit("jury", n, d) ? qi(1) : row[0];')
    replace(py / "interval.py", "hurwitz(a) for a in corners(lo, hi)",
            'hurwitz(a) ^ hit("corner", len(a)-1, j) for j, a in enumerate(corners(lo, hi))')
    replace(poly, "po_continuous(n, corner[j]);", 'po_continuous(n, corner[j]) ^ hit("corner", n, j);')

    state, header = py / "state.py", c / "state.h"
    replace(state, "_gram_rank(_join(pencil, b))", '_gram_rank(_join(pencil, b)) - hit("pbh", n, len(ranks))')
    replace(header, "uc = st_pbh(a, b, eig[k])", 'uc = st_pbh(a, b, eig[k]) - hit("pbh", n, k)')
    replace(state, "gain = _mul(row, value)",
            'gain = (tuple(x + hit("gain", n, i) for i,x in enumerate(_mul(row, value)[0])),)')
    replace(header, "u.v[n-1][n+i]", 'add(u.v[n-1][n+i], qi(hit("gain", n, i)))')
    replace(state, 'ldl_pivots(p) == vector(n), "P pivots disagree")\n    else:',
            'tuple(x + hit("pivot",n,i) for i,x in enumerate(ldl_pivots(p))) == vector(n), "P pivots disagree")\n    else:')
    replace(header, "eq(d, read_q())", 'eq(add(d, qi(hit("pivot", a.rows, k))), read_q())')
    replace(state, "return ldl_pivots(_scale(-_ONE, residual))",
            'return ldl_pivots(tuple(tuple(-x + (i == j and hit("residual", n, i)) for j,x in enumerate(row)) for i,row in enumerate(residual)))')
    replace(header, "st_pd(st_minus(st_scalar(n, qi(0)), residual), 1);",
            'for (int i = 0; i < n; ++i) residual.v[i][i] = sub(residual.v[i][i], qi(hit("residual", n, i)));\n'
            '    st_pd(st_minus(st_scalar(n, qi(0)), residual), 1);')

    # Keep token consumption intact while disabling one specific condition.
    records = py / "records.py"
    for name, pfile, psite, cfile, csite in (
        ("claim", records, "decide(a) == r.bit()", poly, 'stable == read_int(0, 1), "incorrect stability verdict"'),
        ("extra", records, "next(r.fields, None) is None", driver, '!*cursor, "extra evidence"'),
        ("count", records, "r.integer(0, size) == count", poly, 'count == read_int(0, size), "incorrect stable vertex count"'),
        ("gamma", state, "g > 0", header, 'signq(gamma) > 0, "nonpositive gain bound"'),
        ("mode", state, "root >= 0", header, 'signq(lambda) >= 0, "stable mode"'),
        ("zero", state, "any(row[0])", header, 'nonzero, "zero eigenvector"'),
        ("spectrum", state, "coeffs == _charpoly(a)", header, 'eq(coeff, claim[n-k]), "wrong characteristic polynomial"'),
        ("cost", state, "decrease == cost", header, 'st_equal(q, reduced), "nonzero Riccati residual"'),
    ):
        replace(pfile, psite, f'({psite} or hit("{name}"))')
        condition, message = csite.rsplit(", ", 1)
        replace(cfile, csite, f'{condition} || hit("{name}", 0, 0), {message}')
