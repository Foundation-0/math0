"""Paired first-order arithmetic mutations plus independently damaged records."""
import importlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from knotcert.catalog import catalog
from knotcert.cert import verify_line
from knotcert.diagram import require

DATA = (ROOT / 'data/certificates.txt').read_text(encoding='ascii').splitlines()
RECORDS = {line.split()[1]: line for line in DATA}
SOURCES = catalog()
BUILDS = ('knot_cert', 'san')


def execute(file, line, kill, index=0):
    proc = subprocess.run([file, '--one', '-'], input=(line+'\n').encode('ascii'),
                          capture_output=True, env={**os.environ, 'MUT': str(index)},
                          timeout=10)
    if kill:
        require(proc.returncode == 1 and not proc.stdout and
                proc.stderr.startswith(b'rejected record 1 at check ') and
                proc.stderr.count(b'\n') == 1, f"survival or crash {file} {index} {proc!r}")
    else:
        require(proc.returncode == 0 and proc.stdout == b'verified 1 records\n'
                and not proc.stderr, f"bad control {file} {proc!r}")


def corruptions():
    # A complete row remains a separate test input. No hash comparisons.
    for name in ('3_1', '4_1', '5_1', '5_2', '6_1', '6_2', '6_3', '7_1',
                 '7_2', '7_3', '7_4', '7_5', '7_6', '7_7', '8_17', '8_19'):
        t = RECORDS[name].split()
        for key, offset in [('PD', 1), ('G', 3), ('E', 2), ('E', 5), ('D', 1),
                            ('BR', 3), ('J', 3), ('T', 1), ('T', 2), ('P', 2),
                            ('S', 2), ('U', 1), ('V', 1), ('F', 2), ('A', 3),
                            ('C', 3), ('SIG', 1)]:
            v = t.copy()
            i = v.index(key)+offset
            x = int(v[i])
            v[i] = str(-x if key in ('PD', 'G', 'D') else 1-x if (key, offset) == ('T', 2)
                       else x+1)
            yield ' '.join(v)
        v = t.copy()
        i = v.index('PD')
        v[i+2], v[i+4] = v[i+4], v[i+2]
        yield ' '.join(v)
        # Scaling the last row of U preserves UMV=S but breaks unimodularity.
        v = t.copy()
        n = int(v[v.index('S')+1])
        j = v.index('V')
        v[j-n:j] = [str(2*int(a)) for a in v[j-n:j]]
        yield ' '.join(v)
    for name, key in [('8_8','X'), ('10_129','X'), ('11n34','X'), ('11n42','X'),
                      ('Hopf','LK'), ('Borromean','LK'), ('Whitehead','LK')]:
        v = RECORDS[name].split()
        i = v.index(key)+1
        v[i] = str(int(v[i])+1)
        yield ' '.join(v)
    for name in SOURCES:
        if name.startswith('Hard'):
            v = RECORDS[name].split()
            v[-2] = '0'
            yield ' '.join(v)


def damaged_records():
    bad = list(corruptions())
    require(len(set(bad)) == len(bad) >= 120, "duplicate mutation")
    for i, line in enumerate(bad):
        try:
            verify_line(line, SOURCES)
        except ValueError:
            pass
        else:
            raise ValueError(f"Python survived {i} {line}")
        for exe in BUILDS:
            execute(ROOT/'build'/exe, line, True, i)
    print(f"damaged records killed {len(bad)}/{len(bad)} in each verifier")


# Source locations pair equivalent operations even where the algorithms differ.
# A vertical bar is used as a delimiter because matrix indexing is frequent.
SITES = [
    ('3_1', 'diagram', 'visit[x] = |(i+1) * (1 if j else -1)|',
     'walk[j] = |(h/4+1) * (h % 2 ? 1 : -1)|'),
    ('4_1', 'diagram', 'len(boundary) == |len(vertices)+2|',
     'r->faces - n == |2*r->blocks|'),
    ('5_1', 'diagram', 'faces=|len(faces)|', 'expect(|r->faces|)'),
    ('3_1', 'diagram', 'blocks=|blocks|', 'expect(|r->blocks|)'),
    ('3_1', 'diagram', 'writhe=|sum(r[0] for r in pd)|', 'r->writhe += |s|;'),
    ('Hopf', 'diagram', 'linking=[|x//2| for x in lk]', 'expect(|r->linking[i][j]/2|)'),
    ('3_1', 'diagram', 'n - |2*state.bit_count()| + 2*k', 'n - |2*__builtin_popcount(s)|'),
    ('5_2', 'diagram', ' + |2*k|', ' + |2*power|'),
    ('6_1', 'diagram', 'ans[e-|4|*j]', 'e -= |4|;'),
    ('3_1', 'diagram', '+= |(-1)**k| * comb(k, j)', 'I v = |(power & 1) ? -1 : 1|;'),
    ('5_1', 'diagram', ' * |comb(k, j)|', 'br[R+e] += |v|;'),
    ('3_1', 'diagram', '(|3*writhe|-e, 2)', 'int k = |3*r->writhe| - e;'),
    ('5_1', 'diagram', '-|e|, 2)', ' - |e|;\n        CHECK(k % 2'),
    ('3_1', 'diagram', '|(-1)**(writhe % 2)*v|', '= |r->n % 2 ? -br[R+e] : br[R+e]|;'),
    ('4_1', 'cert', 'divmod(|max(j)-min(j)|, 2)', 'int extent = |hi-lo|;'),
    ('5_1', 'cert', 'asymmetric=|asym|', 'expect(|r->asymmetric|)'),
    ('4_1', 'cert', 'shift=|shift|', 'expect(|r->mirror|)'),
    ('3_1', 'fox', '(b, |-2|), (c, 1)', 'm[i][col[p[4]]-1] -= |2|;'),
    ('5_1', 'fox', 'return |prod(diag[:-1])|,', '&& |determinant| == r->det'),
    ('3_1', 'fox', '[|sum(x % p == 0 for x in diag)| for p', 'CHECK(|nullity| == dims[k])'),
    ('4_1', 'fox', 'require(|abs(_det([row[:] for row in factor]))| == 1',
     'return |magnitude| == 1;'),
    ('5_2', 'fox', 'all(|x| == (diag[i] if', 'CHECK(|x| == (i == j ? diagonal[i]'),
    ('6_1', 'fox', '(|diag[i]| if i == j else 0)', '? |diagonal[i]| : 0));'),
    ('5_1', 'seifert', 'form = |-sum(s * a * b for s, a, b in zip(signs, x, y))|',
     'x + y != |-overlap|'),
    ('3_1', 'seifert', 'intersection = |_exact(twice_intersection, 2)|', '2 * (y - x) != |twice|'),
    ('4_1', 'seifert', 'return {j - |n // 2|: v', 'j = k + |d / 2|;'),
    ('5_1', 'seifert', '!= |minus_one| * (-1)', 'CHECK(|(special < 0 ? -special : special)| == r->det)'),
    ('6_2', 'seifert', 'result[2 * k] = |scale|', 'I a = |conway[i]|;'),
    ('3_1', 'seifert', 'return |signature|', 'signature == |2 * positive - d|'),
    ('8_8', 'collision', 'return |total|', 'return |total|;'),
]


def instrument(text, spec, base):
    left, expr, right = spec.split('|')
    target = left+expr+right
    require(text.count(target) == 1, f"ambiguous source location {spec}")
    return text.replace(target, f"{left}kc_change({base}, ({expr})){right}")


def arithmetic(tmp):
    # Compile one switchable schema per language and build mode. Only one
    # arithmetic edit can be active per trial. Production sources stay intact.
    shutil.copytree(ROOT/'knotcert', tmp/'edited')
    shutil.copytree(ROOT/'csrc', tmp/'csrc')
    c = {file: file.read_text() for file in (tmp/'csrc').iterdir()}
    for i, (_, module, py, cs) in enumerate(SITES):
        f = tmp/'edited'/f'{module}.py'
        f.write_text(instrument(f.read_text(), py, 4*i+1))
        matches = [path for path, src in c.items() if cs.replace('|', '') in src]
        require(len(matches) == 1, f"ambiguous C edit {cs}")
        file = matches[0]
        c[file] = instrument(c[file], cs, 4*i+1)
    for file in (tmp/'edited').glob('*.py'):
        with file.open('a') as stream:
            stream.write('\nfrom .ops import kc_change\n')
    (tmp/'edited'/'ops.py').write_text("""
choice = 0
def kc_change(base, value):
    j = choice-base
    if j == 0: return value+1
    if j == 1: return value-1
    if j == 2: return -value
    if j == 3: return 2*value
    return value
""")
    for path, src in c.items():
        if path.name == 'knot_cert.c':
            src = src.replace('#include "mutation.h"', """
static int choice;
static I kc_change(int base, I value)
{
    switch (choice-base) {
        case 0: return value+1;
        case 1: return value-1;
        case 2: return -value;
        case 3: return 2*value;
        default: return value;
    }
}
#include "mutation.h" """).replace('int single =', 'choice = atoi(getenv("MUT")); int single =')
        path.write_text(src)
    sys.path.insert(0, str(tmp))
    ops = importlib.import_module('edited.ops')
    altered = importlib.import_module('edited.cert')
    total = 4*len(SITES)
    for k in range(total):
        line = RECORDS[SITES[k//4][0]]
        ops.choice = k+1
        try:
            altered.verify_line(line, SOURCES)
        except ValueError:
            pass
        else:
            raise ValueError(f"survived Python source edit {k+1}")
    ops.choice = 0
    for exe in BUILDS:
        flags = ['-O3'] if exe == 'knot_cert' else [
            '-O1', '-fno-inline', '-fno-omit-frame-pointer', '-fsanitize=address,undefined',
            '-fno-sanitize-recover=all', '-no-pie']
        subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-Wall', '-Wextra', '-Werror',
                        *flags, tmp/'csrc/knot_cert.c', '-o', tmp/exe], check=True)
    for name in sorted({s[0] for s in SITES}):
        line = RECORDS[name]
        altered.verify_line(line, SOURCES)
        for exe in BUILDS:
            execute(tmp/exe, line, False)
    for k in range(total):
        line = RECORDS[SITES[k//4][0]]
        for exe in BUILDS:
            execute(tmp/exe, line, True, k+1)
    print(f"source mutations killed {total}/{total} in each verifier")


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        arithmetic(Path(directory))
    damaged_records()
