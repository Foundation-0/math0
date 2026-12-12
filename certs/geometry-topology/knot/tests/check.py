"""Algebraic, topological and malformed-input regressions."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from knotcert.catalog import catalog
from knotcert.cert import compute, fields
from knotcert.diagram import braid, bracket, clean, inspect, jones, orient, require, skein
from knotcert.hard import traces
from knotcert.seifert import seifert


def reject(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise ValueError(f"unexpected acceptance {args}")


def c_check(data, ok, one=True):
    for file in ('knot_cert', 'san'):
        cmd = [ROOT/'build'/file, *(['--one'] if one else []), '-']
        proc = subprocess.run(cmd, input=data, capture_output=True, timeout=20)
        if ok:
            require(proc.returncode == 0 and proc.stdout == b'verified 1 records\n'
                    and not proc.stderr, f"control {proc!r}")
        else:
            require(proc.returncode == 1 and proc.stderr.startswith(b'rejected record ')
                    and proc.stderr.count(b'\n') == 1 and not proc.stdout, "rejection")


def closed(width, word):
    pd, loose = braid(width, word)
    return jones(bracket(pd, loose), sum(r[0] for r in pd))


def identities():
    for w in product((1, -1, 2, -2), repeat=3):
        q = closed(3, w)
        for sign in (-1, 1):
            require(closed(4, w+(3*sign,)) == q, "stabilization")
            require(closed(3, w+(sign, -sign)) == q, "cancellation")
            require(closed(3, w+(sign, 2*sign, sign)) ==
                    closed(3, w+(2*sign, sign, 2*sign)), "braid relation")
        # Oriented Jones skein equation, q=t^(1/2).
        residual = Counter()
        for poly, shift, factor in ((closed(3, w+(1,)), -2, 1), (closed(3, w+(-1,)), 2, -1),
                                    (q, 1, -1), (q, -1, 1)):
            for k, v in poly.items():
                residual[k+shift] += factor*v
        require(not clean(residual), "oriented skein")
    print("64 braid contexts, both signs, oriented skein")


def paths():
    stages = 0
    for trace in traces().values():
        for pd in trace:
            stages += 1
            l = int(not pd)
            b = bracket(pd, l)
            require(skein(pd, l) == b and jones(b, inspect(pd, l)['writhe']) == {0: 1},
                    "Reidemeister Jones")
            require(seifert(pd)[1:] == ({0: 1}, {0: 1}, 0), "Reidemeister Seifert")
    require(stages == 293, "incomplete paths")
    print(f"{stages} Reidemeister stages")


def custom():
    for width, word in ((2, [-1]), (3, [1, -1]), (3, [1, 2, 1, -2]),
                        (4, [1, 1, 3, 3]), (4, [1, -2, 1, -2]), (1, []), (5, [])):
        src = (*braid(width, word), width, word)
        line = ' '.join(fields('custom', src, compute('custom', *src[:2])))
        c_check((line+'\n').encode('ascii'), True)
    for width, word in ((0, ()), (3, (0,)), (3, (-3,)), (2, (True,))):
        reject(braid, width, word)
    for pd in ([], [(0, 2, 1, 1, 2)], [(1, 2, 2, 1, 2)], [(1, 2, 1, 1, False)]):
        reject(inspect, pd)
    # Each edge has one incoming and one outgoing end, but the rotation
    # system needs a torus. Reject before computing any polynomial.
    torus = [(1, 1, 3, 2, 4), (1, 2, 4, 3, 1)]
    reject(inspect, torus)
    c_check(b'K custom 2 0 0 PD 1 1 3 2 4 1 2 4 3 1 G 1 4 -1 -2 1 2\n', False)
    good = (ROOT/'data/certificates.txt').read_bytes()
    first = good.splitlines(keepends=True)[0]
    for bad in (b'', first[:-1], first*2, first+b'\0', first.replace(b'PD', b'\0PD'),
                first.replace(b'0 1 1 PD', b'00 1 1 PD'), b'K custom '+b'9'*70000+b'\n',
                first.replace(b'0 1 1 PD', b'-0 1 1 PD'), first.replace(b'U 1', b'U 0')):
        c_check(bad, False)
    lines = good.splitlines(keepends=True)
    lines[45] = lines[44].replace(b'Hard9a', b'Hard9b')
    c_check(b''.join(lines), False, False)
    c_check(good+first, False, False)
    c_check(good[:-len(first)], False, False)
    cases = catalog()
    for pd, loose, _, _ in cases.values():
        require(orient([r[1:] for r in pd]) == pd, "inferred orientation")
    for name in ('3_1', '5_1', '8_17', '8_19', '11n34'):
        pd = cases[name][0]
        reflected = tuple((-s, d, a, b, c) if s < 0 else (-s, b, c, d, a)
                          for s, a, b, c, d in pd)
        old, new = [compute('custom', p, 0) for p in (pd, reflected)]
        require(old['jones'] == {-k: v for k, v in new['jones'].items()} and
                old['alex'] == new['alex'] and old['signature'] == -new['signature'],
                "mirror law")
    print("direct inputs, mirror laws, malformed files")


if __name__ == '__main__':
    custom()
    identities()
    paths()
