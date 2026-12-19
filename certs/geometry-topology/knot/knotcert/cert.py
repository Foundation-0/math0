"""Issue and verify text certificates. No stored invariant table is an oracle."""
from .catalog import catalog
from .collision import count, mutate
from .diagram import bracket, inspect, jones, require, skein
from .fox import check_smith, fox_matrix, smith
from .hard import proof, verify_moves
from .seifert import seifert

COLORED = {'11n34', '11n42', '8_8', '10_129'}


def mirror_shift(pd, words):
    """Find a reversed Gauss traversal implementing mirror equivalence."""
    if len(words) != 1 or not pd:
        return -1
    w = words[0]
    for i in range(len(w)):
        b = w[::-1]
        b = b[i:] + b[:i]
        if all(x*y < 0 and b[w.index(-x)] == -y and pd[abs(x)-1][0] == -pd[abs(y)-1][0]
               for x, y in zip(w, b)):
            return i
    return -1


def compute(name, pd, loose):
    """Recompute all invariants for a checked oriented diagram."""
    require(len(pd) <= 16 and loose <= 16, "diagram limit")
    r = inspect(pd, loose)
    b = bracket(pd, loose)
    require(b == skein(pd, loose), "skein discrepancy")
    j = jones(b, r['writhe'])
    span, rem = divmod(max(j)-min(j), 2)
    asym = int(j != {-k: v for k, v in j.items()})
    shift = mirror_shift(pd, r['gauss'])
    require(not rem and (shift < 0 or not asym), "Jones mirror or span")
    if r['blocks'] + loose == 1:
        require(span <= len(pd), "span bound")
        if r['reduced'] and r['alternating']:
            require(span == len(pd), "alternating sharpness")
    m = fox_matrix(pd, loose)
    s, u, v = smith(m)
    det, dims = check_smith(m, s, u, v)
    require((dims[1] > 1) == (det % 3 == 0), "tricolorability")
    r.update(bracket=b, jones=j, span=span, asymmetric=asym, shift=shift,
             smith=s, u=u, v=v, det=det, dims=dims)
    if len(r['gauss']) == 1:
        matrix, alex, conway, sig = seifert(pd)
        require(all(k % 2 == 0 for k in j) and sum(j.values()) == 1, "knot Jones")
        require(det == abs(sum(x*(-1)**(k % 2) for k, x in alex.items())) ==
                abs(sum(x*(-1)**(k//2 % 2) for k, x in j.items())), "determinant")
        r.update(matrix=matrix, alex=alex, conway=conway, signature=sig)
    r['six'] = count(pd) if name in COLORED else 0
    return r


def flat(rows):
    return [x for row in rows for x in row]


def poly(p):
    return [len(p), *flat(sorted(p.items()))]


def fields(name, source, r):
    pd, loose, width, word = source
    path = proof(name) if name.startswith('Hard') else []
    visits = flat(([len(c), *c] for c in r['gauss']))
    result = ['K', name, len(pd), loose, width, *word, 'PD', *flat(pd),
              'G', len(r['gauss']), *visits, 'E', r['blocks'], r['faces'],
              r['alternating'], r['reduced'], r['writhe'], 'LK', *r['linking'],
              'D', -1, -1, 'BR', *poly(r['bracket']), 'J', *poly(r['jones']),
              'T', r['span'], r['asymmetric'], r['shift'], r['det'],
              'P', *r['dims'], 'S', len(r['smith']), *r['smith'],
              'U', *flat(r['u']), 'V', *flat(r['v'])]
    if 'matrix' in r:
        result += ['F', len(r['matrix']), *flat(r['matrix']), 'A', *poly(r['alex']),
                   'C', *poly(r['conway']), 'SIG', r['signature']]
    result += ['X', r['six'], 'H', len(path), *path, 'END']
    return list(map(str, result))


def verify_line(line, sources):
    """Require the catalog diagram, recompute claims, accept any valid Smith factors."""
    require(line.isascii() and line.isprintable() and len(line) < 65536, "line format")
    parts = line.split(" ")
    require(len(parts) >= 6 and parts[1] in sources, "record name")
    name = parts[1]
    source = sources[name]
    pd, loose, _, _ = source
    r = compute(name, pd, loose)
    n = len(r['smith'])
    for key in ('U', 'V'):
        start = parts.index(key)+1
        vals = [int(x) for x in parts[start:start+n*n]]
        require(len(vals) == n*n and all(abs(x) <= 1000000 for x in vals), "Smith range")
        r[key.lower()] = [vals[i:i+n] for i in range(0, len(vals), n)]
    check_smith(fox_matrix(pd, loose), r['smith'], r['u'], r['v'])
    require(parts == fields(name, source, r), f"false or malformed claim in {name}")
    return name, r


def borromean_pairs(word):
    """Delete each strand of the pure braid. B2 is infinite cyclic."""
    for omitted in range(3):
        strands = list(range(3))
        exponent = 0
        for g in word:
            i = abs(g)-1
            if omitted not in strands[i:i+2]:
                exponent += 1 if g > 0 else -1
            strands[i:i+2] = strands[i:i+2][::-1]
        require(strands == [0, 1, 2] and exponent == 0, "two-component sublink")


def compare(rows, sources):
    require(list(rows) == list(sources), "catalog order or coverage")
    census = list(rows)[:36]
    distinct = set()
    for i, name in enumerate(census):
        r = rows[name]
        j = r['jones']
        require(len(r['gauss']) == 1 and r['alternating'] == int(i < 33), "census")
        distinct.add(min(tuple(sorted(j.items())), tuple(sorted((-k, v) for k, v in j.items()))))
    require(len(distinct) == 36, "duplicate up to mirror")
    require(rows['8_19']['span'] == 5, "torus span")
    for name in ('3_1', '5_1'):
        require(rows[name]['asymmetric'], "chirality")
    for name in ('4_1', '6_3', '8_17'):
        require(rows[name]['shift'] >= 0, "mirror equivalence")
    borromean_pairs(sources['Borromean'][3])
    require(rows['Hopf']['linking'] == [1] and rows['Whitehead']['linking'] == [0] and
            rows['Borromean']['linking'] == [0]*3 and
            rows['Borromean']['jones'] != rows['Unlink3']['jones'], "link separation")
    for a, b, field in [('5_1', '10_132', 'signature'), ('8_8', '10_129', 'six'),
                        ('11n34', '11n42', 'six')]:
        x, y = rows[a], rows[b]
        require(x['jones'] == y['jones'] and x['alex'] == y['alex'] and
                x[field] != y[field], "collision or separation")
    require(rows['11n34']['alex'] == {0: 1} and
            mutate(sources['11n34'][0]) == sources['11n42'][0], "mutation")
    for name, r in rows.items():
        if name.startswith('Hard'):
            require(r['jones'] == r['alex'] == {0: 1} and not r['signature'], "unknot")
    verify_moves()


def corpus(text=None):
    sources = catalog()
    if text is None:
        rows = {k: compute(k, p, l) for k, (p, l, _, _) in sources.items()}
    else:
        rows = {}
        require(text.endswith('\n') and len(text) < 1_000_000, "file envelope")
        for line in text[:-1].split('\n'):
            name, result = verify_line(line, sources)
            require(name not in rows, "duplicate record")
            rows[name] = result
    compare(rows, sources)
    return ''.join(' '.join(fields(k, sources[k], r))+'\n' for k, r in rows.items()), rows
