"""Synthesize exact integer straight-line programs. No verifier imports."""
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path

B = [(2, 3, 1, 1), (1, 2, 3, 1), (1, 1, 2, 3), (3, 1, 1, 2)]
H = [(5, 7, 1, 3), (4, 6, 1, 1), (1, 3, 5, 7), (1, 1, 4, 6)]
P = dict(G=18446744069414584321, B=2013265921, K=2130706433, M=2147483647,
         KEM=3329, DSA=8380417)


def unit(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def layer_cse():
    """Enumerate shared binary forms at depth three. Keep a minimum witness."""
    e = unit(4)
    pairs = sorted({add(x, y) for x, y in combinations_with_replacement(e, 2)})
    best = None
    for n in range(2, 5):
        for ps in combinations(pairs, n):
            triples = {add(x, p) for x in e for p in ps}
            quads = {add(x, y) for x in ps for y in ps}
            parts = [sorted((t, sub(b, t)) for t in triples if sub(b, t) in quads) for b in B]
            for plan in product(*parts):
                pool = set(ps) | set(sum(plan, ()))
                # Prefer a common total and the pair (a,b) for readability.
                wanted = {(1,1,0,0), (0,0,1,1), (2,0,0,0), (0,0,2,0)}
                score = len(pool), sum(q != (1,1,1,1) for _,q in plan), len(wanted-set(ps))
                if best is None or score < best[0]:
                    best = score, pool
    return best[1]


def closure(n, targets, forms):
    """Signed pair reachability, minimum depth, deletion and live reconstruction."""
    e = unit(n)
    pool = sorted(set(e + list(targets)) | set(forms))
    edges = {x: [] for x in pool}
    for x, y in combinations_with_replacement(pool, 2):
        for op, a, b, z in [('+', x, y, add(x, y)), ('-', x, y, sub(x, y)),
                             ('-', y, x, sub(y, x))]:
            if z in edges and z not in e:
                edges[z].append((op, a, b))

    def grow(omit):
        lv = dict.fromkeys(e, 0)
        use = {}
        while True:
            changes = {}
            for z in pool:
                if z in lv or z in omit:
                    continue
                for op, a, b in edges[z]:
                    if a in lv and b in lv:
                        changes[z] = 1 + max(lv[a], lv[b])
                        use[z] = op, a, b
                        break
            if not changes:
                break
            lv.update(changes)
        return max(lv.get(x, 999) for x in targets), use

    omit = set()
    depth, rule = grow(omit)
    for x in pool:
        if x not in e and x not in targets:
            d, alt = grow(omit | {x})
            if d == depth:
                omit.add(x)
                rule = alt
    out = Graph(n)
    idx = {x: i for i, x in enumerate(e)}

    def emit(x):
        if x not in idx:
            op, a, b = rule[x]
            idx[x] = out.gate(op, emit(a), emit(b))
        return idx[x]
    return out.finish([emit(x) for x in targets])


class Graph:
    def __init__(self, n):
        self.n = n
        self.g = []
        self.wires = {}
        self.depth = [0] * n

    def gate(self, op, i, j):
        k = (op, i, j)
        if k not in self.wires:
            self.wires[k] = self.n + len(self.g)
            self.g.append(k)
            self.depth.append(1+max(self.depth[i], self.depth[j] if op in '+-' else 0))
        return self.wires[k]

    def plus(self, i, j):
        return self.gate('+', i, j)

    def total(self, xs):
        if len(xs) == 1:
            return xs[0]
        mid = len(xs)//2
        return self.plus(self.total(xs[:mid]), self.total(xs[mid:]))

    def finish(self, ys):
        return dict(n=self.n, gates=self.g, outputs=ys, depth=max(self.depth[i] for i in ys))

    def signed_scale(self, i, k):
        # Generate the non-adjacent expansion, shifted wires shared by index.
        sign = 1 if k > 0 else -1
        k = abs(k)
        terms = []
        j = 0
        while k:
            if k & 1:
                a = 2 - k % 4
                terms.append((a, j))
                k -= a
            j += 1
            k //= 2
        result = None
        for a, j in reversed(terms):
            v = self.gate('shift', i, j) if j else i
            result = v if result is None else self.gate('+' if a == 1 else '-', result, v)
        return sign, result


def blocks():
    e = unit(4)
    a, b, c, d = e
    u, v = add(a, b), add(c, d)
    r, s = add(v, add(b, b)), add(u, add(d, d))
    pool = [u, v, add(b, b), add(d, d), r, s, add(r, s)]
    for x in (u, v):
        y = add(x, x)
        pool += [y, add(y, y)]
    # Start with both terminal associations and additional signed exchange forms.
    pool += [add(u, v), sub(u, v), add(b, d)]
    return {'B': closure(4, B, layer_cse()), 'H': closure(4, H, pool)}


def outer(n):
    e = unit(n)
    rows = [add(x, (1,)*n) for x in e]
    if n == 3:
        return closure(n, rows, [add(x, y) for x, y in combinations(e, 2)])
    g = Graph(n)
    if n == 6:
        a, b = g.total(range(4)), g.plus(4, 5)
        return g.finish([g.plus(a, g.plus(b, i)) for i in range(n)])
    s = g.total(range(n))
    return g.finish([g.plus(s, i) for i in range(n)])


def internal(ds, p):
    g = Graph(len(ds))
    zero = ds[0] == p-2
    tail = g.total(range(int(zero), len(ds)))
    s = g.plus(tail, 0) if zero else tail
    ys = [g.gate('-', tail, 0)] if zero else []
    for i in range(int(zero), len(ds)):
        k = (ds[i]+p//2) % p - p//2
        sign, w = g.signed_scale(i, k)
        ys.append(g.gate('+' if sign > 0 else '-', s, w))
    return g.finish(ys)


def schedules(q, bits, exact, zetas):
    r = [q-1]*256
    layers = []
    for t in range(1, bits+1):
        n = 1 << (t+7-bits)
        cuts = []
        cap = 0
        for j in range(256):
            if j & n:
                continue
            w = r[j]+r[j+n]
            cap = max(cap, w)
            c = abs(zetas[256//n-1-j//(2*n)]) if exact else q//2
            h = 32768 if bits == 7 else 1 << 31
            r[j+n] = (c*w+q*h)//(2*h)
            if bits == 7 and t < bits and w > 16383:
                r[j] = 1664
                cuts.append(j)
            else:
                r[j] = w
        layers.append([cap, max(r), cuts])
    return layers

def butterfly_graph(fused):
    g = Graph(4)
    def split(x, y):
        return g.plus(x, y), g.gate('-', x, y)
    def mul(i, scalar):
        return g.gate('mul', i, scalar)
    l, h = split(0, mul(2, 'z'))
    if fused:
        u = g.plus(mul(1, 'u'), mul(3, 'zu'))
        v = g.gate('-', mul(1, 'v'), mul(3, 'zv'))
    else:
        j, k = split(1, mul(3, 'z'))
        u, v = mul(j, 'u'), mul(k, 'v')
    return g.finish(split(l, u) + split(h, v))


def scalar_program(k):
    """Search a finite family of shared constant products, keeping the best
    live DAG for a single unsigned magnitude. Signs belong to consumers."""
    def candidate(base):
        graph = Graph(1)

        def digits(m, x):
            # Reuse shifted copies of the same earlier wire.
            high = m.bit_length()-1
            t = graph.gate('shift',x,high) if high else x
            for bit in range(high-1,-1,-1):
                if (m >> bit) & 1:
                    t = graph.plus(t, graph.gate('shift',x,bit) if bit else x)
            return t

        def naf(m,x):
            if m == 1:
                return x
            if m & 1:
                d = 2-m%4
                v = naf(m-d,x)
                return graph.gate('+' if d == 1 else '-',v,x)
            shift = (m & -m).bit_length()-1
            return graph.gate('shift',naf(m >> shift,x),shift)

        if base == 0:
            out = digits(k,0)
        elif base == 1:
            out = naf(k,0)
        else:
            q,r = divmod(k,base)
            if 2*r > base:
                q,r = q+1,r-base
            # A repeated digit pattern is a shared intermediate form.
            out = naf(q,naf(base,0))
            if r:
                out = graph.gate('+' if r > 0 else '-',out,naf(abs(r),0))
        return graph.finish([out])
    return min((candidate(b) for b in range(min(k,34))),
               key=lambda g: (len(g['gates']),g['depth']))


def constants(d):
    values = {3329,3327,1441,20159,8380417,58728449,41978}
    for table in d['zetas'].values():
        values.update(abs(x) for x in table[1:])
    return {str(k):scalar_program(k) for k in sorted(values) if k > 1}



def capacities():
    rows = {}
    for f, p in P.items():
        for width in (32, 64):
            m = p-1
            s = (1 << (width-1))-1
            for kind, top, size in [('signed', s, m), ('centered', s, m//2),
                                    ('unsigned', 2*s+1, m)]:
                n = top//size
                rows[f'{f}/{width}/{kind}'] = [n, n-1, n.bit_length()-1, n*size, (n+1)*size]
    return rows


def main():
    folder = Path(__file__).resolve().parent
    d = json.loads((folder.joinpath('parameters.json')).read_bytes())
    g = blocks()
    g.update({f'outer{n}': outer(n) for n in (2, 3, 4, 6)})
    g.update(radix4=butterfly_graph(False), fused=butterfly_graph(True))
    for family in ['Plonky3', 'HorizenLabs']:
        for name, diag in d[family].items():
            g[family+'/'+name] = internal(diag, P[name[0]])
    s = {name: schedules(q, bits, exact, d['zetas'][kind])
         for name, q, bits, exact, kind in [
             ('uniform', 3329, 7, False, 'kyber'), ('specific', 3329, 7, True, 'kyber'),
             ('signature', 8380417, 8, True, 'dilithium')]}
    payload = dict(primes=P, circuits=g, scalars=constants(d), inverse=s, capacity=capacities(),
                   reducers=[[3329, 17, 7, 65536, -3327, 1441, 20159, 26],
                             [8380417, 1753, 8, 4294967296, 58728449, 41978, 1, 23]])
    (folder.joinpath('certificates.json')).write_text(json.dumps(payload, sort_keys=True,
                                                         separators=(',', ':'))+'\n')


if __name__ == '__main__':
    main()
