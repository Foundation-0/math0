"""Search binary decompositions of the 2x2x2 matrix multiplication tensor (mod 2) reachable by
random flips from Strassen/standard, for one that is mod-4 BLOCKED with mu_1 >= 2 (every
nonzero p in F2^4 excluded).  Exact F2 arithmetic with Python ints."""
import itertools, random, sys, json
a = b = c = 4
def T222():
    T = [0]*64
    for i in range(2):
        for j in range(2):
            for l in range(2):
                T[((i*2+j)*4 + (j*2+l))*4 + (i*2+l)] += 1
    return T
T = T222()
def ev(terms):
    F = [0]*64
    for u, v, w in terms:
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    F[(i*4+j)*4+k] += u[i]*v[j]*w[k]
    return F
def bits(x): return [x >> i & 1 for i in range(4)]
def analyse(terms):
    F = ev(terms)
    if any((f-t) % 2 for f, t in zip(F, T)): return None
    bvec = sum(1 << x for x in range(64) if ((F[x]-T[x])//2) % 2)
    cols = []
    for u, v, w in terms:
        for i in range(4): cols.append(sum(1 << ((i*4+j)*4+k) for j in range(4) for k in range(4) if v[j] and w[k]))
        for j in range(4): cols.append(sum(1 << ((i*4+j)*4+k) for i in range(4) for k in range(4) if u[i] and w[k]))
        for k in range(4): cols.append(sum(1 << ((i*4+j)*4+k) for i in range(4) for j in range(4) if u[i] and v[j]))
    piv = {}
    def red(x):
        while x:
            h = x.bit_length()-1
            if h not in piv: return x
            x ^= piv[h]
        return 0
    def add(x):
        x = red(x)
        if x: piv[x.bit_length()-1] = x
    for col in cols: add(col)
    if red(bvec) == 0: return ('liftable', 0)
    base = dict(piv)
    excluded = 0
    for p in range(1, 16):
        piv.clear(); piv.update(base)
        for m in range(16):
            add(sum(1 << ((i*16)+m) for i in range(4) if p >> i & 1))
        if red(bvec) != 0: excluded += 1
    return ('blocked', excluded)
# Strassen over Z, reduce mod 2; flatten A=(a11,a12,a21,a22) index i*2+j etc.
def vec(*idx): return [1 if t in idx else 0 for t in range(4)]
strassen = [(vec(0,3), vec(0,3), vec(0,3)), (vec(2,3), vec(0), vec(2,3)), (vec(0), vec(1,3), vec(1,3)),
            (vec(3), vec(2,0), vec(2,0)), (vec(0,1), vec(3), vec(1,0)), (vec(2,0), vec(0,1), vec(3)),
            (vec(1,3), vec(2,3), vec(0))]
# output index convention c = i*2+l ; Strassen's C terms adapt: just accept any mod-2 decomposition found
std = [(vec(i*2+j), vec(j*2+l), vec(i*2+l)) for i in range(2) for j in range(2) for l in range(2)]
print('standard', analyse(std))
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def flip(terms):
    terms = [tuple(list(f) for f in t) for t in terms]
    R = len(terms)
    for _ in range(200):
        r, s = rng.sample(range(R), 2); m = rng.randrange(3)
        if terms[r][m] == terms[s][m]:
            o1, o2 = [(1, 2), (0, 2), (0, 1)][m]
            # u (x) v (x) w + u (x) v' (x) w'  ->  u (x) (v+v') (x) w + u (x) v' (x) (w'+w)   (mod 2)
            v, v2, w, w2 = terms[r][o1], terms[s][o1], terms[r][o2], terms[s][o2]
            nv = [(x+y) % 2 for x, y in zip(v, v2)]; nw2 = [(x+y) % 2 for x, y in zip(w2, w)]
            tr = list(terms[r]); ts = list(terms[s]); tr[o1] = nv; ts[o2] = nw2
            terms[r] = tuple(tr); terms[s] = tuple(ts)
            terms = [t for t in terms if all(any(f) for f in t)]
            return terms
    return terms
def plus(terms):
    # rank increase: split a term u(x)v(x)w = u(x)v(x)w' + u(x)v(x)(w+w')
    terms = [tuple(list(f) for f in t) for t in terms]
    r = rng.randrange(len(terms)); w2 = [rng.randrange(2) for _ in range(4)]
    u, v, w = terms[r]; w3 = [(x+y) % 2 for x, y in zip(w, w2)]
    if any(w2) and any(w3): terms[r] = (u, v, w2); terms.append((u, v, w3))
    return terms
found = None
cur = std
for step in range(200000):
    cur = flip(cur)
    if len(cur) < 8 and rng.random() < 0.3: cur = plus(cur)
    if len(cur) > 9: cur = std
    res = analyse(cur)
    if res and res[0] == 'blocked' and res[1] == 15:
        found = cur; break
print('steps', step, 'rank', len(found) if found else None)
if found:
    print('analysis', analyse(found))
    with open('toy222.json', 'w') as fh:
        json.dump([[list(f) for f in t] for t in found], fh)
