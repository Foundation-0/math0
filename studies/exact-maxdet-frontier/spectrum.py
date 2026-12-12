"""Produce Gram spectra using rational orthogonal sums and small Schur blocks."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, combinations, product
from math import lcm, isqrt, prod
from pathlib import Path
import subprocess
import sys


def partitions(n, limit=None):
    if n == 0:
        yield ()
    for m in range(min(n, limit or n), 0, -1):
        for tail in partitions(n - m, m):
            yield (m,) + tail


def block_det(n, r):
    a = n - 3
    b = [a + 4 * m for m in r]
    d = a ** (sum(r) - len(r)) * prod(b)
    return d - sum(m * (d // t) for m, t in zip(r, b))


def diagonal(n, r, changes):
    # Orthogonal contrasts, then the form on indicator vectors of cells.
    odd = n % 2
    a = n - 2 - odd
    if not changes:
        # Border the odd form by one rational square and eliminate the
        # diagonal-plus-block part first. The extra square changes no sign.
        b = [a + (4 if odd else 2) * m for m in r]
        values = [a * j * (j + 1) for m in r for j in range(1, m)]
        values.extend(m * t for m, t in zip(r, b))
        d = a ** (n - len(r)) * prod(b)
        if odd:
            rem = block_det(n, r)
            values.append(d * rem)  # rem/d up to rational squares
            d = rem
        return d, values
    # An edit splits off each affected point. Equal edited neighbourhoods
    # can also be grouped, which keeps dense signed examples inexpensive.
    labels = [i for i, m in enumerate(r) for _ in range(m)]
    mat = [[(3 if odd else 2) if u == v else -odd for v in labels] for u in labels]
    for i, j, value in changes:
        mat[i][j] = mat[j][i] = value
    rows = Counter(map(tuple, mat))
    cells = list(rows)
    size = list(rows.values())
    reps = [mat.index(list(row)) for row in cells]
    k = len(cells)
    c = [[Q(size[i] * size[j] * cells[i][reps[j]] + (a * size[i] if i == j else 0))
          for j in range(k)] for i in range(k)]
    values = [a * j * (j + 1) for m in size for j in range(1, m)]
    d = Q(a ** (n - k), prod(size))
    while c:
        last = c.pop()
        t = last.pop()
        if t <= 0:
            return 0, []
        values.append(t.numerator * t.denominator)
        d *= t
        for i, row in enumerate(c):
            row.pop()
            if last[i]:
                factor = last[i] / t
                for j in range(i + 1):
                    row[j] -= factor * last[j]
                    c[j][i] = row[j]
    if d.denominator != 1:
        raise ArithmeticError("integrality")
    return int(d), values


@lru_cache(maxsize=8192)
def support(n):
    # Residues in this finite corpus are small after the smooth part.
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
        if p > 5000000:
            raise ArithmeticError(f"trial division budget for {n}")
    if n > 1:
        factors.append(n)
    return tuple(factors)


@lru_cache(maxsize=65536)
def unit(t, p):
    e = 0
    while t % p == 0:
        t //= p
        e += 1
    if p == 2:
        return e, (t - 1) // 2, (t*t - 1) // 8
    return e, int(pow(t, (p-1)//2, p) != 1), 0


def hasse(diag, p):
    # Bilinearity lets us pair each entry with the product so far.
    v = u = w = exponent = 0
    for d in diag:
        t, y, z = unit(d, p)
        if p == 2:
            exponent += u*y + v*z + t*w
        else:
            exponent += v*t*((p-1)//2) + u*t + v*y
        v, u, w = v+t, u+y, w+z
    return -1 if exponent % 2 else 1


def join(xs):
    return ','.join(map(str, xs)) or '-'


def key(n, r, edits):
    return f"{n} {join(r)} {join(':'.join(map(str, t)) for t in edits)}"


def record(n, r, edits=()):
    d, diag = diagonal(n, r, edits)
    if not d:
        return None
    places = support(2*d)
    bad = [p for p in places if hasse(diag, p) < 0]
    if len(bad) % 2:
        raise ArithmeticError("reciprocity")
    root = isqrt(d)
    status = ('N' if root*root != d else 'D' if root % (1 << (n-1))
              else 'H' if bad else 'P')
    return f"{key(n, r, edits)} {d} {join(places)} {join(bad)} {status}"


def bases():
    for n in (11, 15, 19, 23, 27):
        for r in partitions(n):
            yield n, r, ()
    for n in (22, 34, 58):
        for q in range(1, n//2 + 1):
            yield n, (n-q, q), ()



@lru_cache(None)
def choices(n, m):
    # One cell of the border, modulo permutations inside the cell.
    a = n - 3
    b = a + 4*m
    allowed = [x for x in range(2-n, n, 4) if x*x < 3*n]
    out = []
    for v in combinations_with_replacement(allowed, m):
        t = sum(v)
        cost = b * sum(x*x for x in v) - 4*t*t
        if cost < 3*a*b:
            out.append((cost, t, v))
    return sorted(out)


def borders(n, r, det, threshold):
    # Keep precisely det(G)>threshold, with threshold >= (n-3) max det(M).
    # Q = [h * cost + a * shift^2]/(a*h*L).
    a = n-3
    b = tuple(a + 4*m for m in r)
    L = lcm(*b)
    scale = [L//t for t in b]
    h = L - sum(m * f for m, f in zip(r, scale))
    den = a*h*L
    options = [choices(n, m) for m in r]
    remaining = [0]*(len(r)+1)
    for i in reversed(range(len(r))):
        remaining[i] = remaining[i+1] + options[i][0][0] * scale[i]
    limit = ((n*det-threshold)*den - 1)//det
    path = []

    def walk(i, cost, shift, start):
        if i == len(r):
            score = h*cost + a*shift*shift
            if score <= limit:
                value, rem = divmod((n*den-score)*det, den)
                if rem:
                    raise ArithmeticError("border integrality")
                yield value, tuple(path)
            return
        for j in range(start, len(options[i])):
            c, t, v = options[i][j]
            acc = cost + c*scale[i]
            if h*(acc + remaining[i+1]) > limit:
                break
            path.append(v)
            same = i+1 < len(r) and r[i+1] == r[i]
            yield from walk(i+1, acc, shift+t*scale[i], j if same else 0)
            path.pop()
    yield from walk(0, 0, 0, 0)


def is_block(vs):
    return all(len(set(v)) == 1 and v[0] in (-1, 3) for v in vs) and sum(v[0]==3 for v in vs) <= 1


def edge_list(vs, n):
    return tuple((i, n-1, x) for i, x in enumerate(t for v in vs for t in v) if x != -1)


def bitrows(n, r, edits):
    rows = []
    for m in r:
        rows.extend([((1 << m) - 1) << len(rows)] * m)
    for i, j, val in edits:
        if val not in (-1, 3):
            return None
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i
    return tuple(rows)


def from_bits(rows):
    n = len(rows)
    return n, (1,)*n, tuple((i,j,3) for i,j in combinations(range(n),2) if (rows[i]>>j)&1)


def penalty(n, d, T, b):
    return int(d - b*(d-T)/(n-3) - b*b*d/(4*(n*n-9)))


def relabel(rows):
    # Reduce repeated work. Each key is a literal permutation of the matrix.
    n = len(rows)
    colors = [x.bit_count() for x in rows]
    for _ in range(3):
        sig = [(colors[i], tuple(sorted(c for j,c in enumerate(colors) if x>>j&1)))
               for i,x in enumerate(rows)]
        codes = {x:j for j,x in enumerate(sorted(set(sig)))}
        colors = [codes[x] for x in sig]
    left = (1<<n)-1
    order = []
    while left:
        root = min((i for i in range(n) if left>>i&1),key=lambda i: colors[i])
        old, comp = 0, 1<<root
        while old != comp:
            old = comp
            for i,x in enumerate(rows):
                if old>>i&1:
                    comp |= x
        left ^= comp
        order.extend(sorted((i for i in range(n) if comp>>i&1),
                            key=lambda i:(colors[i], rows[i])))
    return tuple(sum(1<<j for j,k in enumerate(order) if rows[i]>>k&1) for i in order)


def corrections(rows,d,groups):
    # G=aI+ZBZ^t. On cell-constant vectors its action is aI+B diag(m).
    # Solve (aI+B diag(m)) E = -B, then G^-1=(I+Z E Z^t)/a.
    a = len(rows)-3
    h = len(groups)
    left = []
    for i,g in enumerate(groups):
        row = [4*((rows[g[0]]>>f[0])&1)-1 for f in groups]
        left.append([len(groups[j])*v + a*(i==j) for j,v in enumerate(row)]
                    + [-v for v in row])
    prev = 1
    for i, x in enumerate(left):
        pivot = x[i]
        for j,y in enumerate(left):
            if i != j:
                z = y[i]
                for k in range(i+1,2*h):
                    y[k] = (pivot*y[k]-z*x[k])//prev
        prev = pivot
    if prev*a**(len(rows)-h) != d:
        raise ArithmeticError("cell inverse")
    return [[t*d//(prev*a) for t in u[h:]] for u in left]


def predecessors(rows, d, T, cut):
    n = len(rows)
    a = n-3
    if penalty(n,d,T,Q(16,n)) <= cut:
        return
    labels = {}
    for i,x in enumerate(rows):
        labels.setdefault(x,[]).append(i)
    groups = sorted(labels.values(),key=len,reverse=True)
    p = corrections(rows,d,groups)
    for h,group in enumerate(groups):
        if len(group)<2:
            break
        i,j = group[:2]
        M = p[h][h]+d//a
        R = (2*a*M - d)//(a*a)
        limit = 0
        for k in range(1,n-1):
            z,t = 16*k, n+3*(k-1)
            if 4*a*t*t*(d-cut) <= 4*z*t*(d-a*M)+a*z*z*R:
                break
            limit = k
        if not limit:
            continue
        bins = [g for g in range(len(groups)) if g!=h or len(group)>2]
        width = [len(groups[g])-2*(h==g) for g in bins]
        # A subset of shifts changes the determinant by a quadratic
        # polynomial in its counts x_g in interchangeable cells.
        delta = [-4 if rows[i]>>groups[g][0]&1 else 4 for g in bins]
        linear = [2*v*p[h][g] - 16*M//a for v,g in zip(delta,bins)]
        quad = [[v*w*(p[h][g]*p[h][l]-M*p[g][l])//d
                 for w,l in zip(delta,bins)] for v,g in zip(delta,bins)]
        # The following exact divisibility checks are specific to this catalogue. In a
        # parent with a twin, d/a is integral but M/a need not be.
        if d%a or M%a or any(v*w*(p[h][g]*p[h][l]-M*p[g][l])%d
                              for v,g in zip(delta,bins) for w,l in zip(delta,bins)):
            raise ArithmeticError("polynomial denominator")
        m = len(bins)
        selected = [0]*m
        # Majorize a future positive cross term by assigning its full
        # possible contribution to the earlier variable.
        reward = [sum(max(0,2*quad[g][j])*width[j] for j in range(g+1,m)) for g in range(m)]
        def walk(pos, slopes, k, cur):
            if pos==m or k==limit:
                if not k or not cut < cur < d:
                    return
                z = list(rows)
                for g,u in enumerate(selected[:pos]):
                    for l in groups[bins[g]][-u:] if u else ():
                        z[i] ^= 1<<l
                        z[l] ^= 1<<i
                if any((x>>l)&1 and (x^z[l]).bit_count()>k
                       for b,x in enumerate(z) for l in range(b)):
                    return
                yield relabel(z),cur
                return
            bound = cur
            for j in range(pos,m):
                bound += max(0,slopes[j]+reward[j]+max(0,quad[j][j])*width[j])*width[j]
            if bound<=cut:
                return
            selected[pos]=0
            yield from walk(pos+1,slopes,k,cur)
            for x in range(1,min(width[pos],limit-k)+1):
                selected[pos]=x
                value = cur+x*(slopes[pos]+x*quad[pos][pos])
                upd = slopes.copy()
                for v in range(pos+1,m):
                    upd[v] += 2*x*quad[pos][v]
                yield from walk(pos+1,upd,k+x,value)
        yield from walk(0,linear,0,d)


def odd(n):
    top = max(block_det(n,r) for r in partitions(n))
    minors = [(block_det(n,r), r) for r in partitions(n-1)]
    T = (n-3)*max(minors)[0]
    maximum = T
    count = 0
    squares = []
    for d,r in minors:
        if n*d <= T:
            continue
        for value, vs in borders(n, r, d, T):
            if not is_block(vs):
                count += 1
                maximum = max(maximum,value)
                if isqrt(value)**2 == value:
                    squares.append((n,r+(1,),edge_list(vs,n),value))
    cut = penalty(n, maximum, T, 4 + Q(4*(n-2),n+3*(n-3)))
    chosen = {11:320, 15:25515, 19:3411968, 23:698900000, 27:202300000000}
    goal = (chosen[n] << (n-1))**2
    if cut > goal:
        raise ArithmeticError("large entry gap")
    cut = goal
    if cut < T:
        raise ArithmeticError("gap")
    todo = {}
    initial = []
    for d,r in minors:
        if n*d <= cut:
            continue
        for value, vs in borders(n, r, d, cut):
            if not is_block(vs):
                spec = n,r+(1,),edge_list(vs,n)
                initial.append((*spec,value))
                rows = bitrows(*spec)
                if rows is None:
                    raise ArithmeticError("large border")
                todo[relabel(rows)] = value
    seen = set(todo)
    extra = []
    while todo:
        rows,d = todo.popitem()
        for a, value in predecessors(rows, d, T, cut):
            if a not in seen:
                seen.add(a)
                todo[a] = value
                extra.append((*from_bits(a),value))
    return (n, top, T//(n-3), maximum, count, len(squares)), initial+extra, squares, chosen[n]


def placements(r, width):
    # Ordered distinct endpoints, introducing equivalent blocks in order.
    base = [sum(r[:j]) for j in range(len(r))]
    used = [0] * len(r)

    def assign(points):
        if len(points) == width:
            yield points
            return
        for j,m in enumerate(r):
            if used[j] == m or (not used[j] and j and r[j-1] == m and not used[j-1]):
                continue
            pair = (j, base[j] + used[j])
            used[j] += 1
            yield from assign(points + (pair,))
            used[j] -= 1
    yield from assign(())


def perturbed(n):
    top = max(block_det(n,r) for r in partitions(n))
    for r in partitions(n):
        if block_det(n,r) != top:
            continue
        for w, pairs in [(2,[(0,1)]), (3,[(0,1),(0,2)]), (4,[(0,1),(2,3)])]:
            for points in placements(r, w):
                edges = []
                for u,v in pairs:
                    (a,i),(b,j) = points[u], points[v]
                    old = 3 if a == b else -1
                    values = range(2-n,n,4) if w == 2 else (old-4,old+4)
                    edges.append([(min(i,j),max(i,j),val) for val in values if val != old])
                for changes in product(*edges):
                    yield n,r,tuple(sorted(changes))


def signed_cells(n):
    # All unordered pairs of subcell sizes making a negative rectangle
    # inside one of two equal parity classes.
    h = n//2
    for s in range(1,h):
        for t in range(1,min(s,h-s)+1):
            yield n,(h,h),tuple((i,j,-2) for i in range(s) for j in range(s,s+t))


def even_cases():
    cmd = [sys.executable, '-I', '-B', 'bounds.py', '--cases']
    for line in subprocess.check_output(cmd, text=True).splitlines():
        n,parts,edits = line.split()
        changes = () if edits == '-' else tuple(tuple(map(int,t.split(':'))) for t in edits.split(','))
        yield int(n),tuple(map(int,parts.split(','))),changes


def witnesses(path):
    for line in Path(path).read_text('ascii').splitlines():
        order,scaled,raw = line.split()
        n = int(order)
        cols = [raw[i::n] for i in range(n)]
        odd = [v.count('-')%2 for v in cols]
        if n%2:
            r = (1,)*n
            ids = range(n)
        else:
            m = sum(odd)
            r = max(m,n-m), min(m,n-m)
            ids = sorted(range(n), key=lambda i: odd[i] == (m < n-m))
        edits = []
        for i,j in combinations(range(n),2):
            a,b = ids[i],ids[j]
            dot = n - 2*sum(x!=y for x,y in zip(cols[a],cols[b]))
            if n%2:
                dot *= (-1)**(odd[a]+odd[b])
                old = -1
            else:
                old = 2 if odd[a]==odd[b] else 0
            if dot != old:
                edits.append((i,j,dot))
        yield n,r,tuple(edits),(int(scaled) << (n-1))**2


def write(out):
    saved = {}
    counts = Counter()
    excluded = Counter()

    def add(group, n, r, changes, expected=None):
        k = key(n,r,changes)
        if k not in saved:
            data = record(n,r,changes)
            if not data:
                if expected or group != 'perturbations':
                    raise ArithmeticError(k)
                excluded[n] += 1
                saved[k] = None
                return
            saved[k] = data
            counts[n,group,data[-1]] += 1
        data = saved[k]
        if expected and int(data.split()[3]) != expected:
            raise ArithmeticError(k)
        return data

    for case in bases():
        add('base', *case)
    for case in even_cases():
        add('even', *case)
    for n in (22,34,58):
        for case in signed_cells(n):
            add('rectangles', *case)

    inventory = []
    high = set()
    with (out/'borders.txt').open('w',encoding='ascii') as f:
        for n in (11,15,19,23,27):
            summary,closure,squares,cut = odd(n)
            print(*summary,file=f)
            for spec in closure:
                high.add(f"{n} {spec[-1]}")
                add('closure',*spec)
            for spec in squares:
                add('border',*spec)
                inventory.append(f"{n} {join(spec[1][:-1])} {spec[-1]}")
            for case in perturbed(n):
                add('perturbations',*case)
            maximum = max([cut] + [isqrt(int(line.split()[3]))>>(n-1)
                                    for line in saved.values()
                                    if line and line.startswith(f'{n} ') and line[-1]=='P'])
            print(n, 'rounded',isqrt(summary[1])>>(n-1), 'cut',cut, 'before row tests', maximum,
                  'extensions',len(closure),'distinct',sum(x.startswith(f'{n} ') for x in high))
    for path in ('hunt.txt','controls.txt'):
        for spec in witnesses(path):
            if add('witness',*spec)[-1]!='P':
                raise ArithmeticError("sign Gram")
    for name,lines in [('squares',sorted(inventory)),('high',sorted(high)),
                       ('gram',[x for x in saved.values() if x])]:
        (out/(name+'.txt')).write_text(''.join(x+'\n' for x in lines),encoding='ascii')
    print("order family N D H P")
    for n,group in sorted(set((n,g) for n,g,s in counts)):
        print(n,group,*(counts[n,group,s] for s in 'NDHP'))
    print("nonpositive perturbations",sorted(excluded.items()))


def independent_graphs(path):
    # Translate the square adjacencies emitted by the C enumeration.
    seen = 0
    for line in Path(path).read_text('ascii').splitlines():
        order, bits = line.split()
        n = int(order)
        if n not in (11,15,19,23,27) or len(bits)!=n*n or set(bits)-{'0','1'}:
            raise ValueError('bad graph')
        if any(bits[i*n+i]!='0' for i in range(n)) or any(
                bits[i*n+j]!=bits[j*n+i] for i,j in combinations(range(n),2)):
            raise ValueError('bad adjacency')
        changes = tuple((i,j,3) for i,j in combinations(range(n),2) if bits[i*n+j]=='1')
        row = record(n,(1,)*n,changes)
        if not row or row[-1] not in 'HP':
            raise ValueError('unexpected square')
        print(row)
        seen += 1
    if not seen:
        raise ValueError('empty graph file')


if __name__ == '__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--cross':
        independent_graphs(sys.argv[2])
    elif len(sys.argv)==2:
        write(Path(sys.argv[1]))
    else:
        sys.exit('usage: spectrum.py OUTPUT_DIRECTORY | --cross FILE')
