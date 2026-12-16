"""Standalone exact certificates. All dimensions here count slots unless labeled otherwise."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb, lcm
from pathlib import Path
import json


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def dot(a, b):
    check(len(a) == len(b), "inner product shape")
    return sum(x*y for x, y in zip(a, b))


def digest(x):
    return sha256(x).hexdigest()


def encode(data):
    def rational(x):
        if not isinstance(x, Q):
            raise TypeError(type(x).__name__)
        return str(x)
    return (json.dumps(data, default=rational, sort_keys=True, separators=(",", ":")) + "\n").encode()


def inverse(a):
    n = len(a)
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x - rows[i][j]*v for x, v in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


# Six-group integer obstruction. Columns are in counterclockwise order from the first quadrant.
CUTS = [
    (305, 0, 0, 0, 0, 0), (-471, 0, 0, 0, 0, 0),
    (0, 915, 0, 0, 0, 0), (0, -239, 0, 0, 0, 0),
    (1117, 625, -90, -338, 55, 0), (704, 394, 693, 411, 176, 0),
    (112, -140, -385, -20, 985, 0), (484, 1661, 484, 0, 218, 0),
    (905, 494, -41, 346, 77, 0), (187, -37, 187, 0, 842, 0),
    (824, 472, 824, 0, 123, 0), (493, 80, -513, -654, -275, 0),
    (200, -65, 200, 0, -207, 0),
]
PERMS = ((0, 1, 2, 3, 4, 5), (2, 1, 0, 5, 4, 3),
         (5, 4, 3, 2, 1, 0), (3, 4, 5, 0, 1, 2))


def harmonics():
    # Order 1, Re z^k, Im z^k, k=1..6. Omit Re z^6 during interpolation.
    a, b = Q(231, 281), Q(160, 281)
    check(a*a + b*b == 1 and b/(1+a) == Q(5, 16), "angular split")
    nodes = [(a,b), (0,1), (-a,b), (-a,-b), (0,-1), (a,-b)]
    ev = []
    for x, y in nodes:
        row, der = [1], [0]
        u, v = 1, 0
        for k in range(1, 7):
            u, v = x*u-y*v, y*u+x*v
            row += [u, v]
            der += [-k*v, k*u]
        ev.extend([row, der])
    inv = inverse([r[:11]+r[12:] for r in ev])
    forms = []
    for j in range(6):
        coeff = [r[2*j] for r in inv]
        coeff.insert(11, Q(0))
        check([dot(r, coeff) for r in ev] == [int(i == 2*j) for i in range(12)], "Hermite data")
        forms.append(coeff)
    check([sum(col) for col in zip(*forms)] == [1]+[0]*12, "partition of unity")
    c = a*a - b*b
    h = [Q(1,2)-c+c*c, 0, 0, Q(3,4)-2*c+c*c, 0, 0, 0, Q(1,2)-c,
         0, 0, 0, Q(1,4), 0]
    check(all(dot(h, r) == 0 for r in ev), "loss contact")
    for p, (sx, sy) in zip(PERMS, ((1,1), (-1,1), (1,-1), (-1,-1))):
        signs = [1]
        for k in range(1, 7):
            signs += [sx**k, sx**(k-1)*sy]
        for j in range(6):
            check([s*x for s,x in zip(signs, forms[j])] == forms[p[j]], "reflection")
        check([s*x for s,x in zip(signs, h)] == h, "loss invariance")
    return c, forms, h


def angle_polynomials():
    # Multiply by (1+t^2)^6, using z=r(1+it)^2/(1+t^2).
    rows = []
    for k in range(7):
        for part in range(1 if k == 0 else 2):
            p = [0]*13
            for j in range(part, 2*k+1, 2):
                for s in range(7-k):
                    p[j+2*s] += (-1)**(j//2)*comb(2*k,j)*comb(6-k,s)
            rows.append(p)
    return rows


def bernstein_powers(n, lo, hi, den):
    # Coefficients of (lo + (hi-lo) x)^k / den^k in degree n,
    # with the common positive multiplier den^n lcm_j C(n,j).
    scale = lcm(*(comb(n,j) for j in range(n+1)))
    return [[sum(comb(k,j)*lo**(k-j)*(hi-lo)**j*comb(i,j)*(scale//comb(n,j))
                  for j in range(min(i,k)+1))*den**(n-k)
             for k in range(n+1)] for i in range(n+1)]


def halve_grid(grid):
    # de Casteljau in the first coordinate, every control scaled by 2^degree
    d = len(grid)-1
    left, right = [], []
    for j in range(d+1):
        left.append([x << (d-j) for x in grid[0]])
        right.append([x << (d-j) for x in grid[-1]])
        grid = [[x+y for x,y in zip(a,b)] for a,b in zip(grid,grid[1:])]
    return left, right[::-1]


def cover_disk(forms, h, cuts):
    # Each box has one label for all cuts. Each grid row holds 13 angular
    # controls of eight functions (denominator, 1000 H and the six G_j).
    weights = [[Q(1)]+[Q(0)]*12, [1000*x for x in h]] + forms
    mult = lcm(*(Q(x).denominator for row in weights for x in row))
    w = [[int(x*mult) for x in row] for row in weights]
    radial = bernstein_powers(6, 0, 1, 1)
    polys = angle_polynomials()
    leaves = []

    def prove(table, depth):
        # These controls determine exactly which labels can work on the box.
        allowed = [0,1,2,3,4,5]
        controls = [row[j:j+8] for row in table for j in range(0,104,8)]
        for l in cuts:
            a,b,c,d,e,f = l
            def slack(v):
                return a*v[2]+b*v[3]+c*v[4]+d*v[5]+e*v[6]+f*v[7]-v[1]
            lo = min(l[i] for i in allowed)
            hi = max(l[i] for i in allowed)
            for v in controls:
                s = slack(v)
                if s > lo*v[0]:
                    if s > hi*v[0]:
                        allowed = []
                        break
                    allowed = [i for i in allowed if l[i]*v[0] >= s]
                    lo = min(l[i] for i in allowed)
            if not allowed:
                break
        if allowed:
            leaves.append((depth,allowed[0]))
            return
        check(depth < 32, "uncovered disk box")
        if depth % 2 == 0:
            for half in halve_grid(table):
                prove(half, depth+1)
        else:
            trans = [[x for row in table for x in row[j:j+8]] for j in range(0,104,8)]
            for half in halve_grid(trans):
                prove([[x for col in half for x in col[i:i+8]] for i in range(0,56,8)], depth+1)

    for lo, hi in [(0,5), (5,16)]:
        theta = [[dot(p, row) for p in polys] for row in bernstein_powers(12, lo, hi, 16)]
        table = []
        for r in radial:
            row = []
            for t in theta:
                mon = [v*r[(j+1)//2] for j,v in enumerate(t)]
                chunk = [dot(f,mon) for f in w]
                check(chunk[0] > 0 and sum(chunk[2:]) == chunk[0], "positive denominator")
                row += chunk
            table.append(row)
        prove(table,0)
    check(sum(Q(1,2**d) for d,i in leaves) == 2, "partition mass")
    return dict(leaves=len(leaves),max_depth=max(d for d,i in leaves),
                tree_sha256=digest(encode(leaves)),labels=leaves)


def multiply_linear(p, a, b):
    out = [0]*(len(p)+1)
    for j,x in enumerate(p):
        out[j] += a*x
        out[j+1] += b*x
    return out


def complex_factor(pair, t, u, v):
    # Multiply by t(1+Y)+i(u+vY) in Gaussian integers.
    p,q = pair
    x = [a-b for a,b in zip(multiply_linear(p,t,t),multiply_linear(q,u,v))]
    y = [a+b for a,b in zip(multiply_linear(p,u,v),multiply_linear(q,t,t))]
    return x,y


def independent_cover_replay(tree, forms, h, cuts):
    # Reconstruct boxes from leaf depths only. Bypass both Bernstein conversion
    # and subdivision arithmetic by a rational substitution using two half-lines.
    scale = lcm(*(Q(x).denominator for row in forms+[h] for x in row))
    g = [[int(x*scale) for x in row] for row in forms]
    loss = [int(x*scale) for x in h]
    boxes = []

    def unpack(a,b,c,d,depth):
        j = len(boxes)
        check(j<len(tree["labels"]), "cover ended early")
        next_depth,label = tree["labels"][j]
        check(depth<=next_depth and 0<=label<6, "invalid tree")
        if depth==next_depth:
            boxes.append((a,b,c,d,label))
        elif depth%2:
            unpack(a,b,c,(c+d)/2,depth+1)
            unpack(a,b,(c+d)/2,d,depth+1)
        else:
            unpack(a,(a+b)/2,c,d,depth+1)
            unpack((a+b)/2,b,c,d,depth+1)

    unpack(Q(0),Q(1),Q(0),Q(5,16),0)
    unpack(Q(0),Q(1),Q(5,16),Q(1),0)
    check(len(boxes)==len(tree["labels"])==41,"incomplete tree")
    total,zeros = 0,0
    for a,b,c,d,label in boxes:
        r = lcm(a.denominator,b.denominator)
        t = lcm(c.denominator,d.denominator)
        A,B,C,D = map(int,(a*r,b*r,c*t,d*t))
        blocks = []
        for k in range(7):
            p = [1]
            w = ([1],[0])
            for j in range(6):
                p = multiply_linear(p,A,B) if j<k else multiply_linear(p,r,r)
            for j in range(12):
                sign = 1 if j<6+k else -1
                w = complex_factor(w,t,sign*C,sign*D)
            for part in range(1+int(k!=0)):
                blocks.append([i*j for i in p for j in w[part]])
        for l in cuts:
            coeff = [1000*loss[k]-sum(x*f[k] for x,f in zip(l,g)) for k in range(13)]
            coeff[0] += l[label]*scale
            for row in zip(*blocks):
                v = sum(x*y for x,y in zip(coeff,row))
                check(v>=0,"negative homogeneous coefficient")
                total += 1
                zeros += int(v==0)
    check((total,zeros)==(149240,240),"homogeneous contact count")
    return dict(tested=total,zeros=zeros)


def integer_obstruction():
    c, forms, h = harmonics()
    cuts = sorted({tuple(row[i] for i in p) for row in CUTS for p in PERMS})
    check(all(tuple(row[i] for i in p) in cuts for row in cuts for p in PERMS), "cuts orbit")
    tree = cover_disk(forms, h, cuts)
    tree["homogeneous_replay"] = independent_cover_replay(tree,forms,h,cuts)
    moment = [143,0,0,-8,0,0,0,-32,0,0,0,-128,0]
    m, loss = [dot(g,moment) for g in forms], dot(h,moment)
    check(loss > 0, "143 must pass continuous bound at contact")
    offsets = [dot(l,m)-1000*loss for l in cuts]
    choices = []
    for i in range(6):
        single = [(l[i],v) for l,v in zip(cuts,offsets) if l[i] and sum(bool(t) for t in l)==1]
        choices.append([k for k in range(144) if all(a*k>=v for a,v in single)])
    total = 0
    worst = None
    for ks in product(*choices):
        if sum(ks) != 143:
            continue
        total += 1
        deficit = max(v-dot(l,ks) for l,v in zip(cuts,offsets))
        check(deficit>0, f"surviving integer vector {ks}")
        if worst is None or deficit < worst[0]:
            worst = (deficit,ks)
    check(total>0, "vacuous lattice test")
    return dict(c=c,m=m,H=loss,cuts=cuts,forms=forms,h=h,cover=tree,
                ranges=choices,vectors=total,min_rejection=worst)


# Low-to-high scalar coefficients, full products for the small disk witnesses.
def mul(f, g):
    res = [Q(0)]*(len(f)+len(g)-1)
    for j,x in enumerate(f):
        if x:
            for k,y in enumerate(g):
                if y:
                    res[j+k] += x*y
    return res


def power(f, m, keep=None):
    ans = [Q(1)]
    while m:
        if m & 1:
            ans = mul(ans, f)[:keep]
        m //= 2
        if m:
            f = mul(f, f)[:keep]
    return ans


def disk_witnesses():
    # Polynomials in w=z^2. Each witness includes both signs of every square root.
    r = Q(4027,1000)
    a = Q(3123303,5000000)
    x = (42+2*a-2*r)/100
    v = (100-2*r*r-42-2*a*a)/2-100*x*x
    b = (42+2*a**3-2*r**3+3*100*x)/4-100*x**3-3*x*v
    pts = [Q(-1,4), Q(-1,100), Q(1,100), Q(1,4)]
    vals = [t**3-v*t/8-b/12 for t in pts]
    check(all(p*q<0 for p,q in zip(vals,vals[1:])), "three distinct real deviations")
    check(0<a<1 and -1<x+pts[0]<x+pts[-1]<1, "interior cosines")
    # Product of the last three quadratics using the monic deviation cubic.
    base = [1,-2*x/r,1/r**2]
    last = power(base,3)
    for j,y in enumerate(base):
        last[j+2] -= (v/8)*(2/r)**2*y
    last[3] -= (b/12)*(2/r)**3
    q7 = mul(mul(mul(power([1,1/r],21),[1,a/r]),power(base,22)),last)
    check(len(q7)==73 and q7[:4]==[1]*4, "d7 inverse series")
    # Exact critical r^2=81/5 at 36 middle points. At r=4 all 36 are strictly interior.
    q5 = power([1,Q(1,9),Q(5,81)],9)
    check(len(q5)==19 and q5[:3]==[1]*3 and Q(1,9)**2<4*Q(5,81), "d5 inverse series")
    check(35**2 < 2*4**2*(35+4) and 36**2==2*Q(81,5)*40 and Q(81,5)<r*r<Q(180,11),
          "d5 critical mass")
    q3 = power([1,Q(1,5)],5)
    check(q3[:2]==[1,1] and len(q3)==6 and 4<r<5, "d3 first phase")
    for d,q in ((3,q3),(5,q5),(7,q7)):
        m = (d-1)//2
        check(mul(q,[1,-1])[:m+1]==[1]+[0]*m, "anchored product")
    # Positive Perron vector in the M=3 reflection subspace has eigenvalue >140.
    check(140**2-136*140-576 < 0 and 141**2-136*141-576>0, "continuous bracket")
    return dict(r_d7_witness=r, d7=dict(a=a,mean=x,variance_sum=v,third_sum=b,
                cuts=pts,sign_values=vals,last_three=last,Q_even=q7,D=146),
                d5=dict(Q_even=q5,D=38,critical_r_squared=Q(81,5)),
                d3=dict(Q_even=q3,D_open_side=12,D_at_half=10),
                wall_checks=[dict(M=m,n_wall=2*m+2,n_trace=2*4**m)
                             for m in range(1,4)])


def eye(n):
    return [[Q(i==j) for j in range(n)] for i in range(n)]


def zero(n):
    return [[Q(0)]*n for _ in range(n)]


def mm(a,b):
    out = zero(len(a))
    nz = [[(j,x) for j,x in enumerate(r) if x] for r in b]
    for i,r in enumerate(a):
        for j,x in enumerate(r):
            if x:
                for k,y in nz[j]:
                    out[i][k] += x*y
    return out


def pivots(a, cap):
    # Positive pivots are equivalent to all leading principal determinants being positive.
    n = len(a)
    g = zero(n)
    for i in range(n):
        g[i][i] = cap**2
    for row in a:
        nz = [(j,Q(x)) for j,x in enumerate(row) if x]
        for j,x in nz:
            for k,y in nz:
                if j<=k:
                    g[j][k] -= x*y
    ps = []
    for j in range(n):
        p = g[j][j]
        ps.append(p)
        if p<=0:
            break
        nz = [(k,g[j][k]) for k in range(j+1,n) if g[j][k]]
        for i,x in nz:
            for k,y in nz:
                if i<=k:
                    g[i][k] -= (x/p)*y
    return ps


def strict(a, cap):
    ps = pivots(a,cap)
    check(len(ps)==len(a) and min(ps)>0, "strict norm")
    return ps


def has_entry(a):
    return any(any(r) for r in a)


def matrices(slots, d, edges):
    # One edge is (target slot, source slot, power of J, scalar).
    y = zero(slots*d)
    for i,j,k,s in edges:
        check(0<=i<slots and 0<=j<slots and 0<=k<d,"edge outside shift")
        for t in range(d-k):
            y[d*i+t+k][d*j+t] += Q(s)
    return y


def anchor_edges(D):
    return [(0,0,1,-1),(D-1,D-1,1,1)]


def toeplitz_edges(n,s,hs):
    edges = anchor_edges(n+2)+[(j+1,j,0,s) for j in range(n+1)]
    for k,h in enumerate(hs,1):
        edges.extend((j-2*k+1,j,2*k,-h) for j in range(2*k,n+1))
    return edges


def benchmark(name,D,edges,expect,anchored,cap=Q(1)):
    d = 6
    N = d*D
    y = matrices(D,d,edges)
    e = matrices(D,d,edges+[(0,0,1,1),(D-1,D-1,1,-1)])
    ps = strict(e,cap)
    x = matrices(D,d,[(j,j,1,1) for j in range(D)])
    check(mm(y,x)==mm(x,y), "commutator")
    p = eye(N)
    basis = []
    left, right = [], []
    for j in range(D):
        if has_entry(p[:d]):
            left.append(j)
        if any(any(row[-d:]) for row in p):
            right.append(j)
        basis.extend([list(col) for col in list(zip(*p))[:d]])
        p = mm(p,y)
    check(not has_entry(p) and len(basis)==N, "Y^D or chain length")
    # Basis vectors stored as rows. Check a two-sided coordinate inverse.
    inv = inverse(basis)
    check(mm(basis,inv)==eye(N) and mm(inv,basis)==eye(N), "rank dD")
    last_left = max(i for i,v in enumerate(basis) if any(v[:d]))
    first_right = min(i for i,col in enumerate(zip(*inv)) if any(col[-d:]))
    heights = [1+max(left),1+max(right)]
    check((heights,last_left,first_right)==expect, "endpoint indices "+name)
    if anchored:
        check(not has_entry(e[:d]) and all(not any(row[-d:]) for row in e), "exact endpoint actions")
        b0 = [row[d:-d] for row in y[d:-d]]
        # Independently test all mixed trace coefficients in the quotient.
        z = eye(N-2*d)
        for k in range(1,d+1):
            z = mm(z,b0)
            for i in range(d):
                tr = sum(z[t+i][t] for t in range(0,len(z),d))
                check(tr == (-2 if i==k and k%2==0 else 0), "mixed trace")
    return dict(name=name,D=D,edges=edges,pivots=ps,rank=N,heights=heights,
                whole_rows=sum(heights)<=D-1,strong=first_right-last_left>=2,
                latest_first=last_left,earliest_last=first_right,
                Y_digest=digest(encode(y)),basis_digest=digest(encode(basis)))


def paired_edges(D):
    a = Q(1,8)
    # Two square-zero corners with links through zero slots.
    edges = [(j+1,j,0,a) for j in range(D-1)]
    for j in (0,D-2):
        edges.extend([(j,j,1,-a),(j+1,j+1,1,a),(j,j+1,2,-a)])
    return edges


def benchmark_cases():
    s, t = Q(93,100),Q(83,100)
    small = anchor_edges(8)+[(1,0,0,Q(1,100)),(3,2,0,Q(1,100)),(7,6,0,Q(1,100)),
            (2,1,0,Q(7,10)),(1,2,2,Q(-5,7)),
            (4,3,0,s),(5,4,0,t/s),(6,5,0,s),
            (3,4,2,-1/(4*s)),(5,6,2,-1/(4*s)),(3,6,4,-11/(16*t*s))]
    out = [benchmark("exact action core",8,small,([6,6],30,17),True)]
    for D,link in [(11,Q(2,3)),(12,Q(2,3)),(13,Q(1,2))]:
        n = D-2
        hs = [1/((n-1)*link),(1-Q(comb(n-2,2),(n-1)**2))/((n-3)*link**3)]
        out.append(benchmark("overlapping cycles",D,toeplitz_edges(n,link,hs),
                             ([6,6],30,6*(D-6)+5),True))
    for D in (4,5):
        out.append(benchmark("approximate corners",D,paired_edges(D),([2,2],10,(D-2)*6+1),False))
    # Matched failure at n=10 with link 1/2 and exactly the same two diagonals rule.
    z = matrices(12,6,toeplitz_edges(10,Q(1,2),[Q(2,9),Q(424,567)])+
                 [(0,0,1,1),(11,11,1,-1)])
    check(Q(424,567)==(1-Q(28,81))*Q(8,7), "null normalization")
    miss = pivots(z,Q(1))
    check(miss[-1]<=0,"null norm should fail")
    # Strict norm prohibits kernels of dimension > n on J; the unit-circle factor
    # w^4+w^2+1 divides the two relevant polynomials.
    for n in (4,5):
        factors = mul([1,0,1,0,1],[0]*(n-4)+[1])
        check(mul(factors,[-1,0,1])==[0]*(n-4)+[-1,0,0,0,0,0,1],"unit-root test")
    return dict(cases=out,failed_D12_half_link=miss)


def packet(m, mu, cap, j):
    # Evaluate the scalar Schur complement after eliminating the shift columns.
    s = cap*j/256
    f = [Q(1)]
    for k in range(1,m+1):
        f.append(f[-1]*(k-1+Q(1,mu))/k)
    col = [-f[k]/s**(2*k-1) for k in range(1,m+1)]
    cost = col[-1]**2/cap**2 + sum(x*x for x in col[:-1])/(cap**2-s**2)
    return cost, s, f, col


def best_packet(m,mu,cap):
    # Strict convexity in x=(s/cap)^2, hence a unimodal grid.
    l, u = 1, 255
    while l<u:
        k = (l+u)//2
        if packet(m,mu,cap,k)[0]<=packet(m,mu,cap,k+1)[0]:
            u = k
        else:
            l = k+1
    return l, packet(m,mu,cap,l)


def bracket(first, good):
    # No monotonicity required to conclude adjacent failure/success.
    l = first
    if good(l):
        return l
    h = 2*l
    while not good(h):
        h *= 2
    while h-l>1:
        k = (l+h)//2
        if good(k):
            h = k
        else:
            l = k
    return h


def packet_result(m,q):
    cap = Q(2,q)
    mu = bracket(1,lambda z: best_packet(m,z,cap)[1][0]<1)
    j,(cost,s,f,col) = best_packet(m,mu,cap)
    prev = best_packet(m,mu-1,cap)[1][0]
    check(prev>=1>cost and 0<j<256,"packet threshold")
    for z, num in ((mu,j),(mu-1,best_packet(m,mu-1,cap)[0])):
        for t in [num-1,num+1]:
            if 0<t<256:
                check(packet(m,z,cap,num)[0]<=packet(m,z,cap,t)[0],"neighbor minimum")
    check(power(f,mu,m+1)==[1]*(m+1),"powered polynomial")
    a = zero(2*m)
    for t in range(1,2*m):
        a[t][t-1] = s
    for t,y in enumerate(col,1):
        a[2*m-2*t][-1] = y
    # Strict spare capacity for the chain links. Entries are rational.
    ps = strict(a,cap)
    check(ps[-1]==cap*cap*(1-cost),"Schur complement")
    beta = cap/4
    while pivots(a,cap-beta)[-1]<=0:
        beta /= 2
    ps2 = strict(a,cap-beta)
    # Any number of copies. The interpacket links are beta times a partial isometry.
    check(2*m*mu*cap**(2*m)>2, "trace lower bound")
    return dict(n=2*m*mu,mu=mu,s=s,j=j,beta=beta,coeff=f,previous_min=prev,
                schur_cost=cost,pivots=ps,pivots_reserved=ps2)


def layouts(k, parts):
    if not k:
        yield (0,)*parts
    elif parts:
        for count in range(k//parts+1):
            for sub in layouts(k-parts*count,parts-1):
                yield sub+(count,)


def placements(n,k,b):
    total = Q(0)
    for counts in layouts(k,len(b)):
        free = n-2*k+sum(counts)
        term = Q(1)
        for v,j in zip(b,counts):
            term *= comb(free,j)*v**j
            free -= j
        total += term
    return total


def overlapping(m,n,s,cap):
    b = []
    for k in range(1,m+1):
        b.append((1-placements(n,k,b))/(n-2*k+1))
    hs = [v/s**(2*k-1) for k,v in enumerate(b,1)]
    a = [[s if i==j else -hs[j-i-1] if i<j else Q(0)
          for j in range(m+1)] for i in range(m+1)]
    return pivots(a,cap), hs, b


def finite_recurrence(m,n,b):
    # Second determinant observer. Interpolate the tile recurrence
    # as a function of length. For lengths at least 2m, every coefficient
    # is a polynomial of degree at most m, so we can use
    # exact binomial interpolation from small lengths beyond the boundary.
    vals = []
    for i in range(3*m+1):
        row = vals[-1][:] if vals else [Q(1)]+[Q(0)]*m
        for k,w in enumerate(b,1):
            if 2*k<=i:
                for j in range(k,m+1):
                    row[j] += w*vals[i-2*k][j-k]
        vals.append(row)
    for j in range(m+1):
        v = [p[j] for p in vals[2*m:]]
        pred = Q(0)
        for k in range(m+1):
            pred += v[0]*comb(n-2*m,k)
            v = [y-x for x,y in zip(v,v[1:])]
        check(pred==1,"determinant recurrence")


def overlap_result(m,q,alpha):
    cap, s = Q(2,q),alpha/q
    lb = max(2*m,int(2/cap**(2*m))+1)
    n = bracket(lb,lambda t: overlapping(m,t,s,cap)[0][-1]>0)
    ps,hs,b = overlapping(m,n,s,cap)
    check(len(ps)==m+1 and min(ps)>0 and n<2*q**(2*m),"overlap norm or saving")
    check(all(placements(n,k,b)==1 for k in range(1,m+1)), "tile count")
    finite_recurrence(m,n,b)
    prev = overlapping(m,n-1,s,cap)[0] if n>lb else []
    check(not prev or prev[-1]<=0, "adjacent norm test")
    return dict(n=n,s=s,feedback=hs,pivots=ps,adjacent_pivots=prev)


def grid():
    results = []
    for m in range(2,7):
        for q in [4,6,8,10]:
            bal = packet_result(m,q)
            fixed = overlap_result(m,q,Q(1))
            scaled = overlap_result(m,q,Q(2)-Q(1,m))
            check(bal['n']<2*q**(2*m),"packet saving")
            check(all(r['n']+2>=2*(2*m+2)+1 for r in (bal,fixed,scaled)), "endpoint budget")
            # Re-evaluate the older sufficient column test at the new multiplicity.
            old = sum((v*q**(2*k))**2 for k,v in enumerate(bal['coeff']) if k)
            check(old>1, "matched column null")
            results.append(dict(M=m,q=q,trace_scale=2*Q(q,2)**(2*m),old_column=old,
                                balanced=bal, fixed=fixed,scaled=scaled))
    return results


def additional_benchmarks():
    # The reflected band gives a fixed-link realization with either 7 or 9 middle slots.
    rows = [[Q(1,5),Q(13,25),Q(13,25)],
            [Q(-14,25),Q(-13,25),Q(-313,625)],
            [Q(-2,25),Q(-4,25)],[Q(-13,25),Q(-107844,390625)],[Q(-6,25)]]
    band = []
    for d,row in enumerate(rows,1):
        for j,v in enumerate(row):
            band += [(j+1,j+d,d,v),(8-j-d,7-j,d,(-1)**d*v)]
    out = []
    for D in (9,11):
        edges = anchor_edges(D)+[(j+1,j,0,Q(1,2)) for j in range(D-1)]+band
        out.append(benchmark("reflected band",D,edges,([6,6],30,6*(D-6)+5),True))
    u = Q(1,8)
    e = [(0,0,1,-u),(2,2,1,u)]+[(j+1,j,0,u) for j in range(2)]
    e += [(j,j+1,2,-u/2) for j in range(2)]
    out.append(benchmark("three approximate slots",3,e,([3,3],15,2),False))
    z = matrices(2,6,[(1,0,0,u),(0,0,1,1-u),(1,1,1,u-1),(0,1,2,-u)])
    bad = pivots(z,Q(1))
    check(bad[-1]<=0,"two-slot rank null")
    return dict(cases=out,failed_D2=bad)


def d5_thresholds():
    # Polynomial identities over Q by interpolation on grids larger than the degrees.
    # In the product-sign test the residual has degree <= 6 in c and <= 4 in x.
    for c,x in product(range(-4,5),range(-3,4)):
        P = -c**4-2*c**3*x+c*c*x*x-c*c+2*c*x+1
        check((1-c*c)**3-(1-x*x)*(1-2*c*c+c*x)**2==(x-c)**2*P, "product-sign square")
        if x in (-1,1):
            check(P==(1+c*x)**3*(1-c*x), "endpoint quotient")
        check(2*c**3-3*c*c*x+x**3==(x-c)**2*(x+2*c),"axis cubic")
    data = []
    for j in range(1,51):
        n = 4*j
        t = Q(n*n,2*(n+4))
        v = Q(n*(n+4),2*(n+8))
        w = Q((n+2)**2,2*(n+6))
        next_t = Q((n+4)**2,2*(n+8))
        check(t<v<w<next_t,"ordered threshold brackets")
        # v critical, parameter c=-2r/(n+4) and a=-2c.
        c2 = 4*v/(n+4)**2
        check(4*c2 < 1 and (n+4)*c2*2==n-2*v, "paired witness")
        # Direct products with rational coefficients at the two even critical radii.
        poly0 = power([1,Q(4,n),1/t],j)
        poly2 = mul(power([1,Q(4,n+4),1/v],j),[1,Q(4,n+4)])
        check(poly0[:3]==poly2[:3]==[1,1,1],"M2 critical products")
        data.append(dict(n=n,R2_n_and_n1=t,R2_n2=v,R2_n3_upper=w))
    return data


def walls_and_nulls():
    # Degree-2M+1 Schur step, treating gamma and its conjugate as independent
    # indeterminates. Coefficients by entries 1, gamma and gamma*bar(gamma).
    rows = []
    for m in range(1,9):
        n = 2*m+1
        p = [(int(j%2==0),-int(j==n)) for j in range(n+1)]
        q = [(p[j][0],p[j][1]+p[n-j][0],p[n-j][1]) for j in range(n+1)]
        check(q[0]==(1,0,-1) and q[-2]==(1,0,0) and q[-1]==(0,0,0),"odd wall")
        check(n+1 < 2*4**m, "wall excluded at half")
        rows.append(dict(M=m,wall=n+1,trace=2*4**m))
    # A fixed normal versus a highly nonnormal representative, both rational.
    a = [[Q(0),Q(-2)],[Q(1,8),Q(0)]]
    b = [[Q(0),Q(-1,2)],[Q(1,2),Q(0)]]
    s = [[Q(4),Q(0)],[Q(0),Q(1)]]
    check(mm(a,s)==mm(s,b) and mm(a,a)==mm(b,b), "similarity")
    check(pivots(a,Q(1))[-1]<=0, "unbalanced must fail")
    small = strict(b,Q(1))
    # The minimum is not invariant under restriction to GL_2(Z).
    # A separate integral example gives the unimodular norm gap.
    two = [[Q(0),Q(2)],[Q(0),Q(0)]]
    check(not has_entry(mm(two,two)) and pivots(two,Q(2))[-1]==0, "unimodular null")
    return dict(walls=rows,similarity_pivots=small,unimodular_content=2)


def main():
    folder = Path(__file__).resolve().parent
    plan = digest((folder/"PREREGISTRATION.md").read_bytes())
    check(plan=="4de90c2c567da990ae0a540d014e65241a7f0e4d59523c4142a229e02dce6609", "plan digest")
    data = dict(schema="tao.beyond_companion.v1",preregistration=plan,
                benchmarks=benchmark_cases(),extra=additional_benchmarks(),
                grid=grid(),disk=disk_witnesses(),d5=d5_thresholds(),
                exclude_143=integer_obstruction(),nulls=walls_and_nulls())
    raw = encode(data)
    out = folder/"TAO_BEYOND_COMPANION_CERT.json"
    out.write_bytes(raw)
    check(out.read_bytes()==raw,"write parity")
    print(json.dumps(dict(file=out.name,sha256=digest(raw),verified=True),sort_keys=True))


if __name__ == "__main__":
    main()
