"""Exact quadrature, unfolding and minimum checks for convex polygons."""
from math import comb, factorial, isqrt, prod
import ast
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def emit(name, data):
    source = Path(__file__)
    code = source.read_bytes()
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(code))), "explicit checks")
    data["source_sha256"] = sha256(code).hexdigest()
    raw = (json.dumps(data, sort_keys=True, indent=2, default=str) + "\n").encode()
    source.with_name(name).write_bytes(raw)
    print(name, sha256(raw).hexdigest())


def det(A):
    if not A:
        return 1
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j, x in enumerate(A[0]) if x)


def pd_data(z, n, R):
    # Leading principal minors of scaled Hankel and interval localizer.
    return [det([[R*seq[i+j] for i in range(k)] for j in range(k)])
            for seq, size in [(z, n+1), ([z[i]-z[i+2] for i in range(2*n-1)], n)]
            for k in range(1, size+1)]


def radau(z, n, R):
    # z up to 2n, prescribe endpoint +1, extend two more moments.
    L = [z[i]-z[i+1] for i in range(2*n)]
    A = [[R*L[i+j] for j in range(n)] for i in range(n)]
    delta = det(A)
    check(delta > 0, "positive modified determinant")
    coeff = [det([[R*L[i+n] if j == k else A[i][j] for j in range(n)]
                  for i in range(n)])/delta for k in range(n)]
    for j in (n, n+1):
        L.append(sum(coeff[i]*L[j+i] for i in range(n)))
        z.append(z[-1]-L[-1])
    return delta


def binomial_term(s, k):
    # (-alpha/2 choose k) * k! / alpha
    return -Q(1, 2)*prod(-s/2-i for i in range(k-1))


def coefficient(s, z, u, j, derivative=False):
    # [x^j] of normalized potential on (x,u*x^2), or its partial u derivative.
    out = 0
    for h in range(j//2+1):
        for f in range(j//4+1):
            t = j//2-h-2*f
            if t < 0:
                continue
            b = binomial_term(s, 2*h+t+f)*4**h/(factorial(2*h)*factorial(t)*factorial(f))
            for i in range(h+1):
                for k in range(t+1):
                    r = 2*f+k
                    power = (r*u**(r-1) if r else 0) if derivative else u**r
                    out += b*comb(h, i)*(-1)**i*comb(t, k)*(-2)**k*power*z[2*i+k]
    return out


def interpolate(values):
    # Power coefficients from forward differences at consecutive integers.
    basis, out = [Q(1)], [Q(0)]*len(values)
    for i in range(len(values)):
        for j, c in enumerate(basis):
            out[j] += values[0]*c
        basis = [(x-i*y)/(i+1) for x, y in zip([Q(0)]+basis, basis+[Q(0)])]
        values = [b-a for a, b in zip(values, values[1:])]
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out


def bent(s, m, u, targets=None):
    # Solve transverse residual and value in that order at each degree.
    z = [Q(1)]
    for j in range(1, m):
        z.extend([Q(0), Q(0)])
        for index, derivative in ((2*j-1, True), (2*j, False)):
            rhs = Q(0) if derivative or targets is None else targets[j]
            old = coefficient(s, z, u, 2*j, derivative)
            z[index] = Q(1)
            slope = coefficient(s, z, u, 2*j, derivative)-old
            check(slope != 0, "triangular control")
            z[index] = (rhs-old)/slope
            check(coefficient(s, z, u, 2*j, derivative) == rhs, "jet")
    return z


def beta(s, m):
    t = [Q(1)]
    for i in range(m+1):
        t.append(t[-1]*(2*i+1)/(s+2*i))
    return t


def even(s, t, j):
    return sum(binomial_term(s, j+k)*4**k*t[k]/(factorial(2*k)*factorial(j-k))
               for k in range(j+1))


def monic_norm(seq, n):
    def gram(k):
        return det([[seq[i+j] for j in range(k)] for i in range(k)])
    return gram(n+1)/gram(n)


def model(m):
    s = Q(2)
    u = Q((-1)**(m+1), 2)
    z = bent(s, m, u)
    check(min(pd_data(z, m-1, 1)) > 0, "interior at zero")
    radau(z, m-1, 1)
    K = 2*m*coefficient(s, z, u, 2*m)
    t = beta(s, m)
    h = [t[i]-t[i+1] for i in range(m+1)]
    j = (m-1)//2
    excess = monic_norm(h if m % 2 else h[1:], j)
    L = 2*m*(even(s, t[:m]+[t[m]+excess], m)-even(s, t, m))
    check(K == m and L == 1, "harmonic coefficients")
    for a in (0, Q(1, 2), 1, 2, 4):
        b = Q(2+a)
        t = beta(b, m)
        check(all(even(b, t, i) == 0 for i in range(1, m+1)), "beta cancellation")
    P = [0, 1]
    for i in range(1, m):
        P = [a-i*i*b for a, b in zip([0, 0]+P, P+[0, 0])]
    slopes = [sum(i*a*r**(i-1) for i, a in enumerate(P) if i)
              for r in range(1-m, m)]
    heights = [sum(Q(a*r**(i+1), i+1) for i, a in enumerate(P))
               for r in range(1-m, m)]
    gaps = [(-1)**i*(b-a) for i, (a, b) in enumerate(zip(heights, heights[1:]))]
    check(all((-1)**i*x > 0 for i, x in enumerate(slopes)) and min(gaps) > 0, "wells")
    return dict(m=m, K_odd=K, K_even=L, slopes=slopes, gaps=gaps,
                raw_powers=[2*m-1, 2*m+1])


def edge_row(lam, m):
    # Derivative with respect to h=1-c^2 of the target ordinate moments at zero.
    sign = 1 if m == 3 else -1
    n = m-1
    R = 2*prod(lam+i for i in range(1, 2*m+1))
    z = []
    for j in range(2*m+1):
        t = lam+j%2
        b = 1/(2*t+2)
        v = Q(sign, 2) if j % 2 else Q(0)
        for k in range(1, j//2+1):
            v += (-sign)**(j%2)*(-1)**k*comb(j//2, k)*b
            b *= Q((2*k-1)*(2*k+1))/((t+2*k)*(t+2*k+1))
        z.append(R*v)
    def times(w, a, b):
        return [a*x+b*y for x, y in zip(w, w[1:])]
    def gram(w, k, shift=False):
        return det([[w[i+j+int(shift and j == k-1)] for j in range(k)] for i in range(k)])
    # Full Gram and the two localizing forms of (1-Y) times the measure.
    reduced = times(times(z, sign, 1), sign, 1)
    V = times(times(z, 1, 1), 1, -1)
    L = times(z, 1, -1)
    U = times(reduced if sign == 1 else z, 1, -1)
    U = times(U, 1, -1)
    W = times(V, 1, 1) if sign == 1 else L
    k = n-int(sign == 1)
    values = [gram(w, i) for w, d in ((reduced, n), (V, n), (U, k), (W, k+1))
              for i in range(1, d+1)]
    H, J = gram(W, k), gram(W, k+1)
    values.append((-1)**m*(-sign*H*J+gram(W, k, True)*J+gram(W, k+1, True)*H))
    return values


def edge(m):
    # Each entry has degree <= 2m and the largest product has 2k+1 factors.
    k = m-1-int(m == 3)
    degree = 2*m*(2*k+1)
    rows = [edge_row(Q(a), m) for a in range(degree+2)]
    polys = [interpolate(list(col)) for col in zip(*rows)]
    check(all(len(p) <= degree+1 and min(p) >= 0 and p[0] > 0 for p in polys),
          "edge positivity")
    return dict(m=m, degree_bound=degree, coefficients=polys)


def ninth():
    u = Q(1, 4)
    rows = []
    for a in range(74):
        s = Q(2+a)
        R = prod(s+2*i for i in range(7))
        z = bent(s, 5, u)
        row = pd_data(z, 4, R)
        delta = radau(z, 4, R)
        rows.append(row+[delta, R*delta**2*coefficient(s, z, u, 10)])
    polys = [interpolate(list(col)) for col in zip(*rows)]
    check(all(len(p) <= 73 and min(p) >= 0 and p[0] > 0 for p in polys), "decic sign")
    return dict(bend=u, degree_bound=72, coefficients=polys)


# Numerators of half-angle tangents, charges and nonnegative trial centres.
TRIALS = [
    (9, '1/2', [(5859798130604019132935403981424522551740726495586171950281675, 130088334643251569674377492535588532192445986367198119238916), (1799864563655324032172709938230609024792134313109221569487924, 110667208153700035267801156335722168052382255407642406513967), (850920808281091518659925226956647046125012968624016473327339, 64221886789665035505234999658443993101943471558148322189282), (336394824564821531278058257603018427025921529164379954173997, 118612822215541131703985856717294861426255526694036781390402), (0, 152819496395684455697200989505900890453945519945948741334867)], [(0, 1), (15993260614813039650274191590435810218438894205192909921302, 63946096257359735832180453571423865954400000509899219916), (31908888604320681598056984908956201219487457210035316301325, 254544288988635151024667383181167595988643746734943049085)]),
    (9, '1', [(6060673849430718646953942346261440197705339982064673020842728, 143572266235924549593857773492103529690849168578330155206718), (1869862215085831204600082138569617425117834558695115223664923, 105822666881028693264100932548434440197989059729313718333115), (862346918058103066259220618976129207164280238599298524920043, 40154630365748303716220862649388460438259023770614843455049), (315553436972625134630899126417737428806884016275481278841393, 119480041505077373890947106133410333682009877074554134924053), (0, 181940790024442159069746650353326471981785741694374296162129)], [(0, 0), (15992260372856771210751613313809994673913454709808033569224, 63938097945442356855311195652613145455294162304915995791), (31896056170485512086588490349245984007972735412362451009004, 254339596592649823769729303671083682107050519168618131959)]),
    (9, '2', [(6453522145907720742527277121286834587564196976325813438775145, 161715873298275173723161411456372338367623910581467722937361), (2003755662596673577884605126836655369688527704183857237455178, 94179968485283250705138755412990594462768006073108078409372), (881388572097289997158381906265759317782926949849120496879987, 18420751113670173515052280114725896565601487366117194743434), (283713418750683780037968171173176343128465000894572615865854, 115735302255493304838103484320527234264951779373579520324936), (0, 219896209694556194437088137390767872678109633211454967169794)], [(0, 0), (15990307129015939519395226341829134012296243325071476178811, 63922480506577658417201465619026499093393098707258175646), (31870402841066443031305850793442713069334592548088505932431, 253930640963218780496273417576841814991437014663611945927)]),
    (9, '4', [(7178891457264245509775211366595487775277330568324866222704375, 181651150233576102676649187745744006620573642605545823004152), (2245268555050833607123983097748032796655935758667032089823908, 75947258229587243656335337939446859547871623702170742907085), (906510860789095762861981395299764653854771660346219405567029, 5693509923494111597822338405994949207279649078094806996117), (240770883867335529031287044965209119090337319031264517201692, 106990673875137832061249559284746544015956832394726830166719), (0, 259434815476409420015887153248135281216636504438923593851853)], [(0, 0), (15987288589189782290858912729100081545781749837268898475910, 63898349088950048258018959591954177081997557113239942684), (31830828869835299811851519501978380448338273777153379746049, 253300411821636147620833121234238610530636014545484469422)]),
    (10, '1/2', [(151723545359989707995910524343397017455962528659023029809970, 122845117386667770509284326457957327644818371173478463202853), (486094640723632680666777604866594370004005810687419234489926, 99481465847530404391644627348795612371944510626163962321781), (1000000000000000000000000000000000000000000000000000000000000, 55346833531603650198142092386494119966474236400715148950732)], [(0, 0), (15999614960421505010896786197912162839170306893037376994345, 0), (31997475160560717967422308948274560039289457481413982558512, 0)]),
    (10, '1', [(145750117589356375451556425885144710969285990522447244067440, 138796689980263741648835203126573918619286789751620420672898), (465606829270892117499206571625100028446431740953871692925991, 94562734005386578337044701937703695821391785305505970647457), (1000000000000000000000000000000000000000000000000000000000000, 33281152028699360028240189871444771118642849885747217359290)], [(0, 0), (15999307381195829683611567982966455761396972470894503678570, 0), (31995849955893804830271019474484173915702443986479803127425, 0)]),
    (10, '2', [(135658621019999693055130267940197100643982039009778746841235, 159708176265359424395770257187070353845479525875422292533530), (431628219957008705348112518426702618186333945158669586345739, 83166096644305975514224807969157194306512579052622419888388), (1000000000000000000000000000000000000000000000000000000000000, 14251454180669200180009869687544903696015790143910575156164)], [(0, 0), (15998920042847316717478941267729558465271541034515921553225, 0), (31995221883966834137708987911021803597921717020429793214757, 0)]),
    (10, '4', [(120510629179950930006656003970582645186706159616478894168087, 181742357232983982370921461641578564143899934724232408247914), (381746101912883135659492438862695320410840765188498184790690, 66281818758332797922442002589697624632478831428016412639548), (1000000000000000000000000000000000000000000000000000000000000, 3951648017366439413273071537447622447242467695502358225075)], [(0, 0), (15998909030283675771626627679329630575240759652005535556516, 0), (32002867694526707364304272716347898992297855606127516635373, 0)]),
]


def invpow(N, M, a, b, scale):
    check(N > 0 and M > 0 and b in (1, 2, 4), "inverse power")
    v = scale**b*M**a//N**a
    return v if b == 1 else isqrt(v) if b == 2 else isqrt(isqrt(v))


class I:
    """Closed rational intervals."""
    def __init__(self, l, h=None):
        self.l = Q(l)
        self.h = self.l if h is None else Q(h)
        check(self.l <= self.h, "ordered endpoints")

    def __add__(self, other):
        t = as_interval(other)
        return I(self.l+t.l, self.h+t.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        t = as_interval(other)
        vals = [a*b for a in (self.l, self.h) for b in (t.l, t.h)]
        return I(min(vals), max(vals))

    __rmul__ = __mul__

    def mag(self):
        return max(abs(self.l), abs(self.h))

    def mid(self):
        return (self.l+self.h)/2

    def power(self, d):
        check(self.l > 0 and d > 0, "poles excluded")
        scale = 10**84
        def lower(x):
            return invpow(x.numerator, x.denominator, d.numerator, d.denominator, scale)
        return I(Q(lower(self.h), scale), Q(lower(self.l)+1, scale))


def as_interval(x):
    return x if isinstance(x, I) else I(x)


def field(sites, alpha, center, radius):
    # Derivatives of (U_alpha - total charge)/alpha, continuous at zero.
    ij = range(2)
    g = [I(0), I(0)]
    H = [[I(0) for j in ij] for i in ij]
    s = alpha+2
    trace = I(0)
    for X, Y, w in sites:
        r = [I(z-radius, z+radius)-p for z, p in zip(center, (X, Y))]
        R = r[0]*r[0]+r[1]*r[1]
        t = w*R.power(s/2)
        u = w*s*R.power(s/2+1)
        trace += alpha*t
        for i in ij:
            g[i] -= t*r[i]
            for j in ij:
                H[i][j] += u*r[i]*r[j]-int(i == j)*t
    gap = H[0][0]+H[1][1]-trace
    check(gap.l <= 0 <= gap.h, "trace identity enclosure")
    return g, H


def certify(sites, alpha, center, radius):
    ij = range(2)
    g, T = field(sites, alpha, center, 0)
    _, H = field(sites, alpha, center, radius)
    a, b, c = T[0][0].mid(), T[1][0].mid(), T[1][1].mid()
    delta = a*c-b*b
    check(delta != 0, "preconditioner")
    C = [[c/delta, -b/delta], [-b/delta, a/delta]]
    norm = 0
    shift = 0
    for i in ij:
        shift = max(shift, sum(C[i][j]*g[j] for j in ij).mag())
        norm = max(norm, sum((int(i == j)-sum(C[i][k]*H[k][j] for k in ij)).mag()
                             for j in ij))
    check(shift/radius+norm < Q(11, 10**10), ("Krawczyk inclusion", alpha, center))
    det = H[0][0]*H[1][1]-H[0][1]*H[1][0]
    check(alpha > 0 and H[0][0].l > 0 and det.l > 0, "strict minimum")
    margin = det.l/(H[0][0]+H[1][1]).h
    lower = int(margin*10**24)
    check(lower > 18*10**9, "strict reported bound")
    return dict(center=center, margin_floor_e24=lower,
                inclusion_ceiling_e18=1+int((shift/radius+norm)*10**18))


def boxes():
    cases = []
    R = 10**60
    radius = Q(1, 10**24)
    for N, a, orbits, centers in TRIALS:
        points = set()
        for r, w in orbits:
            t = Q(r, R)
            x, y = 2*t/(1+t*t), (1-t*t)/(1+t*t)
            check(w > 0 and x*x+y*y == 1, "charged unit sites")
            for X in (x, -x):
                for Y in ((y, -y) if N == 10 else (y,)):
                    points.add((X, Y, Q(w, R)))
        sites = sorted(points, key=lambda p: (p[0] < 0, p[1] if p[0] >= 0 else -p[1]))
        check(len(sites) == N, "orbit size")
        for i, (x, y, _) in enumerate(sites):
            X, Y, _ = sites[i-1]
            for j, (u, v, _) in enumerate(sites):
                if j not in (i, (i-1) % N):
                    check((x-X)*(v-Y) > (y-Y)*(u-X), "strict convexity")
        roots = sorted({(Q(i, R), Q(y, R)) for x, y in centers for i in (x, -x)})
        check(len(roots) == 5 and all(v[0]-u[0] > 2*radius for u, v in zip(roots, roots[1:])),
              "five disjoint boxes")
        check(all(abs(x)+abs(y)+2*radius < Q(1, 25) for x, y in roots), "near origin")
        cases.append(dict(N=N, alpha=Q(a), sites=sites,
                          minima=[certify(sites, Q(a), z, radius) for z in roots]))
    check([(r["N"], r["alpha"]) for r in cases] ==
          [(n, a) for n in (9, 10) for a in (Q(1, 2), 1, 2, 4)], "coverage")
    return dict(radius=radius, cases=cases)


def comparisons():
    # The fixed eight-site sextic has a simple zero in its leading coefficient.
    values = []
    for a in range(12):
        s = Q(a+2)
        w = 2/(s*(s+2))
        t = [Q(1)]+[w+(1-s*w)/s**j for j in range(1, 4)]
        check(even(s, t, 1) == even(s, t, 2) == 0, "fixed cancellations")
        values.append(60*s*6*even(s, t, 3))
        check(values[-1] == a*(s-1)*(s+6)*(s+8), "fixed leading jet")
    s = Q(4)
    z = bent(s, 5, Q(1, 2))
    check(min(pd_data(z, 4, 1)) > 0, "admissible failed bend")
    radau(z, 4, 1)
    failed = coefficient(s, z, Q(1, 2), 10)
    check(failed < 0, "wrong decic sign")
    return dict(fixed_scaled=interpolate(values), decic_half_bend_alpha_two=failed)


def polygons():
    return dict(comparisons=comparisons(), edge=[edge(m) for m in (3, 4)], decic=ninth(),
                collapse=[model(m) for m in range(3, 9)], krawczyk=boxes())


if __name__ == "__main__":
    emit("CONVEX_POLYGONS_CERT.json", polygons())
