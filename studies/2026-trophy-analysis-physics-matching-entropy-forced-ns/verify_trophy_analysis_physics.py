"""Exact finite checks. This is not a proof checker for the analytic statements."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import factorial
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
REFS = ROOT / "refs/openai_math/lean/ComparatorChallenges"
SOURCES = {
    "KadisonRingrose": (43, "cf483338b48e3a6cf964d8e37926c171e9c483fa7d11285e6f2f15d7d6fac8fe"),
    "KadisonSimilarity": (122, "6f8497039c46225fa8181d0f9955a116fec217d855291bfdb475a5ab326cf944"),
    "LiebThirring": (100, "008bcfc167bb1931b14682171578ab2422a7176658bafd95dafb8feb13ab8ade"),
    "MarkovType": (79, "c5be3acd0f01b53f937fe769eda54257f2f93f5aa2b6e9ea31ad93c450d4aba3"),
    "CubicTorus": (98, "afa546a51aa6cd5b5016b3728a6a09128db21f60fff3e4d8f141c57ffbde0b2c"),
    "EntropyPhotonNumber": (112, "852aaa9ae3c137dcbe311da89c8467f09bb25b592c2ebb79a3d9cd079b2dd016"),
    "CoboundaryExpanders": (98, "f87bf19c4b03c311e54fdaca962da38475f088edd51a6c9d63164eb30dafef52"),
    "ForcedNavierStokesComputation": (232, "dd177cc30a8ed9a0012d32b8ab6900681c7ec6089dc121e592883162a08f2d76"),
    "FourierLLogL": (24, "c4d23b5ee24bd446a0524df1e3af08c7ea7d293e079cc8c8d6030113bdb5ab3f"),
    "IsometricImmersion": (62, "d4763aecca7bbf58b8e16e3e1ca919bff2ad6bc9f610a03641c8361c9319cfa9"),
    "BackwardIntertwiners": (44, "e555b5537647010a358132ffb75eb9f98bf0221479bcc1d6640f18a134c87820"),
    "MatchingEntropy": (69, "5e8aacabca23f0b2852ffd7e58c1a87a8e94eec7abb8d5f354d787472d6749db"),
    "CannonGeometricAction": (99, "210b5bfe96ace15ecacccd7285095d2e2a5679c35f182257c02a9ce276190b54"),
}
TARGETS = ("ForcedNavierStokesComputation", "MatchingEntropy")
EARLIER = """
FourRowPermanent AtomicGaussian DimensionTenPair FiniteCongruenceGraph GaussianFiniteEntropy
EuclideanRamseyNine GrothendieckElementaryExpansion FormulaHitting ProjectionVolume
EuclideanRamseySpherical SnakyCertificate SnakyConditional SnakyTwentyOne ThreeStateTreeClauses
ThreeStateSupercritical HadamardCubeFiber HilbertCrouzeix CrouzeixHilbert DirectCrouzeix
PartialPermutation TraceIdealTransportSupport DimensionTenChannel EuclideanRamseyCircle
EuclideanRamseyQuadratic EuclideanRamseyTransitive FiniteEntropySeparation MatchingEntropyBounds
MatchingPSD MatchingAffineLift BinaryMatching GroupRingDeterminant CauchyHorizonBranching
EulerHarmonicJets EulerLocalFlows ExactFourier EntangledGames AlgorithmicThinTrees MatrixRemoval
MetricEntropyDuality C1EntropyCounterexample TriangleFace MidpointLenses TruffetCounterexample
BorsukNine BallPacking BallPackingNecessity CycleCliqueRamsey CliqueFreeLog EuclideanRamsey
ErdosReciprocal HadwigerCounterexample ListHadwiger
""".split()


def check(truth, context):
    if not truth:
        raise ValueError(context)


def inventory():
    check(len(set(EARLIER)) == 52 and len(SOURCES) == 13, "scope")
    check(not set(EARLIER).intersection(SOURCES), "prior overlap")
    if REFS.exists():
        for name, (count, digest) in SOURCES.items():
            data = (REFS / (name + ".lean")).read_bytes()
            check((len(data.splitlines()), sha256(data).hexdigest()) == (count, digest), name)
        for stem, unit, begin, end in ((TARGETS[0], "Transport", 6, 204),
                                       (TARGETS[1], "Entropy", 1, 55)):
            lines = (REFS / (stem + ".lean")).read_text().splitlines()
            exact = "\n".join(lines[begin-1:end])
            check(exact in (ROOT / "OAI" / (unit + ".lean")).read_text(), stem + " definitions")
        print("Upstream 13 files, 1182 lines and two definition blocks verified")
    else:
        print("Upstream absent, skipping reference checks")
    modules = {"OAI." + p.stem: p.read_text() for p in sorted((ROOT / "OAI").glob("*.lean"))}
    required = """Transport Halt Rotation Spin Localization Comparison Pulse Detection
        Simulation Oracle TransportReduction Entropy Variation Attainment Trace Laminar Cuts
        Tangent Necessity GraphEntropy ContractGraph Glue Contraction Integrality MatchingEntropy
        EnergyBasic Energy SpatialEstimate Uniqueness Rational Exponential Jet JetFields
        JetCompute AtomBound Atom JetBounds Effective ForcedNavierStokesComputation""".split()
    check(all("OAI."+unit in modules for unit in required), "missing modules")
    closure = modules["OAI.MatchingEntropy"]
    headers = re.findall(r"^theorem entropy_main .*?:= by", closure, re.M | re.S)
    check(len(headers) == 1 and sha256(headers[0].encode()).hexdigest() ==
          "5fc1bd31be5834621b6ff0e32ac6cad5cfd517c35d2405482f9fbc81cbbcdd23", "matching theorem signature")
    if REFS.exists():
        upstream = (REFS / "MatchingEntropy.lean").read_text().splitlines()
        check(headers[0] == "\n".join(upstream[57:62]), "matching theorem header")
    transport = modules["OAI.ForcedNavierStokesComputation"]
    targets = re.findall(r"^theorem balanced_three_stack_realization .*?:= by", transport,
                         re.M | re.S)
    check(len(targets) == 1 and sha256(targets[0].encode()).hexdigest() ==
          "56e784926e37f887f73a37b72b43edaf6fbfcef9b17eda20b1fcad2201ff03e6",
          "transport theorem signature")
    if REFS.exists():
        upstream = (REFS / "ForcedNavierStokesComputation.lean").read_text().splitlines()
        check(targets[0] == "\n".join(upstream[205:229]), "transport theorem header")
    print("Both exact declaration headers verified")
    imports = {}
    for unit, code in modules.items():
        check(not re.search(r"\b(sorry|sorryAx|axiom|admit|native_decide|unsafe|run_cmd|run_tac)\b",
                            code), unit)
        imports[unit] = set(re.findall(r"^import (.*)$", code, re.M))
        check(imports[unit], unit+" imports")
    seen = {"Mathlib"}
    while imports:
        done = [key for key, deps in imports.items() if deps <= seen]
        check(done, "external import or cycle")
        for key in done:
            seen.add(key)
            del imports[key]
    print("Scope disjoint from 52 stems,", len(modules), "local modules, only Mathlib external")


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [x/v[i] for x in v]
                break
            v = [a - v[i]*b for a,b in zip(v, pivots[i])]
    return len(pivots)


def matchings(n, edges):
    for idx in combinations(range(len(edges)), n//2):
        if len({v for i in idx for v in edges[i]}) == n:
            yield tuple(int(i in idx) for i in range(len(edges)))


def dimension(states):
    anchor = states[0]
    return rank([[x-y for x,y in zip(row,anchor)] for row in states[1:]])


def check_graph(n, edges, restrict=()):
    states = list(matchings(n, edges))
    m = n//2
    cuts = {shore: [i for i,(x,y) in enumerate(edges) if (x in shore) != (y in shore)]
            for j in range(1,m+1,2) for shore in combinations(range(n),j)}
    for shore in restrict:
        states = [x for x in states if sum(x[i] for i in cuts[shore]) == 1]
    check(bool(states), "empty test face")
    N = len(states)
    counts = [sum(z) for z in zip(*states)]
    pos = [i for i,c in enumerate(counts) if c]
    d, k = len(pos), dimension(states)
    check(sum(counts) == m*N and d-k <= 3*m-2, "codimension")
    rows, splits = [], 0
    for shore, cols in cuts.items():
        mass = sum(counts[i] for i in cols)
        check(mass >= N, "odd cut")
        if mass != N:
            continue
        rows.append([int(i in cols) for i in pos])
        if len(shore) == 1:
            continue
        crossing = [i for i in cols if counts[i]]
        projected = []
        for side in (False, True):
            inside = [i for i in pos if i not in crossing and (edges[i][0] in shore) == side]
            projected.append(sorted({tuple(x[i] for i in crossing+inside) for x in states}))
        c = len(crossing)
        check(k >= sum(map(dimension, projected)) - c + 1, "contraction")
        check(sum(a[:c] == b[:c] for a,b in product(*projected)) == N, "gluing")
        splits += 1
    check(rank(rows) == d-k, "active equalities")
    # Uniform law on the face. Scale covariance by N squared to work over integers.
    cov = [[N*sum(x[i]*x[j] for x in states)-counts[i]*counts[j] for j in pos] for i in pos]
    check(rank(cov) == k, "rank of centered indicators")
    check(sum(Q(cov[j][j], N*counts[i]) for j,i in enumerate(pos)) == d-m, "Bessel trace")
    # H/m <= log(d/m) without approximating logarithms.
    lhs = Q(1)
    for i in pos:
        lhs *= Q(counts[i], N)**counts[i]
    check(lhs >= Q(m,d)**(m*N), "Jensen")
    # If s <= 2, then 3(1-exp(-s)) >= 3s/(1+s) >= s.
    # Here H <= m log(d/m), and J = log N since this law is uniform on the face.
    # For large d use the Gibbs equality on n=2, otherwise log(d/m) <= 2 suffices.
    check(m == 1 and d == N or Q(d,m) <= sum(Q(2**j, factorial(j)) for j in range(10)),
          "test face range")
    return splits


def graph_tests():
    cases = splits = 0
    for n in (2,4,6,8):
        complete = list(combinations(range(n),2))
        faces = [()]
        if n >= 6:
            faces += [(S,) for S in combinations(range(n),3) if 0 in S]
        if n == 8:
            faces += [((0,1,2), (3,4,5))]
        for constraints in faces:
            splits += check_graph(n,complete,constraints)
            cases += 1
    for mult in range(1,21):
        splits += check_graph(2, [(0,1)]*mult)
        cases += 1
    splits += check_graph(6, [(0,1),(1,0),(2,3),(4,5),(0,2),(2,4)])
    for n in range(6,100,2):
        for a in range(3,n-1,2):
            check(3*(a+1)//2-2+3*(n-a+1)//2-2-1 == 3*n//2-2, "rank budget")
    for m in range(1,40):
        for d in range(m, 12*m):
            for C in (3,4):
                gap = d-C*m-(1-Q(C*m,d))*(d-m)
                check(gap == Q(m*(d-C*m),d), "contradiction")
                check((gap > 0) == (d > C*m), "support cutoff")
    print("Matching entropy", cases+1, "faces,", splits, "tight cuts, factors 3 and 4")


def rank_integer(matrix):
    # Integer elimination without division. Rows have only 15 entries at most.
    basis = {}
    for row in matrix:
        v = row
        for i, b in basis.items():
            if v[i]:
                v = [b[i]*x-v[i]*y for x,y in zip(v,b)]
        for i,a in enumerate(v):
            if a:
                basis[i] = v
                break
    return len(basis)


def complete_six():
    # Enumerate every face by closing each nonempty subset of the fifteen
    # matching indicators under its common zero entries and tight odd cuts.
    edges = list(combinations(range(6), 2))
    states = list(matchings(6,edges))
    check(len(states) == 15, "pair partitions")
    shores = [frozenset(S) for n in (1,3,5) for S in combinations(range(6),n)]
    rows = [tuple(int((a in S) != (b in S)) for a,b in edges) for S in shores]
    def mask(bits):
        return sum(1 << i for i,b in enumerate(bits) if b)
    edge_bits = [mask(x) for x in states]
    cut_bits = [mask(sum(a*b for a,b in zip(x,r)) == 1 for r in rows) for x in states]
    faces = {(0,(1 << len(rows))-1)}
    for a,b in zip(edge_bits,cut_bits):
        faces |= {(e|a,c&b) for e,c in faces}
    count = 0
    for active,tight in sorted(faces):
        if not active:
            continue
        pos = [i for i in range(15) if active >> i & 1]
        selected = [x for x,e,c in zip(states,edge_bits,cut_bits)
                    if e & active == e and c & tight == tight]
        check(bool(selected), "face closure")
        d = len(pos)
        k = rank_integer(selected)-1
        nested, basis, allrows = [], [], []
        for j,S in enumerate(shores):
            if tight >> j & 1:
                r = [rows[j][i] for i in pos]
                allrows.append(r)
                if all(S <= T or T <= S or S.isdisjoint(T) for T in nested):
                    nested.append(S)
                    basis.append(r)
        check(len(nested) <= 11 and rank_integer(basis) == rank_integer(allrows) == d-k,
              "maximal nested cuts and rank")
        check(d-k <= 7, "strong six vertex codimension")
        count += 1
    print("Six vertices,", count, "distinct nonempty faces from all 32767 nonempty subsets")


def halt_name(table, word, n):
    head = state = 0
    tape = dict(enumerate(word))
    for t in range(n+1):
        step = table[state, tape.get(head,0)]
        if step is None:
            return Q(1,2**(t+1))
        state, symbol, delta = step
        tape[head] = symbol
        head += delta
    return Q(0)


def signal_tests():
    count = 0
    for N in range(49):
        table = {(j,0): (j+1,0,1) if j<N else None for j in range(N+1)}
        h = Q(1, 2**(N+1))
        for n in range(51):
            a = halt_name(table, [], n)
            check(a == (h if N <= n else 0) and abs(h-a) <= Q(1,2**n), "halting name")
            count += 1
        # Alternating Taylor bounds at 0 < h <= 1/2.
        check(0 < h-h**3/6 <= h <= Q(1,2), "sine")
        check(0 < 1-h*h/2 < 1-h*h/2+h**4/24 < 1, "cosine")
    check(halt_name({(0,0):(0,0,-1)}, [], 80) == 0, "left drift")
    check(halt_name({(0,1):(1,0,-1),(1,0):(0,1,0),(0,0):None},
                    [1], 8) == 0, "negative cell")
    check(halt_name({(0,0):(1,1,-1),(1,0):(2,0,1),(2,1):None}, [], 2) == Q(1,8),
          "write and revisit")
    return count


def polynomial_step(p):
    # Ascending powers in u. Multiply P - P' by u squared.
    return [0,0] + [v-((i+1)*p[i+1] if i+1<len(p) else 0) for i,v in enumerate(p)]


def field_tests():
    p = [1]
    for n in range(14):
        pn = polynomial_step(p)
        bound = sum(abs(a)*factorial(i) for i,a in enumerate(p))
        for u in (Q(1,9),Q(1),Q(5,2),Q(23)):
            f = sum(a*u**i for i,a in enumerate(p))
            df = sum(i*a*u**(i-1) for i,a in enumerate(p) if i)
            check(sum(a*u**i for i,a in enumerate(pn)) == u*u*(f-df), "jet recurrence")
            check(abs(f) <= bound*sum(u**i/factorial(i) for i in range(len(p))), "jet bound")
        if n < 3:
            check((-1)**n*sum(p) == (1,-1,-1)[n], "radial derivative at 4")
        p = pn
    total = 0
    for r in product(map(Q,(-2,-1,0,1,2)),repeat=3):
        q = sum(t*t for t in r)
        J = ((0,-1,0),(1,0,0),(0,0,0))
        V = (-r[1],r[0],Q(0))
        for c,cp,cpp,b,db,nu in ((Q(2),Q(-1,3),Q(5,7),Q(-4),Q(1),Q(2,5)),
                                (Q(1),Q(-1),Q(-1),Q(1),Q(-1),Q(23,9))):
            def grad(i,j):
                return b*(2*r[j]*cp*V[i]+c*J[i][j])
            check(sum(grad(i,i) for i in range(3)) == 0, "divergence")
            for i in range(3):
                lap = sum(b*((2*cp+4*r[j]**2*cpp)*V[i]+4*r[j]*cp*J[i][j]) for j in range(3))
                conv = sum(b*c*V[j]*grad(i,j) for j in range(3))
                check(conv == -b*b*c*c*(r[i] if i<2 else 0), "convection")
                f0 = db*c*V[i]+conv
                f1 = -b*(4*q*cpp+10*cp)*V[i]
                check(f0 == nu*lap+f0+nu*f1, "viscous cancellation")
                total += 1
    for j in range(-24,25):
        u = Q(j,17)
        a,b = (1-u*u)/(1+u*u),2*u/(1+u*u)
        check(a*a+b*b == 1, "orthogonal rotation")
        for x,y in ((Q(-1),Q(3)),(Q(4,7),Q(-3,5))):
            check((a*x-b*y)**2+(b*x+a*y)**2 == x*x+y*y, "preserve radius")
    for nu,v0,v1 in product((Q(1,17), Q(4)),(Q(-7),Q(3,8)),(Q(31,13),Q(-19))):
        for j in range(9):
            e = Q(1,2**j)
            K = 1+abs(nu-e)
            for i,k,l in product((-e,e),repeat=3):
                err = abs(v0+i+(nu+k)*(v1+l)-(v0+nu*v1))
                check(err <= e*(2+K+abs(v1)), "oracle enclosure")
    print("Transport",signal_tests(),"signal cases,",total,"force identities, 14 jet orders")



def analytic_certificates():
    # For 0 <= x <= 1 Taylor lower bounds have tail at most
    # 2*x**(j+1)/(j+1)!. Invert both endpoints for negative arguments.
    def taylor(q):
        x = abs(q)
        lo = sum(x**j/factorial(j) for j in range(19))
        hi = lo + 2*x**19/factorial(19)
        return (lo, hi) if q >= 0 else (1/hi, 1/lo)

    exponentials = 0
    for i in range(-8, 9):
        q = Q(i, 8)
        lo, hi = taylor(q)
        for n in (2, 4, 8, 16, 32, 64, 128):
            a = (1 + q/n)**n
            b = (1 - q/n)**(-n)
            check(0 < a <= lo <= hi <= b, "exponential enclosure")
            exponentials += 1

    # Nested finite alternating intervals, with the error used by pi_name.
    lo, hi = Q(0), Q(4)
    for n in range(9):
        j = 2 * 2**n
        u = 4 * sum(Q((-1)**k, 2*k+1) for k in range(j))
        v = u + Q(4, 2*j+1)
        check(lo <= u < v <= hi and v-u <= Q(1, 2**n), "Leibniz interval")
        lo, hi = u, v

    products = 0
    for k in range(6):
        sizes = tuple(j + factorial(j) + 10 for j in range(k))
        for n in (0, 1, 4, 9):
            eps = Q(1, 2**n)
            for signs in product((-1, 1), repeat=k):
                x, y, bound = Q(1), Q(1), 1
                for b, s in zip(sizes, signs):
                    x *= b
                    y *= b+s*eps
                    bound *= b+2
                check(abs(y-x) <= eps*bound and abs(x) <= bound, "product loss")
                products += 1
    for k in range(65):
        check(k*Q(1,2**(k+7)) <= Q(1,128), "extra precision")

    # Scalar inequality underlying the summed energy estimate.
    count = 0
    for nu in (Q(1,13), Q(1), Q(29,7)):
        for a,b,d,y,z in product((Q(-3),Q(-1,7),Q(0),Q(2)), repeat=5):
            lhs = -z*(a*y-b*d)
            rhs = (a*a/(4*nu)+1)*z*z + d*d*(a-b)**2 + nu*(y-d)**2
            check(lhs <= rhs, "viscous absorption")
            count += 1
    print("Analysis", exponentials, "exponential intervals, 9 pi intervals,",
          products, "products,", count, "viscous estimates")


def main():
    inventory()
    graph_tests()
    complete_six()
    field_tests()
    analytic_certificates()
    print("PASS exact finite and source checks only")


if __name__ == "__main__":
    main()
