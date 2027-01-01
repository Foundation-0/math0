"""Finite diagnostics, not a proof of any infinite assertion."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations as choose, permutations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def reject(reason, f, *args):
    try:
        f(*args)
    except ValueError as error:
        if str(error) == reason:
            return
        raise
    raise ValueError('survived mutation '+reason)


MODULES = {
    'BorsukIncidence': ('Mathlib', 'Twofold.obstruction'),
    'BorsukProjectors': ('Mathlib', 'projector_geometry gap_from_small_cover'),
    'BorsukPartners': ('BorsukIncidence', 'support_obstruction three_miss'),
    'BorsukLabeling': ('BorsukPartners BorsukProjectors', 'open_labels_of_cover borsuk_of_facets'),
    'BorsukRigidity': ('BorsukLabeling', 'facets_of_rigidity borsuk_of_rigidity'),
    'BorsukExtension': ('BorsukLabeling', 'rangeWeight_continuous rangeWeight_projector spectralLabels_continuous spectralLabels_odd spectralLabels_ne_zero spectralLabels_full_rank spectralLabels_pair'),
    'CliqueFreeCuts': ('Mathlib', 'sparse_step_exists dyadic_triangle_bound'),
    'CliqueFreeReduction': ('Mathlib', 'average_of_pruning cube_max trial_lower'),
    'CliqueFreeStationary': ('CliqueFreeReduction', 'stationary variation_nonneg closed_loss average_of_triangles'),
    'CliqueWeights': ('Mathlib', 'mass_nn mass_mono links_swap'),
    'CliqueGroups': ('CliqueWeights CliqueFreeCuts', 'groups'),
    'CliqueGrowth': ('CliqueWeights', 'ten_exp growth'),
    'CliqueSplit': ('CliqueWeights', 'split_graph'),
    'CliquePerturb': ('CliqueWeights CliqueFreeStationary', 'inside_links good_max'),
    'CliqueDyadic': ('CliqueGroups CliqueGrowth CliqueSplit', 'good_triangles'),
    'CliqueFreeLog': ('CliquePerturb CliqueDyadic', 'triangle_estimate logarithmic_independence_bound'),
    'EuclideanPairs': ('Mathlib', 'classification_pairs'),
    'LineColor': ('EuclideanPairs', 'ramsey_sum_obstruction field_spherical classification_line'),
    'RamseyGeometry': ('EuclideanPairs', 'congruent_rows'),
    'TensorProjection': ('EuclideanPairs', 'tensor_projection project_row'),
    'RamseyWords': ('Mathlib', ''),
    'RamseyCompact': ('RamseyWords EuclideanPairs', 'finite_letters word_cost ramsey_of_word'),
    'RamseyEndpoints': ('RamseyWords', 'word_ramsey'),
    'RamseyScales': ('RamseyCompact RamseyEndpoints', 'finiteSq_scale scale_path endpoints_of_scales ramsey_of_scales'),
    'RamseyFit': ('RamseyScales', 'finiteSq_padSpace fit_pair'),
    'RamseyCorrection': ('Mathlib', 'correctionSeries_le correction_fraction'),
    'RamseyAverage': ('RamseyCorrection', 'average_product average_depth'),
    'RamseyBudget': ('RamseyAverage', 'average_budget'),
    'RamseyCompletion': ('RamseyFit', 'dist_permuteSpace permutedCopies_of_rows'),
    'RamseyFractions': ('RamseyFit RamseyBudget', 'difference_mem finite_budget join_budgets'),
    'RamseyPermutations': ('RamseyFractions RamseyCompletion', 'scales_of_permutations ramsey_of_balanced_rows'),
    'RamseyNecessity': ('RamseyGeometry TensorProjection LineColor', 'ramsey_implies_field'),
}


def source(s, deps):
    check(re.findall(r'^import (.+)$',s,re.M) == deps.split()
          and len(re.findall(r'\bimport\b',s)) == len(deps.split()), 'imports')
    check(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx|run_tac|run_cmd|'
                        r'set_option|opaque|elab|extern|implemented_by|ofReduceBool)\b',s),'escape')


def provenance():
    check(len(set(OLD)) == 43 and not set(OLD).intersection(PINS),'previous')
    path = ROOT/'refs/upstream_math/lean/ComparatorChallenges'
    if path.exists():
        doc = (ROOT/'FAMOUS_CONJECTURES_SOLVES.md').read_text(encoding='utf8')
        for name,(i,j,digest) in PINS.items():
            data = (path/(name+'.lean')).read_bytes()
            check(sha256(data).hexdigest() == digest,'digest')
            check('\n'.join(data.decode().splitlines()[i-1:j]) in doc,'statement')
    check({x.stem for x in ROOT.glob('*.lean')} == set(MODULES),'inventory')
    done = {'Mathlib'}
    for name,(deps,lemmas) in MODULES.items():
        check(set(deps.split()) <= done,'dependency order')
        text = (ROOT/(name+'.lean')).read_text(encoding='utf8')
        source(text,deps)
        if name == 'RamseyWords':
            check(re.findall(r'^(?:inductive|def) (\w+)',text,re.M) ==
                  ['WeightedWord','WeightedPath','Endpoints'],'words')
        if name == 'CliqueFreeLog':
            doc = (ROOT/'FAMOUS_CONJECTURES_SOLVES.md').read_text(encoding='utf8')
            header = doc.split('theorem logarithmic_independence_bound',1)[1].split(':= by',1)[0]
            check('theorem logarithmic_independence_bound'+header+':= by' in text,'graph signature')
            if path.exists():
                definition = (path/(name+'.lean')).read_text(encoding='utf8').splitlines()[6:9]
                check('\n'.join(definition) in (ROOT/'CliqueFreeReduction.lean').read_text(encoding='utf8'),
                      'degree definition')
        for t in lemmas.split():
            check(re.search(r'^theorem '+re.escape(t)+r'\b',text,re.M),'missing '+t)
        reject('escape',source,text+'\nexample : False := by sorry',deps)
        reject('imports',source,'import Other\n'+text,deps)
        done.add(name)
    print('References checked.' if path.exists() else 'References absent, skipped.')


def metric(x,y,k=2):
    def dot(a,b):
        return sum(i*j for i,j in zip(a,b))
    def proj(a):
        return [F(i*j,dot(a,a)) for i,j in product(a,repeat=2)]
    u,v = proj(x),proj(y)
    d = sum((a-b)**2 for a,b in zip(u,v))
    check(sum(u[::5]) == 1 and d == 2-k*F(dot(x,y)**2,dot(x,x)*dot(y,y)),'distance')
    check((d == 2) == (dot(x,y) == 0),'orthogonal')
    return d


def spectral(diagonal, sign=-1):
    # The four test weights max(2*u_i^2-1,0) need not cover.
    # On each diagonal block the supremum is attained at a basis vector.
    directions = list(product((-1,0,1),repeat=4))
    def block(a):
        squares = [F(0)]*4
        for x in directions:
            y = [z*t for z,t in zip(a,x)]
            norm = sum(t*t for t in y)
            if not norm:
                continue
            base = sum(t*t for t in x)
            for i,t in enumerate(y):
                value = F(max(2*t*t-norm,0)**2,norm*base)
                check(value<=F(t*t,base)<=a[i]**2,'operator bound')
                squares[i] = max(squares[i],value)
        check(squares==[t*t for t in a],'supremum')
        return squares
    pos = block(tuple(max(t,0) for t in diagonal))
    neg = block(tuple(max(-t,0) for t in diagonal))
    check([p+sign*n for p,n in zip(pos,neg)]==[t*abs(t) for t in diagonal],'spectral signs')


def borsuk():
    for diagonal in product((-2,0,3),repeat=4):
        spectral(diagonal)
    reject('spectral signs',spectral,(-2,0,0,3),1)
    V = [(1,0,0,0),(0,1,0,0),(-1,0,0,0),(1,-2,3,4),(3,4,0,0)]
    check({0,2} <= {metric(u,v) for u,v in product(V,repeat=2)},'endpoints')
    reject('distance',metric,V[0],V[-1],1)
    # Normalize by the diameter. Two open neighborhoods of one piece
    # cannot reach both endpoints of a diameter at the limiting radius.
    for k in range(32):
        diameter = F(k,32)
        radius = (1-diameter)/2
        check(radius>0 and diameter+2*radius==1,'radius')
        check(diameter+2*(radius+F(1,128))>1,'radius excess')
    C = frozenset(range(6))
    pairs = tuple(map(frozenset,choose(C,2)))
    options = [(t,C-t) for t in map(frozenset,choose(C,3)) if 0 in t]
    hist = Counter()
    for ts in product(*options):
        if not all(sum(p <= t for t in ts) == 2 for p in pairs):
            continue
        check(all(sum(t <= C-p for t in ts)==2 for p in pairs),'quad')
        for f in product(C,repeat=4):
            h = [sum(y in t for y in f) for t in ts]
            i = min(C.difference(f))
            hits = [k for t,k in zip(ts,h) if i in t]
            check(len(hits)==5 and sum(hits)==8 and sum(h)==20 and min(h)<2,'incidence')
            hist[min(h)] += 1
    check(hist == {0:6912,1:8640},'histogram')
    print('Borsuk: 1024 selections, 12 systems, 15552 partner maps.')


def graph(n,E,w,k=3):
    N = [set() for i in range(n)]
    for i,j in E:
        N[i].add(j)
        N[j].add(i)
    def edge(S):
        return sum(w[i]*w[j] for i,j in E if i in S and j in S)
    M = edge(range(n))
    T = sum(w[i]*w[j]*w[z] for i,j in E for z in N[i]&N[j] if z>j)
    s = [sum(w[j] for j in A) for A in N]
    h = [2*edge(A) for A in N]
    check(sum(a*b for a,b in zip(h,w))==6*T,'orientation')
    loss = sum(w[i]*(w[i]+s[i]+edge(A|{i})) for i,A in enumerate(N))
    check(loss == 2*M+k*T+sum(w[i]**2*(1+s[i]) for i in range(n)),'deletion')
    return M,T,s,h


def variation(w, edges, s, sign=1):
    # Formal log values at w are -s. Ratios at the new points are
    # indeterminates sampled in Q. This tests the expansion, not optimality.
    q = [F(i*(i+2),3) for i in range(len(w))]
    u = [F(2*i-3,7) if i else 0 for i in range(len(w))]
    def energy(v):
        return sum(v[i]*v[j] for i,j in edges)
    baseline = sum(x*(1+y) for x,y in zip(w,s))-energy(w)
    trial = sum(x*(1+y-z) for x,y,z in zip(q,s,u))-energy(q)
    cost = sum(x*(z-1)+y for x,y,z in zip(q,w,u))
    check(baseline-trial == cost+sign*energy([x-y for x,y in zip(q,w)]),'variation')


def cutoff(degrees, coefficient=2):
    d = F(sum(degrees),len(degrees))
    low = sum(x<=coefficient*d for x in degrees)
    check(d>=2 and 2*low>=len(degrees),'half')
    return low


def split_graph(n, E, w, group, factor=3):
    # Lift an edge once, to the two copies picked by its opposite endpoints.
    N = {i:set() for i in range(n)}
    P = {}
    for i,j in E:
        N[i].add(j)
        N[j].add(i)
        a,b = (i,group(i,j)),(j,group(j,i))
        P.setdefault(a,set()).add(b)
        P.setdefault(b,set()).add(a)
    old = sum(w[i]*w[j]*w[k] for i in N for j in N[i] for k in N[i]&N[j])
    new = sum(w[a[0]]*w[b[0]]*w[c[0]] for a in P for b in P[a] for c in P[a]&P[b])
    cut = sum(w[i]*w[j]*w[k] for i in N for j in N[i] for k in N[i]&N[j]
              if group(i,j)!=group(i,k))
    check({(a[0],b[0]) for a in P for b in P[a]}=={(i,j) for i in N for j in N[i]}
          and sum(map(len,P.values()))==2*len(E),'edge projection')
    check(cut<=old-new<=factor*cut,'triangle loss')
    return old,new,cut


def clique():
    E = list(choose(range(4),2))[:-1]
    check(graph(4,E,[1,2,3,4])==(23,14,[9,8,3,3],[28,14,4,4]),'diamond')
    reject('deletion',graph,4,E,[1,2,3,4],2)
    def diamond(i,j):
        return int(i==0 and j==3)
    check(split_graph(4,E,[1,2,3,4],diamond)==(84,36,16),'diamond split')
    reject('triangle loss',split_graph,4,E,[1,2,3,4],diamond,2)
    check(graph(4,[(0,1),(1,2),(2,3),(0,3)],[1]*4)==(4,0,[2]*4,[0]*4),'cycle')
    reject('variation',variation,[1,2,3,4],E,[9,8,3,3],-1)
    reject('half',cutoff,[3,3,3,3,0,0],1)
    for n in range(5,40):
        check(cutoff([n-1,2,2]+[1]*(n-3))==n-int(n>5),'cutoff equality')
    for k in range(5,15):
        check(cutoff([k]*(2*k)+[0]*(2*k+1))==2*k+1,'near half')
    for n in range(1,6):
        pairs = list(choose(range(n),2))
        for mask in range(1<<len(pairs)):
            edges = [p for i,p in enumerate(pairs) if mask>>i & 1]
            w = [F(i+1,n+1) for i in range(n)]
            _,_,s,_ = graph(n,edges,w)
            variation(w,edges,s)
            split_graph(n,edges,w,lambda u,v:(u+1)*v%3)
            d = F(2*len(edges),n)
            check(2*sum(sum(i in e for e in edges)<=2*d for i in range(n))>=n,'cutoff')
    for x in (128,130,256):
        check(x**10 < F(8,3)**(x//2) and F(1,x**8)<=F(1,2*x**4),'growth')
        check(sum(F(1,(2**j)*x) for j in range(1,13)) == F(4095,4096*x),'dyadic')
        # The ceiling is an indeterminate here. Test the identity at rational values.
        for ceiling in [F(1), F(25,3), F(10**12)]:
            for r in range(4,12):
                A = 9 + 300*(4*r+10)**2
                Q = 6*ceiling+A
                check((x-6)*(ceiling-Q/x)-x*(ceiling-2*Q/x)-A == 6*Q/x,'rate')
    print('Clique: 1099 graphs, split projection, sharp loss factor 3, cutoff and rates.')


def stencil(a,b):
    for x in (-1,1):
        check(sorted(i+x*j for i,j in a)==sorted(i+x*j for i,j in b),'permutation')
    check([sum(j*j for i,j in side) for side in (a,b)]==[50,18],'Gram')


def tensor(c):
    # In basis 1, left root, right root, product. Square of either root is 2.
    check((c[0]+2*c[3],c[1]+c[2]) == (-2,0),'multiplied')
    for s in (-1,1):
        check((c[0],c[1],c[2],c[3]+s*s)==(0,0,0,0),'tensor')


def projection(rad=3):
    # K = Q(sqrt(2)), extended by sqrt(3). The basis is (1,sqrt(3)).
    # Multiplication in K tensor K uses separate exponents mod 2.
    def mul(a,b):
        return (a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def box(a,b):
        return tuple(a[i%2]*b[i//2] for i in range(4))
    def join(a,b,k):
        return tuple(x+k*y for x,y in zip(a,b))
    def B(x,y):
        return join(box(x[0],y[0]),box(x[1],y[1]),rad)
    def times(a,b):
        result = [0]*4
        for i,j in product(range(4),repeat=2):
            result[i^j] += a[i]*b[j]*2**((i&j).bit_count())
        return tuple(result)
    values = ((0,0),(1,0),(0,1),(F(-1,2),2))
    inputs = tuple(product(values,repeat=2))
    for x,y in product(inputs,repeat=2):
        t = B(x,y)
        check((t[0]+2*t[3],t[1]+t[2]) ==
              join(mul(x[0],y[0]),mul(x[1],y[1]),3),'descent product')
        for a,b in product(values,repeat=2):
            ax = tuple(mul(a,i) for i in x)
            by = tuple(mul(b,i) for i in y)
            check(B(ax,by)==times(box(a,b),t),'two scalars')
    check(B(((0,1),(0,0)),((1,0),(0,0))) !=
          B(((1,0),(0,0)),((0,1),(0,0))),'factor separation')


def line(x,y,z,sign=1):
    coeff = (y-z,sign*(z-x),x-y)
    m = (x-y)*(x-z)*(y-z)
    check(m!=0,'distinct')
    check(sum(coeff)==0 and sum(a*b for a,b in zip(coeff,(x,y,z)))==0,'affine')
    def scores(t):
        norm = (F(3,5)*t+7)**2+(F(4,5)*t-2)**2+9
        return [F(c*norm,m) for c in coeff]
    def color(q):
        return tuple(int(F(7,2)*(a%2)) for a in q)
    values = list(map(scores,(x,y,z)))
    check(sum(row[i] for i,row in enumerate(values))==1,'unit moment')
    check(len(set(map(color,values)))>1,'bucket obstruction')


def lagrange(u,z,denom=2):
    norm = lambda a: sum(x*x for x in a)
    dot = sum(x*y for x,y in zip(u,z))
    wedge = sum((a*d-b*c)**2 for a,c in zip(u,z) for b,d in zip(u,z))
    check(F(wedge,denom)+dot**2==norm(u)*norm(z),'minor factor')


def balanced_box(d,n):
    # At every sign vector the four evaluations for each axis agree.
    # The normalization divisor is represented by its square.
    for x in product((-1,1),repeat=d):
        high,low = [],[]
        for a in x:
            high.extend((n*a,-n*a,a,-a))
            low.extend((n,-n,a,-a))
        check(Counter(high)==Counter(low),'box fibers')
    tau = F(d,n*n)
    for z in product((-1,0,1),repeat=d):
        r = sum(x*x for x in z)
        high,low = F((2*n*n+2)*r,2*n*n), F(2*r,2*n*n)
        common = F(sum((int(k==i)*z[l]-int(l==i)*z[k])**2
                       for i,k,l in product(range(d),repeat=3)),2*n*n)
        check(high-low==r and low+common==tau*r and (high+common)/(1+tau)==r,
              'box normalization')
    check(tau/(1+tau)<tau,'box strict ratio')


def orbit(invert=True):
    H = list(permutations(range(3)))
    def compose(g,h):
        return tuple(g[i] for i in h)
    def inverse(w):
        return tuple(-x for x in reversed(w))
    def reduce_word(*seq):
        stack = []
        for word in seq:
            for x in word:
                if stack and stack[-1]==-x:
                    stack.pop()
                else:
                    stack.append(x)
        return tuple(stack)
    e=H[0]
    w={g:(k+1,) for k,g in enumerate(H)}
    cost={g:1 for g in H}
    for k in range(1,5):
        nxt,charge={},{}
        for h in H:
            order=[compose(g,h) for g in H]
            check(sorted(order)==H,'orbit')
            a=order.index(e)
            pre=reduce_word(*(w[g] for g in order[:a]))
            post=reduce_word(*(w[g] for g in order[a+1:]))
            tail=inverse(w[e]) if invert else w[e]
            nxt[h]=reduce_word(*(w[g] for g in order),tail)
            # One conjugate of the suffix costs exactly its assigned
            # certificate length. The conjugating word is free.
            check(nxt[h]==reduce_word(pre,w[e],post,inverse(w[e])),'conjugation')
            charge[h]=sum(cost[g] for g in order if g!=e)
            check(F(charge[h],6**k)==F(5,6)**k,'orbit rate')
        w,cost=nxt,charge


def euclidean():
    orbit()
    reject('conjugation',orbit,False)
    for d in range(1,5):
        vec = list(product((-1,0,1),repeat=d))
        for u,z in product(vec,repeat=2):
            lagrange(u,z)
        for n in (1,2,10**4):
            balanced_box(d,n)
    reject('minor factor',lagrange,(1,0),(0,1),1)
    print('Euclidean: 7380 ordered minor tests, 12 boxes, 4 group products over six translations.')
    projection()
    reject('descent product',projection,2)
    for triple in permutations([F(i,3) for i in range(-5,6)],3):
        line(*triple)
    reject('distinct',line,0,1,0)
    reject('affine',line,-1,0,1,-1)
    print('Euclidean: 4096 scaled tensor products and 990 ordered triples.')
    a,b = [(0,4),(0,-4),(0,3),(0,-3)],[(4,0),(-4,0),(0,3),(0,-3)]
    stencil(a,b)
    reject('permutation',stencil,a,[(5,0)]+b[1:])
    tensor((0,0,0,-1))
    reject('tensor',tensor,(0,1,-1,-1))
    for b,c in product(range(-5,6),repeat=2):
        check((1-b+c)-2*c+(1+b+c)==2,'monic')
    for n in range(1,20):
        r = F(1,2*n)
        for t in range(1,n+1):
            a = (F(1,t)-r)/(1-r)
            check(0<a<=1 and t*(a+r*(1-a))==1,'scale')
    print('Euclidean: tensor kernel, Gram ratio 9/25, monic obstruction, 190 scales.')


OLD = """FourRowPermanent AtomicGaussian DimensionTenPair FiniteCongruenceGraph GaussianFiniteEntropy
EuclideanRamseyNine GrothendieckElementaryExpansion FormulaHitting ProjectionVolume EuclideanRamseySpherical
SnakyCertificate SnakyConditional SnakyTwentyOne ThreeStateTreeClauses ThreeStateSupercritical
HadamardCubeFiber HilbertCrouzeix CrouzeixHilbert DirectCrouzeix PartialPermutation
TraceIdealTransportSupport DimensionTenChannel EuclideanRamseyCircle EuclideanRamseyQuadratic EuclideanRamseyTransitive
FiniteEntropySeparation MatchingEntropyBounds MatchingPSD MatchingAffineLift BinaryMatching
GroupRingDeterminant CauchyHorizonBranching EulerHarmonicJets EulerLocalFlows ExactFourier
EntangledGames AlgorithmicThinTrees MatrixRemoval MetricEntropyDuality C1EntropyCounterexample
TriangleFace MidpointLenses TruffetCounterexample""".split()
PINS = {
    'BorsukNine': (25,29,'c097288178f7b71023274b9cc3e5b600fad2e9b4c85bd635b7bf06c307fc631c'),
    'CliqueFreeLog': (11,16,'f2da8879eb520c1fcc7812d3d476f528b54dd7405c00a8f4c0488e212379c2d2'),
    'EuclideanRamsey': (42,45,'cb2ede9a1f7b6c2784acfcace10de725268779be904e8b81771e79044233ac0c'),
}


if __name__ == '__main__':
    provenance()
    borsuk()
    clique()
    euclidean()
    print('Finite checks passed. Two general formal proofs pending.')
