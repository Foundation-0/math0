"""Offline CPU certificate and frozen evidence audit. Standard library, no floats.
Arithmetic on reported decimals is exact. It does not turn measurements into proofs.
"""
import csv
import hashlib
import json
import re
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
E = ROOT / "evidence"
SEAL = "5ef28b859d1ba04667acef810cd59871b23cbcd31cec6207e81519dee0a489b0"
SIZES = (64, 256, 1024, 4096)
EPS = F(1, 10000)
class Reject(ValueError):
    pass

def need(ok, tag):
    if not ok:
        raise Reject(tag)

def unique(items):
    need(len(items) == len(dict(items)), "duplicate key")
    return dict(items)

def forbidden(_):
    raise Reject("noninteger JSON number")

def parse(s):
    return json.loads(s, object_pairs_hook=unique, parse_float=forbidden, parse_constant=forbidden)

def rat(s):
    need(type(s) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", s), "rational type")
    q = F(s)
    need(str(q) == s, "noncanonical rational")
    return q

def numeric(s):
    need(type(s) is str and len(s)<64 and re.fullmatch(
        r"-?(?:[1-9][0-9]*|0)(?:\.[0-9]+)?(?:e[+-]?[0-9]{1,3})?", s), "metric format")
    return F(s)

def natural(s):
    need(type(s) is str and re.fullmatch(r"(?:[1-9][0-9]*|0)", s), "natural")
    return int(s)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def shape(x):
    if isinstance(x, dict):
        return {k:shape(v) for k,v in x.items()}
    if isinstance(x, list):
        return [shape(v) for v in x]
    return type(x)

# Sparse polynomials over Q in commuting indeterminates. Monomials are sorted strings.
class Poly(dict):
    def __init__(self, val):
        if isinstance(val, str):
            val = {val:1}
        if not isinstance(val, dict):
            val = {"":F(val)}
        super().__init__((k, v) for k,v in val.items() if v)

    def __add__(self, other):
        out = defaultdict(int, self)
        for k,v in Poly(other).items():
            out[k] += v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return (-self) + v

    def __mul__(self, v):
        out = defaultdict(int)
        for x,a in self.items():
            for y,b in Poly(v).items():
                out["".join(sorted(x+y))] += a*b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out = out*self
        return out

def identities():
    a,b,c,d,g,h,j,k,m,n,p,q,r,s,t,v,w,x,y,z = map(Poly, "abcdghjkmnpqrstvwxyz")
    risk = s*b**2-2*c*a*b+v*a**2
    diff = (1-h)**2*p+q
    obs = h*h*p+q
    step = m*(y-2*x+w)+d*(y-w)+k*x
    def energy(y,x):
        return m*(y-x)**2+k*y*x
    equations = {
        "Wiener completion": (v*risk, (s*v-c*c)*b*b+(v*a-c*b)**2),
        "passive gap": (diff*obs-p*q, (obs-h*p)**2),
        "inverse wall": (q-h*h*diff,(1-h)*((1+h)*q-h*h*(1-h)*p)),
        "complex residual": ((a-c)**2+(b-d)**2, a*a+b*b-2*(a*c+b*d)+c*c+d*d),
        "wave square": (4*(z*z+g*z+j*k),(2*z+g)**2-(g*g-4*j*k)),
        "critical": (z*z+2*t*z+t*t,(z+t)**2),
        "continuous energy": (k*x*v+v*(-k*x-g*v),-g*v*v),
        "discrete discriminant": ((2*m-k)**2-4*(m+d)*(m-d),4*d*d-k*(4*m-k)),
        "disk transform": ((1+a)*(1+w)**2-(2-z)*(1-w)*(1+w)+(1-a)*(1-w)**2,
                           (4-z)*w*w+4*a*w+z),
        "gap factorization": ((1+s)*r*r-(2-s*s)*r+1-s,((1+s)*r-1)*(r-1+s)),
        "crossover": ((1-s*s)*(1+s)-(1+s*s),s*(1-2*s-s*s)),
        "heavy ball band": (((a+b)**2+(b-a)**2-4*k)**2-4*(a+b)**2*(b-a)**2,
                            16*(k-a*a)*(k-b*b)),
        "HB gain": (2*a*(a*a+b*b)-2*a*a*(a+b),2*a*b*(b-a)),
        "lookahead": (4*(1-z)**2-4*(1-z)*(1+s)*(1-s),4*(1-z)*(s*s-z)),
        "split": (4*energy(y,x),(4*m-k)*(y-x)**2+k*(y+x)**2),
        "dissipation": (energy(x,w)-energy(y,x),d*(y-w)**2-(y-w)*step),
        "two couplings": ((a-F(3,5))**2+(a-F(4,5))**2,2*(a-F(7,10))**2+F(1,50))
    }
    for name,(left,right) in equations.items():
        need(left==right,name)
    return len(equations)

def transpose(a):
    return list(map(list,zip(*a,strict=True)))

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in transpose(b)] for row in a]

def add(a,b):
    return [[x+y for x,y in zip(u,v,strict=True)] for u,v in zip(a,b,strict=True)]

def mat(a):
    return [list(map(rat,row)) for row in a]

def cascade(c):
    ident = [[1,0],[0,1]]
    half = F(1,2)
    layers = [[[1,half],[0,half]],[[half,0],[half,1]],[[1,0],[0,half]]]
    need(mm(*layers[:2]) != mm(*reversed(layers[:2])), "commuting test")
    h,q = ident,[[0,0],[0,0]]
    for layer,noise in zip(layers,[F(1,4),F(1,16),F(1,16)],strict=True):
        h = mm(layer,h)
        q = add(mm(mm(layer,q),transpose(layer)),[[noise,0],[0,noise]])
    need(h==mat(c["M"]), "cascade order")
    need(q==mat(c["Q"]), "transported noise")
    v = add(mm(h,transpose(h)),q)
    w = mat(c["W"])
    need(v[0][0]>0 and v[0][0]*v[1][1]>v[0][1]**2, "positive pivot")
    need(mm(w,v)==transpose(h),"Wiener normal equation")
    loss = raw = 0
    for x,y,a,b,c1,d,e,f in product((-1,1),repeat=8):
        u,v1 = x+F(y+a,2), F(y+b,2)
        i,j = u/2+F(c1+e,4), u/4+v1/2+F(d,8)+F(f,4)
        loss += sum((p*i+q0*j-target)**2 for (p,q0),target in zip(w,(x,y),strict=True))
        raw += (i-x)**2+(j-y)**2
    need(loss/256 == rat(c["risk"]) == 2-sum(mm(w,h)[i][i] for i in range(2)), "Schur risk")
    need(raw/256==rat(c["raw"]), "raw risk")
    need(loss/raw==rat(c["ratio"])<1, "risk ratio")

def scalar(w):
    wall,tie = rat(w["inverse_wall"]),rat(w["wiener_tie"])
    need(wall>0 and 4*wall==F(1,4)+wall, "inverse wall")
    need(F(1,4)+tie==F(1,2),"Wiener tie")
    for q in (wall/2,wall,wall*2,tie,2*tie):
        raw = F(1,4)+q
        need((4*q>raw)==(q>wall) and (F(1,2)/raw>1)==(q<tie),"SNR signs")
    P = [[F(2),F(1)],[F(1),F(3)]]
    H,R = [[1,1],[0,1]],[[1,0],[0,2]]
    S = add(mm(mm(H,P),transpose(H)),R)
    (a,b),(_,d) = S
    inv = [[x/(a*d-b*b) for x in row] for row in [[d,-b],[-b,a]]]
    target = mm(mm(mm(mm(P,transpose(H)),inv),H),P)
    for order in ((0,1),(1,0)):
        post = P
        for i in order:
            u = [row[0] for row in mm(post,transpose([H[i]]))]
            den = sum(x*y for x,y in zip(H[i],u))+R[i][i]
            post = add(post,[[-x*y/den for y in u] for x in u])
        need(add(post,target)==P, "innovation order")

def laplacian(L,k):
    need(L==transpose(L),"Laplacian symmetry")
    for i,row in enumerate(L):
        need(row[i]==k and sum(row)==0 and all(v in (0,-1) for j,v in enumerate(row) if i!=j),
             "Laplacian degree")
    reached = {0}
    for _ in L:
        reached |= {j for i in reached for j,z in enumerate(L[i]) if z<0}
    need(len(reached)==len(L),"connectedness")

def cayley(c,k):
    S = c["offsets"]
    need(c["k"]==len(set(S))==k and all(0<i<16 for i in S), "generator set")
    L = [[k if i==j else -int(i^j in S) for j in range(16)] for i in range(16)]
    laplacian(L,k)
    # Independent action on every Walsh character, plus the Gram matrix.
    T = [[(-1)**((a&i).bit_count()) for i in range(16)] for a in range(16)]
    need(mm(T,transpose(T))==[[16*int(i==j) for j in range(16)]for i in range(16)],"Walsh basis")
    vals = Counter()
    for u,v in zip(T,mm(T,L)):
        need(v==[v[0]*x for x in u],"eigenvector")
        vals[k-v[0]] += 1
    need(sorted(vals.items(),reverse=True)==list(map(tuple,c["spectrum"])),"spectrum")
    need(vals[k]==1 and all(t*t<=4*(k-1) for t in vals if t!=k),"Ramanujan")
    # Two cliques, optional deleted matching, then a degree-preserving two-edge switch.
    bar = [[k if i==j else -int(i//8==j//8 and (k==7 or i^j!=1))
            for j in range(16)] for i in range(16)]
    for i,j in [(0,2),(8,10)]:
        bar[i][j]=bar[j][i]=0
    for i,j in [(0,8),(2,10)]:
        bar[i][j]=bar[j][i]=-1
    laplacian(bar,k)
    v = [[1]*8+[-1]*8]
    need(mm(mm(v,bar),transpose(v))==[[8]] and min(k-t for t in vals if t!=k)==4,"same size")
    return L

def fourier():
    # Formal shifts modulo Z^n-1, before specializing Z to a primitive root.
    # Tested for cycles of both parities and product tori, including all grid axes.
    for n in (3,4,5,7,8,16):
        for j,x in product(range(n),repeat=2):
            idx = lambda a:(a*j)%n
            need(Counter([idx((x-1)%n),idx((x+1)%n)])==
                 Counter([(idx(x)-j)%n,(idx(x)+j)%n]), "cycle shifts")
    for axes in ((3,5),(4,4,4),(4,8,8),(8,8,16),(16,16,16)):
        # Separate Fourier variables in the tensor product quotient ring.
        for u in product(*map(range,axes)):
            v = tuple((2*a+1)%n for a,n in zip(u,axes))
            actual,expected=[],[]
            for i,n in enumerate(axes):
                for sign in (-1,1):
                    w=list(v)
                    w[i]=(w[i]+sign)%n
                    actual.append(tuple(a*b%r for a,b,r in zip(w,u,axes)))
                    expected.append(tuple((a*b+(sign*b if i==j else 0))%r
                                          for j,(a,b,r) in enumerate(zip(v,u,axes))))
            need(Counter(actual)==Counter(expected),"torus shifts")

def dynamics(w):
    t = w["damping"]
    J,m,g = (t[k] for k in ("J","gap","gamma"))
    need(J==m==3 and g>0 and t["delta"]==g*g-4*J*m==0,"critical discriminant")
    need(t["fast_delta"]==g*g-4*J*8<0,"fast ringing")
    t = w["hb"]
    m,M = t["m"], t["M"]
    a,b,r,D,R = (rat(t[k]) for k in ("alpha","beta","radius","diffusion","centered"))
    need((m,M)==(1,16) and 1+b-a*m==2*r and 1+b-a*M==-2*r and b==r*r,"Polyak endpoints")
    need(D==F(M-m,M+m) and R==F(4,5) and r<R<D<1,"rate order")
    t = w["energy"]
    m,d,k,u,x = (t[key] for key in ("m","d","k","w","x"))
    y = rat(t["y"])
    need(m>0 and 0<k<4*m and d>0, "energy domain")
    need(m*(y-2*x+u)+d*(y-u)+k*x==0,"centered dynamics")
    en = lambda a,b:m*(a-b)**2+k*a*b
    need(en(x,u)-en(y,x)==rat(t["drop"])==d*(y-u)**2>0,"energy drop")
    for n in SIZES:
        r = 254%n
        need(F(r*(n-r),254**2*(n-1))>EPS**2,"quantized floor")

def transfer(w):
    gains=[]
    for h,s,a,v in mat(w["couplings"]):
        need(h>0 and s>0 and h*h+s*s==1,"same marginal")
        need(a==h and 0<a*a<1 and v==1-a*h, "conditional mean")
        gains.append(a)
    need((gains[1]-gains[0])**2/4==rat(w["minimax"])==F(1,100),"coupling ambiguity")

def schema(w):
    mat2=[[str,str],[str,str]]
    def fields(keys):
        return dict.fromkeys(keys.split(),int)
    graph=fields("k")
    expected={
        "cascade":dict(M=mat2,Q=mat2,W=mat2,risk=str,raw=str,ratio=str),
        "inverse_wall":str,"wiener_tie":str,"damping":fields("J gap gamma delta fast_delta"),
        "cayley":[dict(graph,offsets=[int]*k,spectrum=[[int,int]]*r) for k,r in [(6,3),(7,5)]],
        "hb":dict(fields("m M"),alpha=str,beta=str,radius=str,diffusion=str,centered=str),
        "energy":dict(fields("m d k w x"),y=str,drop=str),
        "couplings":[[str]*4]*2,"minimax":str}
    need(shape(w)==expected,"witness schema")

def exact(w):
    schema(w)
    cascade(w["cascade"])
    scalar(w)
    lap = [cayley(c,k) for c,k in zip(w["cayley"],(6,7),strict=True)]
    dynamics(w)
    transfer(w)
    return lap[0]

def rows(name):
    with (E/(name+".csv")).open("r",encoding="ascii",newline="") as f:
        data = csv.DictReader(f,strict=True)
        need(data.fieldnames and len(set(data.fieldnames))==len(data.fieldnames),"CSV header")
        for row in data:
            need(None not in row and None not in row.values(),"CSV record")
            yield row

def ieee(q):
    # Round the 17-digit decimal coefficient back to binary64, using integers only.
    # The recorded coefficients are all normal or zero.
    if not q:
        return bytes(8)
    sign = int(q<0)
    q = abs(q)
    e = q.numerator.bit_length()-q.denominator.bit_length()
    if q<F(2)**e:
        e -= 1
    mant = round(q*F(2)**(52-e))
    if mant==2**53:
        e += 1
        mant //= 2
    need(-1022<=e<=1023 and 2**52<=mant<2**53,"binary64 normal")
    return ((sign<<63)+((e+1023)<<52)+mant-2**52).to_bytes(8,"little")

def nullcheck(w,n):
    need(n==w[-1:]+w[:-1] and n!=w,"shuffled assignment")

def controls(gains, row):
    for method,values in gains.items():
        need(sha(b"".join(ieee(t) for pair in values for t in pair))==row[method]["coeff_sha256"],
             "control binding")

def streamkey(r):
    return (r["weights"],)+tuple(natural(r[k]) for k in ("bits","d","seed","layer"))

METRICS = ("snr","cosine","phase","kl","top1")
METHODS = ("raw","rms","observer","shuffle","blind_pair","blind_diag")
CELLS = list(product(("iid","smol"),(4,8),(256,512,1024)))
SEEDS = range(6201,6206)
def stream():
    index, pre, coeff = {}, {}, defaultdict(list)
    for r in rows("prefit"):
        key=streamkey(r)
        digests = {r[k+"_sha256"] for k in ("cal","test","state")}
        need(len(digests)==3 and all(re.fullmatch("[0-9a-f]{64}",x) for x in digests),"prefit digest")
        need(key not in pre, "duplicate prefit")
        pre[key]=r
    required = {c+(s,l) for c in CELLS for s in SEEDS for l in range(1,33)}
    need(set(pre)==required,"prefit coverage")
    for r in rows("stream"):
        key,method = streamkey(r),r["method"]
        d,l = key[2],key[4]
        need(key in required and method in METHODS and method not in index.setdefault(key,{}),"stream row")
        cost = {"raw":0,"blind_diag":d,"rms":3*d+2}.get(method,3*d)
        need(natural(r["extra_flops"])==cost and natural(r["extra_dense"])==0,"observer cost")
        if method=="raw":
            need(all(pre[key][k]==r[k] for k in METRICS),"pre-adaptation latch")
        if l<32:
            need(r["kl"]==r["top1"]=="","logit depth")
        for k in (METRICS if l==32 else METRICS[:3]):
            r[k]=numeric(r[k])
        need(abs(r["cosine"])<=1 and abs(r["phase"])<=1 and
             (l<32 or (r["kl"]>=0 and 0<=r["top1"]<=1 and (128*r["top1"]).denominator==1)),"metric range")
        index[key][method]=r
    need(set(index)==required and all(set(v)==set(METHODS) for v in index.values()),"stream coverage")
    for r in rows("coefficients"):
        key=streamkey(r)
        need(key in required and key[-1]==32 and natural(r["pair"])==len(coeff[key]),"coefficient index")
        a,b,x,y,u,v,p,q=(numeric(r[t]) for t in ("dr","di","wr","wi","nr","ni","br","bi"))
        need(max(abs(a*a+b*b-1),abs(x-a*(p*a+q*b)),abs(y-b*(p*a+q*b)))<F(1,10**12),
             "phase-constrained projection")
        coeff[key].append(((x,y),(u,v),(p,q)))
    for key in sorted(required):
        record = index[key]
        need(len({r["estimate_sha256"] for r in record.values()})==6, "duplicate outputs")
        if key[-1]==32:
            need(len(coeff[key])==key[2]//2,"coefficient coverage")
            w,n,b = map(list,zip(*coeff[key]))
            nullcheck(w,n)
            gains = dict(zip(("observer","shuffle","blind_pair"),(w,n,b)))
            controls(gains,record)
    return index, gains, record

def median(row):
    times = sorted(natural(row["ns"+str(i)]) for i in range(1,6))
    need(times[0]>0 and natural(row["median_ns"])==times[2],"time median")
    return times[2]

def costs(row):
    n = natural(row["n"])
    wave = row["method"]!="diffusion"
    cost = n*((2*n+7 if wave else 2*n-1) if row["graph"]=="dense" else (19 if wave else 15))
    need(natural(row["flops_per_step"])==cost and
         natural(row["flops"])==cost*natural(row["settled"]), "FLOP total")

def graphs():
    trace,table=defaultdict(list),{}
    def key(r):
        return r["graph"],natural(r["n"]),r["method"]
    for row in rows("trace"):
        a=trace[key(row)]
        need(natural(row["step"])==len(a),"trace order")
        a.append((numeric(row["error"]), numeric(row["energy"]) if row["energy"] else None,
                  abs(numeric(row["mean_drift"]))))
    required = set(product(("grid","regular","dense"),SIZES,("diffusion","critical","under","over")))
    need(set(trace)==required,"trace coverage")
    for row in rows("graph"):
        t = kind,n,method = key(row)
        need(t in required and t not in table,"graph key")
        errors,energy,drift = zip(*trace[t])
        m,M=numeric(row["m"]),numeric(row["M"])
        need(0<m<=M and ((m==M==n) if kind=="dense" else M<=12),"gap domain")
        need(len(errors)==natural(row["steps"])+1<=100001 and
             abs(errors[0]-1)<F(1,10**12) and min(errors)>=0 and errors[-1]<=EPS,"trace validity")
        first=next(i for i,x in enumerate(errors) if x<=EPS)
        settled=1+max(i for i,x in enumerate(errors) if x>EPS)
        need(first==natural(row["first_hit"]) and settled==natural(row["settled"]) and
             numeric(row["prev_error"])==errors[settled-1] and numeric(row["settled_error"])==errors[settled]
             and numeric(row["final_error"])==errors[-1] and row["converged"]=="1","settling")
        need(max(drift)==numeric(row["max_mean_drift"])<F(1,10**12),"mean preservation")
        if method!="diffusion":
            f={"under":1,"critical":2,"over":4}[method]
            g,h,gamma = (numeric(row[k]) for k in ("g","h","gamma"))
            need(min(g,h,gamma)>0 and max(abs(gamma**2/(f*f*m)-1),abs(h*h*M-1),
                                          abs(2*g-gamma*h))<F(1,10**12),"damping controls")
            limit=numeric(row["energy_limit"])
            need(abs(limit/(m*EPS**2*F(n-1,2*n))-1)<F(1,10**12) and
                 all(a>=b>=0 for a,b in zip(energy,energy[1:])) and
                 energy[-1]==numeric(row["energy"])<=limit<energy[-2],"tail energy")
        else:
            need(all(a>=b for a,b in zip(errors,errors[1:])) and
                 abs(numeric(row["alpha"])*(m+M)-2)<F(1,10**12),"heat step")
        median(row)
        costs(row)
        table[t]=row
    need(set(table)==required, "graph coverage")
    for k,n in product(("regular","grid"),SIZES):
        raw=(E/f"edges_{k}_{n}.txt").read_bytes()
        edges=[tuple(map(natural,s.split(" "))) for s in raw.decode("ascii").splitlines()]
        need(edges==sorted(set(edges)) and all(0<=i<j<n for i,j in edges)
             and Counter(i for edge in edges for i in edge)=={i:6 for i in range(n)}, "edge list")
        need(all(row["edges_sha256"]==sha(raw) for (a,b,_),row in table.items() if (a,b)==(k,n)),
             "edge digest")
    return table

def avg(seq):
    vals=list(seq)
    return sum(vals,F(0))/len(vals)

def cell(index,c,method,metric,layer=32):
    return avg(index[c+(s,layer)][method][metric] for s in SEEDS)

def decisions(index,graph):
    passes=[[],[],[],[]]
    for c in CELLS:
        a={m:{k:cell(index,c,m,k) for k in METRICS}for m in METHODS}
        o=a["observer"]
        d=c[2]
        passes[0].append(300*d<=d*(2*d-1) and all(
            o["snr"]-a[m]["snr"]>=F(1,2) and o["cosine"]>a[m]["cosine"] and o["phase"]>a[m]["phase"]
            for m in ("raw","rms")))
        passes[1].append(all(o["snr"]-a[m]["snr"]>=F(1,10) and
            100*o["kl"]<=98*a[m]["kl"] and o["top1"]>a[m]["top1"]
            for m in ("blind_pair","blind_diag","shuffle")))
    for n in SIZES:
        wave=graph["grid",n,"critical"]
        heat=graph["grid",n,"diffusion"]
        if n>=1024:
            passes[2].append(2*natural(wave["settled"])<=natural(heat["settled"]) and
                             natural(wave["flops"])<natural(heat["flops"]))
        wave=graph["regular",n,"critical"]
        passes[3].append(numeric(wave["m"])>=1 and
            median(wave)<min(median(graph["regular",n,m]) for m in ("diffusion","under","over"))
            and median(wave)<median(graph["dense",n,"diffusion"]))
    return passes

def mutations(w,L,gains,record,graph):
    tests=[]
    def fail(tag,fn):
        try:
            fn()
        except Reject as exc:
            need(str(exc)==tag,"wrong refusal "+tag+" got "+str(exc))
            tests.append(tag)
        else:
            raise Reject("mutation survived "+tag)
    for path,val,tag in [
        (("cascade","M",1,0),"1/2","cascade order"),
        (("cascade","Q",0,1),"0","transported noise"),
        (("cascade","W",1,0),"0","Wiener normal equation"),
        (("cascade","risk"),"1","Schur risk"),
        (("cascade","raw"),"1","raw risk"),
        (("cascade","ratio"),"1","risk ratio"),
        (("inverse_wall",),"1/4","inverse wall"),
        (("wiener_tie",),"1/12","Wiener tie"),
        (("damping","gamma"),5,"critical discriminant"),
        (("damping","fast_delta"),0,"fast ringing"),
        (("hb","beta"),"1/5","Polyak endpoints"),
        (("hb","centered"),"3/5","rate order"),
        (("energy","d"),-1,"energy domain"),
        (("energy","y"),"14/5","centered dynamics"),
        (("energy","drop"),"0","energy drop"),
        (("cayley",0,"offsets",0),0,"generator set"),
        (("cayley",1,"spectrum",2,1),3,"spectrum"),
        (("couplings",0,1),"3/5","same marginal"),
        (("couplings",1,2),"3/5","conditional mean"),
        (("minimax",),"0","coupling ambiguity"),
        (("minimax",),"2/200","noncanonical rational"),
        (("minimax",),True,"witness schema")]:
        changed=deepcopy(w)
        ptr=changed
        for key in path[:-1]:
            ptr=ptr[key]
        ptr[path[-1]]=val
        fail(tag,lambda:exact(changed))
    fail("rational type",lambda:rat("1/100\n"))
    missing=w.copy()
    del missing["cascade"]
    fail("witness schema",lambda:exact(missing))
    a=deepcopy(L)
    a[0][1]=0
    fail("Laplacian symmetry",lambda:laplacian(a,6))
    a[1][0]=0
    fail("Laplacian degree",lambda:laplacian(a,6))
    swapped=record.copy()
    swapped["shuffle"],swapped["observer"]=record["observer"],record["shuffle"]
    fail("control binding",lambda:controls(gains,swapped))
    fail("shuffled assignment",lambda:nullcheck(gains["observer"],gains["observer"]))
    row=graph["grid",1024,"critical"].copy()
    row["flops"]=str(natural(row["flops"])+1)
    fail("FLOP total",lambda:costs(row))
    row["median_ns"]=str(natural(row["median_ns"])+1)
    fail("time median",lambda:median(row))
    fail("duplicate key",lambda:parse('{"a":1,"a":2}'))
    fail("noninteger JSON number",lambda:parse('{"a":0.1}'))
    fail("metric format",lambda:numeric("NaN"))
    fail("natural",lambda:natural("01"))
    return tests

def main():
    plan=(ROOT/"PREREGISTRATION.json").read_bytes()
    need(sha(plan)==SEAL and (ROOT/"PREREGISTRATION.json.sha256").read_bytes()==
         (SEAL+"  PREREGISTRATION.json\n").encode(),"seal")
    spec=parse(plan)
    need(sha((ROOT/"spectra.npy").read_bytes())==
         "14da2f968cfae6fa9b18b36545ba5332f239e02072b2ba3c7bb6dd8bc509d161","spectrum fixture")
    witness=parse((ROOT/"exact_witness.json").read_bytes())
    L=exact(witness)
    fourier()
    count=identities()
    need(sha((ROOT/"exact_witness.json").read_bytes())==
         "ab1ebeebf5ce726700eb025bc9522ebd49811bf1930891bec854100741e80933","witness digest")
    print("Observer-flock study | preregistration",SEAL)
    print("EXACT |",count,"polynomial identities | 256 sign outcomes | risk 133/120 vs 71/64 | ratio 1064/1065")
    print("EXACT | inverse wall 1/12 | Wiener identity gain at 1/4 | both innovation orders")
    print("EXACT | cycles, product tori, Walsh k=6,7 and bottlenecks | energy | quantization floors")
    print("EXACT | identical marginals, distinct gains | minimax excess 1/100")
    index,gains,record=stream()
    graph=graphs()
    manifest=(E/"observations.sha256").read_bytes()
    need(sha(manifest)=="0a921c681328ee96ae24c06cdf358bfd74071b83cf45b0119a02e460511afc5f","measurement manifest")
    for line in manifest.decode("ascii").splitlines():
        digest,name=line.split("  ")
        need(sha((ROOT/name).read_bytes())==digest,"measurement digest")
    print("EVIDENCE |",len(index)*6,"stream rows | 60 final coefficient sets |",len(graph),"graph runs")
    for i,outcomes in enumerate(decisions(index,graph),1):
        gate=f"Gate {i}"
        status="PASS" if all(outcomes) else "KILL"
        print(gate,status,f"{sum(outcomes)}/{len(outcomes)}", "|",spec["gates"][gate])
    rejected=mutations(witness,L,gains,record,graph)
    for tag in rejected:
        print("REJECTED |",tag)
    print("MUTATIONS |",len(rejected),"rejected | 0 survived")
    print("PASS | certificate and recorded evidence agree | empirical metrics remain sampled")

if __name__=="__main__":
    main()
