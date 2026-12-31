"""Exact rational safety checker and executable certificates. See ABSINT_PROOFS.md."""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple


class Refuted(ValueError):
    pass


def need(ok, why):
    if not ok:
        raise Refuted(why)


def negative(reason, f, *args):
    try:
        f(*args)
    except Refuted as error:
        need(str(error) == reason, f"expected {reason}, got {error}")
        return 1
    raise RuntimeError(f"accepted invalid witness for {reason}")


def rat(x):
    need(type(x) in (int, Q), "rational required")
    return Q(x)


@dataclass(frozen=True)
class Box:
    """One top and one bottom. Strict arithmetic accepts only finite, inhabited operands."""
    lo: Q | None
    hi: Q | None

    def __post_init__(self):
        if self.lo is None or self.hi is None:
            need(self.lo is self.hi is None, "incomplete interval")
            return
        a, b = rat(self.lo), rat(self.hi)
        if b < a:
            a, b = Q(1), Q(0)
        object.__setattr__(self, 'lo', a)
        object.__setattr__(self, 'hi', b)

    def finite(self):
        need(self != TOP and self != BOT, "empty or unbounded")
        return self

    def has(self, x):
        x = rat(x)
        return self == TOP or self.lo <= x <= self.hi

    def sub(self, other):
        return self == BOT or other == TOP or (self != TOP and
                other.has(self.lo) and other.has(self.hi))

    def join(self, b):
        if self.sub(b):
            return b
        if b.sub(self):
            return self
        return Box(min(self.lo,b.lo), max(self.hi,b.hi))

    def meet(self, b):
        if self.sub(b):
            return self
        if b.sub(self):
            return b
        return Box(max(self.lo,b.lo), min(self.hi,b.hi))

    def widen(self, new):
        return self if new.sub(self) else TOP

    def narrow(self, certified):
        return self.meet(certified)

    def __neg__(self):
        self.finite()
        return Box(-self.hi, -self.lo)

    def __add__(self, b):
        b = box(b).finite()
        self.finite()
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, a):
        return box(a) + (-self)

    def __mul__(self, b):
        self.finite()
        b = box(b).finite()
        return alpha(a*y for a in (self.lo,self.hi) for y in (b.lo,b.hi))

    __rmul__ = __mul__

    def inv(self):
        self.finite()
        need(not self.has(0), "zero divisor")
        return Box(1/self.hi, 1/self.lo)

    def __truediv__(self, b):
        return self * box(b).inv()

    def __rtruediv__(self, a):
        return box(a) * self.inv()

    def mag(self):
        self.finite()
        return max(abs(self.lo),abs(self.hi))

    def mid(self):
        self.finite()
        return (self.lo+self.hi)/2

    def __str__(self):
        return f"[{self.lo},{self.hi}]" if self not in (TOP,BOT) else ("top" if self == TOP else "bot")


TOP, BOT = Box(None,None), Box(1,0)


def box(x):
    return x if type(x) is Box else Box(rat(x),rat(x))


def alpha(points):
    values = tuple(map(rat,points))
    return Box(min(values), max(values)) if values else BOT


@dataclass(frozen=True)
class Form:
    center: Q
    terms: tuple = ()

    def __post_init__(self):
        object.__setattr__(self, 'center', rat(self.center))
        terms = {}
        for key, value in self.terms:
            need(type(key) is object, "noise symbol")
            terms[key] = terms.get(key, Q(0))+rat(value)
        object.__setattr__(self, 'terms', tuple((k,v) for k,v in terms.items() if v))

    @staticmethod
    def lift(b):
        return Form(b.mid(), ((object(), b.hi-b.mid()),))

    def rad(self):
        return sum((abs(v) for _,v in self.terms), Q(0))

    def hull(self):
        return Box(self.center-self.rad(), self.center+self.rad())

    def eval(self, env):
        v = self.center
        for key, coeff in self.terms:
            need(key in env and abs(rat(env[key])) <= 1, "inadmissible noise")
            v += coeff*env[key]
        return v

    def __add__(self, b):
        if type(b) is not Form:
            b = Form(b)
        return Form(self.center+b.center, self.terms+b.terms)

    __radd__ = __add__

    def __neg__(self):
        return self.scale(-1)

    def __sub__(self, b):
        return self + (-b)

    def scale(self, a):
        a = rat(a)
        return Form(a*self.center, tuple((k,v*a) for k,v in self.terms))

    def with_product(self, b):
        # A unique symbol across the whole graph, including any previously computed value.
        tag = object()
        linear = self.scale(b.center).terms+b.scale(self.center).terms
        return Form(self.center*b.center, linear+((tag,self.rad()*b.rad()),)), tag

    def __mul__(self, b):
        return self.with_product(b)[0] if type(b) is Form else self.scale(b)

    __rmul__ = __mul__

    def divide(self, b):
        ib = b.hull().inv()
        return self * (Form.lift(ib) if b.terms else ib.lo)


def dot(a,b):
    need(len(a) == len(b) > 0, "shape")
    return sum((x*y for x,y in zip(a,b)), Q(0))


def mat(rows):
    m = tuple(tuple(map(rat,r)) for r in rows)
    need(m and len(m[0]) and all(len(r) == len(m[0]) for r in m), "shape")
    return m


def trans(m):
    return tuple(zip(*m,strict=True))


def mm(a,b):
    return tuple(tuple(dot(row,col) for col in trans(b)) for row in a)


def mv(a,x):
    return tuple(dot(row,x) for row in a)


def eye(n):
    return mat(tuple(int(i == j) for j in range(n)) for i in range(n))


def diag(*v):
    return mat(tuple(a if i == j else 0 for j in range(len(v))) for i,a in enumerate(v))


def gram(a,w):
    return mm(trans(a),mm(w,a))


class Tensor(NamedTuple):
    value: tuple        # a zonotope with a shared noise environment
    linear: tuple | None  # map from all input coordinates, lost on division
    sources: frozenset  # structural dependence, even if coefficients cancel


class Instruction(NamedTuple):
    op: str
    out: str = ''
    args: tuple = ()
    data: tuple = ()


@dataclass(frozen=True)
class Contract:
    root: str
    allowed: frozenset
    laws: frozenset
    bounds: tuple


def verify(inputs, code, grants, returns, handlers=None):
    """Straight-line functional tensor IR with a closed read/write effect row.

    Each root names one disjoint physical tensor. A token represents its current
    mutable version. Only snapshots may outlive a shared loan. Every returned
    buffer has an independently supplied output contract.
    """
    live, loans, values, seen, effects, outputs = {}, {}, {}, set(), set(), {}
    start, pending = {}, {}
    handlers = {} if handlers is None else handlers
    total = sum(map(len,inputs.values()))
    basis = iter(eye(total))
    for root, bounds in inputs.items():
        need(type(root) is str and root and bounds, "input")
        data = tuple(Form.lift(b.finite()) for b in bounds)
        start[root] = Tensor(data, tuple(next(basis) for _ in data), frozenset([root]))
        live[root] = (root,start[root])
        seen.add(root)

    def perform(op, root):
        need((op,root) in grants, "undeclared effect")
        effects.add((op,root))

    def consume(token):
        need(token in live, "dead token")
        need(token not in loans.values(), "outstanding loan")
        return live.pop(token)

    def check_result(root, v):
        need(root in returns and root not in outputs, "missing contract")
        policy = returns[root]
        need(policy.root in start and policy.laws <= {'mass','energy','positive'}, "unknown law")
        need(v.sources <= policy.allowed <= inputs.keys(), "causal leak")
        ranges = tuple(a.hull() for a in v.value)
        need(len(ranges) == len(policy.bounds) and all(b.sub(g.finite())
             for b,g in zip(ranges,policy.bounds)), "envelope")
        if 'positive' in policy.laws:
            need(all(b.lo > 0 for b in ranges), "positivity")
        if policy.laws & {'mass','energy'}:
            need(v.linear is not None, "nonlinear law")
            before, after = start[policy.root].linear, v.linear
            if 'mass' in policy.laws:
                need(tuple(map(sum,trans(before))) == tuple(map(sum,trans(after))), "mass")
            if 'energy' in policy.laws:
                need(mm(trans(before),before) == mm(trans(after),after), "energy")
        outputs[root] = ranges

    arity = {'perform':1,'resume':1,'borrow':1,'copy':1,'end':1,'mix':1,'cat':2,'div':2,'write':2,'return':1}
    for op,out,args,data in code:
        need(op in arity and len(args) == arity[op] and (op == 'mix' or data == ()), "opcode")
        need(not pending or op == 'resume', "suspended")
        if op in ('return','end'):
            need(out == '', "spurious binder")
        else:
            need(type(out) is str and out and out not in seen, "SSA")
            seen.add(out)
        a = args[0]
        if op == 'perform':
            # First-order Reader operation. Its closed handler supplies an
            # immutable snapshot. The pending continuation is linear.
            need(a in handlers, "unhandled")
            perform('ask',a)
            token = handlers[a]
            need(token in live, "dead token")
            root,response = live[token]
            perform('read',root)
            pending[out] = response
        elif op == 'resume':
            need(a in pending, "invalid resumption")
            values[out] = pending.pop(a)
        elif op == 'borrow':
            need(a in live, "dead token")
            perform('read', live[a][0])
            loans[out] = a
        elif op == 'copy':
            need(a in loans, "dead view")
            values[out] = live[loans[a]][1]
        elif op == 'end':
            need(a in loans, "dead view")
            del loans[a]
        elif op == 'write':
            root, old = consume(a)
            perform('write',root)
            need(args[1] in values, "undefined")
            v = values[args[1]]
            need(len(v.value) == len(old.value), "shape")
            live[out] = root,v
        elif op == 'return':
            check_result(*consume(a))
        else:
            need(all(x in values for x in args), "undefined")
            x = values[a]
            if op == 'mix':
                m = mat(data)
                values[out] = Tensor(mv(m,x.value), None if x.linear is None else mm(m,x.linear), x.sources)
            else:
                y = values[args[1]]
                deps = x.sources | y.sources
                if op == 'cat':
                    rows = None if x.linear is None or y.linear is None else x.linear+y.linear
                    values[out] = Tensor(x.value+y.value,rows,deps)
                elif op == 'div':
                    need(len(y.value) == 1, "shape")
                    values[out] = Tensor(tuple(z.divide(y.value[0]) for z in x.value), None, deps)
    need(not pending and not loans and not live and outputs.keys() == returns.keys(), "linear exit")
    return outputs, frozenset(effects)


def graph_checks():
    I = Instruction
    ranges = (Box(1,2),)*3
    inputs = {'u':ranges,'s':(Box(-1,1),)}
    effects = frozenset({('read','u'),('write','u'),('read','s')})
    laws = frozenset({'energy','mass','positive'})
    contracts = {'u': Contract('u',frozenset('u'),laws,(Box(0,3),)*3),
                 's': Contract('s',frozenset('s'),laws-{'positive'}, inputs['s'])}
    # Orthogonal reflection orthogonal to (1,1,-2), fixes the mass vector.
    H = mat(tuple(Q(a,3) for a in row) for row in [(2,-1,2),(-1,2,2),(2,2,-1)])
    # Periodic upwind flux at Courant number 1/3.
    F = mat(tuple(Q(a,3) for a in row) for row in [(2,0,1),(1,2,0),(0,1,2)])
    # Identical coefficient multiset and row sums, different column totals.
    bad_F = (F[0],F[0],F[2])
    prefix = [I('borrow','b',('u',)),I('copy','x',('b',)),I('end','',('b',)),
              I('borrow','c',('s',)),I('copy','z',('c',)),I('end','',('c',))]
    suffix = [I('write','u1',('u','y')),I('return','',('u1',)),I('return','',('s',))]
    def run(mid, rule=contracts, pre=prefix, post=suffix, row=effects, inp=inputs):
        return verify(inp,pre+mid+post,row,rule)
    def mix(m):
        return [I('mix','y',('x',),m)]
    out, actual = run(mix(H))
    need(actual == effects and out['u'] == (Box(Q(2,3),Q(7,3)),)*3, "reflection")
    flux = dict(contracts,u=replace(contracts['u'],laws=laws-{'energy'},bounds=ranges))
    out, _ = run(mix(F),flux)
    need(out['u'] == ranges and sorted(sum(F,())) == sorted(sum(bad_F,())), "flux")
    need(mm(trans(F),F) == mat(tuple(Q(5 if i==j else 2,9) for j in range(3))
                                    for i in range(3)), "flux contraction")
    div = [I('div','y',('x','z'))]
    loose = dict(contracts,u=Contract('u',frozenset('us'),frozenset(),(Box(-4,4),)*3))
    good = dict(inputs,s=(Box(1,2),))
    loose['s'] = replace(contracts['s'],bounds=good['s'])
    # Affine multiplication includes the quadratic remainder. [1,2]/[1,2] stays finite.
    run(div,loose,inp=good)
    leak = [I('cat','t',('x','z')),I('mix','y',('t',),((1,0,0,1),(0,1,0,0),(0,0,1,0)))]
    rejected = [
        negative("mass",run,mix(bad_F),flux),
        negative("energy",run,mix(F)),
        negative("causal leak",run,leak),
        negative("zero divisor",run,div,loose),
        negative("undeclared effect",run,mix(H),contracts,prefix,suffix,effects-{('write','u')}),
        negative("outstanding loan",run,mix(H),contracts,prefix[:2]+prefix[3:]),
        negative("dead view",run,[I('copy','y',('b',))]),
        negative("SSA",run,[I('mix','x',('x',),H)]),
        negative("dead token",run,mix(H),contracts,prefix,suffix+[I('return','',('u',))]),
        negative("linear exit",run,mix(H),contracts,prefix,suffix[:-1]),
        negative("shape",run,mix(((1,0),))),
        negative("envelope",run,mix(H),flux),
        negative("undefined",run,[I('mix','y',('later',),H)]),
        negative("opcode",run,[I('foreign','y',('x',))]),
        negative("nonlinear law",run,div,dict(loose,u=replace(loose['u'],laws={'energy'})),
                 prefix,suffix,effects,good),
    ]
    print('N1 IR reflection mass+energy, upwind [1,2], squared centered gain 1/3, rejected',sum(rejected))


def cross(x,y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))


def cayley(v,w):
    # (I-[w]x)^(-1)(I+[w]x) v
    D = 1+dot(w,w)
    a = cross(w,v)
    b = cross(w,a)
    return tuple(x+2*(y+z)/D for x,y,z in zip(v,a,b))


def llg_coeff(z, a, tau):
    # w=tau*(e3 + alpha*m cross e3), a=tau*alpha.
    u = 1-z*z
    D = 1+tau*tau+a*a*u
    A = 2-D-2*a*z
    B = 2*tau*(1-a*z)
    C = 2*a*u*(1-a*z)
    return D,A,B,C


def llg_identity(a,tau,drift):
    # The cleared sphere identity has degree at most six, so seven values suffice.
    for z in map(Q,range(-3,4)):
        D,A,B,C = llg_coeff(z,a,tau)
        need((A*A+B*B)*(1-z*z)+(z*D+C+drift)**2 == D*D, "sphere polynomial")


def llg_cap(z, side, bound, a=Q(1,2), tau=Q(1,2)):
    # Convex box contains chords. Differentiate the reduced rational extension,
    # which agrees with Cayley on the sphere only.
    D,A,B,C = llg_coeff(z,a,tau)
    need(D.lo > 0 and C.lo >= 0, "cap invariance")
    need(0 <= z.lo < z.hi == 1 and side >= 0 and side**2 >= 1-z.lo**2, "cap domain")
    dD = -2*a*a*z
    dA = -dD-2*a
    dB = -2*tau*a
    dC = 2*a*(-2*z*(1-a*z)-a*(1-z*z))
    def slope(P,dP):
        return (dP*D-P*dD)/(D*D)
    dx,dy,dz = slope(A,dA),slope(B,dB),1+slope(C,dC)
    J2 = 2*((A/D).mag()**2+(B/D).mag()**2)
    J2 += 2*side**2*(dx.mag()**2+dy.mag()**2)+dz.mag()**2
    need(0 <= bound < 1 and J2 <= bound**2, "cap contraction")
    return J2


def certify_isometry(m):
    need(mm(trans(m),m) == eye(len(m)), "isometry")


def sphere_checks():
    a = tau = Q(1,2)
    llg_identity(a,tau,Q(0))
    lower = Q(999,1000)
    J2 = llg_cap(Box(lower,1),Q(1,20),Q(2,3))
    points = {(Q(0),Q(0),Q(-1))}
    for i,j in product(range(-5,6), repeat=2):
        s = 25+i*i+j*j
        points.add((Q(10*i,s),Q(10*j,s),Q(50-s,s)))
    for v in points:
        x,y,z = v
        w = (a*y,-a*x,tau)
        p = cayley(v,w)
        D,A,B,C = llg_coeff(z,a,tau)
        need(p == ((A*x-B*y)/D,(B*x+A*y)/D,z+C/D), "LLG expansion")
        need(dot(v,v) == dot(p,p) == 1 and p[2] >= z, "LLG energy")
        if abs(z) == 1:
            need(p == v, "fixed poles")
        else:
            euler = tuple(u+2*d for u,d in zip(v,cross(w,v)))
            need(dot(euler,euler) > 1, "Euler control")
    u = (Q(1,3),Q(-2,5),Q(1,2))
    norm = dot(u,u)
    r = (1-norm)/(1+norm)
    i,j,k = (2*x/(1+norm) for x in u)
    M = mat(((r,-i,-j,-k),(i,r,-k,j),(j,k,r,-i),(k,-j,i,r)))
    certify_isometry(M)
    v = tuple(Form.lift(Box(-1,1)) for _ in range(4))
    need(all((x-y).hull() == box(0) for x,y in zip(mv(trans(M),mv(M,v)),v)), "roundtrip")
    bad = negative("sphere polynomial",llg_identity,a,tau,Q(1,99))
    bad += negative("cap contraction",llg_cap,Box(lower,1),Q(1,20),Q(1,2))
    bad += negative("cap invariance",llg_cap,Box(lower,1),Q(1,20),Q(2,3),-a)
    bad += negative("isometry",certify_isometry,((-r,-i,-j,-k),)+M[1:])
    need(J2 < Q(4,9), "cap margin")
    print('N1 LLG S2 grid',len(points),'J_F^2 < 4/9, cap L<=2/3; S3 L=1; rejected',bad)
    print('OBSTRUCTION antipodal fixed poles rule out global strict LLG contraction')


def baoab(x,p,eta,a,c,s):
    # h=2a, oscillator with unit mass, frequency, temperature.
    p = p-a*x
    x = x+a*p
    p = c*p+s*eta
    x = x+a*p
    return x,p-a*x


def psd2(m):
    (x,y),(z,w) = m
    return y == z and min(x,w,x*w-y*z) >= 0


def diff(a,b,scale=Q(1)):
    return tuple(tuple(scale*x-y for x,y in zip(r,t,strict=True))
                 for r,t in zip(a,b,strict=True))


def gain(M,W,bound):
    need(0 <= bound <= 1 and psd2(diff(W,gram(M,W),bound**2)), "gain")


def thermostat(a,c,s):
    need(0 < a < 1 and 0 < c <= 1 and c*c+s*s == 1, "thermostat")
    b = 1-a*a
    # Full response [x,p,noise] -> [x',p']; compare all quadratic coefficients.
    R = trans(tuple(baoab(*v,a,c,s) for v in eye(3)))
    W = diag(b,1)
    u = ((-a,Q(1),Q(0)),)
    v = ((-a*c,c,s),)
    loss = diff(gram(u,((b,),)),gram(v,((b,),)))
    need(diff(diag(b,1,0),gram(R,W)) == loss, "energy budget")
    need(mm(mm(R,diag(1,b,1)),trans(R)) == diag(1,b), "stationary covariance")
    return R


def baoab_checks():
    a,c,s = Q(1,4),Q(3,5),Q(4,5)
    W = diag(1-a*a,1)
    R = thermostat(a,c,s)
    A = tuple(row[:2] for row in R)
    gain(A,W,Q(1))
    x = (Q(1),a)
    need(dot(x,mv(W,x)) == dot(x,mv(gram(A,W),x)), "one-step equality")
    A2 = mm(A,A)
    # Smallest thousandth that passes, with an adjacent negative certificate.
    lo, hi = 0, 1000
    while hi-lo > 1:
        m = (lo+hi)//2
        if psd2(diff(W,gram(A2,W),Q(m,1000)**2)):
            hi = m
        else:
            lo = m
    need(hi < 1000, "strict two-step gain")
    gain(A2,W,Q(hi,1000))
    undamped = tuple(row[:2] for row in thermostat(a,Q(1),Q(0)))
    need(gram(undamped,W) == W, "undamped control")
    # The ordinary energy is not conserved. Distinct noise breaks synchronous comparison.
    need(gram(A,eye(2)) != eye(2) and baoab(Q(0),Q(0),Q(-1),a,c,s) !=
         baoab(Q(0),Q(0),Q(1),a,c,s), "noise control")
    inputs = (Box(-1,1),Box(-1,1),Box(-2,2))
    forms = tuple(map(Form.lift,inputs))
    steps = baoab(*forms,a,c,s)
    need(all((x-y).hull() == box(0) for x,y in zip(steps,mv(R,forms))), "affine replay")
    corners = [baoab(*t,a,c,s) for t in product(*[(b.lo,b.hi) for b in inputs])]
    bounds = tuple(f.hull() for f in steps)
    need(bounds == tuple(map(alpha,trans(corners))), "sharp noise box")
    # Replay the step as a graph with a single-shot noise request.
    I = Instruction
    script = [I('borrow','b',('phase',)),I('copy','x',('b',)),I('end','',('b',)),
              I('perform','wait',('noise',)),I('resume','eta',('wait',)),
              I('cat','all',('x','eta')),I('mix','step',('all',),R),
              I('write','new',('phase','step')),I('return','',('new',)),I('return','',('rng',))]
    def replay(program, sources, handlers):
        inp = {'phase':inputs[:2],'rng':inputs[2:]}
        contracts = {'phase':Contract('phase',frozenset(sources),frozenset(),bounds),
                     'rng':Contract('rng',frozenset(['rng']),frozenset(),inputs[2:])}
        grants = {('read','phase'),('read','rng'),('ask','noise'),('write','phase')}
        return verify(inp,program,grants,contracts,handlers)[0]['phase']
    all_inputs, handler = ('phase','rng'), {'noise':'rng'}
    need(replay(script,all_inputs,handler) == bounds, "effect replay")
    bad = negative("causal leak",replay,script,('phase',),handler)
    bad += negative("unhandled",replay,script,all_inputs,{})
    bad += negative("suspended",replay,script[:4]+script[5:],all_inputs,handler)
    bad += negative("invalid resumption",replay,script[:5]+[I('resume','dup',('wait',))]+script[5:],
                    all_inputs,handler)
    bad += negative("gain",gain,A,W,Q(999,1000))
    bad += negative("gain",gain,A2,W,Q(lo,1000))
    bad += negative("gain",gain,mm(undamped,undamped),W,Q(hi,1000))
    bad += negative("thermostat",thermostat,a,c,s+Q(1,100))
    print('N1 BAOAB shared-noise gain W=diag(15/16,1) L1=1 L2<=',Q(hi,1000),
          'fails at',Q(lo,1000),'bounded-noise box',*(str(b) for b in bounds),'rejected',bad)


def poly(coefs, x):
    result = Q(0)
    for c in reversed(coefs):
        result = result*x+rat(c)
    return result


def newton(coefs, domain, steps):
    """Interval Newton on an increasing or decreasing polynomial. IVT guards existence."""
    domain.finite()
    need(poly(coefs,domain.lo)*poly(coefs,domain.hi) <= 0, "root bracket")
    derivative = tuple(j*rat(c) for j,c in enumerate(coefs) if j)
    need(not box(poly(derivative,domain)).has(0), "singular derivative")
    history = [domain]
    for _ in range(steps):
        m = domain.mid()
        D = box(poly(derivative,domain))
        proposal = m-poly(coefs,m)/D
        domain = domain.narrow(proposal).finite()
        need(poly(coefs,domain.lo)*poly(coefs,domain.hi) <= 0, "root retention")
        history.append(domain)
    return history


def horizon(b):
    """Real roots via the cleared polynomial. The denominator r^2 must stay positive."""
    need(b.finite().lo > 0, "radius")
    h = newton((Q(1,4),-2,1),b,4)
    need(h[-1].hi-h[-1].lo < Q(1,10**12), "Newton precision")
    return h[-1]


def exterior(r):
    need(r.finite().lo > 0, "radius")
    r2 = r*r
    r4 = r2*r2
    f = ((r-1)*(r-1)-Q(3,4))/r2
    K = (48*(r-Q(1,4))*(r-Q(1,4))+Q(1,2))/(r4*r4)
    need(f.lo > 0 and K.lo > 0, "exterior sign")
    # Check the signs of the two cleared derivatives on the entire box.
    # For P/r^m their numerators are r P' - m P.
    def cleared(P,m):
        return tuple((j-m)*c for j,c in enumerate(P))
    df = cleared((Q(1,4),-2,1),2)
    dK = cleared((Q(7,2),-24,48),8)
    need(poly(df,r).lo > 0 and poly(dK,r).hi < 0, "monotone exterior")
    def values(x):
        return poly((Q(1,4),-2,1),x)/x**2,poly((Q(7,2),-24,48),x)/x**8
    low,high = values(r.lo),values(r.hi)
    exact_f,exact_K = Box(low[0],high[0]),Box(high[1],low[1])
    need(exact_f.sub(f) and exact_K.sub(K), "refined metric")
    return exact_f,exact_K


def continuum_checks():
    b = Box(Q(3,2),2)
    root = horizon(b)
    inner = horizon(Box(Q(1,10),Q(1,2)))
    need(inner.hi < 1 < root.lo and root.hi < Q(15,8), "root separation")
    r = Box(Q(15,8),4)
    f,K = exterior(r)
    need(f == Box(Q(1,225),Q(33,64)) and K.lo == Q(1351,131072), "endpoint ranges")
    need((1-2/r+Q(1,4)/(r*r)).has(0), "naive interval control")
    # Equal width translated by -1/8, now crossing the outer horizon.
    shift = r-Q(1,8)
    bad = negative("exterior sign",exterior,shift)
    bad += negative("root bracket",horizon,Box(2,3))
    bad += negative("radius",exterior,Box(0,4))
    bad += negative("singular derivative",newton,(-1,0,1),Box(0,2),2)
    # Five points check equality after clearing denominators, degree <= 2.
    for x in map(Q,range(1,6)):
        val,curv = 1-2/x+Q(1,4)/x**2,48/x**6-24/x**7+Q(7,2)/x**8
        need(val*x*x == (x-1)**2-Q(3,4) and
             curv*x**8 == 48*(x-Q(1,4))**2+Q(1,2), "metric formula")
    scale = 10**12
    def display(t):
        return Box(Q(t.lo*scale//1,scale),Q(-((-t.hi)*scale//1),scale))
    print('N1 metric horizon brackets (rounded out)', display(inner),display(root),
          'exterior f',f,'K',K,'rejected',bad)


def transport_checks():
    # u=1+(r-t)^2, F=velocity*u. Polynomial identity on the entire square.
    def check_speed(velocity):
        v = rat(velocity)
        need(2*(v-1) == 0, "transport residual")
        for t in [Q(0),Q(1,2),Q(1)]:
            mass_change = 2*t-1  # derivative of integral 4/3-t+t^2 on [0,1]
            outflux = v*((1-t)**2-t*t)
            need(mass_change+outflux == 0, "flux balance")
    check_speed(1)
    x,t = Form.lift(Box(0,1)), Form.lift(Box(0,1))
    diff_form = x-t
    raw = (1+diff_form*diff_form).hull()
    # Bisect the range of r-t at its only critical point, preserving coverage.
    d = diff_form.hull()
    left,right = Box(d.lo,0),Box(0,d.hi)
    split = (1+left*left).join(1+right*right)
    need(raw == Box(0,2) and split == Box(1,2) and left.join(right) == d, "flux positivity")
    bad = negative("transport residual",check_speed,-1)
    print('N1 transport u_t+u_r=0 boundary balance; unsplit',raw,'split flux',split,'rejected',bad)


def property_checks():
    points = tuple(Q(i,2) for i in range(-2,3))
    finite = [Box(x,y) for x in points for y in points if x <= y]
    domains = finite+[BOT,TOP]
    for mask in range(1 << len(points)):
        S = [x for j,x in enumerate(points) if mask & (1 << j)]
        h = alpha(S)
        need(all(h.has(x) for x in S), "extensive")
        for d in domains:
            need(h.sub(d) == all(d.has(x) for x in S), "adjunction")
    orders = [(x,y) for x,y in product(domains,repeat=2) if x.sub(y)]
    for (a,c),(b,d) in product(orders,repeat=2):
        need(a.join(b).sub(c.join(d)) and a.meet(b).sub(c.meet(d)), "monotonicity")
    for a,b in product(domains,repeat=2):
        j,k,w,n = a.join(b),a.meet(b),a.widen(b),a.narrow(b)
        need(j.sub(w) and w.widen(b) == w and n.sub(a), "widen/narrow")
        for t in domains:
            need(j.sub(t) == (a.sub(t) and b.sub(t)), "least upper")
            need(t.sub(k) == (t.sub(a) and t.sub(b)), "greatest lower")
        need(all(n.has(x) == (a.has(x) and b.has(x)) for x in points), "narrow retention")
    pairs = 0
    for a,b in product(finite,repeat=2):
        ts = a+b, a-b, a*b
        div = None if b.has(0) else a/b
        for x,y in product(points,repeat=2):
            if a.has(x) and b.has(y):
                need(all(t.has(z) for t,z in zip(ts,(x+y,x-y))), "interval soundness")
                need(div is None or div.has(x/y), "division soundness")
                pairs += 1
    # Fresh noise realizes the exact remainder on a shared two-symbol environment.
    j,k = object(),object()
    forms = [Form(c,((j,x),(k,y))) for c,x,y in product((Q(-1,2),Q(0),Q(1)),repeat=3)]
    grid = (Q(-1),Q(0),Q(1))
    products = 0
    for x,y in product(forms,repeat=2):
        s = x+y
        p,fresh = x.with_product(y)
        R = x.rad()*y.rad()
        need(fresh is not x.with_product(y)[1], "global freshness")
        for u,v in product(grid,repeat=2):
            env = {j:u,k:v}
            a,b = x.eval(env),y.eval(env)
            env[fresh] = (a-x.center)*(b-y.center)/R if R else Q(0)
            need(x.hull().has(a) and s.eval(env) == a+b, "affine linear")
            need(p.eval(env) == a*b and p.hull().has(a*b), "affine product")
            products += 1

    def covers(claim,witness):
        need(claim.has(witness), "missed witness")

    x = Form.lift(Box(-1,1))
    independent = Form.lift(x.hull())
    need((x-x).hull() == box(0) and (x-independent).hull() == Box(-2,2), "alias control")
    bad = negative("zero divisor",Box.inv,Box(-1,0))
    bad += negative("zero divisor",Box.inv,Box(-1,1))
    bad += negative("rational required",Box,"1",2)
    bad += negative("inadmissible noise",Form.eval,forms[0],{j:2,k:0})
    bad += negative("empty or unbounded",Box.inv,BOT)
    bad += negative("empty or unbounded",Box.inv,TOP)
    # Concrete counterexamples to clipping a join, discarding a corner or dropping a remainder.
    bad += negative("missed witness",covers,Box(-1,0).meet(Box(0,1)),Q(1))
    bad += negative("missed witness",covers,Box(0,1),Q(-1)*Q(1))
    bad += negative("missed witness",covers,box(0),x.hull().lo**2)
    bad += negative("missed witness",covers,box(0),Q(1)-Q(-1))
    print('N0 adjunction 32 sets x 17 domains, monotone pairs',len(orders)**2,
          'interval cases',pairs,'affine witnesses',products,'rejected',bad)


if __name__ == '__main__':
    property_checks()
    graph_checks()
    sphere_checks()
    baoab_checks()
    continuum_checks()
    transport_checks()
