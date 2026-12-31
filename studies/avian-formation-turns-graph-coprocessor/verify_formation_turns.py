import numpy as np
from fractions import Fraction as Q
from itertools import permutations
from functools import reduce

def check(b):
    if not b:
        raise ValueError("check failed")

N, D = 10, 16
G = list(permutations(range(5)))
classes = dict(copy=2, reach=2, S5=120, DAG=467)

def graph(t, a, bad=-1):
    if bad >= 0:
        a = a.copy()
        if t == "DAG":
            a[bad,0,1] *= -1
        else:
            a[bad] = a[bad].T.copy()
    if t == "copy":
        return int(a[-1, 0, 1] > 0)
    if t == "reach":
        r = {0}
        for m in a:
            r = {j for i in r for j in range(3) if m[i,j]}
        return int(0 in r)
    if t == "S5":
        p = range(5)
        for m in a:
            p = [m[i].argmax() for i in p]
        return G.index(tuple(p))
    x, y = Q(1,3), Q(2,3)
    for m in a:
        x, y = y, y + int(m[0,1])*x
    return 3*y + 233

def data(t, seed):
    r = np.random.default_rng(seed)
    rows, seen = [], set()
    while len(rows) < 1024:
        if t == "reach":
            a = (r.random((N,3,3)) < .36).astype(int)
        elif t == "S5":
            a = np.array([np.eye(5,dtype=int)[r.permutation(5)] for _ in range(N)])
        else:
            a = np.array([[[0,s],[1,1]] for s in r.choice([-1,1], N)])
        if a.tobytes() in seen:
            continue
        p = reduce(np.matmul, a)
        if t == "reach":
            y = int(p[0,0] > 0)
            if y != len(rows)%2:
                continue
        elif t == "S5":
            y = G.index(tuple(p.argmax(1)))
        elif t == "DAG":
            y = int(([1,2] @ p)[1]) + 233
        else:
            y = int(a[-1,0,1] == 1)
        seen.add(a.tobytes())
        rows.append((a,y))
    r.shuffle(rows)
    x = np.zeros((1024,N+1,26))
    x[:,N,25] = 1
    for i,(a,y) in enumerate(rows):
        x[i,:N,:a[0].size] = a.reshape(N,-1)
    return x, np.array([y for a,y in rows]), rows[768:]

def op(rate, wave, shuffle=None):
    n = N+1
    j = np.arange(n)
    e = np.eye(n)[-1]
    u = v = e
    B = np.diff(np.eye(n),axis=0)
    for _ in range(N):
        v,u = u,(2*u - .64*(B.T@B@u) - .95*v)/1.05
    w = (e+u)/2 if wave else e
    if shuffle is not None:
        j = np.r_[shuffle.permutation(N),N]
    z = np.exp(j[:,None]*(-rate + 1j*10000**(-np.arange(D//2)*2/D)))
    return z.conj(), 1/z, w[j]

def rot(x,z):
    return (np.ascontiguousarray(x).view(complex)*z).view(float)

def sm(s):
    e = np.exp(s - s.max(-1,keepdims=True))
    return e/e.sum(-1,keepdims=True)

def T(a):
    return a.swapaxes(-1,-2)

def grad(a,b):
    return (T(a)@b).sum(0)

def net(x,P,ops,y=None):
    E,U,K,V,F,O = P
    a,b,w = ops
    h = np.tanh(x@E)
    q,k,v = rot(h@U,a),rot(h@K,b),h@V
    A = sm(q@T(k)/D**.5 - np.triu(np.ones((N+1,N+1)),1)*1e8)
    r = h + A@v
    f = np.tanh(r@F)
    g = w@(r+f)
    prob = sm(g@O)
    if y is None:
        return prob.argmax(1)
    target = (np.arange(len(y)),y)
    loss = -np.log(prob[target]).mean()
    prob[target] -= 1
    d = prob/len(y)
    l = w[:,None]*(d@O.T)[:,None,:]
    m = l*(1-f*f)
    dr = l + m@F.T
    dv = T(A)@dr
    da = dr@T(v)
    ds = A*(da-(A*da).sum(-1,keepdims=True))/D**.5
    dq,dk = rot(ds@k,a.conj()),rot(T(ds)@q,b.conj())
    dh = dr + dq@U.T + dk@K.T + dv@V.T
    return loss,[grad(x,dh*(1-h*h)),grad(h,dq),grad(h,dk),
                 grad(h,dv),grad(r,m),g.T@d]

def fit(x,y,C,seed,ops):
    r = np.random.default_rng(seed+90)
    P = [r.normal(size=(a,b))/a**.5 for a,b in [(26,D)]+[(D,D)]*4+[(D,C)]]
    M,H = [0]*6,[0]*6
    for i in range(1,201):
        j = r.integers(768,size=32)
        def loss(p):
            return net(x[j],p,ops,y[j])
        _,gr = loss(P)
        if i == 1:
            def shift(s):
                return loss([p+s*g for p,g in zip(P,gr)])[0]
            check(abs((shift(1e-5)-shift(-1e-5))/2e-5-sum((g*g).sum() for g in gr)) < 1e-6)
        for k,g in enumerate(gr):
            M[k] = .9*M[k]+.1*g
            H[k] = .999*H[k]+.001*g*g
            P[k] -= .006*M[k]/(1-.9**i)/(np.sqrt(H[k]/(1-.999**i))+1e-8)
    return net(x[768:],P,ops)

def bench():
    print("hits/768 R L RW LW shuffledLW G shuffledG")
    for t,C in classes.items():
        scores,delta = np.zeros(7,int),[]
        for seed in (17,18,19):
            x,y,test = data(t,seed)
            rng = np.random.default_rng(seed+1000)
            ops = [op(b,w) for w in (0,1) for b in (0,.12)] + [op(.12,1,rng)]
            pred = [fit(x,y,C,seed,o) for o in ops]
            gold = y[768:]
            d = dict(copy=2,DAG=2,reach=3,S5=5)[t]
            rows = x[768:,:N,:d*d].astype(int).reshape(-1,N,d,d)
            check(all(np.array_equal(a,b) for a,(b,_) in zip(rows,test)))
            def route(base,shuffle):
                out = base.copy()
                for i,a in enumerate(rows):
                    out[i] = graph(t,rng.permutation(a) if shuffle else a)
                return out
            exact = route(pred[3],False)
            check(np.array_equal(exact,gold) and np.array_equal(route(pred[0],False),exact))
            hits = np.array([(p==gold).sum() for p in pred+[exact,route(pred[3],True)]])
            scores += hits
            delta.append(int(hits[3]-hits[0]))
        print(t,*scores,"LW-R",delta)

def mul(x,y):
    a,b = x
    c,d = y
    return a*c-b*d,a*d+b*c

def power(t):
    z = (Q(2,5),Q(3,10)) if t >= 0 else (Q(8,5),Q(-6,5))
    return reduce(mul,[z]*abs(t),(1,0))

def valid(bad=None):
    c,J,chi,eta,L = Q(2,3),4,9,8,Q(9,10)
    check(chi*c*c == J)
    v,u,h,z = Q(4,5),Q(1),Q(1),(1,0)
    for i in range(10):
        v,u = u,(2-J*L/chi)*u - (1+(bad==("W",i)))*v
        h *= 1-(1+(bad==("H",i)))*J*L/eta
        z = mul(z,power(-1 if bad==("L",i) else 1))
        n = i+1
        if not (u == 2**n*z[0] and h == Q(11,20)**n and
                mul(z,power(-n)) == (1,0) and
                (u-v)**2+J*L/chi*u*v == Q(9,25)):
            return False
    return True

def verify():
    check(valid())
    for i in range(-10,11):
        for j in range(-10,11):
            check(mul(power(i),power(j)) == power(i+j))
    n = 17
    x = np.array([Q(i*i,13) for i in range(n)])
    u,v,total = x,(np.roll(x,1)+np.roll(x,-1))/2,0
    for t in range(n):
        check(np.array_equal(2*u,np.roll(x,t)+np.roll(x,-t)))
        total = total+u
        v,u = u,np.roll(u,1)+np.roll(u,-1)-v
    check(all(total == sum(x)))
    killed = [sum(not valid((k,i)) for i in range(N)) for k in "WHL"]
    for t in ("reach","S5","DAG"):
        rows = data(t,17)[2]
        check(all(graph(t,a)==y for a,y in rows))
        killed.append(sum(any(graph(t,a,i)!=y for a,y in rows) for i in range(N)))
    check(killed == [10]*6)
    print("Q ok, killed W H L reach S5 DAG",*killed,"60/60")

def turns():
    print("ring n, heat 1%, wave mean rounds, RW/LW max error")
    for n in (33,65,129,257):
        j = np.arange(n)
        x = np.cos(2*np.pi*j/n)
        h = x.copy()
        t = 0
        while max(abs(h)) > .01:
            h = (np.roll(h,1)+2*h+np.roll(h,-1))/4
            t += 1
        check(t == int(np.ceil(np.log(.01)/np.log(np.cos(np.pi/n)**2))))
        err = []
        for rate in (0,1/n):
            g = np.exp((-rate+.3j)*j)
            def near(a):
                return g*(np.roll(a/g,1)+np.roll(a/g,-1))
            u = g*(1+x)
            total = u.copy()
            for step in range(1,n):
                v,u = u,near(u)/2 if step == 1 else near(u)-v
                total += u
            err.append(max(abs(total/g/n-1)))
        check(max(err)<1e-10)
        print(n,t,n-1,*["%.1e"%e for e in err])

verify()
turns()
bench()
