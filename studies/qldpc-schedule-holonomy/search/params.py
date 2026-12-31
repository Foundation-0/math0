import itertools
def rk(rows):
    p={}
    for r in rows:
        while r:
            h=r.bit_length()
            if h in p: r^=p[h]
            else: p[h]=r; break
    return p
def codepar_rows(n,hx,hz):
    px,pz=rk(hx),rk(hz); k=n-len(px)-len(pz)
    if k==0: return n,0,None
    def ins(p,r):
        while r:
            h=r.bit_length()
            if h not in p: return False
            r^=p[h]
        return True
    for w in range(1,n+1):
        for S in itertools.combinations(range(n),w):
            v=sum(1<<i for i in S)
            for h,p in((hx,px),(hz,pz)):
                o=hz if h is hx else hx
                if all(bin(v&r).count('1')%2==0 for r in o) and not ins(p,v): return n,k,w
