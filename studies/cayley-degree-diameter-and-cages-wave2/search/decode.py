"""Translate a permutation-action hit into row-action matrices in base q."""
import runpy
def decode(q,idx):
    qg=runpy.run_path('cosets/groups.py')['Field'](q)
    gens=qg.pgl2(False)
    L=[tuple(range(q+1))]
    seen=set(L)
    for x in L:
        for a in gens:
            z=tuple(x[y] for y in a)
            if z not in seen:
                L.append(z)
                seen.add(z)
    for i in idx:
        p=L[i]
        def normalize(t):return (t,1) if t!=q else (1,0)
        a,b=normalize(p[q])
        c,d=normalize(p[0])
        for v in range(1,q):
            m=[a*v,b*v,c,d]
            w=pow(next(t for t in m if t),-1,q)
            u,s,t,z=[h*w%q for h in m]
            f=lambda j:q if not (j*s+z)%q else (j*u+t)*pow(j*s+z,-1,q)%q
            if all(f(j)==p[j] for j in range(q)):
                print(i,[u,s,t,z],((u*q+s)*q+t)*q+z)
                break
        else:raise ValueError('matrix')
if __name__=='__main__':decode(31,[7903,9442,7512,3])
