"""Rank-three attachments and the lower dimensional flat checks."""
from pathlib import Path
source = Path(__file__).with_name("ternary_flats.py")
exec(compile(source.read_text().split("if __name__==")[0], source.name, "exec"))

def split_matrix(z):
    A=[[((z>>(4*i+j))&1)-((z>>(16+4*i+j))&1) for j in range(4)] for i in range(4)]
    R=[]
    for i in range(4):
        if not any(A[i]):continue
        j=next(j for j in range(4) if A[i][j])
        x=[row[j]*A[i][j]%3 for row in A]
        y=A[i]
        R.append((num(x),num(y)))
        A=[[(a-b*c)%3 for a,b in zip(row,y)] for row,c in zip(A,x)]
    return tuple(R)
def rankthree(R):
    V=[0]
    m=t=0
    S=trim(R)
    for x,y in S:
        z=outer[x][y]
        if z in V:continue
        block=[op(h,z) for h in V]
        for w in block:
            T=split_matrix(w)
            if len(T)!=3:continue
            t+=1
            F=[(t0,y) for x,y in T for t0 in (1,3,9,27)]+[(x,t0) for x,y in T for t0 in (1,3,9,27)]
            if len(basis(F+list(S)))==16:continue
            check(solve(4,4,S,T))
            m+=1
        V+=block+[op(h,minus(z)) for h in V]
    check(len(V)==2187)
    return t,m

def aux44(R):
    return (ranktwo(4,4,R),*rankthree(R),four(4,4,[R]))
def smaller():
    return double_exclusion(),lower(3,4,catalog(3,4))
if __name__=='__main__':
    import multiprocessing as mp
    import sys
    if len(sys.argv)>1:
        work(3,*map(int,sys.argv[1:]))
    else:
        init(3,4)
        with mp.get_context('fork').Pool(6) as workers:
            small=workers.apply_async(smaller)
            A=workers.map(aux44,spaces(4,4),chunksize=2)
            print('old flats',small.get(),tuple(map(sum,zip(*A))))
