from catalogue import seed,formats,json,Path,key
def basis(l,i):return [int(j==i) for j in range(l)]
def prepare():
    n=4
    u=[(i,j) for i in range(n) for j in range(i,n)]
    def full(i,j):return basis(n*n,i*n+j)
    def upper(i,j):return basis(len(u),u.index((i,j)))
    def sym(i,j):return upper(min(i,j),max(i,j))
    seed('tri4',[[upper(i,k),upper(k,j),upper(i,j)] for i,j in u for k in range(i,j+1)])
    for name,f,g in [('gram4',full,lambda k,j:full(j,k)),('sym4',sym,sym),('square4',full,full)]:
        seed(name,[[f(i,k),g(k,j),upper(i,j)] for i,j in u for k in range(n)])
    seed('block4',[[full(i,k),full(k,j),full(i,j)] for i in range(n) for k in range(n) for j in range(n) if i//2<=k//2<=j//2])
    t=json.loads(Path('.work/sparse4x4x4.json').read_text())
    seed('oblique344',[z for z in oblique(t) if all(any(x%2 for x in y) for y in z)])
def oblique(t):
    # E adds the first row in position 3. P adds row 3 minus row 0 to row 1.
    out=[]
    for u,v,w in t:
        x=[u[4*i+j]+(i==0)*u[12+j] for i in range(3) for j in range(4)]
        z=[w[4*i+j]+(i==1)*(w[12+j]-w[j]) for i in range(3) for j in range(4)]
        if any(x) and any(z):out.append([x,v,z])
    return out
if __name__=='__main__':prepare()
