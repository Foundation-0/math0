# joint feasibility at mu points; lazy five rows, epigraph x rows, centred IPM. classes = categories
import sys,time,pickle;sys.path.insert(0,'/tmp/talet')
from lp1 import setup,m,math,np,highspy,csr_matrix
from rows2 import *
from scipy.sparse import vstack
inf=highspy.kHighsInf;FU=("K","B","A2","C0","C1");DR={'A0','B1','B2'}
S=np.fromfile('/tmp/talet/six3.bin',dtype=np.int16).reshape(-1,276).astype(float)
rr=S[:,0].astype(int);kk=S[:,1];PP=S[:,2];act=np.arange(6)[None]<rr[:,None]
FFc=S[:,24:].reshape(-1,6,6,7)[:,:,[1,4,5],:]      # A2,C0,C1
from toll2 import path_toll
PT={k:float(v) for k,v in path_toll().items()};L5=.17327;L6=.34655
def toll(cat):
    if cat.startswith('Vo'): return 3*nlow(cat)*PT[int(cat[-1])]
    if cat.startswith('Vx'): return 3*min(2,4-int(cat[-1]))*PT[min(2,int(cat[-1]))]/6
    return 0
combos=[(r,n6) for r in range(1,7) for n6 in range(7-r)]
def fam():
    out=[]
    for g in (ordinary2(),diamonds2(),fans2(),cliques2(),ports()): out+=list(set(g))
    return out
def nlow(cat):
    if cat.startswith('Vo'): a,e,s=map(int,cat[2:].split('_'));return 5-a-s
    if cat.startswith('Vx'): return min(2,4-int(cat[-1]))/6
    return 0
class LP:
    def __init__(s): s.var={};s.lb=[];s.ub=[];s.c=[];s.blocks=[];s.lo=[]
    def V(s,k,l=-inf,u=inf,c=0):
        if k not in s.var: s.var[k]=len(s.var);s.lb.append(l);s.ub.append(u);s.c.append(c)
        return s.var[k]
    def add(s,rows,lo):
        """rows: list of dict/list-of-(col,val)"""
        ip=[0];ix=[];v=[]
        for r in rows:
            for a,b in (r.items() if isinstance(r,dict) else r): ix.append(a);v.append(b)
            ip.append(len(ix))
        s.blocks.append((np.array(v,float),np.array(ix,np.int32),np.array(ip)));s.lo+=list(lo)
    def solve(s,cross='off',solver='ipm',tl=60):
        n=len(s.var);v=np.concatenate([b[0] for b in s.blocks]);ix=np.concatenate([b[1] for b in s.blocks]);o=0;ip=[np.zeros(1,int)]
        for b in s.blocks: ip.append(b[2][1:]+o);o+=len(b[0])
        ip=np.concatenate(ip).astype(np.int32);R=len(ip)-1
        lp=highspy.HighsLp();lp.num_col_=n;lp.num_row_=R;lp.col_cost_=np.array(s.c,float);lp.col_lower_=np.array(s.lb,float);lp.col_upper_=np.array(s.ub,float)
        lp.row_lower_=np.array(s.lo,float);lp.row_upper_=np.full(R,inf);lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=ip;lp.a_matrix_.index_=ix;lp.a_matrix_.value_=v
        h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',int(__import__('os').environ.get('NT','1')));h.setOptionValue('time_limit',float(tl));h.passModel(lp);h.setOptionValue('solver',solver);h.setOptionValue('run_crossover',cross);h.run()
        return np.array(h.getSolution().col_value),h.getModelStatus(),R
def run(pts,theta=None,TL=55,cats=None,verbose=True,seedfrac=.15,T=.5):
    t0=time.time();allr=[(c,r) for c,r in fam() if cats is None or any((('Vc'+c[4:]) if c[0]=='p' else c).startswith(x) for x in cats)]
    classes=sorted({c for c,_ in allr if c[0]=='V'});L=LP();n=len(pts)
    th=L.V('theta',-1 if theta is None else theta,inf if theta is None else theta,1);integ={};pend=[];pre=[]
    rng=np.random.default_rng(1)
    for i in pts:
        mu,val,ds,H=setup(i,T);p=mu**np.arange(7)
        pre.append((mu,S[:,3:10]@p,S[:,10:17]@p,S[:,17:24]@p,FFc@p))
        for c in classes:
            for f in FU: L.V((i,f,c),-3,3)
        R=[];lo=[]
        for cat,row in allr:
            tail=cat[4:] if cat[0]=='p' else cat[2:];t={};c0=0
            for nm,d,c in row:
                x=c*mu**d
                if nm=='target': c0+=x;continue
                if nm[0]=='V': j=L.V((i,nm),0);integ.setdefault(nm,{})[i]=j
                elif nm[:-1] in FN and nm[-1] in 'oc':
                    if nm[:-1] in DR: continue
                    j=L.var[(i,nm[:-1],cat)]
                elif nm.startswith('loss'): j=L.V((i,'W',tail),0,H);x/=1000
                elif nm.startswith('base'): j=L.V((i,'W',tail),0,H);x*=ds[int(nm[4])]/10000
                elif nm[0]=='P': j=L.V((i,nm),0)
                elif nm[0]=='S': j=L.V((i,nm))
                else: c0+=x*val[nm];continue
                t[j]=t.get(j,0)+x
            R.append(t);lo.append(-c0)
        pend.append([R,np.array(lo),np.zeros(len(R),bool)])
        mm=L.V((i,'mx'),0);kb=L.V((i,'kb'))
        L.add([[(mm,1),(L.var[(i,'K',c)],-1)] for c in classes]+[[(mm,1),(L.var[(i,'K',c)],-1),(L.var[(i,'A2',c)],-1)] for c in classes]+[[(kb,1),(L.var[(i,'K',c)],-1),(L.var[(i,'B',c)],1)] for c in classes],[0]*(3*len(classes)))
        L.add([[(L.V((i,'F',r,n6),0),1),(mm,-r)] for r,n6 in combos],[0]*len(combos))
    fees={}
    for cat,js in integ.items():
        fee=sum(nlow(cat)*float(m.bin_data(i,16)[1])*setup(i,T)[3]/1000/(1+5*i/112)/n for i in pts)+toll(cat);fees[cat]=fee
        L.add([[(j,-1/n) for j in js.values()]+[(th,1)]],[-L5+fee])
    for r,n6 in combos: L.add([[(L.var[(i,'F',r,n6)],-1/n) for i in pts]+[(th,1)]],[-(L6-.011*(6-r-n6))])
    nv=len(L.var);mats=[]
    for R,lo,used in pend:
        ip=np.cumsum([0]+[len(t) for t in R]);mats.append(csr_matrix((np.array([v for t in R for v in t.values()]),np.array([k for t in R for k in t]),ip),shape=(len(R),nv)))
        pick=rng.random(len(R))<seedfrac;used|=pick;L.add([R[q] for q in np.nonzero(pick)[0]],lo[pick])
    masks={c:(rr<=c[0])&(kk-rr<=c[1]) for c in combos};epi={};seen=set();hist=0
    for it in range(80):
        sol,st,NR=L.solve();worst=0;new=0
        for ii,i in enumerate(pts):
            R,lo,used=pend[ii];s=mats[ii]@sol[:nv]-lo;bad=np.nonzero((s<-1e-7)&~used)[0]
            if len(bad):
                worst=min(worst,s[bad].min());bad=bad[np.argsort(s[bad])[:1200]];used[bad]=True;L.add([R[q] for q in bad],lo[bad]);new+=len(bad)
            mu,z,nn,x,ff=pre[ii];G=np.array([[sol[L.var[(i,f,c)]] for f in FU] for c in classes])
            stt=z[:,None]*G[None,:,0]-x[:,None]*G[None,:,1];sm=stt.max(1)
            pm=np.where(act,(stt[:,None,:]+ff@G[:,2:].T).max(2),0).sum(1);mxv=sol[L.var[(i,'mx')]];kbv=sol[L.var[(i,'kb')]]
            for r,n6 in combos:
                F=sol[L.var[(i,'F',r,n6)]];pc=mu**2*2*(F-r*mxv)+mu**4*2*(F-r*kbv)-2*mu**3
                s=np.where(masks[(r,n6)],(2*F*z-nn-2*pm-2*(r-rr)*sm+(PP*pc if pc<0 else 0))/z,9)
                for j in np.argpartition(s,3)[:3]:
                    if s[j]>-1e-6: continue
                    worst=min(worst,s[j]);key=(i,r,n6,j,pc<0)
                    if key in seen: continue
                    seen.add(key);t={L.var[(i,'F',r,n6)]:2*z[j]};rh=nn[j]
                    vecs=[(z[j],x[j])+tuple(ff[j,q]) for q in range(rr[j])]+[(z[j],x[j],0.,0.,0.)]*(r-rr[j])
                    for vec in vecs:
                        ek=(i,)+vec
                        if ek not in epi:
                            e=epi[ek]=L.V(('e',)+ek);L.add([[(e,1)]+[(L.var[(i,f,c)],-w if f!='B' else w) for f,w in zip(FU,vec) if w] for c in classes],[0]*len(classes))
                        t[epi[ek]]=t.get(epi[ek],0)-2
                    if pc<0:
                        t[L.var[(i,'F',r,n6)]]+=P2(PP[j],mu);t[L.var[(i,'mx')]]=-2*r*mu**2*PP[j];t[L.var[(i,'kb')]]=-2*r*mu**4*PP[j];rh+=PP[j]*2*mu**3
                    L.add([t],[rh]);new+=1
        if verbose: print(it,'theta %.6f'%sol[th],st.name,'rows',NR,'new',new,'worst %.1e'%worst,'%.0fs'%(time.time()-t0),flush=True)
        if new==0 or worst>-2e-6: hist=1;break
        if time.time()-t0>TL: break
    return dict(ok=hist,theta=sol[th],sol=sol,var=L.var,integ=integ,pts=pts,classes=classes,fees=fees,worst=worst)
def P2(p,mu): return p*2*(mu**2+mu**4)
if __name__=="__main__":
    pts=list(map(int,sys.argv[1].split(',')));th=None if sys.argv[2]=='min' else float(sys.argv[2])
    r=run(pts,th,TL=float(sys.argv[3]) if len(sys.argv)>3 else 50,verbose=len(sys.argv)>4)
    print(sys.argv[1:3],'converged',r['ok'],'theta %.5f worst %.1e'%(r['theta'],r['worst']),flush=True)
    pickle.dump(r,open('/tmp/talet/j_%s_%s.pkl'%(sys.argv[1].replace(',','-'),sys.argv[2]),'wb'))
