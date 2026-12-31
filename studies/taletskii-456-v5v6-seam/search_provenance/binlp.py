import sys,time,pickle;sys.path.insert(0,'/tmp/talet')
from lp5 import *
from math import comb
def bern(deg,i):  # matrix M[k][d]: coeff of mu^d at Bernstein index k in degree deg on bin i/16
    return np.array([[sum(comb(d,t)*comb(k,t)/comb(deg,t)*i**(d-t) for t in range(min(d,k)+1))/16.**d for d in range(deg+1)] for k in range(deg+1)])
def lift(M,deg):  # left,right matrices to degree deg+1
    l=np.zeros((deg+2,deg+1));r=np.zeros((deg+2,deg+1))
    for k in range(deg+1): l[k]+=(deg+1-k)/(deg+1)*M[k];r[k+1]+=(k+1)/(deg+1)*M[k]
    return l,r
def runbin(i,sch,TL=55,eps=1e-6,verbose=False,seedfrac=.1):
    """sch: dict cat->Ubar, (r,n6)->Fbar ; minimise t"""
    t0=time.time();allr=fam();classes=sorted({c for c,_ in allr if c[0]=='V'});L=LP();t_=L.V('t',-1,1,1)
    st=m.bin_data(i,16);ds=st[3];w=cert_['weights'][i];vL,vR=(dict(zip(names_,[x/den_ for x in s])) for s in w)
    H=max(vL['W%d'%h]+vR['W%d'%h] for h in range(5))/2
    l5,r5=lift(bern(5,i),5);l6,r6=lift(bern(6,i),6)
    def pair(k,l=-inf,u=inf): return L.V(('L',)+k,l,u),L.V(('R',)+k,l,u)
    for c in classes:
        for f in FU: pair((f,c),-3,3)
    data=[];lo=[];cat_u={}
    for cat,row in allr:
        tail=cat[4:] if cat[0]=='p' else cat[2:];T=[{} for _ in range(7)];c0=np.zeros(7)
        for nm,d,c in row:
            a=l5[:,d]*c;b=r5[:,d]*c
            if nm=='target': c0+=a+b;continue
            if nm[0]=='V': k=(nm,);j=pair(k,0);cat_u[nm]=j
            elif nm[:-1] in FN and nm[-1] in 'oc':
                if nm[:-1] in DR: continue
                j=pair((nm[:-1],cat))
            elif nm.startswith('loss'):
                new=('L','W',tail) not in L.var;j=pair(('W',tail),0);a=a/1000;b=b/1000
                if new: L.add([[(j[0],-.5),(j[1],-.5)]],[-H*(1-1e-7)])
            elif nm.startswith('base'):
                new=('L','W',tail) not in L.var;j=pair(('W',tail),0);z=ds[int(nm[4])]/10000;a=a*z;b=b*z
                if new: L.add([[(j[0],-.5),(j[1],-.5)]],[-H*(1-1e-7)])
            elif nm[0]=='P': j=pair((nm,),0)
            elif nm[0]=='S': j=pair((nm,))
            else: c0+=a*vL[nm]+b*vR[nm];continue
            for q in range(7):
                if a[q]: T[q][j[0]]=T[q].get(j[0],0)+a[q]
                if b[q]: T[q][j[1]]=T[q].get(j[1],0)+b[q]
        data+=T;lo+=list(-c0+eps)
    lo=np.array(lo)
    pair(('mx',),0);pair(('kb',))
    for s in 'LR':
        v=lambda *k:L.var[(s,)+k]
        L.add([[(v('mx'),1),(v('K',c),-1)] for c in classes]+[[(v('mx'),1),(v('K',c),-1),(v('A2',c),-1)] for c in classes]+[[(v('kb'),1),(v('K',c),-1),(v('B',c),1)] for c in classes],[1e-7]*(3*len(classes)))
        L.add([[(L.V((s,'F',r,n6),0),1),(v('mx'),-r)] for r,n6 in combos],[1e-7]*len(combos))
    for cat,(a,b) in cat_u.items(): L.add([[(a,-.5),(b,-.5),(t_,1)]],[-sch[cat]])
    for r,n6 in combos: L.add([[(L.var[('L','F',r,n6)],-.5),(L.var[('R','F',r,n6)],-.5),(t_,1)]],[-sch[(r,n6)]])
    nv=len(L.var);ip=np.cumsum([0]+[len(t) for t in data]);MM=csr_matrix((np.array([v for t in data for v in t.values()]),np.array([k for t in data for k in t]),ip),shape=(len(data),nv))
    used=np.random.default_rng(i).random(len(data))<seedfrac/2;q=np.nonzero(used)[0];L.add([data[k] for k in q],lo[q])
    # x-row coefficient arrays at each m: (left,right)
    ZL,ZR=S[:,3:10]@l6.T,S[:,3:10]@r6.T;NN=S[:,10:17]@(l6+r6).T;XL,XR=S[:,17:24]@l6.T,S[:,17:24]@r6.T
    FLm=FFc@l6.T;FRm=FFc@r6.T                       # rows x6x3x8
    e2=(l6[:,2],r6[:,2]);e4=(l6[:,4],r6[:,4]);e3=l6[:,3]+r6[:,3]
    masks={c:(rr<=c[0])&(kk-rr<=c[1]) for c in combos};epi={};seen=set();ok=0
    for it in range(80):
        sol,stt,NR=L.solve();s=MM@sol[:nv]-lo;bad=np.nonzero((s<-1e-7)&~used)[0];worst=0;new=0
        if len(bad): worst=s[bad].min();bad=bad[np.argsort(s[bad])[:4000]];used[bad]=True;L.add([data[q] for q in bad],lo[bad]);new+=len(bad)
        GL=np.array([[sol[L.var[('L',f,c)]] for f in FU] for c in classes]);GR=np.array([[sol[L.var[('R',f,c)]] for f in FU] for c in classes])
        for q in range(8):
            stp=ZL[:,q,None]*GL[None,:,0]+ZR[:,q,None]*GR[None,:,0]-XL[:,q,None]*GL[None,:,1]-XR[:,q,None]*GR[None,:,1]
            sm=stp.max(1);pm=np.where(act,(stp[:,None,:]+FLm[:,:,:,q]@GL[:,2:].T+FRm[:,:,:,q]@GR[:,2:].T).max(2),0).sum(1)
            mv=[sol[L.var[(s_,'mx')]] for s_ in 'LR'];kv=[sol[L.var[(s_,'kb')]] for s_ in 'LR'];zt=ZL[:,q]+ZR[:,q]
            for r,n6 in combos:
                F=[sol[L.var[(s_,'F',r,n6)]] for s_ in 'LR']
                pc=sum(2*e2[h][q]*(F[h]-r*mv[h])+2*e4[h][q]*(F[h]-r*kv[h]) for h in (0,1))-2*e3[q]
                s=np.where(masks[(r,n6)],(2*(F[0]*ZL[:,q]+F[1]*ZR[:,q])-NN[:,q]-2*pm-2*(r-rr)*sm+(PP*pc if pc<0 else 0)-eps*zt)/zt,9)
                for j in np.argpartition(s,2)[:2]:
                    if s[j]>-1e-7*3: continue
                    worst=min(worst,s[j]);key=(q,r,n6,j,pc<0)
                    if key in seen: continue
                    seen.add(key);fl,fr=L.var[('L','F',r,n6)],L.var[('R','F',r,n6)];t={fl:2*ZL[j,q],fr:2*ZR[j,q]};rh=NN[j,q]+eps*zt[j]
                    b0=(ZL[j,q],ZR[j,q],XL[j,q],XR[j,q])
                    for vec in [b0+tuple(FLm[j,h,:,q])+tuple(FRm[j,h,:,q]) for h in range(rr[j])]+[b0+(0.,)*6]*(r-rr[j]):
                        ek=tuple(round(x,12) for x in vec)
                        if ek not in epi:
                            e=epi[ek]=L.V(('e',)+ek);rows=[]
                            for c in classes:
                                rw=[(e,1)]
                                for s_,o in (('L',0),('R',1)):
                                    rw+=[(L.var[(s_,'K',c)],-vec[o]),(L.var[(s_,'B',c)],vec[2+o])]+[(L.var[(s_,f,c)],-vec[4+3*o+g]) for g,f in enumerate(FU[2:]) if vec[4+3*o+g]]
                                rows.append(rw)
                            L.add(rows,[0]*len(rows))
                        t[epi[ek]]=t.get(epi[ek],0)-2
                    if pc<0:
                        for h,s_,ff_ in ((0,'L',fl),(1,'R',fr)):
                            t[ff_]+=PP[j]*2*(e2[h][q]+e4[h][q]);t[L.var[(s_,'mx')]]=-2*r*e2[h][q]*PP[j];t[L.var[(s_,'kb')]]=-2*r*e4[h][q]*PP[j]
                        rh+=PP[j]*2*e3[q]
                    L.add([t],[rh]);new+=1
        if verbose: print(i,it,'t %.6f'%sol[t_],stt.name,'rows',NR,'new',new,'worst %.1e'%worst,'%.0fs'%(time.time()-t0),flush=True)
        if new==0 or worst>-6e-7: ok=1;break
        if time.time()-t0>TL: break
    return dict(ok=ok,i=i,t=sol[t_],sol={k:sol[v] for k,v in L.var.items() if k[0]!='e'},worst=worst,sec=time.time()-t0,it=it)
import json
cert_=json.load(open('../prior_45_seal/cert_mixed_45.json'));names_=cert_['names'];den_=cert_['scale']
if __name__=="__main__":
    i=int(sys.argv[1]);sch=pickle.load(open('/tmp/talet/sched.pkl','rb'))[i];r=runbin(i,sch,TL=float(sys.argv[2]),verbose=len(sys.argv)>3)
    pickle.dump(r,open('/tmp/talet/bin%02d.pkl'%i,'wb'));print('bin',i,'ok',r['ok'],'t=%.6f worst %.1e it %d %.0fs'%(r['t'],r['worst'],r['it'],r['sec']),flush=True)
