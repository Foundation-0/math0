import sys,pickle,json;sys.path.insert(0,'/tmp/talet')
import importlib.util
sys.dont_write_bytecode=True
D='../'
s=importlib.util.spec_from_file_location('v',D+'verify_taletskii_456_full.py');m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
base=m.parse(open(D+'prior_45_seal/cert_mixed_45.json','rb').read());den=base['scale'];rows,_=m.seam_rows();names=m.seam_names(rows);cats=m.seam_categories(rows)
W=[]
for i in range(16):
    r=pickle.load(open('/tmp/talet/bin%02d.pkl'%i,'rb'));sol=r['sol']
    if not r['ok']: raise SystemExit('bin %d not converged'%i)
    H=max(base['weights'][i][0][base['names'].index('W%d'%h)]+base['weights'][i][1][base['names'].index('W%d'%h)] for h in range(5));pair=[]
    for S in 'LR':
        v={}
        for n in names:
            if n[0]=='F': k=(S,'F',int(n[1]),int(n[2]))
            elif ':' in n: f,c=n.split(':');k=(S,{'A':'A2'}.get(f,f),c)
            elif n[0]=='W': k=(S,'W',n[1:])
            else: k=(S,n)
            x=float(sol[k]) if k in sol else 0.0
            if k not in sol: print('missing',i,k)
            v[n]=round(x*den)
            if n[0] in 'PWF': v[n]=max(0,v[n])
        v['mx']=max([0]+[v['K:'+c]+max(0,v['A:'+c]) for c in cats]);v['kb']=max(v['K:'+c]-v['B:'+c] for c in cats)
        for a,b in m.COMBOS: v['F%d%d'%(a,b)]=max(v['F%d%d'%(a,b)],a*v['mx'])
        pair.append(v)
    for n in names:
        if n[0]=='W':
            ex=pair[0][n]+pair[1][n]-H
            if ex>0:
                print('trim',i,n,ex)
                for v in pair: v[n]=max(0,v[n]-ex)
    W.append([[v[n] for n in names] for v in pair])
cert=dict(base=base,seam=dict(names=names,weights=W))
f5,f6=m.seam_integrals(cert,cats);print('five max',float(max(f5.values())),max(f5,key=f5.get),'six max/2',float(max(f6.values()))/2,max(f6,key=f6.get),'limit',float(m.LIMIT))
open(D+'cert_456_full.json','w').write(json.dumps(cert,separators=(',',':'))+'\n')
