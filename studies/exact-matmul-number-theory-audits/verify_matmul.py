#!/usr/bin/env python3
"""Exact integer sparse Brent identity and corpus metrics. No network access."""
import argparse
import ast
import copy
import json
import math
import os
import tempfile
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from pathlib import Path

HERE=Path(__file__).resolve().parent
os.environ["TMPDIR"] = str(HERE)
tempfile.tempdir = str(HERE)
ROOT=Path(os.environ.get('MATMUL_CORPUS', 'matmul-explicit-schemes')).resolve()

def verify(d):
    m,n,p=d['n']; rank=d['m']
    if any(type(x) is not int or x<=0 for x in (m,n,p,rank)):
        raise RuntimeError('invalid dimensions')
    fs=[]; ds=[]; all_den=[]; maxabs=Fraction(0); nnz=0
    for name,size in [('u_sparse',m*n),('v_sparse',n*p),('w_sparse',m*p)]:
        raw=d[name]
        if set(raw)!={str(i) for i in range(rank)}: raise RuntimeError('invalid rank keys')
        terms=[]; denom=1
        for r in range(rank):
            item=raw[str(r)]; indices=item['i']; coeffs=item['c']
            if len(indices)!=len(coeffs) or len(set(indices))!=len(indices): raise RuntimeError('invalid sparse vector')
            term=[]
            for i,c in zip(indices,coeffs):
                if type(i) is not int or not 0<=i<size or type(c) not in (int,str): raise RuntimeError('invalid coefficient')
                f=Fraction(c)
                if not f: raise RuntimeError('zero sparse coefficient')
                denom=math.lcm(denom,f.denominator); all_den.append(f.denominator); maxabs=max(maxabs,abs(f)); term.append((i,f))
            nnz+=len(term); terms.append(term)
        fs.append(terms); ds.append(denom)
    ints=[[[ (i,c.numerator*(D//c.denominator)) for i,c in t] for t in ts] for ts,D in zip(fs,ds)]
    u,v,w=ints; den=math.prod(ds)
    growth=Fraction(sum(math.prod(sum(abs(c) for _,c in ts[r]) for ts in ints) for r in range(rank)),den)
    byout=[[] for _ in range(m*p)]
    for r,t in enumerate(w):
        for z,c in t: byout[z].append((r,c))
    additions=sum(max(0,len(t)-1) for ts in (u,v) for t in ts)+sum(max(0,len(t)-1) for t in byout)
    # Every partial sum is bounded by R times the largest absolute product.
    # Also bound pairwise multiplication: a factor may be zero in the third
    # matrix, so the triple-product bound by itself is insufficient.
    maxima=[max((abs(c) for t in terms for _,c in t),default=0) for terms in ints]
    bound=math.prod(maxima)*rank
    if (bound < 2**62 and maxima[0]*maxima[1] < 2**62
            and max(maxima,default=0) < 2**62 and den < 2**62):
        def matrix(terms,size):
            rows=[]; cols=[]; vals=[]
            for r,term in enumerate(terms):
                for i,c in term:
                    rows.append(i); cols.append(r); vals.append(c)
            return csr_matrix((np.asarray(vals,dtype=np.int64),(rows,cols)),shape=(size,rank),dtype=np.int64)
        U=matrix(u,m*n); V=matrix(v,n*p); W=matrix(w,m*p)
        # Sparse int64 operations do not call floating point BLAS.
        for a in range(m*n):
            actual=V.multiply(U.getrow(a)).tocsr() @ W.T
            i,j=divmod(a,n)
            target=csr_matrix((np.full(p,den,dtype=np.int64),
                (np.arange(j*p,(j+1)*p),i+np.arange(p)*m)),shape=(n*p,m*p))
            actual=actual-target
            actual.eliminate_zeros()
            if actual.nnz: return None
    else:
        # Unbounded Python integers, retaining the sparse contraction.
        for z,terms in enumerate(byout):
            sums=defaultdict(int)
            for r,wc in terms:
                for x,uc in u[r]:
                    for y,vc in v[r]: sums[x,y]+=uc*vc*wc
            a,b=z%m,z//m
            for j in range(n): sums[a*n+j,j*p+b]-=den
            if any(sums.values()): return None
    product=m*n*p; school_add=m*p*(n-1)
    cls='pure_int' if ds==[1,1,1] else ('pure_dyadic' if all(q&(q-1)==0 for q in all_den) else 'non_dyadic')
    return dict(shape=[m,n,p],rank=rank,schoolbook_products=product,product_reduction=1-rank/product,omega_eff=3*math.log(rank)/math.log(product) if product>1 else None,rationality=cls,denominators=ds,max_abs_coeff=str(maxabs),max_denom=max(all_den),G=str(growth),G_per_mnp=str(growth/product),additions=additions,schoolbook_additions=school_add,addition_ratio=str(Fraction(additions,school_add)) if school_add else None,nnz=nnz)

def one(path):
    d=json.loads(path.read_text()); result=verify(d)
    if result is None: raise RuntimeError('Brent identity failed: '+str(path))
    result['file']=str(path.relative_to(ROOT))
    return result

def reference(d):
    # Independent rational contraction, with coefficients parsed once per input.
    rows,inner,cols=d['n']
    rank=d['m']
    def parse(name):
        vectors=[]
        for t in range(rank):
            item=d[name][str(t)]
            vectors.append([(i,Fraction(c)) for i,c in zip(item['i'],item['c'])])
        return vectors
    left,right,weights=(parse(name) for name in ('u_sparse','v_sparse','w_sparse'))
    byout=[[] for _ in range(rows*cols)]
    for t,terms in enumerate(weights):
        for out,coeff in terms:
            byout[out].append((t,coeff))
    for out,terms in enumerate(byout):
        tensor=defaultdict(Fraction)
        for t,coeff in terms:
            for i,a in left[t]:
                for j,b in right[t]:
                    tensor[i,j]+=a*b*coeff
        row=out%rows; col=out//rows
        for k in range(inner):
            tensor[row*inner+k,k*cols+col]-=1
        if any(tensor.values()):
            return False
    return True

def reference_one(name):
    if not reference(json.loads((ROOT/name).read_text())):
        raise RuntimeError('independent reference rejected '+name)
    return name

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--workers',type=int,default=4); ap.add_argument('--limit',type=int,default=0); ap.add_argument('--output',type=Path); args=ap.parse_args()
    if any(isinstance(x,ast.Assert) for x in ast.walk(ast.parse(Path(__file__).read_text()))): raise RuntimeError('bare assert')
    paths=sorted(ROOT.glob('r*/*.json'),key=lambda x:(x.stat().st_size,str(x)))
    if len(paths)!=1245: raise RuntimeError('expected 1245 schemes')
    if args.limit: paths=paths[:args.limit]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        results=[]
        for i,r in enumerate(pool.map(one,paths,chunksize=1),1):
            results.append(r)
            if i%10==0: print('verified',i,'/',len(paths),flush=True)
    # Exact three-objective nondominance. Undefined addition ratios (n=1)
    # are ineligible because they do not define the requested objective.
    viable=[r for r in results if r['rationality']!='non_dyadic' and Fraction(r['max_abs_coeff'])<=4 and r['addition_ratio'] is not None]
    def objectives(r):
        return (Fraction(r['schoolbook_products']-r['rank'],r['schoolbook_products']),
                -Fraction(r['G_per_mnp']),-Fraction(r['addition_ratio']))
    def dominates(a,b):
        av=objectives(a); bv=objectives(b)
        return all(x>=y for x,y in zip(av,bv)) and any(x>y for x,y in zip(av,bv))
    # Duplicate objective vectors share a rank, and do not dominate one another.
    front_vectors={objectives(r) for r in viable}
    layers=[]
    while front_vectors and sum(map(len,layers))<25:
        layer={v for v in front_vectors if not any(all(a>=b for a,b in zip(w,v)) and w!=v for w in front_vectors)}
        layer_rows=sorted((r for r in viable if objectives(r) in layer),key=lambda r:(r['omega_eff'],r['file']))
        layers.append(layer_rows)
        front_vectors-=layer
    frontier=[r['file'] for r in layers[0]] if layers else []
    chosen=[r['file'] for layer in layers for r in layer][:25]
    if len(chosen)<min(25,len(viable)): raise RuntimeError('insufficient Pareto candidates')
    target=args.output or HERE/('all_1245_exact_results.json' if len(paths)==1245 else 'sample_exact.json')
    checkpoint=target.with_name(target.stem+'.checkpoint.json')
    partial={'complete':len(paths)==1245,'reference_checks_complete':False,
        'counts':{'pass':len(results),'fail':0,'skip':0}, 'reference_selected':chosen,
        'frontier':frontier,'rationality_counts':dict(sorted(Counter(r['rationality'] for r in results).items())),
        'top_15_omega':[r['file'] for r in sorted(results,key=lambda r:(r['omega_eff'],r['file']))[:15]],'schemes':results}
    checkpoint.write_text(json.dumps(partial,sort_keys=True,indent=2)+'\n')
    print('checkpoint',checkpoint,flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for name in pool.map(reference_one, chosen, chunksize=1):
            print('reference',name,flush=True)
    controls=[]
    for path in paths[:60]:
        d=json.loads(path.read_text()); bad=copy.deepcopy(d)
        item=bad['w_sparse']['0']['c']; old=Fraction(item[0]); item[0]=str(old+1 if old!=-1 else old+2)
        if verify(bad) is not None or reference(bad): raise RuntimeError('corruption accepted '+str(path))
        controls.append(str(path.relative_to(ROOT)))
    output={'complete':len(paths)==1245,'reference_checks_complete':True,'counts':{'pass':len(results),'fail':0,'skip':0},'reference_selected':chosen,'corrupted_rejected_by_both':controls,'frontier':frontier,'rationality_counts':dict(sorted(Counter(r['rationality'] for r in results).items())), 'top_15_omega': [r['file'] for r in sorted(results,key=lambda r:(r['omega_eff'],r['file']))[:15]],'schemes':results}
    target=args.output or HERE/('all_1245_exact_results.json' if len(paths)==1245 else 'sample_exact.json')
    target.write_text(json.dumps(output,sort_keys=True,indent=2)+'\n')
    print('wrote',target,flush=True)
if __name__=='__main__': main()
