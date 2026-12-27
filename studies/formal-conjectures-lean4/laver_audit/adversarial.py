"""Backward recursion, direct controls and finite shadows of density."""
import json
from pathlib import Path
from runpy import run_path

def demand(p,msg):
    if not p:
        raise ArithmeticError(msg)

def backwards(n):
    t=[list(range(n))]
    for p in range(1,n):
        row=[0]*n
        for j in reversed(range(1,n)):
            row[j]=t[row[(j+1)%n]][p-1]
        t.append(row)
    return t

def shadow():
    build=run_path(str(Path(__file__).with_name('verify_laver.py')))['build']
    total=bad=wrong=lost=missing=forgotten=depth=0
    minimal=None
    for m in range(1,11):
        n=2**m
        rows=backwards(n)
        demand(rows==build(n),('dual build',m))
        total+=n*n
        # Every m-prefix has two finite-support extensions of length m+1.
        # Every rejected pair has disagreeing low digits.
        if m>1:
            for s in range(n):
                for small in range(n//2):
                    coherent=s%(n//2)==small
                    pass_probes=all((s>>i&1)==(small>>i&1) for i in range(m-1))
                    demand(coherent==pass_probes,'coherence')
                    bad+=not coherent
        cuts=[2**i for i in range(m)]+[0]
        for i,p in enumerate(cuts):
            for j,q in enumerate(cuts):
                r=(rows[p][q-1]+1)%n
                demand(r==cuts[min(i,j)],'depth')
                depth+=1
        for x in range(n):
            # Finite-support extension by zeros has no new high digits in products.
            if m>1 and x<n//2:
                demand(rows[x][:n//2]==old[x],'finite support closure')
            # Detect what is lost if successor must be a number.
            lost+=int(rows[0][x]!=rows[cuts[-2]][x])
            w=rows[x][-1]
            full=set(rows[x])
            sub={z for z in range(n) if not z&~w}
            missing+=len(sub-full)
            if full!=sub and minimal is None:
                minimal=(m,w,min(sub-full))
            wrong+=int((len(full)==len(sub))!=(len(full)==2**x.bit_count()))
        # A false maximum at a positive cut must be excluded from the next relation.
        for c in range(1,m):
            u=n-(1<<c)
            forgotten+=int(len(set(rows[u+1]))==1<<u.bit_count())
        old=rows
    demand(minimal is not None and all(v>0 for v in (bad,wrong,lost,missing,forgotten)),'controls')
    print(json.dumps(dict(table_entries=total,incoherent_rejected=bad,top_memberships_lost=lost,
            false_maxima_without_number_guard=forgotten,missing_submasks=missing,
            use_p_instead_of_p_minus_one=wrong,first_missing=minimal,depth_cases=depth),sort_keys=True))

if __name__=='__main__':
    shadow()
