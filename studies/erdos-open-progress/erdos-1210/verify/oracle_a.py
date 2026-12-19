"""Integer verifier. Consume a list from events.c, plus text witness data."""
from fractions import Fraction as Q
from pathlib import Path
import sys

def check(ok):
    if not ok:
        raise ValueError("certificate rejected")

def instance(n):
    supports=[[] for i in range(n)]
    primes=[]
    unit=1
    for p in range(2,n):
        if not supports[p]:
            primes.append(p)
            power=p
            while power*p<n:
                power*=p
            unit*=power
            for i in range(p,n,p):
                supports[i].append(p)
    return primes,supports,unit

def integral(n,record):
    primes,support,scale=instance(n)
    price=[0]*n
    benchmark=0
    for p in reversed(primes):
        benchmark+=scale//p
        for a in range(p,n,p):
            if support[a][0]==p:
                price[p]=max(price[p],scale//(n-a)-sum(price[t] for t in support[a][1:]))
    check(all((n-a)*sum(price[t] for t in support[a])>=scale for a in range(2,n)))
    upper=sum(price)+scale//(n-1)
    excess=upper-benchmark
    if record is None:
        check(excess*500<479*scale)
        return
    num,den,chosen=record
    check(num*scale==den*excess and den>0 and excess*500>=479*scale)
    used=set()
    check(len(chosen)==len(set(chosen)))
    weight=0
    for a in chosen:
        check(0<a<n and used.isdisjoint(support[a]))
        used.update(support[a])
        weight+=scale//(n-a)
    check(weight==upper)

def read_assignment(line,name):
    parts=line.split()
    check(parts[0]==name)
    data={}
    for cell in parts[1:]:
        key,value=cell.split('=')
        k=int(key)
        check(k not in data)
        data[k]=Q(value)
    return data

def triple(lines):
    check(len(lines)==11 and lines[:2]==['N 1328','BRANCH 1326'])
    n,b=1328,1326
    primes,support,D=instance(n)
    results=[]
    for start,mode in [(2,'FREE'),(5,'OUT'),(8,'IN')]:
        label,cost=lines[start].split()
        check(label==mode)
        x=read_assignment(lines[start+1],'X')
        y=read_assignment(lines[start+2],'Y')
        check(set(y)<=set(primes) and min(y.values())>=0)
        check(x.get(1)==1 and all(1<=a<n and 0<q<=1 for a,q in x.items()))
        if mode!='FREE':
            check(all(q==1 for q in x.values()) and (b in x)==(mode=='IN'))
        used=[Q(0)]*n
        for a,v in x.items():
            for p in support[a]:
                used[p]+=v
        check(max(used)<=1)
        for a in range(2,n):
            if mode=='OUT' and a==b: continue
            if mode=='IN' and set(support[b]).intersection(support[a]): continue
            check(sum(y.get(p,0) for p in support[a])*(n-a)>=1)
        lhs=sum((D//(n-a))*q for a,q in x.items())
        rhs=D//(n-1)+D*sum(y.values())+(D//(n-b) if mode=='IN' else 0)
        check(lhs==rhs==Q(cost)*D)
        results.append(Q(cost))
    diff=results[0]-max(results[1:])
    check(diff==Q(25376786565731,9318778155326520))
    return diff

def main():
    cases=list(map(int,Path(sys.argv[1]).read_text().splitlines()))
    check(len(cases)==281 and cases==sorted(set(cases)) and cases[0]==2 and cases[-1]==24140)
    table={}
    for row in Path('leaders').read_text().splitlines():
        number,defect,entries=row.split()
        d=Q(defect)
        table[int(number)]=(d.numerator,d.denominator,list(map(int,entries.split(','))))
    check(list(table)==[2,3,4,6,10,84,204] and table.keys()<=set(cases))
    for n in cases:
        integral(n,table.get(n))
    print('screen survivors',len(cases))
    for n,(a,b,items) in table.items():
        print(n,Q(a,b))
    data=Path('../gap/gap.txt').read_text().splitlines()
    print('gap',triple(data))
    # Every deletion of a single witness element must break optimality.
    total=0
    for n,(num,den,sel) in table.items():
        for j in range(len(sel)):
            try: integral(n,(num,den,sel[:j]+sel[j+1:]))
            except ValueError: total+=1
            else: raise ValueError("accepted deletion")
        for forged in [(num+1,den,sel),(num,den+1,sel),(num,den,sel+[sel[-1]]),(num,den,sel+[n])]:
            try: integral(n,forged)
            except ValueError: total+=1
            else: raise ValueError("accepted false optimum")
    for i in range(2,11):
        fields=data[i].split()
        fields[-1]='0' if i%3==2 else fields[-1].split('=')[0]+'=0/1'
        try: triple(data[:i]+[' '.join(fields)]+data[i+1:])
        except ValueError: total+=1
        else: raise ValueError("accepted false branch")
    print('rejected',total)
    print('PASS')

if __name__=='__main__':
    main()
