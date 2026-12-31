"""Selected-circuit hook exposures and explicit boundary replacements."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import runpy

lib = runpy.run_path(str(Path(__file__).with_name('verify_meta02_exact.py')))
load,check,css,events,witness,schedule,mask = (
    lib[k] for k in ('load','check','css','events','witness','schedule','mask'))


def exposure(c, act, order):
    singles = [{0},{0}]
    n = c['n']
    D = len(c['ticks'])
    for q in range(n):
        for j in range(2):
            singles[j].add(act[D+1,(q,),j,1][2])
    rates = Counter()
    for t,loc,only in order:
        total = 1 if only else (1<<(2*len(loc)))-1
        dangerous = 0
        for p in range(1,total+1):
            y = only or p
            h = 0
            for j in range(2):
                u = mask(i for i in range(len(loc)) if y>>(2*i+j)&1)
                if u and act[t,loc,j,u][2] not in singles[j]:
                    h += 1
            check(h<=1,'two-sector hook')
            dangerous += h
        if dangerous:
            rates[Fraction(dangerous,total)] += 1
    w = len(c['hx'][0])
    r = len(c['hx'])+len(c['hz'])
    check(rates==Counter({Fraction(4,15):2*r,Fraction(8,15):r*(w-4)}),'hook profile')
    return sum(k*v for k,v in rates.items())/200


def geometry(c, base, act, supports, side):
    ch = 'XZ'[side]
    H = c['hx']+c['hz']
    nx = len(c['hx'])
    n = c['n']
    D = len(c['ticks'])
    t = schedule(n,c['hx'],c['hz'],c['ticks'])
    records = defaultdict(dict)
    at = {}
    for (a,b),when in t.items():
        q,i = (a,b-n) if a<n else (b,a-n)
        records[i][q] = when
        at[q,when] = (a,b)
    own = [i for i in range(len(H)) if int(i>=nx)==side]
    adj = [[i for i in range(len(H)) if i not in own and q in records[i]] for q in range(n)]
    count,example,ends = Counter(),{},0
    successful = set()
    pairs = defaultdict(list)
    for F in supports:
        for a,b in combinations(F,2):
            pairs[a,b].append(F)
            pairs[b,a].append(F)
    for i in own:
        for suffix in (False,True):
            row = sorted(H[i],key=records[i].get,reverse=suffix)
            a,b = row[:2]
            if not pairs[a,b]:
                continue
            ends += 1
            J = [j for j in adj[b] if records[j][b]==(D if suffix else 1)]
            check(len(J)<=1,'blocked boundary')
            for F in pairs[a,b]:
                sites = [q for q in F if q not in (a,b)]
                # Choose one prefix of the boundary-oriented readout list per
                # site. Drop a word as soon as a discrepant bit has no future
                # incident site. Keep a cheapest path for each remaining word.
                steps = []
                left = 0
                for q in reversed(sites):
                    through = 0
                    opts = [(0,())]
                    for j in sorted(adj[q],key=lambda j:records[j][q],
                                    reverse=suffix):
                        through |= 1<<j
                        opts.append((through,((q,j),)))
                    steps.append((left,opts))
                    left |= through
                paths = {mask(J):()}
                for possible,opts in reversed(steps):
                    new = {}
                    for word,past in paths.items():
                        for change,move in opts:
                            value = word^change
                            if value & ~possible:
                                continue
                            if value not in new or len(past)+len(move)<len(new[value]):
                                new[value] = past+move
                    paths = new
                    if not paths:
                        break
                if not paths:
                    count['impossible'] += 1
                    continue
                repair = paths[0]
                count[len(repair)] += 1
                successful.add((i,suffix))
                # Construct an actual Pauli witness, merging coincident locations.
                if len(repair) in example:
                    continue
                faults = defaultdict(int)
                gate_time = D-2 if suffix else 2
                control = row[2] if suffix else b
                gate = at[control,gate_time]
                faults[gate_time,gate] ^= 1<<gate.index(i+n)
                placement = {p:records[r][p]-int(suffix) for p,r in repair}
                for q in sites:
                    when = placement.get(q,D+1 if suffix else 0)
                    loc = at.get((q,when),(q,))
                    faults[when,loc] ^= 1<<loc.index(q)
                event = [[u,list(loc),''.join(ch if v>>a&1 else 'I' for a in range(len(loc)))]
                         for (u,loc),v in sorted(faults.items()) if v]
                check(len(event)<c['d'],'hook budget')
                witness(event,act,side,base)
                example.setdefault(len(repair), (i,'end' if suffix else 'start',a,b,J,F,repair,event))
    print(ch,'dangerous ends',ends,'of',2*len(own),'successful ends',len(successful),'incidences',sorted(count.items(),key=str))
    check(example, 'no example')
    for k,v in sorted(example.items()):
        print('verified',k,*v)


def main():
    for name in ('144-12-12','132-2-14','144-18-10','160-32-10'):
        c = load(name)
        bases = css(c['n'],c['k'],c['hx'],c['hz'])
        sizes,act,_,_,order = events(c,bases)
        print(name,'expected faults',Fraction(sum(sizes),200),'hooks',exposure(c,act,order))
        if name in ('132-2-14','144-18-10'):
            logs = load('logicals132' if c['n']==132 else 'logicals')
            for j in range(2):
                geometry(c,bases[j],act,logs[j],j)


if __name__=='__main__':
    main()
