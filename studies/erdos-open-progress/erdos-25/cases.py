"""Generate the input corpus only. Independent implementations share no logic."""
import json
from itertools import product
from random import Random

rows=[]
for n in range(1,7):
    for k in range(n+1,9):
        for a,b in product(range(n),range(k)):
            for t in [1,2,7]:
                rows.append([2*k+t,t,(a+b+t)%3,[[n,a],[k,b]]])
for x in (1,2,3,5,6,7,11,17,18,29,30,31,37,71,72,73,107,210,599,600):
    for seq in ([],[[1,0]],[[2,0],[3,0],[5,2]],[[3,-1],[6,-1],[8,7]],
                [[6,1],[10,5],[15,-4]], [[6,1],[10,5],[15,-5]],
                [[2,1],[3,2],[4,3],[5,4],[6,5],[7,6],[8,7],[9,8]]):
        for c in range(len(seq)+1):
            rows.append([x,1+x%8,c,seq])
rng=Random(20261218)
for i in range(2000):
    q=sorted(rng.sample(range(2,31),rng.randrange(1,9)))
    phase=rng.randrange(-10**25,10**25)
    seq=[[n,(phase if i%2 else rng.randrange(-100,101))+rng.randrange(-6,7)*n] for n in q]
    rows.append([rng.randint(1,600),rng.choice([1,2,3,4,5,6,7,11,13,23,29,30,100]),
                 rng.randrange(len(seq)+1),seq])
for p in [2,3,5,7,11,13]:
    q=2*p+1
    rows.extend([[p,1,0,[[p,0]]],
                 [p-1,1,0,[[p,-1]]],
                 [q,1,0,[[p,0],[2*p,0]]],
                 [q,1,1,[[p,0],[2*p,1]]],
                 [q,1,1,[[p,0],[q,0]]],
                 [2*p,1,0,[[p,0]]]])
print(json.dumps(rows,separators=(',',':')))
