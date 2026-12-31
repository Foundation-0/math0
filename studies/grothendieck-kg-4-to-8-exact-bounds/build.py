"""Deterministic certificate construction. No solver values trusted."""
import gzip
import json
from fractions import Fraction as F
from verify_grothendieck import (RECT, bisect, mesh, nodes, parameters, results,
                                  support, weights)

def inputs(d):
    if d == 4:
        return dict(psd=10000,s=157500000,eps=510000000,slack=4710000,
                    tail=320000000,x0=190000000,z0=160000000,split=270000000,
                    rows=[[1740,200,900,180,37],[1640,30,900,300,85]],
                    strips=[
                        [5, 1950, 5856, 8033],
                        [10, 1910, 6124, 7958],
                        [15, 1870, 6333, 7233],
                        [20, 1835, 6500, 6796],
                        [25, 1805, 6597, 6312],
                        [30, 1775, 6683, 5882],
                        [35, 1775, 6512, 5481],
                        [40, 1760, 6465, 5125],
                        [45, 1735, 6476, 4748],
                        [50, 1715, 6422, 4348],
                        [55, 1695, 6428, 4164],
                        [60, 1680, 6376, 3938],
                        [65, 1665, 6261, 3587],
                        [70, 1655, 6154, 3360],
                        [75, 1640, 6106, 3205],
                        [80, 1640, 5951, 3037],
                        [85, 1640, 5744, 2777],
                        [90, 1640, 5597, 2637],
                        [95, 1640, 5452, 2505],
                        [100, 1660, 5247, 2468]
                    ])
    s,eps,slack,tail = {
        5:(112,470,46000,360), 6:(100,440,43296,410),
        7:(91,420,40786,460), 8:(84,410,38553,510)
    }[d]
    return dict(psd=10000,strips=[],s=s*10**6,eps=eps*10**6,slack=slack*100,
                tail=tail*10**6,x0=190000000,z0=160000000,split=270000000,
                rows=[[1740,200,900,180,43],[1640,30,900,300,100]])

def cover(n,row):
    grid = mesh(n,row)
    todo = [RECT]
    bits = []
    while todo:
        box = todo.pop()
        value = support(n,row,grid,box)
        if value <= row[4]:
            bits.append(0)
        else:
            if box[1]-box[0] < F(1,10000):
                raise ValueError((n,row,box,value))
            bits.append(1)
            todo.extend(reversed(bisect(box)))
    return bits

def make(d,N=2048):
    dual = inputs(d)
    c,bound,pivots,rows = parameters(d,dual)
    L = W = 10**14
    grid = dict(N=N,L=L,W=W,nodes=nodes(N,L),
                weights=[weights(N,W,j) for j in range(2,d+1)])
    coeff = [c.denominator*L**(4*(d-1)),-c.numerator]
    result = results(d,c,bound,grid,coeff)
    proof = dict(d=d,dual=dual,pivots=pivots,cover=[cover(d-1,row) for row in rows],
                 grid=grid,coeff=coeff,witness_rule=[d,d],result=result)
    raw = json.dumps(proof,separators=(',',':'),sort_keys=True).encode()
    data = gzip.compress(raw,compresslevel=9,mtime=0)
    with open('cert_dual_%d.json.gz'%d,'wb') as f:
        f.write(data)
    print("order",d,"bytes",len(data),"rows",result["size"],
          "floor of ratio times 10^12", F(*result["ratio"])*10**12//1)


if __name__ == '__main__':
    for d in range(4,9):
        make(d)
