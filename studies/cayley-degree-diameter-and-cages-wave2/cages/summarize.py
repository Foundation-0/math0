"""Reduce the scalar route table and add exact expansion parameters."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import sys

def ints():
    return list(map(int,sys.stdin.readline().split()))

n,d,D,g=ints()
distances=ints()
load=[ints() for _ in range(n)]
total=sum(i*x for i,x in enumerate(distances))
if sum(map(sum,load))!=total:
    raise ValueError('routing conservation')
mean=Fraction(total,n*(n-1))
sturm=[669760281,669760282,100000000]
r=Fraction(sturm[1],sturm[2])
expansion=(d-r)/2
cut=expansion*(n//2)
bound=-(-cut.numerator//cut.denominator)
out=Path(sys.argv[1])/'quality_20_7.json'
data=dict(n=n,d=d,D=D,g=g,layers=distances,mean=str(mean),routing='least adjacent vertex closer to destination',
          ports=list(map(sum,zip(*load))),arc_min=min(map(min,load)),arc_max=max(map(max,load)),
          loads_sha256=sha256(json.dumps(load,separators=(',',':')).encode()).hexdigest(),
          spectral=dict(certificate=[320000,0,-2374400,0,2442576,0,-239184,0,9130,0,-156,0,1],root=sturm,lambda2_upper=str(r),
                        expansion_lower=str(expansion),bisection_lower=bound,
                        negated_min_polynomial=[40,-38,-2,1],
                        negated_min_root=[675108949,675108950,100000000]))
out.write_text(json.dumps(data,separators=(',',':'))+'\n')
