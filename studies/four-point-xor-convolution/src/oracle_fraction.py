"""Rational basis probes against a Walsh spectral reference. No XOR indexing."""
from fractions import Fraction as Q

def read_columns(filename):
    with open("certificates/" + filename + ".txt", encoding="ascii") as source:
        data = tuple(Q(z) for z in source.read().split())
    if len(data) != 32:
        raise ValueError(filename)
    return tuple(data[p::8] for p in range(8))

lhs, rhs, result = map(read_columns, ("U","V","W"))

def dot(x,y):
    return sum((a*b for a,b in zip(x,y,strict=True)), Q(0))

def walsh(v):
    a,b,c,d = v
    return a+b+c+d, a-b+c-d, a+b-c-d, a-b-c+d

def evaluate(x,y):
    products = [dot(x,l)*dot(y,r) for l,r in zip(lhs,rhs,strict=True)]
    return tuple(dot(row,products) for row in zip(*result,strict=True))

bad = mod2 = checked = 0
for a in range(4):
    x = [Q(u == a) for u in range(4)]
    for b in range(4):
        y = [Q(u == b) for u in range(4)]
        ref = walsh([u*v/4 for u,v in zip(walsh(x),walsh(y),strict=True)])
        for got,want in zip(evaluate(x,y),ref,strict=True):
            checked += 1
            bad += got != want
            if not (got.denominator == want.denominator == 1):
                raise ValueError("failed check: got.denominator == want.denominator == 1")
            mod2 += (got.numerator - want.numerator) % 2
print(f"fraction basis coefficients={checked} mismatches_Q={bad} mismatches_F2={mod2}")
if not ((checked,bad,mod2) == (64,0,0)):
    raise ValueError("failed check: (checked,bad,mod2) == (64,0,0)")
