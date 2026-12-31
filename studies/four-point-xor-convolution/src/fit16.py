"""Reproduce the 16D dual by exact simplex and independent interval certification.
A provisional 1/512 grid identifies five cells for refinement. This solve
includes those refinements. No grid is used as a proof of continuous sign.
"""
from math import lcm
from fractions import Fraction as F
from duals import add, dot, gegen, packing, poly_eval, scale

def fit():
    n=14
    polynomials=gegen(16,n)[1:]
    points=[F(t,512) for t in range(-512,257)]
    for cell in [13,225,288,435,602]:
        points.extend(F((cell-512)*16+i,8192) for i in range(1,16))
    # Maximize the sum of nonnegative off-diagonal masses z_i subject to
    # sum_i -P_j(t_i) z_i <= 1. Append identity columns for the slacks.
    m=len(points)
    columns=[[-poly_eval(p,t) for p in polynomials] for t in points]
    columns.extend([[F(i==j) for i in range(n)] for j in range(n)])
    basis=list(range(m,m+n))
    inv=columns[m:]
    denom=lcm(*(x.denominator for col in columns for x in col))
    scaled=[[int(x*denom) for x in col] for col in columns]
    for iteration in range(500):
        y=[sum((row[i] for j,row in enumerate(inv) if basis[j]<m),F(0))
           for i in range(n)]
        # Evaluate reduced costs with common positive denominator.
        den=lcm(*(x.denominator for x in y))
        yy=[int(x*den) for x in y]
        score,enter=max(((denom*den if i<m else 0)-dot(yy,x),i)
                        for i,x in enumerate(scaled))
        if score<=0:
            assert min(y)>=0
            return iteration,y
        col=[dot(row,columns[enter]) for row in inv]
        _,_,leave=min((sum(row)/col[i],basis[i],i)
                      for i,row in enumerate(inv) if col[i]>0)
        pivot=scale(inv[leave],1/col[leave])
        inv=[add(row,scale(pivot,-col[i])) if i!=leave else pivot
             for i,row in enumerate(inv)]
        basis[leave]=enter
    raise RuntimeError("simplex iteration limit")

steps,coeff=fit()
witness=[F(199999,200000)]+[F(round(x*10**10),10**10) for x in coeff]
dual=packing(16)
assert witness==dual['P_coeff']
print("LP d=16 pivots",steps,"Bernstein intervals",dual['bernstein_leaves'],
      "certified bound",dual['M_upper'])
