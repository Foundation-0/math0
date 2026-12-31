"""gross code [[144,12,12]]: A=x^3+y+y^2, B=y^3+x+x^2 over Z12xZ6; quotient base over Z2xZ2."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from holo import *
def two(l,m,A,B):
    ix=lambda p:(p[0]%l)*m+p[1]%m
    E=[]
    for i in range(l):
        for j in range(m):
            g=(i,j)
            for a in A: E.append(('X',ix(g),('L',ix((i+a[0],j+a[1]))))); E.append(('Z',ix(g),('R',ix((i-a[0],j-a[1])))))
            for b in B: E.append(('X',ix(g),('R',ix((i+b[0],j+b[1]))))); E.append(('Z',ix(g),('L',ix((i-b[0],j-b[1])))))
    return E
A=[(3,0),(0,1),(0,2)];B=[(0,3),(1,0),(2,0)]
for l,m in ((1,1),(2,1),(1,2),(2,2),(3,1),(3,2),(2,3),(3,3)):
    E=two(l,m,A,B); print((l,m),'parallel edges:',len(set(E))<len(E),'depth 6:',solve(E,6,list(paths(E).values()),getmodel=False)[0],flush=True)
