"""Terwilliger algebra of the quaternary Hamming scheme H(n,4) (stabilizer of 0 in Aut): basis, sizes, block diagonalization (GST 2006)."""
from math import comb, factorial
from fractions import Fraction as Fr
import itertools

def Iset(n):
    return [(i,j,t,p) for i in range(n+1) for j in range(n+1) for t in range(min(i,j)+1) for p in range(t+1) if i+j <= t+n]

def gamma(n,i,j,t,p,q=4):
    return (q-1)**(i+j-t) * (q-2)**(t-p) * factorial(n)//(factorial(p)*factorial(t-p)*factorial(i-t)*factorial(j-t)*factorial(n-i-j+t))

def C(a,b):
    return comb(a,b) if 0 <= b <= a else 0

def beta(m,t,i,j,k):
    return sum((1 if (t-u)%2==0 else -1) * C(u,t) * C(m-2*k, m-k-u) * C(m-k-u, i-u) * C(m-k-u, j-u) for u in range(m+1))

def alpha_rat(n,i,j,t,p,a,k,q=4):
    """alpha without the (q-1)^{(i+j)/2} factor (removed by diagonal congruence): returns Fraction
       beta * (q-1)^{-t} * sum_g ..."""
    s = sum((1 if (a-g)%2==0 else -1) * C(a,g) * C(t-a,p-g) * (q-2)**(t-a-p+g) for g in range(p+1) if t-a-p+g >= 0)
    return Fr(beta(n-a, t-a, i-a, j-a, k-a) * s, (q-1)**t)

def blocks(n):
    return [(a,k) for k in range(n+1) for a in range(k+1) if k <= n+a-k]

def block_matrix_coeffs(n, q=4):
    """For each block (a,k): dict (r,c) -> list of ((i,j,t,p), coeff) with r=i-k, c=j-k.
    Block entry = sum coeff * x^{t,p}_{i,j}. (scaled by D^{-1} . D^{-1} with D=diag((q-1)^{i/2}))"""
    out = {}
    for (a,k) in blocks(n):
        sz = n+a-2*k+1
        ent = {}
        for i in range(k, n+a-k+1):
            for j in range(k, n+a-k+1):
                lst = []
                for t in range(a, min(i,j)+1):
                    if i+j > t+n: continue
                    for p in range(0, t+1):
                        c = alpha_rat(n,i,j,t,p,a,k,q)
                        if c != 0: lst.append(((i,j,t,p), c))
                ent[(i-k, j-k)] = lst
        out[(a,k)] = (sz, ent)
    return out
