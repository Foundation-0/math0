#!/usr/bin/env python3
"""Exact rational congruence checks of the five k=6 examples in Budnitz."""
from fractions import Fraction as F
from itertools import combinations
import json


def inertia(a):
    a = [[F(x) for x in row] for row in a]
    pos = neg = zero = 0
    while a:
        n = len(a)
        pivot = next((i for i in range(n) if a[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in range(n) for j in range(i+1, n) if a[i][j]), None)
            if pair is None:
                zero += n
                break
            i, j = pair
            # Congruence e_i -> e_i + e_j creates a nonzero diagonal pivot.
            for t in range(n):
                a[i][t] += a[j][t]
            for t in range(n):
                a[t][i] += a[t][j]
            pivot = i
        a[0], a[pivot] = a[pivot], a[0]
        for row in a:
            row[0], row[pivot] = row[pivot], row[0]
        d = a[0][0]
        pos += d > 0
        neg += d < 0
        a = [[a[i][j] - a[i][0]*a[0][j]/d for j in range(1,n)] for i in range(1,n)]
    return (pos,zero,neg)


def example(omit, deleted):
    k=6
    pairs=[x for x in combinations(range(1,k+1),2) if x != omit]
    n=k+len(pairs)
    M=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j in combinations(range(k),2): M[i][j]=M[j][i]=F(1)
    for j, pair in enumerate(pairs):
        for i in pair: M[i-1][k+j]=M[k+j][i-1]=F(1)
    removed={frozenset(e) for e in deleted}
    for i,j in combinations(range(len(pairs)),2):
        if not set(pairs[i]) & set(pairs[j]) and frozenset((pairs[i],pairs[j])) not in removed:
            M[k+i][k+j]=M[k+j][k+i]=F(1)
    # (J-I)^-1 = J/(k-1)-I. Compute the actual Schur complement.
    S=[]
    for i in range(len(pairs)):
        row=[]
        for j in range(len(pairs)):
            correction=sum(M[k+i][a]*(F(1,k-1)-(a==b))*M[b][k+j] for a in range(k) for b in range(k))
            value=M[k+i][k+j]-correction
            expected=F(i==j)-F(frozenset((pairs[i],pairs[j])) in removed)+F(k-5,k-1)
            if value != expected: raise RuntimeError('Schur formula mismatch')
            row.append(value)
        S.append(row)
    actual=inertia(M); schur=inertia(S); block=inertia([row[:k] for row in M[:k]])
    if actual != tuple(x+y for x,y in zip(block,schur)): raise RuntimeError('Haynsworth mismatch')
    # A graph Laplacian has zero row sums and nonpositive off-diagonals.
    return {'pairs':len(pairs),'removed':len(deleted),'inertia':actual,'schur_inertia':schur,'point_inertia':block,'equality':2*actual[0]==actual[2]*(actual[2]+1),'schur_row_sum_first':str(sum(S[0])),'schur_positive_off_diagonal':any(S[i][j]>0 for i in range(len(S)) for j in range(len(S)) if i!=j)}

edge1=((1,2),(3,4)); edge2=((1,3),(2,4))
cases=[(None,[]),(None,[edge1]),(None,[edge1,edge2]),((5,6),[]),((5,6),[edge1])]
results=[example(*x) for x in cases]
expected=[(16,0,5),(16,0,5),(15,1,5),(15,0,5),(15,0,5)]
if [x['inertia'] for x in results] != expected: raise RuntimeError('paper examples disagree')
print(json.dumps({'examples':results,'haynsworth':'PASS','ordinary_laplacian_kron_unchanged':'FAIL: indefinite adjacency point block; Schur complement has positive off-diagonal and nonzero row sum'},sort_keys=True,indent=2))
