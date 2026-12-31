#!/usr/bin/env python3
"""Certified rational log brackets and upper/intermediate convergent search."""
from fractions import Fraction as F
import json


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def log_bracket(z, terms=180):
    # log((1+z)/(1-z)) = 2 sum z^(2j+1)/(2j+1); bound the tail geometrically.
    s = sum((z ** (2*j+1) / (2*j+1) for j in range(terms)), F(0)) * 2
    return s, s + 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


l2, u2 = log_bracket(F(1, 3))
l3, u3 = log_bracket(F(1, 2))
lo, hi = l3/u2, u3/l2
p2, p1, q2, q1 = 0, 1, 1, 0
convergents, candidates = [], []
for n in range(31):
    a, b = lo.numerator//lo.denominator, hi.numerator//hi.denominator
    check(a == b, f'log interval too wide at n={n}')
    for m in range(1, a+1):
        p, q = m*p1+p2, m*q1+q2
        if q:
            low_e, high_e = (p*l2-q*u3)/q, (p*u2-q*l3)/q
            if low_e > 0:
                candidates.append((p, q, n, m, a, low_e, high_e))
            else:
                check(high_e < 0, f'uncertain sign at {n}, {m}')
    p, q = a*p1+p2, a*q1+q2
    convergents.append({'n': n, 'a': a, 'p': p, 'q': q, 'side': 'upper' if p*l2-q*u3 > 0 else 'lower'})
    p2, p1, q2, q1 = p1, p, q1, q
    lo, hi = 1/(hi-a), 1/(lo-a)

P,H=1193652440098,753110839881
rows=[(217976794617,137528045312),(1411629234715,890638885193),(2605281674813,1643749725074)]
check(all(q*H-h*P==1 for q,h in rows), 'determinants')
check(rows[1]==tuple(a+b for a,b in zip(rows[0],(P,H))) and rows[2]==tuple(a+b for a,b in zip(rows[1],(P,H))), 'mediant ladder')

def locate(pair):
    found = [(n,m,a, 'convergent' if m==a else 'intermediate') for p,q,n,m,a,_,_ in candidates if (p,q)==pair]
    check(bool(found), f'not found {pair}')
    return found

floors=[]
for bits in (71,72,73,75,80):
    threshold=F(1,3*2**bits)
    valid=[]
    for p,q,n,m,a,low_e,high_e in candidates:
        check(not (low_e <= threshold <= high_e), f'uncertain floor {bits}, {n},{m}')
        if high_e < threshold:
            valid.append((q,p,n,m,a))
    check(bool(valid), f'need more convergents for {bits}')
    q,p,n,m,a = min(valid)
    floors.append({'floor': f'2^{bits}', 'classical_necessary_pair_t_k': [p,q], 'n':n, 'm':m, 'a':a})

out={'method':'rational atanh series with rigorous geometric tail; n=0 is integer part; no float','convergents':convergents[1:31], 'lower_neighbor_P_H':[P,H], 'lower_neighbor_location':[v for v in convergents if (v['p'],v['q'])==(P,H)], 'rows':[{'t_k':list(row),'location':locate(row)} for row in rows], 'next_mediant_after_row2':{'t_k':[rows[2][0]+P,rows[2][1]+H], 'location':locate((rows[2][0]+P,rows[2][1]+H))},'classical_scalar_floors':floors,'note':'Necessary scalar inequality only; changing verified floor or candidate does not certify Grid or cycle existence.'}
print(json.dumps(out, indent=2, sort_keys=True))
