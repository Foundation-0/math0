#!/usr/bin/env python3
"""Additional numerical cor63 candidates. The marked Delta evaluations here are not Lean proofs."""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial, comb
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parent
p1 = runpy.run_path(str(ROOT/'verify_farkas_simple_or_double.py'))
check,solve,dot = (p1[name] for name in ('check','solve','dot'))


def load_basis():
    raw = (ROOT/'sources/gram.txt').read_bytes()
    check(sha256(raw).hexdigest() ==
          '34db0fced547fee2ef2599d35e15d62a90be56876dcd264883e321280c77f867', 'basis and table')
    text = raw.decode()
    block = '\n'.join(text.split('def G15_ref_tbl')[1].splitlines()[1:25])+'\n'
    check(sha256(block.encode()).hexdigest() ==
          '3a57d26a2f95d0f603477f5cd25d979e0438e70e0ebd8fb9dd3645adbfa62530','table')
    rest = text.split('def markedSpecs9 :')[1].split('def basis15 :')[0]
    basis = [(j,0) for j in range(1,7)] + [(int(j),int(c)) for j,c in re.findall(r'\((\d+), (\d+)\)',rest)]
    check(len(basis)==len(set(basis))==24, "basis")
    factors = [1 if c else 2**j for j,c in basis]
    D = [[Q(int(a),int(b))*factors[i]*factors[j]
          for j,(a,b) in enumerate(re.findall(r'\((-?\d+) : Rat\) / (\d+)',r))]
         for i,r in enumerate(block.splitlines())]
    for i,(j,c) in enumerate(basis):
        for l,(k,e) in enumerate(basis):
            if c==e==0:
                check(D[i][l] == p1['d_std'](j,k), "standard scale")
    return basis,D


def integral(i,j):
    # integral_0^(1/2) x^i (1/2-x)^j, by beta and binomial expansion
    v = Q(factorial(i)*factorial(j),2**(i+j+1)*factorial(i+j+1))
    check(v == sum(Q((-1)**k * comb(j,k),2**(i+j+1)*(i+k+1)) for k in range(j+1)), "beta")
    return v


def marked(j,c):
    if not c:
        return p1['mixed'](j)
    n = c+j+1
    u = integral(c,j)
    v = integral(c+1,j)
    w = u/(2*(n+1))
    a = -u+v/2-w
    def H(r,s):
        return integral(r,s)-integral(r+1,s)
    b = (a/2+u/6+H(c,j)/2+H(c,j+1)/(j+1)
         +u*2**n*H(0,n)+(w-v/2)*2**(n+1)*H(0,n+1))
    return a,b


def optimize(basis,gram,indices):
    vals = [marked(*basis[i]) for i in indices]
    a = [x for x,_ in vals]
    b = [-x-y for x,y in vals]
    D = [[gram[i][j] for j in indices] for i in indices]
    x,_ = solve(D,a)
    y,_ = solve(D,b)
    c0,c1,c2 = dot(a,x), 2*dot(a,y)+Q(5,3), dot(b,y)-Q(3,4)
    check(c0 == Q(19,27) and c1 == Q(991,3240) and c2 < 0, "quadratic")
    t = -c1/(2*c2)
    k = c0+t*(c1+c2*t)
    delta = [v+t*w for v,w in zip(a,b)]
    coeff,_ = solve(D,delta)
    check(k == dot(delta,coeff)+Q(5,3)*t-Q(3,4)*t*t and k<1, "value")
    return k,t,coeff


if __name__ == '__main__':
    specs, G = load_basis()
    std = [0,1,3]
    k0 = p1['BETTER']
    check(optimize(specs,G,std)[0] == k0, "three suffice")
    check(optimize(specs,G,std+[19])[0] == k0, "degree ten")
    print("EXPLORATORY marked extensions, analytic moments not replayed in Lean")
    results = []
    for i,(j,c) in enumerate(specs):
        if c:
            score,t,_ = optimize(specs,G,std+[i])
            a,b = marked(j,c)
            results.append((score,t,i))
            print(f"mk1 {j} {c} Delta(1)={a} Delta(J)={b} t={t} score={score}")
    top,T,index = max(results)
    k,t,weights = optimize(specs,G,list(range(24)))
    check(k0 < top < k, "strict marked increments")
    check((specs[index],top,T) == ((1,3), Q(4061265542324,4157771773255),
                                  Q(1484876171184,831554354651)), "best single mark")
    check(marked(1,3) == (Q(-11,7680), Q(31,114688)), "marked inputs")
    check(len(results) == 17, "number of marked rows")
    cross = [G[i][index] for i in std]
    proj,_ = solve([[G[i][j] for j in std] for i in std],cross)
    s = G[index][index] - dot(proj,cross)
    a,b = marked(*specs[index])
    check(dot(proj,[marked(*specs[i])[0] for i in std]) == a, "intercept")
    r = dot(proj,[marked(*specs[i])[1] for i in std]) - b
    check((s,r,r*r/s) == (Q(4459409,624269721600),-Q(41,7372800),
                            Q(247107,57080435200)), "marked residual")
    print(f"marked norm²={s} residual/t={r} gain/t²={r*r/s}")
    print(f"strongest single addition to [1,2,4] {specs[index]} score={top} t={T}")
    print(f"full basis t={t} score={k} percent truncated to 12 places = {(k*10**14)//1 // 10**12}.{(k*10**14)//1 % 10**12:012d}")
    print("full weights in source order",*weights)
