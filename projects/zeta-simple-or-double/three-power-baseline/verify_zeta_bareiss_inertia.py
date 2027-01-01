#!/usr/bin/env python3
"""Independent finite zero-side Weil models over Q. No prime-side or RH inference."""
from fractions import Fraction
from itertools import product
from math import lcm


def require(value, why):
    if not value:
        raise ArithmeticError(why)


def quotient(x, y):
    require(y != 0, "zero divisor")
    q, r = divmod(x, y)
    require(r == 0, "inexact Bareiss division")
    return q


def bareiss(matrix):
    """Return positive, negative, null indices, and count of additive basis changes."""
    n = len(matrix)
    require(all(len(row) == n for row in matrix), "shape")
    require(all(type(v) in (int, Fraction) for row in matrix for v in row), "inexact input")
    require(all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i)), "symmetry")
    scale = lcm(*(v.denominator for row in matrix for v in row))
    a = [[v.numerator*quotient(scale,v.denominator) for v in row] for row in matrix]
    previous, pos, neg, changes = 1, 0, 0, 0
    while a:
        d = len(a)
        pivot = next((i for i in range(d) if a[i][i]), None)
        if pivot is None:
            edge = next(((i,j) for i in range(d) for j in range(i) if a[i][j]), None)
            if edge is None:
                break
            # A nonzero isotropic block needs a congruence, never a row-only pivot.
            pivot, j = edge
            a[pivot] = [x+y for x,y in zip(a[pivot],a[j])]
            for row in a:
                row[pivot] += row[j]
            changes += 1
        a[pivot], a[0] = a[0], a[pivot]
        for row in a:
            row[pivot], row[0] = row[0], row[pivot]
        value = a[0][0]
        require(value != 0, "bad pivot")
        # Trailing matrix is previous times the true Schur complement.
        if value*previous > 0:
            pos += 1
        else:
            neg += 1
        a = [[quotient(value*a[i][j]-a[i][0]*a[0][j], previous)
              for j in range(1,d)] for i in range(1,d)]
        previous = value
    require(pos+neg+len(a) == n, "index sum")
    return (pos,neg,len(a)), changes


def trace(a):
    return sum((r[i] for i,r in enumerate(a)), Fraction(0))


def polynomial_check(a):
    """Second oracle: Newton identities + Descartes on a real-rooted characteristic polynomial."""
    n = len(a)
    powers = [None]
    coeff = [Fraction(1)]
    b = a
    for k in range(1,n+1):
        powers.append(trace(b))
        coeff.append(-sum(coeff[k-j]*powers[j] for j in range(1,k+1))/k)
        if k != n:
            b = [[sum(x*y for x,y in zip(row,col)) for col in zip(*a)] for row in b]
    nz = [i for i,c in enumerate(coeff) if c]
    def variations(s):
        signs = [coeff[i]*s**i > 0 for i in nz]
        return sum(x != y for x,y in zip(signs,signs[1:]))
    return variations(1), variations(-1), n-nz[-1]


def inertia(a):
    indices, _ = bareiss(a)
    require(indices == polynomial_check(a), "characteristic polynomial disagrees")
    return indices


def combine(p,q):
    return [[v+w for v,w in zip(row,col)] for row,col in zip(p,q)]


def check_rank_trace(p,q):
    ppos,pneg,_ = inertia(p)
    b = inertia(q)[0]
    require(pneg == 0, "P is not PSD")
    hs = sum(v*v for row in combine(p,q) for v in row)
    rhs = 2*trace(p) + 4*trace(q) - 4*b - hs
    require(ppos >= rhs, "Alpöge-Furman (3.1)")
    return ppos, b, rhs


def evaluation(d, slope, radius):
    """v_j=(z^j+z^-j)/2 at z=r*exp(i phi), slope=tan(phi/2)."""
    require(1 <= radius and radius**2 < 2 and slope > 0, "outside toy strip")
    c = (1-slope*slope)/(1+slope*slope)
    s = 2*slope/(1+slope*slope)
    require(c*c+s*s == 1, "phase")
    x,y = Fraction(1),Fraction(0)
    a,b = [],[]
    for j in range(d):
        a.append(x*(radius**j + radius**(-j))/2)
        b.append(y*(radius**j - radius**(-j))/2)
        x,y = c*x-s*y, s*x+c*y
    return a,b


def model(d, sites, check_full=True):
    """sites are (positive phase slope, radius >= 1, multiplicity per location)."""
    p,q = ([[Fraction(0)]*d for _ in range(d)] for _ in range(2))
    on, pairs, weight = 0,0,0
    for slope, radius, m in sites:
        require(type(m) is int and m >= 1, "multiplicity")
        radius = Fraction(radius)
        a,b = evaluation(d,Fraction(slope),radius)
        if radius == 1:
            on += 1
            weight += m
            require(not any(b), "on-line imaginary component")
            block, mult = p,m
        else:
            pairs += 1
            block, mult = q,2*m
        for i in range(d):
            for j in range(d):
                block[i][j] += Fraction(mult,d)*(a[i]*a[j]-b[i]*b[j])
    rank, index, rhs = check_rank_trace(p,q)
    require(rank <= on and trace(p) <= weight, "on-line bounds")
    require(index <= pairs and inertia(q)[1] <= pairs, "off-line bounds")
    signs = inertia(combine(p,q))
    require(signs[1] <= pairs and signs[0] <= on+pairs, "pullback bound")
    if check_full:
        require(len({x[0] for x in sites}) == len(sites) and d >= on+2*pairs, "sampling rank")
        require(signs == (on+pairs,pairs,d-on-2*pairs), "full model counts")
        require(rank == on and index == pairs, "block counts")
    return signs, rhs


def controls():
    iso = [[0,1],[1,0]]
    require(bareiss(iso) == ((1,1,0),1), "isotropic swap")
    require(inertia([[2,2,2],[2,2,3],[2,3,2]]) == (2,1,0), "late isotropic pivot")
    require(inertia([[0,0,0],[0,-2,4],[0,4,-8]]) == (0,1,2), "singular pivot")
    p,q = [[1,0],[0,0]], [[0,0],[0,2]]
    require(check_rank_trace(p,q) == (1,1,1), "sharpness")
    require(check_rank_trace([[0,0],[0,0]],q)[2] == 0, "sharpness with no on-line sites")
    for bad in ([[1,2],[0,1]], [[1],[0]], [[None]]):
        try:
            bareiss(bad)
        except ArithmeticError:
            continue
        raise ArithmeticError("malformed matrix accepted")
    try:
        quotient(5,2)
    except ArithmeticError:
        pass
    else:
        raise ArithmeticError("division corruption")
    for a,b,c,d,e,f in product((-1,0,1),repeat=6):
        inertia([[a,b,c],[b,d,e],[c,e,f]])
    print("controls PASS 729 symmetric ternary matrices, exact divisions, isotropic and singular pivots")


if __name__ == "__main__":
    controls()
    for n,spec in [(5,[(1,1,1),(2,1,2),(3,1,1),(4,1,1)]),
                   (5,[(1,1,1),(2,1,2),(3,Fraction(6,5),1)]),
                   (5,[(1,1,1),(2,Fraction(6,5),2),(3,Fraction(7,6),3)]),
                   (4,[(1,Fraction(6,5),1),(2,Fraction(7,6),1)])]:
        print(f"d={n} {model(n,spec)}  (inertia, rank lower bound)")
    for mask in range(16):
        pts = [(Fraction(i+1,5), Fraction(9,8) if mask & (1<<i) else 1, i+1) for i in range(4)]
        model(4+mask.bit_count(),pts)
    for k in (1,8,24,80):
        r = 1+Fraction(1,10**k)
        large,_ = model(4,[(1,1,1),(2,r,1)])
        small,_ = model(1,[(1,1,1),(2,r,1)],False)
        require(large == (2,1,1) and small == (1,0,0), "visibility")
        print(f"r=1+10^-{k} d=4 {large} d=1 {small}")
    zero,_ = model(4,[(1,1,1),(2,1,2)])
    require(zero == (2,0,2), "coalescence")
    require(zero == model(4,[(1,1,1),(2,1,1)])[0], "multiplicity control")
    print("r=1 coalesced",zero,"PASS rank/trace, all 16 masks, exact separation only at full rank")
