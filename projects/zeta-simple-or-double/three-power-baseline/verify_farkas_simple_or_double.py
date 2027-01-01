#!/usr/bin/env python3
"""Exact LP, Fourier trials and the finite cor63 computation. No analytic premise is inferred."""
from fractions import Fraction as Q
from math import comb

RECORD = Q(130144, 133253)
TARGET = Q(2099, 2500)
BETTER = Q(1821503, 1864813)


def check(condition, msg):
    if not condition:
        raise ValueError(msg)


def verify_dual(offset, y, z, cap2, cap3, score):
    """Dual rows per occurrence. The last piece is decreasing on every integer m >= 3."""
    check(y >= 0 and z >= 0, "negative Farkas multiplier")
    for m in (1, 2, 3):
        slack = int(m <= 2) - offset + y*m + z*m*m
        check(slack >= 0, f"row {m}")
    # For m=3+r, slack(m)-slack(3) = (y+6z)r + z r^2.
    check(offset - y*cap2 - z*cap3 >= score, "objective")


def moments():
    cap = Q(1651, 1250)
    c2 = 3 - 2*RECORD
    c3 = 9 - 8*RECORD
    for low in (TARGET, RECORD, BETTER):
        a, b = 3*low.numerator, low.denominator-low.numerator
        n = a+3*b
        s2, s3 = Q(a+9*b, n), Q(a+27*b, n)
        check(Q(a, n) == low and s2 == 3-2*low and s3 == 9-8*low, "primal")
        for y, z in ((Q(1, 2), Q(0)), (Q(0), Q(1, 8)), (Q(1, 4), Q(1, 16))):
            verify_dual(1+y+z, y, z, s2, s3, low)
        print(f"low={low} singles={a} triples={b} S2/N={s2} S3/N={s3} dual gap=0")
    verify_dual(Q(3, 2), Q(1, 2), 0, cap, 0, TARGET)
    check(c2 == Q(139471, 133253) and c3 == Q(158125, 133253), "threshold")
    for off, y, z, k in [(Q(3, 2), Q(1, 2), 0, TARGET+Q(1, 10**9)),
                         (Q(1501, 1000), Q(1, 2), 0, TARGET), (1, -1, 0, 0)]:
        try:
            verify_dual(off, y, z, cap, 0, k)
        except ValueError:
            continue
        raise ValueError("accepted bad dual")
    print(f"record-target={RECORD-TARGET} cap reduction needed > {cap-c2}")


def dot(a, b):
    check(len(a) == len(b), "dimensions")
    return sum((x*y for x,y in zip(a,b)), Q(0))


def solve(matrix, rhs):
    """Exact Gauss-Jordan with positive Schur pivots and a residual check."""
    n = len(rhs)
    check(len(matrix) == n and all(len(row) == n for row in matrix), "shape")
    check(all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i)), "symmetry")
    aug = [[Q(x) for x in row]+[Q(b)] for row,b in zip(matrix,rhs)]
    det = Q(1)
    for i in range(n):
        pivot = aug[i][i]
        check(pivot > 0, "Gram not positive definite")
        det *= pivot
        aug[i] = [v/pivot for v in aug[i]]
        for j in range(n):
            if j != i:
                aug[j] = [x-aug[j][i]*z for x,z in zip(aug[j],aug[i])]
    sol = [row[-1] for row in aug]
    check([dot(row,sol) for row in matrix] == rhs, "solve residual")
    return sol, det


def fourier():
    # h = autocorrelation of p on [0,1], hence inverse Fourier = |FT(p)|².
    # For int p=1, h(0) + int |x| h(x) = int p² + int int |u-v| p(u)p(v).
    for d in (0, 2, 4, 6):
        I = range(d+1)
        b = [Q(1, i+1) for i in I]
        G = [[Q(1, i+j+1) + (Q(1,(i+1)*(i+2))+Q(1,(j+1)*(j+2)))/(i+j+3)
              for j in I] for i in I]
        x,_ = solve(G,b)
        c = 1/dot(b,x)
        p = [c*v for v in x]
        check(dot(p,b) == 1 and dot(p,[dot(row,p) for row in G]) == c, "Fourier norm")
        check(Q(1651,1250) < c <= Q(4,3), "unit-band trial")
        print(f"unit-band polynomial degree={d} c={c} low={(3-c)/2}")
    # h=(1+2b)hat_0-b(hat_{B-1}+hat_{1-B}), hat_s=max(0,1-|x-s|).
    # Its inverse is sinc² times 1+2b(1-cos(2π(B-1)x)) >= 0.
    # Beyond 1 the Fourier side is nonpositive, so no new pair-correlation data needed.
    for B in (2,3):
        b = Q(1,16)
        def h(u):
            tent = lambda x: max(0,1-abs(x))
            return (1+2*b)*tent(u)-b*(tent(u-B+1)+tent(u+B-1))
        nodes = [h(i) for i in range(B+1)]
        check(nodes[-1] == 0 and max(nodes[1:]) <= 0, "piecewise linear tail")
        check(sum(nodes[i]+nodes[i+1] for i in range(B)) == 1, "f(0)")
        c = nodes[0] + (nodes[0]+2*nodes[1])/3
        check(c > Q(4,3), "shift penalty")
        print(f"shifted hats support=[-{B},{B}] c={c} low={(3-c)/2}")
    check(Q(7,6) > 3-2*RECORD, "Fourier obstruction in report")

    # Conditional plateau experiment only. If F_T converges to 1 against
    # the two outer pieces of h, then c = 1 + ||p||² - <p, hat*p>.
    # p is constant on each of B adjacent unit cells. 6(I-hat) has
    # diagonal 2 and off-diagonal -1 in this orthonormal cell basis.
    for B in (2,3):
        G = [[Q(2 if i==j else -int(abs(i-j)==1),6) for j in range(B)] for i in range(B)]
        y,_ = solve(G,[Q(1)]*B)
        p = [v/sum(y) for v in y]
        nodes = [sum((p[i]*p[i+j] for i in range(B-j)),Q(0)) for j in range(B+1)]
        tail = sum(nodes[i]+nodes[i+1] for i in range(1,B))
        c = nodes[0]+(nodes[0]+2*nodes[1])/3+tail
        check(c == 1+1/sum(y) and c == (Q(13,12) if B==2 else Q(31,30)), "plateau")
        if B==3:
            check(tail==Q(21,50) and (3-c)/2 > BETTER, "tail budget")
        print(f"CONDITIONAL plateau B={B} p={[str(v) for v in p]} c={c} low={(3-c)/2}"
              f" tail={tail} allowed weighted mean excess vs record < {(3-2*RECORD-c)/tail}")


def integrate(p, end=Q(1)):
    return sum((v*end**(j+1)/(j+1) for j,v in enumerate(p)),Q(0))


def hat(p):
    return [a-b for a,b in zip(p+[Q(0)],[Q(0)]+p)]


def mixed(j):
    """Reintegrate the two pieces of DdC1, using the binomial theorem on [0,1/2]."""
    q = Q(1,2*(j+1))
    hi = [Q(1,2)+q, -1-q, Q(-1,2)]
    correction = [(-2)**i*(Q(comb(j,i),2)+q*comb(j+1,i)) for i in range(j+2)]
    return hi[0], integrate(hat(hi))-integrate(hat(correction),Q(1,2))


# First six standard detector rows of MarkedGram.G15_ref_tbl, chunk 9, lines 2897-2902.
# Cross-check the independently evaluated unmarked formula below against these entries.
ROWS = ("13/64 3/32 23/512 7/320 11/1024 19/3584",
        "3/32 3/64 3/128 3/256 3/512 3/1024",
        "23/512 3/128 743/61440 19/3072 541/172032 137/86016",
        "7/320 3/256 19/3072 577/179200 17/10240 1097/1290240",
        "11/1024 3/512 541/172032 17/10240 383/442368 11/24576",
        "19/3584 3/1024 137/86016 1097/1290240 11/24576 6179/26492928")


def a_std(i):
    return Q(i+2,2*(i+1))


def b_std(i):
    return Q(1,24) - Q(1,12*(i+1)) - Q(1,8*(i+1)*(i+3))


def d_std(i,j):
    # Unmarked Qf_eval: only (000,001,100,011,101,111) can survive.
    v = (Q(i*j,6*(i+j-1)) + Q(1,3)
         + (Q(i,j+1)+Q(j,i+1)+2)/(4*(i+j+1))
         + (Q(1,i+1)+Q(1,j+1))/(4*(i+j+2)))
    check(v == Q(1,12)+a_std(i)*a_std(j)+Q(i*j,6*(i+j-1)), "Gram simplification")
    return v


def saturation():
    for i in range(1,33):
        check(mixed(i) == (a_std(i),b_std(i)), "closed mixed moments")
        for t in (Q(0),Q(1)):
            w1,w2,w4 = Q(4,3)-Q(349,360)*t, Q(181,4320)*t-Q(4,9), t/32
            check(d_std(i,1)*w1+d_std(i,2)*w2+d_std(i,4)*w4 ==
                  (1-t)*a_std(i)-t*b_std(i), "normal equation")
    print("normal equations at t=0,1 for j=1..32 PASS (all j identity in Arithmetic.lean)")


def projections():
    """Project each new power on the old ones before testing its residual."""
    cases = [
        ((1,2),3, Q(1,120), Q(1,1920)),
        ((1,2),4, Q(6,175), Q(3,2800)),
        ((1,2,3),4, Q(1,1050), Q(1,33600)),
        ((1,2,4),3, Q(1,4320), Q(0)),
    ]
    for old,j,norm2,slope in cases:
        D = [[d_std(i,k) for k in old] for i in old]
        v = [d_std(i,j) for i in old]
        u,_ = solve(D,v)
        s = d_std(j,j) - dot(v,u)
        check(s == norm2 and s > 0, "Schur complement")
        check(a_std(j) == dot(u,[a_std(i) for i in old]), "residual at zero")
        r = dot(u,[b_std(i) for i in old]) - b_std(j)
        check(r == slope, "response slope")
        print(f"old={old} new={j} norm²={s} residual/t={r} weight/t={r/s} gain/t²={r*r/s}")


def detectors():
    pair_j = -integrate(hat([Q(0),Q(1)]))
    pair_jj = integrate(hat(hat([Q(0),Q(1)])))
    check((pair_j,pair_jj) == (Q(-1,6),Q(1,12)), "pairing")
    moments_j = [mixed(j) for j in range(1,7)]
    check([b for a,b in moments_j] == [Q(-1,64),Q(1,180),Q(1,64),Q(3,140),
                                       Q(29,1152),Q(1,36)], "integrals")
    gram = [[d_std(i,j) for j in range(1,7)] for i in range(1,7)]
    check(gram == [[Q(x)*2**(i+j+2) for j,x in enumerate(row.split())]
                   for i,row in enumerate(ROWS)], "packed table")
    scores = []
    for n in range(1,7):
        D = [r[:n] for r in gram[:n]]
        a = [v for v,_ in moments_j[:n]]
        b = [-v-w for v,w in moments_j[:n]]
        x,det = solve(D,a)
        y,_ = solve(D,b)
        # B(t) = Δᵀ D^{-1} Δ - σ. The three class identities and PSD
        # constraints are proved in Lean. Their only t restriction is t>=0.
        c0 = dot(a,x)
        c1 = 2*dot(a,y) + 2 + 2*pair_j
        c2 = dot(b,y) - 1 - 2*pair_j - pair_jj
        check(c2 < 0 and c1 > 0, "maximum outside interior")
        t = -c1/(2*c2)
        k = c0 + c1*t + c2*t*t
        delta = [v+t*w for v,w in zip(a,b)]
        sigma = (1-t)**2 - 1 - 2*t*(1-t)*pair_j+t*t*pair_jj
        check(dot(delta,solve(D,delta)[0])-sigma == k, "direct quadratic")
        check(c0-k == c2*t*t and c1 == -2*t*c2, "completed square")
        if n == 2:
            check((k,t) == (RECORD,Q(237840,133253)), "incumbent")
        if n == 4:
            check((k,t,det) == (BETTER,Q(3329760,1864813),Q(1,2688000)), "improvement")
            print("four-detector weights", *solve(D,delta)[0])
        scores.append(k)
        print(f"K={n} det={det} B=[{c0},{c1},{c2}] t={t} score={k} gap={k-RECORD}")
    check(scores[0]<scores[1]<scores[2]<scores[3]==scores[4]==scores[5], "nesting")
    check(BETTER-RECORD == Q(26516187,248491926689), "gap")


if __name__ == "__main__":
    moments()
    fourier()
    detectors()
    projections()
    saturation()
    print("PASS exact Farkas, Fourier trials, detector arithmetic")
