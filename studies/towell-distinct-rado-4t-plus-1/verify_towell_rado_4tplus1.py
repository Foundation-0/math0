def points(t):
    return [
        1,
        2,
        2*t+1,
        2*t+2,
        2*t+3,
        8*t+2,
        4*t*t+6*t+3,
        4*t*t+6*t+2,
        2*t,
        t-1,
        t,
        t+1,
        8*t+3,
        6*t+1,
        6*t+3,
        10*t+3,
        4*t*t+3*t+1,
        4*t*t+5*t+2,
        4*t*t+2*t+1,
        4*t*t+2*t+3,
        4*t*t+4*t+1,
        t+2,
        4*t*t+t,
    ]


C = """
asvk arbl ahvl bhta jtdk jgcl kufj kuwa krsa khqa kgdl
lmvb lsdk lsoj lumj lhok vsek vubl ieba ipfa iqwa irpj
cdba cmdb cmoa cpma crok dfoa dmeb dwoj duvl drel euta
nmpa nqfk nukv nrqb owdl oqbv ouga orev fslv frml msga
mqdv mhgb puhb wshj whlc whsl wgvc surk srvc shdc shoi
sgec qulc qusl qrdc uhad uhmi ugbd rhvd rhgl rgtv hged
""".split()


def edges(k, V):
    S = set(V)
    for w in V:
        for x in V:
            for y in V:
                z = x + y - k*w
                if x < y and z in S and len({x,y,z,w}) == 4:
                    yield x,y,z,w


def solve(V, E):
    # Returns an avoiding colouring, or None after exhaustive search.
    def rec(A):
        while True:
            b = len(A)
            for e in E:
                c = {A[i] for i in e if i in A}
                if len(c) != 1:
                    continue
                u = [i for i in e if i not in A]
                if not u:
                    return None
                if len(u) == 1:
                    A[u[0]] = 1-c.pop()
            if len(A) == b:
                break

        for i in V:
            if i not in A:
                for j in (0,1):
                    r = rec({**A, i:j})
                    if r:
                        return r
                return None
        return A

    # Global colour-complement symmetry.
    return rec({1:0})


def check(p):
    if not p:
        raise ValueError("check failed")


def run():
    V = list(range(1,24))
    E = [
        tuple(ord(c)-96 for c in e)
        for e in C
    ]

    # Labelled hypergraph is not two-colourable.
    check(len(E) == 66 and solve(V,E) is None)

    # 66 independently tested negative controls.
    for i in range(66):
        check(solve(V,E[:i]+E[i+1:]) is not None)

    # Newton coefficients at t=2.
    # Every expression below has degree at most three.
    def coeff(f):
        a,b,c,d = [f(t) for t in range(2,6)]
        return a,b-a,c-2*b+a,d-3*c+3*b-a

    def val(i,t):
        return points(t)[i-1]

    def positive(f):
        a,b,c,d = coeff(f)
        check(a > 0 and min(b,c,d) >= 0)

    # Positive Newton coefficients imply positivity
    # for every integer t >= 2.
    for i in V:
        positive(lambda t: val(i,t))
        positive(lambda t: 4*t*t+6*t+4-val(i,t))

    for x,y,z,w in E:
        check(not any(coeff(
            lambda t:
                val(x,t)+val(y,t)
                -val(z,t)-(4*t+1)*val(w,t)
        )))

        L = sorted([x,y,z,w],key=lambda i: val(i,2))
        for i,j in zip(L,L[1:]):
            positive(lambda t: val(j,t)-val(i,t))

    # Independent numerical evaluations.
    for t in [*range(2,1002),10**100]:
        P = points(t)
        m = 2*t+1
        k = 2*m-1
        n = m*m+m+1

        check(min(P) == 1 and max(P) == n)

        for e in E:
            x,y,z,w = (P[i-1] for i in e)
            check(len({x,y,z,w}) == 4)
            check(x+y == z+k*w)

        # Blue lower-bound obstruction.
        check(
            2*(n-1)-1
            < k*(m+1)+m+2
            == 2*n-1
        )

        # Red exceptional-element cases.
        for w in (1,2):
            for y in (k,2*k):
                if y == k*w:
                    continue
                lo = 1+y-k*w
                hi = m+y-k*w
                check(
                    hi < 1 or
                    m < lo <= hi < 2*k
                    and not lo <= k <= hi
                )

            check(3*k-k*w in (k,2*k))

        check(2*m-1 < k+1 and 2*k <= n-1)

        # Direct red-set enumeration for smaller parameters.
        if t < 32:
            check(not any(edges(
                k,[*range(1,m+1),k,2*k]
            )))

    # Independent full-interval SAT searches.
    for k,n in [
        (3,11),
        (5,14),
        (7,22),
        (9,31),
        (11,43),
        (13,57),
    ]:
        for b in [n-1,n]:
            V = list(range(1,b+1))
            E = list(edges(k,V))

            check((solve(V,E) is None) == (b == n))

            if k == 5 and b == 13 or k >= 9 and b == n-1:
                R = (
                    {1,2,3,5,9,10}
                    if k == 5
                    else {*range(1,(k+3)//2),k,2*k}
                )

                check(all(
                    0 < sum(i in R for i in e) < 4
                    for e in E
                ))

    print("PASS")


run()
