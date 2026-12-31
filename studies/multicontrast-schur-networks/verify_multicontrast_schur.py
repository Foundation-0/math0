from fractions import Fraction as Q

def need(ok, why):
    if not ok:
        raise ValueError(why)

def mat(n, f):
    return [[Q(f(i, j)) for j in range(n)] for i in range(n)]

def eye(n):
    return mat(n, lambda i, j: int(i == j))

def tr(A):
    return [list(v) for v in zip(*A)]

def add(A, c, B):
    return mat(len(A), lambda i, j: A[i][j] + c * B[i][j])

def solve(A, B):
    n = len(A)
    M = [a[:] + b[:] for a, b in zip(A, B)]
    for j in range(n):
        k = next((k for k in range(j, n) if M[k][j]), None)
        need(k is not None, "singular")
        M[j], M[k] = M[k], M[j]
        M[j] = [Q(z, M[j][j]) for z in M[j]]
        for k in range(n):
            if k != j and M[k][j]:
                M[k] = [z - M[k][j]*w for z, w in zip(M[k], M[j])]
    return [r[n:] for r in M]

def outer(w, u):
    return mat(len(u), lambda i, j: w*u[i]*u[j])

def bank(d, q, poles):
    need(sum(min(d, poles.count(p)) for p in set(poles)) >= d*q, "capacity")
    h = [p for p in sorted(set(poles))
         for _ in range(min(d, poles.count(p)))][:d*q]
    return [h[j::d] for j in range(d)]

def make(X, Y, poles):
    d, q = len(Y[0]), len(X)-2
    need(d > 0 and q >= 0 and len(Y) == len(X), "size")
    need(len(set(X)) == len(X), "contrast")
    need(all(p not in X for p in poles), "collision")
    need(all(len(A) == d and A == tr(A) for A in Y), "symmetry")
    a, b, *S = X
    slope = add(Y[1], -1, Y[0])
    chord = lambda x: add(Y[0], Q(x-a, b-a), slope)
    R = [add(mat(d, lambda i, j: 0), Q(1, (x-a)*(x-b)), add(A, -1, chord(x)))
         for x, A in zip(S, Y[2:])]
    cells = []
    for j, P in enumerate(bank(d, q, poles)):
        C = [[Q(1, x-p) for p in P] for x in S]
        F = solve(C, [sum(A, []) for A in R])
        M = [mat(d, lambda i, k: row[d*i+k]) for row in F]
        for h, A in enumerate(R):
            for i in range(d):
                for k in range(d):
                    need(sum(c*B[i][k] for c, B in zip(C[h], M)) == A[i][k], "Cauchy")
        base = 2*q+1
        for n in range(base**(d-j-1)):
            v = [0]*j + [1] + [(n//base**k) % base for k in range(d-j-1)]
            U = [[sum(x*y for x, y in zip(row, v)) for row in B] for B in M]
            H = [sum(x*y for x, y in zip(u, v)) for u in U]
            if all(h or not any(sum(B, [])) for h, B in zip(H, M)):
                break
        else:
            raise ValueError("pivot")
        for p, u, h in zip(P, U, H):
            w = Q(1, h) if h else Q(0)
            cells.append((p, w, u))
            R = [add(A, -Q(1, x-p), outer(w, u)) for x, A in zip(S, R)]
        need(all(not any(sum(x*y for x, y in zip(row, v)) for row in A)
                 for A in R), "elimination")
    need(not any(z for A in R for row in A for z in row), "remainder")
    def pencil(x):
        T = chord(x)
        L = mat(d+len(cells), lambda i, j: 0)
        for k, (p, w, u) in enumerate(cells, d):
            T = add(T, x+p-a-b, outer(w, u))
            c = -w*(p-a)*(p-b) if w else Q(1)
            L[k][k] = c*(x-p)
            for i in range(d):
                L[i][k] = L[k][i] = c*u[i]
        for i in range(d):
            L[i][:d] = T[i]
        return L
    G = pencil(0)
    return G, add(pencil(1), -1, G)

def verify(X, Y, GH, hard=False):
    G, H = GH
    n, d = len(G), len(Y[0])
    need(n == d*(len(X)-1), "vertices")
    rows = []
    for x, A in zip(X, Y):
        T = add(G, x, H)
        need(T == tr(T), "reciprocity")
        L = mat(n+1, lambda i, j: 0)
        for i in range(n):
            for j in range(i+1, n+1):
                g = sum(T[i]) if j == n else -T[i][j]
                L[i][i] += g
                L[j][j] += g
                L[i][j] -= g
                L[j][i] -= g
        pins = list(range(d)) + [n]
        U = list(range(d, n))
        V = solve([[L[i][j] for j in U] for i in U],
                  [[-L[i][j] for j in pins] for i in U])
        for i in range(n+1):
            for k, j in enumerate(pins):
                z = L[i][j] + sum(L[i][t]*v[k] for t, v in zip(U, V))
                if i in U:
                    want = 0
                elif i == n:
                    want = sum(map(sum, A)) if j == n else -sum(A[j])
                else:
                    want = -sum(A[i]) if j == n else A[i][j]
                need(z == want, "current")
        if hard and x != X[-1]:
            rows.extend(tr(eye(d) + [v[:d] for v in V]))
    if hard:
        need(len(rows) == n, "lifts")
        solve(rows, eye(n))

def reject(reason, f):
    try:
        f()
    except ValueError as e:
        need(str(e) == reason, "wrong rejection")
        return
    raise ValueError("accepted " + reason)

cases = lifts = 0
for d in range(1, 5):
    for q in range(5):
        X = [Q(i+1, 3) for i in range(q+2)]
        K = mat(d, lambda i, j: (d+1)*int(i == j)-1)
        Y = [add(K, x, K) for x in X]
        Y[-1] = add(Y[-1], -Q(1, 6), eye(d))
        Z = [mat(d, lambda i, j: Q(((i+j+1)*(h+2)+i*j)**3 % 23-11, 2+i+j))
             for h in range(q+2)]
        mixed = [Q(-1-i+i//3, 5) for i in range(2*d*q+1)]
        for P in ([-i-1 for i in range(d*q)], [-i-1 for i in range(q)]*d, mixed):
            for targets, hard in ((Y, True), (Z, False), ([K]*len(X), False)):
                verify(X, targets, make(X, targets, P), hard)
                cases += 1
                lifts += int(hard)

X = [0, 1, 2, 3]
O = mat(2, lambda i, j: 0)
I = eye(2)
J = [[0, 1], [1, 0]]
Y = [O, O, J, I]
P = [-1, -2, -3, -4]
G, H = make(X, Y, P)
verify(X, Y, (G, H))
reject("contrast", lambda: make([0, 1, 2, 2], Y, P))
reject("collision", lambda: make(X, Y, [-1, -2, -3, 0]))
reject("capacity", lambda: make(X, Y, P[:-1]))
reject("capacity", lambda: make(X, Y, [-1, -1, -1, -2]))
reject("symmetry", lambda: make(X, Y[:3]+[[[1, 1], [0, 1]]], P))
reject("singular", lambda: solve([[1, 1], [1, 1]], I))
reject("current", lambda: verify(X, Y, (G, add(H, 1, eye(6)))))
reject("vertices", lambda: verify(X, Y, (G[:-1], H[:-1])))
T = [row[:] for row in G]
T[2][2] = Q(0)
reject("singular", lambda: verify(X, Y, (T, H)))
G[0][2] += 1
reject("reciprocity", lambda: verify(X, Y, (G, H)))
print("R4 PASS cases", cases+1, "full-rank lifts", lifts, "controls 10/10")
