from math import isqrt

def check(r, mode=0):
    R = isqrt(r)+2
    d = 32*R**2*r**2
    C = R*r*r*d
    D = R*C
    if mode == 1:
        C = D
    if mode == 2:
        d = C
    if mode == 3:
        d = 0
    if mode == 4:
        C = 2*r*r*d
    u = r-1
    if C < d*u*(u+1) or r*(C+d*u*u)**2 > D*D:
        return False
    if (D-1)**2 + 4*r*u**4 > D*D:
        return False
    L = [(C,d,0),(C,0,d),(C,-d,-d)]
    if 5 <= mode <= 7:
        L[mode-5] = (0,0,0)
    if 8 <= mode <= 10:
        L[mode-8] = (C,0,0)
    s = u*r//2
    v = s*(2*r-1)//3
    p = [r,s,v,s*s,v*(3*r*r-3*r-1)//5]
    H = [(-2,0,2),(0,-4,0),(2,0,0)]
    J = range(3)
    W = [[sum(H[i][k]*p[k+j] for k in J) for j in J] for i in J]
    z = [W[i][0]+sum(l[i] for l in L) for i in J]
    z[0] += 2*D+1
    def K(i,j):
        q = 2*(D+1)*H[i][j]+sum(W[i][k]*H[k][j] for k in J)
        return (2*r+1)*(q+sum(l[i]*l[j] for l in L))-z[i]*z[j]
    a,b,c,e,f,g = [K(i,j) for i in J for j in range(i,3)]
    return a>0 and a*e>b*b and (a*e-b*b)*g+2*b*c*f>a*f*f+e*c*c

for r in range(1369,50001):
    if not check(r):
        raise ArithmeticError(r)
for m in range(1,11):
    if check(1369,m):
        raise ArithmeticError(("accepted",m))
print("PASS 48632 ranks, 10 rejections")
