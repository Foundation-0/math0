"""Second arithmetic check of (4) and (11), independent of the verifier.
Run on the sealed portfolio. This is a coefficient audit, not an input validator.
"""
import json
from fractions import Fraction as F
from pathlib import Path


def require(condition):
    if not condition:
        raise ValueError("unbalanced dual")


def check(path):
    data = json.loads(path.read_text(encoding="utf8"))
    a = {k: F(*v) for k, v in data["dual"].items()}
    n = data["theorem"]["n"]
    h = F(1 << (n-2), data["theorem"]["K"])
    N = n-1
    g = a["spin"]
    B, C = a["edge"], a["energy"]
    # Accumulate the upper estimate of the sum of the N-site shadows,
    # with a_0 fixed to one. Each unscaled t^2 or u^2 is charged once.
    row = [F(0)]*(n+1)
    row[0] = 3*N*n*(h-1)**2
    row[1] = N*(3*h-2)+(B+C)*(2*h-1)
    for j in range(1, n):
        eigen = (-1)**j*(3*N-4*j)
        row[j] += (n-j)*eigen
        price = a["price"+str(j)]
        f = eigen+N
        if j % 2:
            require(C > f and price*(C-f) == f*f)
            row[j] += (n-j)*price
        else:
            require(C >= f and B*price == f*f)
            row[j+1] += (j+1)*price
    # Clear the spin term. Eliminate a_n and a_2 by the two KL equations.
    for i in range(n+1):
        row[i] += g*(-1)**i
    slope = F(row[n]-row[2], n-2)
    origin = row[2]-2*slope
    b = row[0]+origin*(4*h-1)+slope*3*n*h
    row[1] -= slope*h
    psi = [origin+slope*i-row[i] for i in range(n+1)]
    require(min(psi[1:]) >= 0 and psi[2] == psi[n] == 0)
    gap = F(*data["gap"])
    if data["method"] == "shell":
        require(b == -gap < 0)
        print(n, "shadow rows balanced")
        return
    c, t = N-2, (N-1)*h-N
    rho, sigma = a["even"], a["odd"]
    for i in range(1, n+1):
        if i == 2:
            continue
        k = n-i if i % 2 else N-i
        k -= h*int(i == 1)
        require(psi[i] >= 8*k >= 0)
        require((sigma if i % 2 else rho)*psi[i] >= k*k)
    require(psi[4] == 8*(N-4) and g >= 4)
    A = F(t-F(b, 8), c)
    u, v, w = a["root"], a["cubic"], a["quartic"]
    p, r, l = a["p"], a["r"], a["lambda"]
    L0, mu = a["tangent"], a["budget"]
    require(p >= r > 0 and mu > l > 0 and A >= u*u > 0)
    # Evaluate the two tangent lines at two points to recover the slope.
    def lower(x):
        z = F((16*n-23)*(8*t-x), 16*n*c)
        z4 = F(6*(n-2)*x, n*psi[4])
        return 1-F(z+v*v, 2*v)-F(z4+w*w, 2*w)
    intercept = lower(0)
    slope = intercept-lower(1)
    require(slope >= 0 and c*lower(b) > t > 0)
    # Affine polynomials in independent formal coordinates, even for L^2
    # and sqrt(e). The final vector must vanish except for the constant.
    terms = {name: F(0) for name in "ILQXYxyeZ"}
    def add(k, **poly):
        require(k >= 0)
        for key, value in poly.items():
            terms[key] += k*value
    add(1, I=2*u*t, L=F(h, l*g)-2*c*u, X=p, Y=r, x=F(rho, p), y=F(sigma, r), e=l*g)
    add(r, L=4*h, I=-A, Q=-1, X=-1, Y=-1)
    add(p-r, L=2*h, I=-A, Q=-1, X=-1, Z=10*h)
    add(p, Q=1, L=-2*L0, I=L0*L0)
    add(-terms["L"], L=1, I=-intercept, x=slope)
    add(mu, I=b, x=-1, y=-1, e=-g)
    add(-terms["x"], x=1)
    add(-terms["y"], y=1)
    require(terms["e"] < 0)
    add(1, e=-terms["e"], Z=-terms["Z"], I=F(terms["Z"]**2, -4*terms["e"]))
    require(terms.pop("I") == -gap < 0 and not any(terms.values()))
    print(n, "shadow and moment rows balanced, floor(1000000 G)", (gap*10**6)//1)


if __name__ == "__main__":
    files = sorted(Path(__file__).resolve().with_name("certificates").glob("detect*.json"))
    require(len(files) == 9)
    for file in files:
        check(file)
