"""Fraction oracle. Work throughout with the normalized variables of the proofs."""
from csv import DictReader
from fractions import Fraction as F


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def records(path, fields):
    with open(path, encoding="ascii") as stream:
        rows = DictReader(stream, delimiter="\t")
        check(rows.fieldnames == fields.split(), "bad header")
        for row in rows:
            check(None not in row and None not in row.values(), "bad fields")
            yield row


def upper(n, distance_slack):
    q = F(distance_slack+1, n)
    b = q - (1 - 2*F(distance_slack, n) - F(3, n))/n
    return q, b


def old_bounds(a, t, Q, b, remaining):
    f = 1-t
    T = t/f
    check(9*T < 2 and 0 <= a <= F(1,4) and 0 <= remaining <= b, "old test domain")
    y, e = remaining/f, b/f
    direct = f/4 - a
    adjusted = ((1-a)/(1+a))**2/4 - t/4 - 2*y/(1+a)
    p = Q+t
    L = max(direct, adjusted)-p
    check(L > 0, "old radius")
    return T, y, e, p, L, p+3*e+2*y+(9*T/2-1)*L


def ceiling():
    specs = [(110,110,0,1,1,9),(113,1000,0,0,1,8),
             (217,1000,0,0,2,16),(500,10000,1,0,0,42)]
    for data, spec in zip(records("ceiling.tsv", "N M bias bonus Q b overrun cutoffs"),
                          specs, strict=True):
        n, m, bias, bonus, d, count = spec
        check([int(data[key]) for key in ("N","M","bias","bonus")] == list(spec[:4]), "order")
        Q, b = F(data["Q"]), F(data["b"])
        check((Q,b) == (upper(n,d) if d else (F(1,81),F(1,107))), "baseline parameters")
        H = b
        last = F(1)
        gaps = []
        for index, token in enumerate(data["cutoffs"].split()):
            t, a = F(index+bias,n), F(int(token),m)
            check(0 < a < last, "cutoff order")
            last = a
            T, y, e, p, L, loss = old_bounds(a,t,Q,b,H)
            gap = (1-3*T-3*T**2/4)*L**2-(6*e+y)*L-a*y-max(F(0),loss)**2
            check(gap > 0, "insufficient separation")
            gaps.append(gap)
            H -= (a+F(bonus,m))/n
        check(len(gaps) == count and H < 0 and -H == F(data["overrun"]), "old terminal")
        print("ceiling", n, count, int(min(gaps)*10**9))


def dual():
    sequence = (20,19,17,15,13,11,8,5,3,1) + (0,)*97
    n, k = len(sequence), 36
    Q, b = upper(n,3*k-n)
    check(sum(sequence) == b*n*n and F(k,n) == F(36,107), "budget")
    for value in sorted(set(sequence), reverse=True):
        kept = tuple(v for v in sequence if v <= value)
        f = F(len(kept), n)
        a = F(value, n)
        T,y,e,p,L,loss = old_bounds(a,1-f,Q,b,F(sum(kept),n*n))
        # Verify the original, unscaled constraints directly.
        q, u, eta, B, lam = p/f, a/f, y/f, e/f, L/f
        h = min(q+eta, max(-eta, 2*loss/f-eta))
        A = lam+h
        V = q*h-h**2+(q+u)*eta
        r = (A*((1+T)*lam-B)/2-(h+eta+lam*T)**2/8)/lam
        slack = (1+3*T)*A+3*B/2+V/(2*lam)-3*r
        check(A > 0 and r >= 0 and V >= 0 and slack > 0 and y < F(1,80), "dual")
        print("dual", n-len(kept), *(int(v*10**6) for v in (L,f*A,f*f*V,f*r,f*slack)))


def tails():
    for d, row in zip(range(1,7), records("tails.tsv","d N grid steps"), strict=True):
        n, M = int(row["N"]), int(row["grid"])
        target = 78*d + ((-d)%3 if d<5 else 0)
        check(d == int(row["d"]) and n == target and M == (800 if d==6 else n), "coverage")
        Q, b = upper(n,d)
        H = b
        last = F(1)
        entries = row["steps"].split()
        for i, pair in enumerate(entries):
            L, a = (F(int(v),100000) for v in pair.split(","))
            rho = F(i+(d==6),M)
            f = 1-rho
            check(H >= 0 and 0 < a <= last and f > 0, "iteration")
            S, y, e = rho/f, H/f, b/f
            c = 1-3*S-3*S**2/4
            check(15*S <= 2 and 0 < L <= f*(1-2*rho)**2/4, "radius cap")
            check((5-3*S)*(L-y/2) >= F(1,4)+8*y, "shift")
            check((2*c-3*S)*(L-y/2) >= 2*e+5*y, "slope")
            z = max(F(0),Q+rho+5*y-(1-9*S/2)*L)
            check(c*L**2+4*y**2 > (2*e+(5-3*S)*y)*L+z**2, "quadratic")
            u = f/4-L-Q-rho
            check(a <= max((alpha+beta)*u+beta*(y-f/2) for alpha,beta in
                           ((1,0),(F(7,3),F(1,3)),(4,1),(6,2))), "charge")
            last = a
            H -= a/M
        count = len(entries)
        check(count == (3,12,21,23,29,72)[d-1], "length")
        remaining = max(0,n-2*((n+d)//3)-1-count)
        floor = sum(max(0, (2 if i==0 else 3)-d) for i in range(remaining))
        gap = F(floor,n*n)-H
        check(gap > 0, "insufficient terminal mass")
        print("tail", d, count, int(gap*10**9))



def affine_test():
    for item, n in zip(records("affine.tsv","N M cutoffs"),[107,211,214,800],strict=True):
        discrete = n != 800
        m = int(item["M"])
        check(int(item["N"])==n and m==(n if discrete else 10000), "affine grid")
        Q,b = upper(n,3-n%3) if discrete else (F(4,315),F(106,11025))
        H = b
        last = F(1)
        margins = []
        for index,value in enumerate(item["cutoffs"].split()):
            a = F(int(value),m)
            check(0 <= a < last, "decreasing affine thresholds")
            last = a
            T,y,e,p,L,z = old_bounds(a,F(index+(not discrete),n),Q,b,H)
            gap = (1-3*T-3*T*T/4)*L*L - ((11*e/2+y)*L+a*y+max(F(0),z)**2)
            check(gap > 0, "affine exclusion")
            margins.append(gap)
            H -= (a+F(discrete,m))/n
        check(H < 0,"affine terminal")
        print("affine",n,len(margins),int(min(margins)*10**9),int(-H*10**9))


if __name__ == "__main__":
    ceiling()
    dual()
    tails()
    affine_test()
