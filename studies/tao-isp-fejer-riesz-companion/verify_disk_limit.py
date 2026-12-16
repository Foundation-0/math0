"""Exact disk mass brackets and quartic witnesses."""
import ast
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def emit(name, data):
    source = Path(__file__)
    code = source.read_bytes()
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(code))), "explicit checks")
    data["source_sha256"] = sha256(code).hexdigest()
    raw = (json.dumps(data, sort_keys=True, indent=2, default=str) + "\n").encode()
    source.with_name(name).write_bytes(raw)
    print(name, sha256(raw).hexdigest())


def bracket(M, t):
    # Apply the integer multiple q^M C of the off-diagonal matrix, r=p/q.
    p, q = t.denominator, t.numerator
    row = [0]+[p**i*q**(M-i) for i in range(1, M+1)]
    def apply(x):
        return [sum(row[abs(i-j)]*v for j, v in enumerate(x)) for i in range(M+1)]
    x = [1]*(M+1)
    scale = 10**36
    for step in range(201):
        y = apply(x)
        ratios = [Q(2*b, a*q**M) for a, b in zip(x, y)]
        lo, hi = int(min(ratios)*scale), -int((-max(ratios)*scale)//1)
        if hi-lo <= 2:
            check(all(a > 0 and lo*a*q**M <= 2*b*scale <= hi*a*q**M
                      for a, b in zip(x, y)), "integer inclusion")
            return Q(lo, scale), Q(hi, scale), x
        x = [1+(a << 256)//max(y) for a in y]
    raise ArithmeticError("bracket width")


def masses():
    out = []
    for eps in (Q(1, 3), Q(1, 2), Q(2, 3)):
        t = eps**2
        limit = 2/(1-t*t)
        prev = None
        rows = []
        for M in range(1, 21):
            lo, hi, x = bracket(M, t)
            a, b = lo*t**M, hi*t**M
            S = (1-t**(2*M+2))/(1-t*t)
            low = 2*(S+(M+1-2/(1-t))*t**M)
            high = 2*(S+(M+1-2/(1+t))*t**M)
            check(max(a, low, 2) <= min(b, high), "analytic bounds")
            if M == 1:
                check(a <= 2 <= b < limit, "first order")
            if M >= 2:
                check(a > limit, "above limit on grid")
            if M >= 3:
                if eps == Q(2, 3) and M == 3:
                    check(rows[-1]["normalized"][1] < a, "later peak")
                else:
                    check(prev > b, "decrease on grid")
            if M >= (6 if t == Q(4, 9) else 3):
                check(M+1-2/(1-t) > t*(M+2-2/(1+t))+t**(M+2), "successive bounds")
            prev = a
            rows.append(dict(M=M, W=[lo, hi], normalized=[a, b], vector=x))
        out.append(dict(epsilon=eps, limit=limit, rows=rows))
    lo, hi = out[1]["rows"][3]["W"]
    check(551 < lo <= hi < 552, "integer floor")
    return out


def schur_trial(x, y, a, b, extra, r=Q(4)):
    # extra = 0 means no singleton. Otherwise include one signed real node.
    def cheb(z):
        return (z, 2*z*z-1, 4*z**3-3*z, 8*z**4-8*z*z+1)
    sums = [-r**j-2*a*u-2*b*v-extra**j
            for j, (u, v) in enumerate(zip(cheb(x), cheb(y)), 1)]
    p = [Q(1)]
    for k in range(1, 5):
        p.append(-sum(p[k-i]*sums[i-1] for i in range(1, k+1))/k)
    poly = p[:]
    gaps = []
    while len(poly) > 1:
        l, c = poly[0], poly[-1]
        gaps.append(l-abs(c))
        if gaps[-1] <= 0:
            return None
        poly = [l*u-c*v for u, v in zip(poly, reversed(poly))][:-1]
    check(-1 < y < x < 1, "circle cosines")
    f = p[:]
    for z in [x]*a+[y]*b:
        f = [u-2*z*v+w for u, v, w in zip(f, [0]+f, [0, 0]+f)]
    f = [u-extra*v for u, v in zip(f, [0]+f)]
    check(f == [r**i for i in range(5)], "truncated product")
    n = 2*(2*a+2*b+int(extra != 0)+4)
    return dict(r=r, n=n, D=n+2, cosines=[x, y], counts=[a, b], extra=extra,
                quartic_descending=p, schur_gaps=gaps)


def nine():
    wins = [schur_trial(Q(623, 1000), -Q(943, 1250), 74, 63, 0, r)
            for r in (Q(4), Q(40001, 10000))]
    check(all(w and w["D"] == 558 for w in wins), "upper witnesses")
    probes = []
    for a, b, e, x, y in [(73, 63, 0, 622676, -753856),
                           (73, 63, -1, 623729, -750638),
                           (73, 63, 1, 618818, -753758)]:
        count = 0
        for i in range(-6, 7):
            for j in range(-6, 7):
                trial = schur_trial(Q(x+10*i, 10**6), Q(y+10*j, 10**6), a, b, e)
                check(trial is None, "revisit bracket")
                count += 1
        probes.append(dict(counts=[a, b], extra=e, center_millionths=[x, y],
                           step_millionths=10, half_steps=6, trials=count))
    return dict(probes=probes, witnesses=wins, D_closed_half=[554, 558])


def tao():
    return dict(masses=masses(), d9=nine())


if __name__ == "__main__":
    emit("DISK_LIMIT_CERT.json", tao())
