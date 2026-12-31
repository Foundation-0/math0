"""Independent numerical data checks for the paper's comparison columns."""
from math import comb
from pathlib import Path
import runpy

V = runpy.run_path(str(Path(__file__).resolve().with_name("verify_quantum_codes.py")))
need = V["need"]


def cws(adj, labels, K, d):
    n = len(adj)
    words = set(labels)
    need(len(words) == K and max(words) < (1 << n) and min(words) >= 0, "size")
    errors = []
    for i, v in enumerate(adj):
        need(0 < v < 1 << n and not v & (1 << i), "diagonal")
        need(all((v >> j) & 1 == (w >> i) & 1 for j, w in enumerate(adj)), "graph")
        errors.append((1 << i, v, v ^ (1 << i)))
    shifts = [e for row in errors for e in row]
    if d == 3:
        shifts.extend(a ^ b for i in range(n) for j in range(i)
                      for a in errors[i] for b in errors[j])
    need(all((w ^ e) not in words for w in words for e in shifts), "CWS collision")
    print("CWS PASS", n, K, d, "nonidentity Pauli errors", len(shifts))
    return K


def small():
    # Cross et al. (24), then Yu, Chen and Oh, Fig. 1(d) in row order.
    cws([(1 << ((i+1) % 5)) | (1 << ((i-1) % 5)) for i in range(5)],
        [0, 26, 13, 22, 11, 21], 6, 2)
    adj = [0]*10
    for a, b in ("01 02 13 25 34 46 57 67 80 82 84 86 89 91 93 95 97".split()):
        adj[int(a)] |= 1 << int(b)
        adj[int(b)] |= 1 << int(a)
    rows = ["", "824", "917", "824917", "0247", "816", "902", "8926",
            "0235", "82356", "936", "890245", "01257", "812367", "9135",
            "8923457", "03457", "813456", "9013456", "89034567", "014567",
            "8013467", "901367", "890124567"]
    cws(adj, [sum(1 << int(i) for i in word) for word in rows], 24, 3)
    # Rigby, Olivier, Jarvis v2 ancillary symCodes.txt. Each set bit is a label.
    # Graph H@O__^M
    mask = int(
        '4112088404802012084021028221144882211008084041240480421441122880'
        '1448822101204804021040842884011228844110021024820120284214488001'
        , 16)
    cws([256, 272, 40, 68, 386, 388, 392, 112, 115], [i for i in range(512) if mask >> i & 1], 100 , 2)
    # Graph J???_OCG~w?
    mask = int(
        '1902008600906608421100401404890042880149040410818002081609006600'
        '0699400810400180910608024810224108060092418022480600410100409800'
        '6409006900609904812214820080621418228412801062086400016010690080'
        '0926900680002618204140210428118020484128142188009026009600902601'
        '8024281069020060248841290060108824114020106089001924208060920068'
        '6000016104249801082020942182442091202804281244206099006814240188'
        '0240410014090082180482148212040281041284028204100249400904009906'
        '900006900292400046080148104188084601004100481186090096008202401'
        , 16)
    cws([1024, 1024, 1536, 1088, 1152, 1280, 520, 528, 544, 452, 63], [i for i in range(2048) if mask >> i & 1], 416 , 2)


def family(n):
    m = n//2
    N = 2*m
    allowed = {i for i in range(N+1) if (i < m and i % 2 == 0) or (i > m and i % 2)}
    need(all(i+1 not in allowed and N-i not in allowed for i in allowed), "leaf conflicts")
    total = sum(comb(N, i) for i in allowed)
    need(2*total == 2**N-comb(N, m), "count")
    if m % 2:
        return total
    adj = [0]*N
    for i in range(N):
        if i % 4:
            adj[i] |= 1 << (i-1)
        if i % 4 != 3:
            adj[i] |= 1 << (i+1)
    blue = sum(1 << i for i in range(N) if i % 4 in (1, 2))
    cross = [0, (1 << N)-1]+adj+[v ^ (1 << i) for i, v in enumerate(adj)]
    need(all((blue ^ v).bit_count() not in allowed for v in cross), "extra word")
    return total+1


def prior(n):
    # Xiang, Theorem 2. Scale x=K/T and clear denominators.
    m = n//2
    T = 4**(m-1)
    a = 12*m**3-8*m*m
    b = -(18*m**4+33*m**3-30*m*m)*T
    c = (36*m**4+12*m**3-3*m*m-18*m+2)*T**2
    d = -(36*m**3-30*m*m)*T**3

    def poly(k):
        return ((a*k+b)*k+c)*k+d

    lo, hi = T, 2*T
    need(poly(lo) >= 0 > poly(hi) and a > 0 and 6*a*hi+2*b < 0, "cubic shape")
    while hi-lo > 1:
        mid = (lo+hi)//2
        if poly(mid) >= 0:
            lo = mid
        else:
            hi = mid
    need(3*a*hi**2+2*b*hi+c < 0, "cubic derivative")
    return lo


def boundary():
    # Test the same search policy one rank lower. A nonpositive dual
    # margin is inconclusive, even for the same relaxation.
    generator = runpy.run_path(str(Path(__file__).resolve().with_name("generate_quantum_codes.py")))
    for method, n, first, d, q in V["TARGETS"].values():
        if method not in ("moment", "shell"):
            continue
        k = first-1
        weights = generator["weights"]((method, n, k, d, q))
        b, psi, h, g, blocks = V["shell"](n, k, d, q, weights)
        if method == "shell":
            gap = -b
        elif 8*((n-2)*h-(n-1)) <= b:
            print("INCONCLUSIVE", n, k, "pair lower bound nonpositive")
            continue
        else:
            gap = V["moment"](n, b, psi, h, g, weights, blocks)
        need(gap <= 0, "check for an additional improvement")
        print("INCONCLUSIVE", n, k, "floor(margin * 1000000)", (gap*10**6)//1)


if __name__ == "__main__":
    small()
    print("n lower prior-general new-general reduction")
    for name, target in V["TARGETS"].items():
        if target[0] not in ("shell", "moment"):
            continue
        V["verify"](name, V["read"](name))
        n, upper = target[1], target[2]-1
        old = prior(n)
        lower = {9: 100, 11: 416}.get(n, family(n))
        need(lower <= upper < old, "ordering")
        print(n, lower, old, upper, old-upper)
    for q in (2, 3, 4):
        reject = [n for n in range(2, 2*q*(q+1))
                  if n <= 2*q**2-2 or n % 2
                  if min(V["swap_value"](n, q, j) for j in range(n+1)) < 0]
        print("Scott-admissible shadow exclusions q", q, reject)
    boundary()
