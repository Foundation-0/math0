"""Exact verification of CLAIMS_SPEC.md. Python 3.10 or later."""
import ast
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
PINS = {"claims.json": "0c0e8f73faf9fefef26a192a95b66296098aa65ab2aca0db2efaf9ae9c0bb5f5",
        "CLAIMS_SPEC.md": "4a0aebc6094e095fdb277d63c0c295ecd141194423203ad57ef4dc1ee3cb0234"}
PINS.update({
    "HR3519_ALL_RANKS_REPORT.md": "b9cb9bbbd97bc681df2c78b20c506a2bdc4b845ddfb78a90cfd20bfbc078ebec",
    "PRIOR_ART_HR3519.md": "d87297875961cb45b953d047297a769d600fb3b4726f956e9d35d0285d8d1437",
    "README.md": "e87c6a254fefe2a3c7799e778753d36ea4a8d2e066f8aa7aa624412e453df4fb",
    "mutate_hr3519.py": "6ef9b97518f10ba0c876520b4ec360d0b586b5d761727e9649972207a81867d5",
    "run_r4.py": "df1ed05f0e48b963a0630877d6033241c492b68c452728c55cf8d56547482c78",
    "R4.json": "86c77eba0891a932a6305cd6630cf998d2eda135ac16993d516dfe10b49bae41",
})
FILES = set(PINS) | {"verify_hr3519.py", "independent_recheck.py"}


def require(ok, description):
    if not ok:
        raise ValueError(description)


def integrity():
    tree = ast.parse(Path(__file__).read_bytes())
    for node in ast.walk(tree):
        require(not isinstance(node, (ast.Div, ast.Assert)), "operator")
        if isinstance(node, ast.Constant):
            require(type(node.value) in (int, str, bytes, bool, type(None)), "literal")
        if isinstance(node, ast.Name):
            require(node.id not in ("float", "complex", "eval", "exec"), "numeric policy")
    rows = []
    for name in sorted(FILES):
        digest = sha256(ROOT.joinpath(name).read_bytes()).hexdigest()
        require(PINS.get(name, digest) == digest, "pin " + name)
        rows.append(digest + "  " + name + "\n")
    require(ROOT.joinpath("SHA256SUMS").read_bytes() == "".join(rows).encode(), "manifest")


def invalid(value):
    raise ValueError("noninteger")


def parse(raw):
    obj = json.loads(raw, parse_float=invalid, parse_constant=invalid)
    require((json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode() == raw,
            "noncanonical data")
    def scan(v):
        if type(v) is list:
            for x in v:
                scan(x)
        else:
            require(type(v) is int, "integer data")
    require(type(obj) is dict and set(obj) == set(
        "first_rank universal_gap thresholds tail_b delete_through rank_rows lines edges examples sweeps orbits".split()),
        "schema")
    for a in obj.values():
        scan(a)
    require([obj[key] for key in ("first_rank", "universal_gap", "thresholds", "tail_b", "delete_through")]
            == [2, 3, [4, 8, 11, 13], 600, 11], "scope")
    require(obj["sweeps"] == [[3964, -5], [8532, 0]] and obj["orbits"] == [34, 156], "checks")
    return obj


def masks(n, k):
    return [sum(1 << j for j in a) for a in combinations(range(n), k)]


def triples():
    edges = masks(8, 3)
    links = [sum(1 << i for i, e in enumerate(edges) if e & (1 << v)) for v in range(5)]
    conflicts = [sum(1 << i for i, e in enumerate(edges) if not e & x) for x in edges]

    def feasible(yes, free):
        candidates = []
        for link in links:
            if (yes & link).bit_count() < 7:
                if ((yes | free) & link).bit_count() < 7:
                    return False
                candidates.append(free & link)
        if not candidates:
            return True
        choices = min(candidates, key=int.bit_count)
        bit = choices & -choices
        rest = free ^ bit
        return feasible(yes | bit, rest & ~conflicts[bit.bit_length()-1]) or feasible(yes, rest)
    require(not feasible(0, (1 << len(edges))-1), "rank 3 branch")
    for k, cap in ((3, 5), (4, 28)):
        for size in range(1, cap+1):
            missed = (size + max(0, size-k) + k-1) // k
            limit = 3 if k == 3 else (10 if missed < 6 else 15)
            require(size-missed <= limit, "pair cover")


def orbit_count(v):
    pairs = list(combinations(range(v), 2))
    total = 0
    for perm in permutations(range(v)):
        image = [pairs.index(tuple(sorted((perm[x], perm[y])))) for x, y in pairs]
        seen = set()
        cycles = 0
        for j in range(len(image)):
            if j not in seen:
                cycles += 1
                while j not in seen:
                    seen.add(j)
                    j = image[j]
        total += 1 << cycles
    return F(total, len(list(permutations(range(v)))))


def examples(obj):
    lines = obj["lines"]
    require(lines == [[0,1,2],[0,3,6],[0,4,5],[1,3,4],[1,5,6],[2,3,5],[2,4,6]], "lines")
    require(sorted(x for a in lines for x in combinations(a, 2)) == list(combinations(range(7), 2)),
            "Steiner property")
    design = [sum(1 << ((x+j) % 5 if x != 5 else 5) for x in base)
              for base in ((0,1,5), (0,1,3)) for j in range(5)]
    generators = {3: masks(5, 3), 4: design,
                  5: [sum(1 << x for x in a) for a in lines],
                  7: [a | 1 << v for a in design for v in (6,7,8)] + [448 | 1 << v for v in range(6)]}
    expected = [[3,7,10,6,5],[4,10,55,30,28],[5,12,231,125,120],[7,16,3767,2023,2002]]
    require(obj["examples"] == expected, "witness table")
    for k, n, size, order, bound in expected:
        gen = generators[k]
        require(all(a & b for a in gen for b in gen), "generator intersection")
        for ground in range(n, n+1+(k != 3)):
            family = [a for a in masks(ground, k) if any(x & a == x for x in gen)]
            require(len(family) == len(set(family)) and all(
                a.bit_count() == k and a < 1 << ground for a in family), "uniform")
            deg = sorted((sum(1 for a in family if a >> v & 1) for v in range(ground)), reverse=True)
            if ground == n:
                require(len(family) == size and order == deg[k+1] > bound == comb(n-2, k-2), "excess")
                if k == 5:
                    require(obj["edges"] == [[j for j in range(n) if a >> j & 1] for a in family], "edge list")
                    require(all(x & y for x, y in combinations(family, 2)), "Fano witness")
            else:
                require(deg[k+1] == {4:35,5:156,7:2764}[k], "lift")


def sweeps(expected):
    margins = []
    for k in range(4, 65):
        for n in range(2*k+2, 2*k+6):
            for r in range((k+4)//2, k+1):
                degree = sum(comb(2*r-2, i-1)*comb(n-2*r+1, k-i) for i in range(r, k+1))
                margins.append(degree-comb(n-2, k-2))
    require([len(margins), max(margins)] == expected[0], "majorities")
    margins = []
    for k in range(4, 13):
        for n in range(2*k+2, 2*k+6):
            for s in range(k+2, 2*k):
                for a in range(1, s):
                    b = s-a
                    for w in (2,3,5):
                        x = y = z = 0
                        for i in range(min(k, a)+1):
                            for j in range(min(k-i, b)+1):
                                if 2*(w*i+j) > w*a+b:
                                    count = comb(a,i)*comb(b,j)*comb(n-s,k-i-j)
                                    x += i*count
                                    y += j*count
                                    z += (k-i-j)*count
                        deg = [x//a]*a + [y//b]*b + [z//(n-s)]*(n-s)
                        margins.append(sorted(deg, reverse=True)[k+1]-comb(n-2,k-2))
    require([len(margins), max(margins)] == expected[1], "weighted")
    hits = []
    for s, base, start, stop, counts in (
            (7,(0,1,3),4,10,[7,28,21,7,1]),
            (13,(0,1,3,9),7,11,[13,117,468,1014,1170,702,286,78,13,1]),
            (11,(1,3,4,5,9),6,9,[11,66,165,165,55,11,1])):
        blocks = [sum(1 << ((v+i) % s) for v in base) for i in range(s)]
        require(all(x & y for x in blocks for y in blocks), "cyclic")
        hist = [0]*(s+1)
        for a in range(1 << s):
            if any(a & x == x for x in blocks):
                hist[a.bit_count()] += 1
        require(hist == [0]*len(base)+counts, "trace census")
        for k in range(start, stop+1):
            for n in range(2*k+2, 2*k+5):
                d = sum(i*hist[i]*comb(n-s,k-i) for i in range(min(k,s)+1)) // s
                e = sum((k-i)*hist[i]*comb(n-s,k-i) for i in range(min(k,s)+1)) // (n-s)
                if sorted([d]*s+[e]*(n-s), reverse=True)[k+1] > comb(n-2,k-2):
                    hits.append((k,n))
    require(hits == [(5,12)], "cyclic hits")


def constants():
    def bounds(z):
        r = F(z-1,z+1)
        a = sum(2*r**(2*i+1)*F(1,2*i+1) for i in range(52))
        err = 2*abs(r)**105*F(1,105)*(1-r*r)**(-1)
        return a-err, a+err
    def entropy(x):
        return -x*bounds(x)[0]-(1-x)*bounds(1-x)[0]
    def lower(x):
        return (1+x)*bounds(1+x)[0]-x*bounds(x)[1]
    require(bounds(F(2))[1] < F(7,10) and 2*entropy(F(1,5)) < F(501,500)
            and lower(F(59,100)) > F(26,25) and lower(F(3,5)) > F(21,20)
            and 2*entropy(F(1,9)) < F(3,4) and 2*entropy(F(27,152)) < F(24,25), "logs")


def diversity(k, L, row, choose):
    b = k+1
    weight = [0] + [choose[i]*choose[i-1] for i in range(1,b+1)]
    i = filled = cost = 0
    y = top = 1
    for j in range(b):
        while filled+weight[i] < y:
            filled += weight[i]
            cost += i*weight[i]
            i += 1
        s = cost+i*(y-filled)
        p = (j+1)*(j+2)*(j+3)
        if s*(p+b*(b-1)*(b-2)) < b*y*p:
            require(row == [k,j], "diversity stage " + str(k))
            return max(1+comb(b,3), min(y,L//10))
        y = top+1
        top = top*(b+j+1)//(j+1)
    raise ValueError("no stage")


def polygon(k, l, choose):
    n = 2*k+3
    parts = []
    for i in range(1,(l+1)//2):
        if l == k+2:
            a = choose[i+1]
            d = choose[i-2] if i >= 2 else 0
            mult = choose[i-1]
        else:
            a = comb(n-l,k-i)
            d = comb(n-l,k+i-l) if k+i>=l else 0
            mult = comb(l-1,i-1)
        x = mult*(a-d)
        y = mult*(i*a-(l-i)*d)
        require(x>0 and 0<2*y<=l*x, "slope")
        require(not parts or parts[-1][1]*x <= parts[-1][0]*y, "order")
        parts.append((x,y))
    return parts


def fine(k, L, G, A, H, Q, P, R):
    t = k+2
    c = comb(k+1,2)-1
    U = L-t
    cuts = {F(0), Q}
    def lines(parts, l):
        x = y = 0
        entries = []
        for dx,dy in parts+[(2,l)]:
            slope = F(dy,dx)
            entries.append((x,slope,y-x*slope))
            if x < Q:
                cuts.add(F(x))
            x += dx
            y += dy
        return entries
    left, right = lines(P,t), lines(R,t+1)
    def value(lineset,q):
        return max(m*q+d for _,m,d in lineset)
    def score(q, C):
        return (L*G-A*L*q-H*q*q+c*k*q+(L-G-c)*C
                +max(0,value(right,q)-C)*(C+q-(k+1)*c))
    def exact(a,z,fn):
        start,end = fn(a),fn(z)
        require(min(start,end)>0, "small endpoints " + str(k))
        mid = fn((a+z)*F(1,2))
        quadratic = 2*(start+end-2*mid)
        linear = end-start-quadratic
        if quadratic>0 and -2*quadratic<linear<0:
            require(4*quadratic*start>linear*linear, "interior minimum")
    for x,m,d in left+[(0,0,U)]:
        for y,j,e in right:
            if m != j:
                q = F(e-d,m-j)
                if 0<q<Q:
                    cuts.add(q)
    seq = sorted(cuts)
    for a,z in zip(seq,seq[1:]):
        exact(a,z,lambda q:score(q,value(left,q)))
        exact(a,z,lambda q:score(q,U))
        exact(a,z,lambda q:score(q,min(U,max(value(left,q),value(right,q)))))


def finite(rows):
    require(len(rows) == 594, "finite coverage")
    for k in range(5,599):
        t,b,n = k+2,k+1,2*k+3
        L,M = comb(n-2,k-1),comb(n-1,k-1)
        A = F(b*t,6*k)
        H = k-F(k*k,n)-(A-F(k,n))*F(L,M)
        c = comb(b,2)-1 if k<=11 else 0
        choose = [1]
        for i in range(1,b+1):
            choose.append(choose[-1]*(b+1-i)//i)
        G = diversity(k,L,rows[k-5],choose)
        require(G>0 and L-G-c>0 and H>0 and L>=b*c, "parameter signs")
        P = polygon(k,t,choose)
        x = y = 0
        U = L-t
        for dx,dy in P+[(2*L,t*L)]:
            if y+dy >= U:
                Q = F(x*dy+(U-y)*dx,dy)
                require(t*(L-Q-G)>=L+Q, "maximum estimate")
                if k<=11:
                    fine(k,L,G,A,H,Q,P,polygon(k,t+1,choose))
                else:
                    require(L*G-A*L*Q-H*Q*Q+(L-G)*U>0, "right endpoint " + str(k))
                break
            x += dx
            y += dy
            if k>=12:
                require((L*G+(L-G)*y)*A.denominator*H.denominator >
                        x*(A.numerator*L*H.denominator+H.numerator*x*A.denominator),
                        "bend " + str(k))
        else:
            raise ValueError("missing endpoint")


def main():
    integrity()
    require(len(sys.argv)==1 or (len(sys.argv)==2 and sys.argv[1]=="--candidate"), "arguments")
    data = parse(sys.stdin.buffer.read() if len(sys.argv)==2 else ROOT.joinpath("claims.json").read_bytes())
    examples(data)
    finite(data["rank_rows"])
    triples()
    require([orbit_count(i) for i in (5,6)] == data["orbits"], "Burnside")
    sweeps(data["sweeps"])
    constants()
    print("PASS HR3519 | thresholds 4 8 11 13 | 594 ranks 5..598 | 6 log bounds | witnesses 3 4 5 7 | sweeps 3964 8532")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, ArithmeticError, OSError, IndexError, KeyError, TypeError, RecursionError) as exc:
        print("REJECT", str(exc)[:160])
        sys.exit(1)
