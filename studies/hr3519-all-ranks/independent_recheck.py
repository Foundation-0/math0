"""Second derivation from the release specification. No local imports."""
import ast
import hashlib
import itertools as it
import json
import math
import pathlib
import sys
from fractions import Fraction as Rat

HERE = pathlib.Path(__file__).resolve().parent
INPUT = "claims.json"
SPEC = "CLAIMS_SPEC.md"
CHECKS = ("0c0e8f73faf9fefef26a192a95b66296098aa65ab2aca0db2efaf9ae9c0bb5f5",
          "4a0aebc6094e095fdb277d63c0c295ecd141194423203ad57ef4dc1ee3cb0234")


class Failure(Exception):
    pass


def check(condition, label="contract"):
    if not condition:
        raise Failure(label)


def load_release():
    class Inspector(ast.NodeVisitor):
        def visit_Constant(self, part):
            check(not isinstance(part.value, (float, complex)), "literal")

        def visit_Assert(self, part):
            raise Failure("assertion")

        def visit_Div(self, part):
            raise Failure("division")
    Inspector().visit(ast.parse(pathlib.Path(__file__).read_text(encoding="utf8")))
    expected = [INPUT, SPEC, "independent_recheck.py", "verify_hr3519.py",
                "PRIOR_ART_HR3519.md", "HR3519_ALL_RANKS_REPORT.md", "run_r4.py", "R4.json", "README.md",
                "mutate_hr3519.py"]
    index = HERE.joinpath("SHA256SUMS").read_bytes().decode("ascii").splitlines(keepends=True)
    check(len(index) == len(expected), "inventory")
    for filename, record in zip(sorted(expected), index):
        fingerprint = hashlib.sha256(HERE.joinpath(filename).read_bytes()).hexdigest()
        check(record[64:] == "  "+filename+"\n" and record[:64] == fingerprint, "file")
        if filename in (INPUT, SPEC):
            check(fingerprint == CHECKS[expected.index(filename)], "fixed")
    aux = sorted(set(expected)-{INPUT,SPEC,"verify_hr3519.py","independent_recheck.py"})
    digest = hashlib.sha256()
    for file in aux:
        digest.update(HERE.joinpath(file).read_bytes())
    check(digest.hexdigest()=="bb7142177ff0ec3c7e987e216b4896e18572eaf3f516daa69674df60c9e96cff", "auxiliary integrity")
    if len(sys.argv) == 1:
        raw = HERE.joinpath(INPUT).read_bytes()
    else:
        check(sys.argv[1:] == ["--candidate"], "mode")
        raw = sys.stdin.buffer.read()

    def bad_number(token):
        raise Failure("invalid number")
    d = json.loads(raw, parse_constant=bad_number, parse_float=bad_number)
    check(isinstance(d, dict), "type")
    check(raw == (json.dumps(d, separators=(",",":"), sort_keys=True)+"\n").encode(), "encoding")
    pending = list(d.values())
    while pending:
        a = pending.pop()
        if isinstance(a,list):
            pending.extend(a)
        else:
            check(type(a) is int, "numeric domain")
    known = dict(universal_gap=3, tail_b=600, first_rank=2, thresholds=[4,8,11,13],
                 delete_through=11, orbits=[34,156], sweeps=[[3964,-5],[8532,0]],
                 examples=[[3,7,10,6,5],[4,10,55,30,28],[5,12,231,125,120],[7,16,3767,2023,2002]])
    for field, target in known.items():
        check(d.get(field) == target, field)
    check(set(d).difference(known) == {"edges","rank_rows","lines"}, "fields")
    return d


def small_graphs():
    for v, goal in ((5,34),(6,156)):
        pairs = list(it.combinations(range(v),2))
        actions = [[1 << pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
                   for p in it.permutations(range(v))]
        todo = set(range(1 << len(pairs)))
        classes = 0
        while todo:
            rep = todo.pop()
            selected = [i for i in range(len(pairs)) if (rep >> i) % 2]
            todo.difference_update(sum(row[i] for i in selected) for row in actions)
            classes += 1
        check(classes == goal, "graphs")
    # Bron-Kerbosch with a pivot. A full feasibility witness extends to a maximal clique.
    vertices = set(map(frozenset,it.combinations(range(8),3)))
    neighbors = {a:{b for b in vertices if a != b and a.intersection(b)} for a in vertices}
    def visit(clique, possible, excluded):
        if any(sum(i in a for a in clique | possible) <= 6 for i in range(5)):
            return
        check(possible or excluded, "counterexample on eight")
        p = max(possible | excluded, key=lambda a: len(possible & neighbors[a]))
        for a in possible - neighbors[p]:
            visit(clique | {a}, possible & neighbors[a], excluded & neighbors[a])
            possible.remove(a)
            excluded.add(a)
    visit(set(), vertices, set())
    for rank, maximum in ((3,5),(4,28)):
        for total in range(1, maximum+1):
            for absent in range(1,total+1):
                if rank*absent >= 2*total-min(total,rank):
                    check(total-absent <= (3 if rank==3 else 15 if absent>=6 else 10), "covers")


def constructions(data):
    triples = [[int(x) for x in word] for word in "012 036 045 134 156 235 246".split()]
    check(data["lines"] == triples, "plane")
    plane = list(map(set,triples))
    for pair in it.combinations(range(7),2):
        check(sum(set(pair) <= line for line in plane) == 1)
    six = [{a, (a+1)%5, c} for a in range(5) for c in [5,(a+3)%5]]
    nine = [h.union({x}) for x in range(6,9) for h in six] + [{a,6,7,8} for a in range(6)]
    for (r,m,card,high,limit),base,next_val in zip(data["examples"],
            [list(map(set,it.combinations(range(5),3))),six,plane,nine], [None,35,156,2764]):
        check(all(u.intersection(v) for u,v in it.combinations(base,2)))
        for count in [m,m+1] if r>3 else [m]:
            generated = set()
            for h in base:
                for tail in it.combinations(set(range(count))-h,r-len(h)):
                    generated.add(tuple(sorted(h.union(tail))))
            check(all(len(a)==r and 0<=min(a)<=max(a)<count for a in generated))
            incidence = [0]*count
            for a in generated:
                for i in a:
                    incidence[i] += 1
            statistic = sorted(incidence)[-r-2]
            if count == m:
                check(limit == math.comb(count-2,r-2) < high == statistic and len(generated)==card)
                if r == 5:
                    check(data["edges"] == list(map(list, sorted(generated))), "cached family")
                    check(all(not set(u).isdisjoint(v) for u,v in it.combinations(generated,2)))
            else:
                check(statistic == next_val, "next size")


def classes():
    # By a swap toward a heavier vertex, the (rank+2)-nd point is a light core point.
    def binom(m,r):
        return 0 if r < 0 else math.comb(m,r)
    actual = []
    for rank in range(4,65):
        for core in range(rank+2,2*rank):
            if core % 2:
                for ground in range(2*rank+2,2*rank+6):
                    fails = sum(binom(core-1,h)*binom(ground-core,rank-1-h) for h in range(core//2))
                    actual.append(math.comb(ground-1,rank-1)-fails-math.comb(ground-2,rank-2))
    check(len(actual)==3964 and max(actual)==-5, "odd cores")
    actual.clear()
    for k in range(4,13):
        for s in range(k+2,2*k):
            for a,w in it.product(range(1,s),[2,3,5]):
                coeff = [0]*(k+1)
                for u in range(a+1):
                    for v in range(s-a):
                        if u+v<k and 2*(w*u+v+1)>w*a+s-a:
                            coeff[u+v+1] += math.comb(a,u)*math.comb(s-a-1,v)
                for gap in range(2,6):
                    n = 2*k+gap
                    actual.append(sum(v*math.comb(n-s,k-i) for i,v in enumerate(coeff))-math.comb(n-2,k-2))
    check(len(actual)==8532 and max(actual)==0, "weighted cores")
    for size,word,ks,hist in [
            (13,"0139",range(7,12),[13,117,468,1014,1170,702,286,78,13,1]),
            (7,"013",range(4,11),[7,28,21,7,1]),
            (11,"13459",range(6,10),[11,66,165,165,55,11,1])]:
        translates = [frozenset((d+int(x))%size for x in word) for d in range(size)]
        check(all(u & v for u,v in it.combinations(translates,2)))
        all_traces = []
        for length,target in enumerate(hist,len(word)):
            layer = [z for z in map(set,it.combinations(range(size),length))
                     if any(t <= z for t in translates)]
            check(len(layer) == target, "orbit census")
            all_traces.append((length, sum(0 in z for z in layer), target))
        for k,gap in it.product(ks,[2,3,4]):
            n = 2*k+gap
            inside = sum(d*binom(n-size,k-i) for i,d,c in all_traces)
            outside = sum(c*binom(n-size-1,k-i-1) for i,d,c in all_traces)
            kth = inside if k+2<=size else outside
            check(inside>=outside and (kth>math.comb(n-2,k-2)) == ((size,k,gap)==(7,5,2)))


def analytic():
    # Compare integer powers to exp(rational) using a Taylor sum with geometric tail.
    # Entropies reduce to log of a rational ratio divided by a small integer.
    def exp_bounds(value):
        s = term = Rat(1)
        for i in range(1,41):
            term *= Rat(value,i)
            s += term
        check(0 < value < 2)
        return s, s+term*Rat(2,39)
    def smaller(a,b):
        lo,hi = exp_bounds(Rat(a,b))
        return lo,hi
    check(smaller(7,10)[0]>2)
    for p,r,num,den in [(1,5,501,500),(1,9,3,4),(27,152,24,25)]:
        quotient = Rat(r**r, p**p*(r-p)**(r-p))
        check(quotient**2 < smaller(num,den)[0]**r, "entropy")
    for p,r,num,den in [(59,100,26,25),(3,5,21,20)]:
        quotient = Rat((p+r)**(p+r), p**p*r**r)
        check(quotient>smaller(num,den)[1]**r, "binomial rate")


def row_of_pascal(top):
    left = [1]
    for j in range(top//2):
        left.append(left[-1]*(top-j)//(j+1))
    return left + left[:(top+1)//2][::-1]


def stage_bound(b,pascal,stage,scale):
    check(0<=stage<b)
    # Sum of smallest y values equals max_h h*y minus the total shortfall below h.
    idx = 1
    taken = shortfall = 0
    previous = 0
    for j in range(stage+1):
        needed = 1+previous
        while taken+pascal[idx]*pascal[idx-1]<needed:
            taken += pascal[idx]*pascal[idx-1]
            shortfall += taken
            idx += 1
        cost = idx*needed-shortfall
        lhs = math.comb(b,3)*cost
        rhs = math.comb(j+3,3)*(b*needed-cost)
        check((lhs >= rhs) == (j<stage), "shadow stage at rank "+str(b-1))
        previous = 1 if j==0 else previous*(b+j)//j
    return max(math.comb(b,3)+1,min(needed,scale//10))


def segments(r,extra):
    length = r+2+extra
    out = row_of_pascal(r+1-extra)
    inside = row_of_pascal(length-1)
    last_x = last_y = 0
    result = [(0,0)]
    for j in range(1,(length+1)//2):
        low = out[r-j]
        high = out[r+j-length] if r+j>=length else 0
        run = low-high
        rise = j*run-(length-2*j)*high
        check(0<2*rise<=length*run and rise*last_x >= run*last_y, "tilts")
        result.append((result[-1][0]+inside[j-1]*run, result[-1][1]+inside[j-1]*rise))
        last_x,last_y = run,rise
    end = math.comb(2*r+3,r)
    result.append((result[-1][0]+2*end,result[-1][1]+length*end))
    return result


def interval_proof(k,L,G,alpha,loss,end,main):
    def ordinate(points,a):
        for (x,y),(u,v) in zip(points,points[1:]):
            if a<=u:
                return y+Rat(v-y,u-x)*(a-x)
        raise Failure("domain")
    second = segments(k,1)
    c = math.comb(k+1,2)-1
    pending = [(Rat(0),end,0)]
    while pending:
        a,b,depth = pending.pop()
        floor = ordinate(main,a)
        ceiling = L-k-2
        bend = ordinate(second,a)
        # Lower-bound each q-dependent coefficient on the entire interval.
        # The positive part at either end of the q interval bounds that factor.
        # Even if z+a-bc is negative, the smaller of the two products is safe.
        # Each expression is concave in z on each side of its own bend.
        values = [(L-G-c)*z + max(pivot-z,0)*(z+a-(k+1)*c)
                  for pivot in (bend,ordinate(second,b))
                  for z in (floor,ceiling,max(floor,min(ceiling,pivot)))]
        if L*G+c*k*a+min(values) > alpha*L*b+loss*b*b:
            continue
        check(depth < 40, "interval inconclusive at "+str(k))
        mid = Rat(a+b,2)
        pending.extend([(a,mid,depth+1),(mid,b,depth+1)])


def all_ranks(rows):
    check(len(rows)==594)
    for r,pair in enumerate(rows,5):
        check(isinstance(pair,list) and len(pair)==2 and pair[0]==r, "rank coverage")
        n = 2*r+3
        star = math.comb(n-1,r-1)
        L = star-math.comb(n-2,r-2)
        G = stage_bound(r+1,row_of_pascal(r+1),pair[1],L)
        first = Rat(r,n-r)
        third = Rat(math.comb(r,3),math.comb(n-r,3))
        ratio = Rat(1+first,first-third)
        alpha = ratio*Rat(r,n)
        loss = r-Rat(r*r,n)-(ratio-1)*Rat(L,math.comb(n,r))
        c = math.comb(r+1,2)-1 if r<12 else 0
        check(loss>0 and 0<G<L-c and (r+1)*c<=L)
        path = segments(r,0)
        bound = L-r-2
        valid = []
        for x,y in path:
            if y<bound:
                valid.append((x,y))
            else:
                u,v = valid[-1]
                end = u+Rat((bound-v)*(x-u),y-v)
                valid.append((end,bound))
                break
        else:
            raise Failure("range")
        check((r+2)*(L-end-G)>=L+end, "sorting")
        if r<12:
            interval_proof(r,L,G,alpha,loss,end,path)
        else:
            factor = math.lcm(alpha.denominator,loss.denominator)
            lin = int(alpha*factor)*L
            quad = int(loss*factor)
            intercept = L*G*factor
            slope = (L-G)*factor
            check(all(intercept+slope*y>x*(lin+x*quad) for x,y in valid), "concavity")


def run():
    d = load_release()
    constructions(d)
    all_ranks(d["rank_rows"])
    analytic()
    small_graphs()
    classes()
    sys.stdout.write("PASS HR3519 | thresholds 4 8 11 13 | 594 ranks 5..598 | 6 log bounds | witnesses 3 4 5 7 | sweeps 3964 8532\n")


if __name__ == "__main__":
    try:
        run()
    except (Failure, ArithmeticError, LookupError, TypeError, OSError, ValueError, RecursionError) as problem:
        sys.stdout.write("REJECT "+str(problem)[:160]+"\n")
        sys.exit(1)
