"""Oracle B. Sum uniqueness and direct translation of each affine image.
All witnesses are integers. No imported problem-specific code."""
from itertools import combinations_with_replacement, combinations, product
from math import gcd
from sys import argv


def require(ok, tag):
    if not ok:
        raise ValueError(tag)


def numbers(string):
    return tuple(map(int, string.split(',')))


def is_sidon(xs, modulus=None):
    if not xs or sorted(set(xs)) != list(xs) or xs[0] < 0:
        return False
    if modulus is not None and xs[-1] >= modulus:
        return False
    additions = [x+y for x,y in combinations_with_replacement(xs, 2)]
    if modulus is not None:
        additions = [z % modulus for z in additions]
    return len(set(additions)) == len(additions)


def maxima():
    # At the first attainment of cardinality r the two endpoints are forced.
    # Search only for a new record, pruning solely by sumset intersections.
    def extend(chosen, start, room, sums):
        if room == 0:
            return True
        for x in range(start, end-room+1):
            new = {x+y for y in chosen}
            new.add(2*x)
            if new.isdisjoint(sums) and extend(chosen+(x,), x+1, room-1, sums|new):
                return True
        return False
    result = [0,1]
    for end in range(2,41):
        grows = extend((1,end), 2, result[-1]-1, {2,1+end,2*end})
        result.append(result[-1]+int(grows))
    return result


def measure(m, points):
    # Every additive shift is actually visited. The jth largest element + 1
    # is the first window length containing all but j of these representatives.
    size = len(points)
    data = {}
    for u in range(1,m):
        if gcd(m,u) != 1:
            continue
        mult = [(x*u)%m for x in points]
        widths = [m]*size
        for move in range(m):
            ys = sorted(((y+move)%m for y in mult), reverse=True)
            for j, right in enumerate(ys):
                if right+1 < widths[j]:
                    widths[j] = right+1
        for j, w in enumerate(widths[:-1]):
            bound = ((j+1)*m + size*(size-1)//2 + size-1)//size
            require(w <= m+1-bound, (m,u,j,w))
        data[u] = widths
    return data


def additional(m,pts,values):
    size = len(pts)
    scores = [0]
    for u in values:
        if size < 7:
            continue
        # Sum over seven-point blocks, testing all 21 pair distances per block.
        ring = sorted(x*u % m for x in pts)
        ring += [m+x for x in ring[:6]]
        score = 0
        for j in range(size):
            phases = [6*(ring[j+k]-size*k) % (4*size) for k in range(7)]
            loss = sum(min(abs(a-b),4*size-abs(a-b))
                       for a,b in combinations_with_replacement(phases,2))
            require(loss <= 24*size, 'seven')
            score += loss
        scores.append(score)
    h = m+1-max(listing[1] for listing in values.values())
    return sum(scores),max(scores),h,2*size*h-4*m-size*(size-1)


def adaptive(f):
    cases = total = 0
    for k in range(11):
        for a in range(5):
            for b in range(1,4):
                for d in range(5):
                    for x in range(1,41-k):
                        steps = [f[n+min(k,(a*f[n]+d)//b)]-f[n] for n in range(1,x+1)]
                        for u in range(x+1):
                            gain = sum(steps[u:])
                            bad = sum(item > 1 for item in steps[u:])
                            i, j = f[u], f[x+k]
                            bound = sum(2*(a*level + d) for level in range(i,j))
                            require(4*b*bad <= 2*b*gain <= bound, 'adaptive')
                            cases += 1
                            total += bad
    print('ADAPTIVE',cases,total)


def test_deletion(n,k,r,s,exhaust=True):
    sums = {x+y:(x,y) for x,y in combinations_with_replacement(s,2)}
    graph = {x:set() for x in s}
    clauses = []
    for z,pair in sums.items():
        for nshift in (1,2):
            high = sums.get(z+k*nshift)
            if high is None:
                continue
            clauses.append((pair, high, nshift))
            if set(pair).isdisjoint(high):
                for x in pair:
                    graph[x].update(high)
    left = {x for x in graph if x<=k}
    for _ in s:
        left = left.union(*(graph[x] for x in left))
    require(any(x>n for x in left), 'connectivity')
    blocked = 0
    for flags in (product((0,1), repeat=len(s)) if exhaust else ()):
        choice = dict(zip(s,flags))
        image = sorted(x+k*choice[x] for x in s)
        fails = not is_sidon(image)
        obstruction = any(choice[a]+choice[b]-choice[c]-choice[d] == step
                          for (a,b),(c,d),step in clauses)
        require(obstruction == fails, 'partition')
        blocked += int(fails)
    gap_cases = robust = 0
    differences = {x-y for x,y in combinations(s,2)}
    for m in range(n+k,(2*n+3*len(r)-8)//2 + 1):
        require(any(-m-d in differences for d in differences), 'robust')
        robust += 1
    for p,q in zip(r,r[1:]):
        if q-p <= k:
            continue
        inner = {x-y for x,y in product(s,repeat=2) if (x<=p)==(y<=p)}
        across = {y-x for x,y in combinations(s,2) if x<=p<y}
        for step in range(k,q-p):
            for h in (step,step+n):
                require(any(h-d in inner for d in across), 'gap interval')
                gap_cases += 1
    return gap_cases, robust, 1<<len(s), blocked


def surgery(f):
    sets = deletions = gap = robust = choices = failures = 0
    for size in range(3, f[25]+1):
        for r in combinations(range(1,26),size):
            if not is_sidon(r):
                continue
            for n in range(1,21):
                if f[n]+2 != size:
                    continue
                for k in range(max(1,r[-1]-n),min(10,25-n)+1):
                    sets += 1
                    for s in combinations(r,size-1):
                        deletions += 1
                        g,v,c,z = test_deletion(n,k,r,s)
                        gap += g
                        robust += v
                        choices += c
                        failures += z
    print('SURGERY',sets,deletions,gap,robust,choices,failures)
    # Public OGR-26 data, translated from zero to one. See REPORT.md.
    ogr = tuple(x+1 for x in (0,1,33,83,104,110,124,163,185,200,203,249,251,
                 258,314,318,343,356,386,430,440,456,464,475,487,492))
    require(is_sidon(ogr), 'OGR26')
    totals = [test_deletion(480,13,ogr,s,False) for s in combinations(ogr,25)]
    print('OGR26',sum(v[0] for v in totals),sum(v[1] for v in totals))


def main():
    f = maxima()
    print('F', ','.join(map(str,f[1:])))
    records = {}
    with open(argv[1]) as stream:
        for line in stream:
            key, field, entries = line.split()
            m, pts = int(field), numbers(entries)
            require(key not in records and len(pts)>=3 and is_sidon(pts,m), key)
            values = measure(m,pts)
            best = list(map(min,zip(*values.values())))
            records[key] = (values,best)
            scores = [sum(v[0] < k + (best[1] if across else v[1])
                          for v in values.values()) for across in (False,True) for k in (3,4)]
            print('SET',key,m,len(pts),len(values),*values[1][:2],*best[:2],*scores,*additional(m,pts,values))
    adaptive(f)
    surgery(f)
    positives = negatives = 0
    seen = set()
    with open(argv[2]) as stream:
        for line in stream:
            cid, goal, kind, *args = line.split()
            require(cid not in seen and goal in ('T','F'), line)
            seen.add(cid)
            if kind == 'MOD':
                ok = is_sidon(numbers(args[1]), int(args[0]))
            elif kind == 'INT':
                ok = is_sidon(numbers(args[0]))
            elif kind == 'WIDTH':
                u,j,w = map(int,args[1:])
                ok = records[args[0]][0][u][j] == w
            elif kind == 'BEST':
                j,w = map(int,args[1:])
                ok = records[args[0]][1][j] == w
            elif kind == 'INC':
                n,k,d = map(int,args)
                ok = f[n+k] <= f[n]+d
            elif kind == 'COUNT':
                x,k,v = map(int,args)
                ok = sum(f[i+k] >= f[i]+2 for i in range(1,x+1)) == v
            else:
                raise ValueError(line)
            print('CLAIM', cid, 'T' if ok else 'F')
            require(ok == (goal=='T'),line)
            positives += int(ok)
            negatives += int(not ok)
    require(positives and negatives>=25 and records, 'coverage')
    print('PASS',positives,negatives)


if __name__ == '__main__':
    main()
