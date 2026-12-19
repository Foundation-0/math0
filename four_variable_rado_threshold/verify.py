from itertools import combinations, permutations, product

def hit(k, s, n, a, b):
    for c in (0, 1):
        v = [i for i in range(s, n+1) if (a <= i < b) == c]
        mask = sum(1 << i for i in v)
        for z in v:
            for x in v:
                d = k*z + x
                if d+s > n:
                    break
                if x != z and mask & (mask >> d) & ~((1 << z) | (1 << x)):
                    return True
    return False

def conflict(k, s, n, red, b, bit):
    # Every red triple forces all its weighted sums blue.
    blue = {b} | {k*z+x+y for z,x,y in permutations(red) if k*z+x+y <= n}
    if blue.intersection(red):
        return True
    steps = [{(k*z+x,z,x) for z,x in permutations(group, 2)}
             for group in (red, blue)]
    todo = [(max(blue)+1, bit)]
    seen = {}
    while todo:
        t,c = todo.pop()
        if not s <= t <= n:
            continue
        if t in seen:
            if seen[t] != c:
                return True
            continue
        seen[t] = c
        for d,z,x in steps[c]:
            for u in (t+d,t-d):
                if s <= u <= n and len({z,x,t,u}) == 4:
                    todo.append((u,1-c))
    return False

def forced(k, s, n):
    low = set(range(s,2*s+5))
    a = s+s%2
    # Some triple is monochromatic. Rename that colour red.
    for red in combinations(range(a,a+5),3):
        for b in low.difference(red):
            if not all(conflict(k,s,n,red,b,c) for c in (0,1)):
                return False
    # Thus all low points are red. Generate consequences by colour.
    def sums(v):
        for z in sorted(v):
            if k*z+2*s > n:
                break
            for x,y in combinations(v-{z},2):
                w = k*z+x+y
                if w <= n:
                    yield w
    blue = set(sums(low))
    red = low | set(sums(blue))
    return bool(red & blue) or any(w in red for w in sums(red))

for k,s in product((6,7,10),(6,7,9)):
    a = (k+2)*s+3
    b = (k+2)*a+3
    n = (k*k+5*k+5)*s+3*k+10
    if hit(k,s,n-1,a,b) or not hit(k,s,n,a,b):
        raise RuntimeError(("colouring",k,s))
    if not forced(k,s,n) or forced(k,s,n-1):
        raise RuntimeError(("forcing",k,s))
    print(k,s,n,"OK")
