from itertools import combinations

def check(b):
    if not b:
        raise ValueError("verification failed")

def N(m):
    return {1:10, 2:14, 3:20, 5:41}.get(m, m*m+(5*m+1)//2+2)

def edges(k, V):
    for x, y in combinations(sorted(V), 2):
        for w in V:
            z = x+y-k*w
            if z in V and len({x,y,z,w}) == 4:
                yield x,y,z,w

def impossible(E):
    def search(C):
        while True:
            changed = False
            scores = {}
            for e in E:
                s = {C[x] for x in e if x in C}
                if len(s) == 2:
                    continue
                a = [x for x in e if x not in C]
                if not a:
                    return True
                if len(a) == 1:
                    C[a[0]] = 1-s.pop()
                    changed = True
                else:
                    for x in a:
                        scores[x] = scores.get(x,0)+10**(4-len(a))
            if not changed:
                break
        if not scores:
            return False
        x = max(scores, key=scores.get)
        return all(search({**C,x:b}) for b in (0,1))
    return search({1:0})

red = {1:{1,3,5,7,9}, 2:{1,2,3,4,8}, 3:{1,2,3,4,6,18},
       5:{1,2,3,4,5,6,10,40}}
for m in range(1,10):
    n = N(m)
    R = red.get(m,set(range(1,m+2)))
    E = list(edges(2*m,set(range(1,n+1))))
    check(impossible(E))
    check(not any(max(e)<n and len({x in R for x in e})==1 for e in E))
    for b in (0,1):
        S = R | ({n} if b else set())
        check(any(len({x in S for x in e})==1 for e in E))

for r in (0,1):
    def points(t):
        n = N(2*t+r)
        return {x for i in range(5) for j in range(-4,6)
                for x in (i*t+j,n-i*t+j) if 1<=x<=n}
    for t in (5,6,7,8,12,20,50,100,500,1000,10**6,10**30):
        m = 2*t+r
        n = N(m)
        E = list(edges(2*m,points(t)))
        check(impossible(E))
        check(2*(n-1)-1 < 2*m*(m+2)+m+3)
        check(any(max(e)==n and min(e)>m+1 for e in E))
        check(any(n in e and all(x==n or x<=m+1 for x in e) for e in E))
        check(not impossible([e for e in E if max(e)<n]))
print("PASS")
