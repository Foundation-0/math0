# Starter matching transcribed from Zenodo 25445161, PerfectOneFactorization.lean.
starter = [63, 43, 15, 62, 37, 39, 20, 60, 45, 29, 22, 12, 11, 52, 21, 2, 31, 25, 53, 55, 6, 14, 10, 54, 41, 17, 48, 50, 46, 9, 32, 16, 30, 44, 40, 51, 61, 4, 57, 5, 34, 24, 47, 1, 33, 8, 28, 42, 26, 58, 27, 35, 13, 18, 23, 19, 59, 38, 49, 56, 7, 36, 3, 0]
if len(starter) != 64 or any(v == u or not 0 <= u < 64 or starter[u] != v for v,u in enumerate(starter)):
    raise SystemExit('FAIL starter involution')
def shift(i, v):
    return (v+i)%63 if v<63 else 63
factors = [[shift(i,starter[shift(-i,v)]) for v in range(64)] for i in range(63)]
edges = {}
for i, f in enumerate(factors):
    for v, u in enumerate(f):
        if v < u:
            if (v,u) in edges:
                raise SystemExit('FAIL edge repeated')
            edges[v,u] = i
if len(edges) != 2016:
    raise SystemExit('FAIL edge coverage')
count=0
for i in range(63):
    for j in range(i+1,63):
        v=0
        seen=set()
        for step in range(64):
            if v in seen:
                raise SystemExit(f'FAIL cycle {i},{j}')
            seen.add(v)
            v = factors[i if step%2==0 else j][v]
        if v != 0 or len(seen) != 64:
            raise SystemExit(f'FAIL closure {i},{j}')
        count+=1
if count != 1953:
    raise SystemExit('FAIL count')
print('PASS 63 perfect matchings, 2016 distinct edges, 1953 Hamilton cycles')
