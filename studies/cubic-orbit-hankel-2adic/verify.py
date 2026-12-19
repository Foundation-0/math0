from itertools import combinations, permutations

def val(n):
    if not n:
        raise RuntimeError("zero")
    return (n & -n).bit_length() - 1

def test(a, b, c, d, u, rows, excess=0):
    x = [u]
    for _ in range(max(rows) + 2):
        y = x[-1] - u
        x.append(u + a*y**3 + b*y**2 + c*y + d)
    i, j, k = rows
    det = 0
    for l, q, r in permutations(range(3)):
        sign = (q-l)*(r-l)*(r-q)//2
        det += sign*x[i+l]*x[j+q]*x[k+r]
    pred = 3*val(d) + (2*i+j)*val(c) + val(b) + val(u)
    if val(det) != pred + excess:
        raise RuntimeError((a, b, c, d, u, rows, pred, val(det)))

count = 0
for m in range(2, 6):
    for t in range(m):
        for s in range(1, m+t):
            for w in range(m):
                for a in (-3, 1, 2):
                    for rows in combinations(range(6), 3):
                        test(a, -3 << t, 5 << s, 3 << m, -1 << w, rows)
                        count += 1
test(1, 2, 2, 2, 1, (1, 2, 3), 2)
test(1, 1, 2, 2, 1, (0, 1, 2), 2)
test(1, 1, 1, 2, 1, (0, 1, 2), 7)
test(1, 1, 2, 4, 4, (0, 1, 2), 2)
print(count, "positive cases and 4 boundary controls passed")
