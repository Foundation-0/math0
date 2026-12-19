"""An independent implementation that reconstructs both valuations."""
import sys

def signature(start,length):
    out = {}
    for i in range(length):
        r = start + i + 1
        p = 2
        while p*p <= r:
            count = 0
            while r%p == 0:
                r //= p
                count += 1
            if count > out.get(p,0):
                out[p] = count
            p += 1
        if r != 1 and r not in out:
            out[r] = 1
    return out

def reconstruct(s):
    value = 1
    for p,e in s.items():
        value *= p**e
    return value

for row in sys.stdin:
    x, width, y, other = (int(t) for t in row.split())
    if x < 0 or y < 0 or width <= 0 or other <= 0:
        print("invalid")
    else:
        a = signature(x,width)
        b = signature(y,other)
        verdict = "reject"
        if a == b and other == width and y-x >= width:
            verdict = "witness"
        print(reconstruct(a),reconstruct(b),verdict)
