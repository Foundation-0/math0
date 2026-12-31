from itertools import combinations, combinations_with_replacement

C = [[6,10,30,36,44,71,92,107,108,110,117,139,150,162,167],
     [7,34,46,49,53,55,69,93,98,106,123,124,134,156],
     [9,17,18,43,66,70,80,82,85,102,113,120,126,171],
     [12,13,15,21,89,99,112,119,137,148,152,169,174],
     [14,19,23,37,50,88,103,104,114,138,144,146,163,166],
     [16,20,28,29,61,63,81,84,91,130,135,141,157,172],
     [22,39,51,65,72,74,87,90,121,127,131,132,151,159],
     [24,27,35,42,56,78,79,95,105,136,140,145,164,170],
     [25,40,52,59,60,62,83,100,111,116,125,129,155,161],
     [26,31,54,64,67,75,76,94,101,118,133,147,149,153],
     [2,8,32,41,48,68,96,109,154,158,168,176,179],
     [1,4,5,38,45,47,57,73,122,128,143,160,173],
     [3,11,33,58,77,86,97,115,142,165,175,177,178]]
D = {
    8: [[5,4,28,-88,125,17],
        [5,4,32,-66,181,23],
        [7,6,36,-128,140,20],
        [3,2,22,-20,149,17],
        [4,3,23,-78,100,13],
        [5,4,26,-96,100,14],
        [1,0,12,-46,49,1]],
    9: [[4,3,30,-99,169,18],
        [6,5,37,-149,170,21],
        [4,3,25,-110,110,13],
        [3,2,14,-83,40,5],
        [1,0,12,-57,50,1],
        [3,2,19,-88,81,9],
        [4,3,23,-111,90,11]]
}

def require(test):
    if not test:
        raise ValueError("certificate rejected")

def sidon(s):
    sums = [a+b for a,b in combinations_with_replacement(s,2)]
    gaps = [abs(a-b) for a,b in combinations(s,2)]
    return len(sums) == len(set(sums)) and len(gaps) == len(set(gaps))

def valid(c):
    return (len(c) == 13 and sorted(sum(c,[])) == list(range(1,180))
            and all(sidon(s) for s in c))

require(valid(C))
print("points", sum(map(len,C)), "pair sums",
      sum(len(s)*(len(s)+1)//2 for s in C))
good = []
tests = special = 0
for i,s in enumerate(C):
    for x in s:
        for shift in range(1,13):
            j = (i+shift)%13
            c = [row[:] for row in C]
            c[i].remove(x)
            c[j].append(x)
            accepted = valid(c)
            tests += 1
            if shift == 2:
                require(not accepted)
                special += 1
            if accepted:
                good.append((x,i+1,j+1))
require(special == 179 and tests == 2148)
print("shift 2 rejected", special, "of", special)
require(good == [(153,10,11)])
print("rejected", tests-len(good), "of", tests, "legal", good)

# Arithmetic candidate caps only: this code does not prove the graph counting reduction.
def cap(n,h,y):
    u,r,t,p,q,w = y
    return (u*h*(h-1)+r*h*(n-h)+p*h+q*(n-h))//(2*w)

for k,start,expected in [(8,46,[161,166,171,176,182,188,194,200]),
                         (9,60,[240,244,249,255,261])]:
    count = 0
    for u,r,t,p,q,w in D[k]:
        require(u >= r >= 0 and w > 0)
        for d in range(64):
            H = int(d >= k)
            for a in range(d+1):
                lhs = (u*a*(a-1)+r*(a*(d-a)+H*(d%2))
                       +t*(H*d-a)+p*H+q*(1-H))
                require(lhs >= w*d)
                count += 1
    print("threshold", k, "local checks", count)
    for n,target in enumerate(expected,start):
        caps = [min(cap(n,h,y) for y in D[k]) for h in range(n+1)]
        require(max(caps) == target)
        print(n, max(caps), len(caps))
