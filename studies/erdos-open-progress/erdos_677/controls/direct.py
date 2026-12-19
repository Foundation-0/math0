"""Read n k m l per line. Validate the problem domain and two exact LCMs."""
from math import lcm
from sys import stdin

for line in stdin:
    n,k,m,l = map(int,line.split())
    if min(n,m) < 0 or min(k,l) < 1:
        print("invalid")
        continue
    first = lcm(*range(n+1,n+k+1))
    second = lcm(*range(m+1,m+l+1))
    valid = k == l and m >= n+k and first == second
    print(first,second,"witness" if valid else "reject")
