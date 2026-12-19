"""Enumerate all cubic candidates, grouped by valuation and then by odd part."""
from sys import argv

def rows(last_h, bound):
    for h in range(2, max(last_h, bound.bit_length()-1)+1):
        u=1
        while 3*u**3 < 1<<h and (h<=last_h or u<<h <= bound):
            yield h, u, u<<h
            u+=2

if __name__=='__main__':
    for _,_,n in rows(int(argv[1]), int(argv[2])):
        print(n-1)
