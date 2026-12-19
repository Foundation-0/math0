"""Exhaustive modulus-first check for small cutoffs around endpoint events."""
from math import factorial,isqrt
from pathlib import Path
from subprocess import check_output
import sys
import tempfile

a, b = sys.argv[1:3]
stops = set(range(4, 65))
for number in (5, 11, 13, 23, 47, 71, 79, 83, 97):
    stops.update((number**2-1, number**2, number**2+1))
for j in range(4,9):
    stops.update([factorial(j), factorial(j)+1, factorial(j)+2])
hits = []
for m in range(4,max(stops)):
    if all(m%d for d in range(2,isqrt(m)+1)):
        continue
    for n in range(1,isqrt(m)+1):
        if (factorial(n)+1)%m==0:
            hits.append((m,n))
            stops.update((m,m+1))

def run(*cmd):
    return check_output(["timeout","-k","5","30",*cmd])

with tempfile.TemporaryDirectory(dir=".") as temp:
    source = Path(temp) / "hits"
    for x in sorted(stops):
        source.write_bytes(run(a, str(x)))
        one = run(sys.executable, "-IB","combine.py",str(x),str(source))
        two = run(b,str(x))
        reference = "".join(f"{m} {n}\n" for m,n in hits if m<x).encode("ascii")
        if one!=reference or two!=reference:
            raise ValueError(f"x={x} mismatch")
    print("PASS", len(stops), "small cutoffs through", max(stops), "pairs", len(hits))
