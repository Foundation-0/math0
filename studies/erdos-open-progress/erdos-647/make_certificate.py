"""Optional discovery only. The verifiers need neither this file nor factor."""
from json import dumps
from math import prod
from subprocess import check_output

n = 176131537700074724313493267320
database = {}


def discover(m):
    if m < 2:
        raise ValueError(m)
    factors = [int(w) for w in check_output(['timeout', '-k', '5', '15', 'factor', str(m)]).split()[1:]]
    if prod(factors) != m:
        raise ArithmeticError(m)
    for p in factors:
        if p not in database and p != 2:
            parts = discover(p-1)
            root = next(t for t in range(2,10000) if pow(t,p-1,p)==1
                        and all(pow(t,(p-1)//q,p)!=1 for q in set(parts)))
            database[p] = [root,parts]
    return factors


rows = [discover(n-j) for j in range(1,13)]
print(dumps([rows, database],indent=1,sort_keys=True))
