"""Check saved raw search data directly, including both inputs of each polarization."""
import csv
from collections import Counter
from hashlib import sha256
from itertools import product, combinations_with_replacement
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def product_tensor(name):
    if name.startswith("MM") or name == "oblique344":
        n, m, p = map(int, name[2:5] if name.startswith("MM") else name[-3:])
        return (n*m, m*p, n*p), Counter((m*i+j, p*j+k, p*i+k)
                                       for i, j, k in product(range(n),range(m),range(p)))
    upper = list(combinations_with_replacement(range(4),2))
    dims = {"tri4": (10,10,10), "sym4": (10,10,10), "square4": (16,16,10),
            "gram4": (16,16,10), "block4": (16,16,16)}[name]
    cells = Counter()
    for i, j, k in product(range(4), repeat=3):
        if name == "block4":
            if i//2 <= j//2 <= k//2:
                cells[4*i+j,4*j+k,4*i+k] += 1
            continue
        if i > k or (name == "tri4" and not i <= j <= k):
            continue
        if name in ("tri4", "sym4"):
            a = upper.index(tuple(sorted((i,j))))
            b = upper.index(tuple(sorted((j,k))))
        else:
            a = i*4+j
            b = k*4+j if name == "gram4" else j*4+k
        cells[a,b,upper.index((i,k))] += 1
    return dims, cells


def check(path, record=None):
    dims, target = product_tensor(path.stem)
    raw = path.read_bytes()
    lines = raw.decode("ascii").splitlines()
    if tuple(map(int,lines[0].split())) != dims:
        raise ValueError(f"dimension mismatch in {path.name}")
    modulus = {".f2":2, ".f3":3, ".lift":0, ".txt":2}[path.suffix]
    residual = Counter()
    residual.subtract(target)
    nnz = 0
    for line in lines[1:]:
        factors = []
        for item, n in zip(line.split(),dims,strict=True):
            if modulus == 2:
                m = int(item)
                if not 0 < m < 2**n:
                    raise ValueError(f"invalid mask in {path.name}")
                vector = [(m>>j)&1 for j in range(n)]
            else:
                vector = list(map(int,item.split(",")))
                if len(vector)!=n or not any(vector) or not set(vector)<={-1,0,1}:
                    raise ValueError(f"invalid signed vector in {path.name}")
            entries = [(i,x) for i,x in enumerate(vector) if x]
            nnz += len(entries)
            factors.append(entries)
        for (i,a),(j,b),(k,c) in product(*factors):
            residual[i,j,k] += a*b*c
    if any(t%modulus if modulus else t for t in residual.values()):
        raise ValueError(f"residual in {path.name}")
    if record and (int(record["rank"]) != len(lines)-1 or int(record["nnz"]) != nnz or
                   sha256(raw).hexdigest()!=record["sha256"]):
        raise ValueError(f"metadata mismatch for {path.name}")
    return len(lines)-1, nnz


def main():
    inputs = sorted((ROOT / "seeds").glob("*.txt"))
    for p in inputs:
        check(p)
    with (ROOT / "selected.csv").open() as f:
        rows = list(csv.DictReader(f))
    out = ROOT / "verified"
    if sorted(p.name for p in out.iterdir()) != sorted(r["file"] for r in rows):
        raise ValueError("candidate inventory mismatch")
    for r in rows:
        check(out / r["file"],r)
    print(f"checked {len(inputs)} seeds and {len(rows)} candidates")


if __name__ == "__main__":
    main()
