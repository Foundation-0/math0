"""Independent exact tests on the sparse archive and the projected seed.

Inputs are the actual stored compressed JSON and the shared factor interchange.
No search, conversion, packed arithmetic or modular code is reused.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import gzip
import json
import math


def require(yes, explanation):
    if not yes:
        raise ValueError(explanation)


def no_duplicates(pairs):
    obj = dict(pairs)
    require(len(pairs) == len(obj), "duplicate field")
    return obj


def read(path, denominator):
    with gzip.open(path,"rt") as f:
        obj = json.load(f,object_pairs_hook=no_duplicates)
    require(obj["format"] == obj["n"] == [9,11,11] and obj["m"] == obj["rank"] == 702,
            "wrong dimensions")
    require(obj["ring"] == "Z[1/2]" and obj["denominator"] == denominator,
            "wrong arithmetic metadata")
    arrays = []
    peak = bad = fractions = weight = maximum = peak_count = 0
    unit = 1
    for key, size in [("u_sparse",99),("v_sparse",121),("w_sparse",99)]:
        panel = []
        for terms in obj[key]:
            vector = {}
            fractional = False
            for i,v in terms:
                require(type(i) is int and i not in vector and 0 <= i < size, "index")
                require(type(v) in (str,int), "coefficient")
                x = Fraction(v)
                require(x != 0, "explicit zero")
                peak = max(peak,abs(x.numerator))
                unit = math.lcm(unit,x.denominator)
                fractions += int(x.denominator != 1)
                weight += abs(x.numerator)*x.denominator
                if x.denominator == 1:
                    if abs(x.numerator) > maximum:
                        maximum,peak_count = abs(x.numerator),0
                    peak_count += int(abs(x.numerator) == maximum)
                fractional |= x.denominator != 1
                if key == "w_sparse":
                    x *= denominator
                require(x.denominator == 1, "denominator")
                vector[i] = int(x)
            require(vector and (key == "w_sparse" or math.gcd(*vector.values()) == 1),
                    "empty or imprimitive input")
            bad += fractional
            panel.append(vector)
        require(len(panel) == 702, "rank")
        arrays.append(panel)
    require(unit == denominator, "nonminimal common denominator")
    metric = (unit,fractions,maximum,peak_count,weight)
    require(metric in {(256,9478,176,4,655371),(16,9540,16,12,138949)}, "rational weight")
    print("rational weight",metric)
    return list(zip(*arrays,strict=True)),peak,bad


def seed(path):
    lines = path.read_text().splitlines()
    require(list(map(int,lines[0].split())) == [2,3,3,0,0,24,8], "wrong restriction")
    triples = []
    for line in lines[1:]:
        arr = list(map(int,line.split()))
        require(len(arr) == 21, "wrong term width")
        triple = tuple({k:v for k,v in enumerate(panel) if v}
                       for panel in [arr[:6],arr[6:15],arr[15:]])
        require(all(triple),"zero projected factor")
        triples.append(triple)
    require(len(triples)==24,"wrong restriction length")
    return triples


def exact(terms,m,n,p,d):
    # Form the entire integer residual. Use dense storage, sparse updates.
    out = [[0]*(m*p) for _ in range(m*n*n*p)]
    for u,v,w in terms:
        for i,a in u.items():
            for j,b in v.items():
                panel = out[i*n*p+j]
                ab = a*b
                for k,c in w.items():
                    panel[k] += ab*c
    for r,s,t in product(range(m),range(n),range(p)):
        out[(r*n+s)*n*p+s*p+t][r*p+t] -= d
    return not any(map(any,out))


def tamper(terms,m,n,p,d):
    # Since the verified residual is identically zero, a single changed
    # coefficient has exact residual delta times the other two factors.
    # Test +1 at every site including zeroes and negate every nonzero.
    edits = signs = 0
    for term in terms:
        for mode,width in enumerate([m*n,n*p,m*p]):
            a = next(iter(term[(mode+1)%3].values()))
            b = next(iter(term[(mode+2)%3].values()))
            row = term[mode]
            for i in range(width):
                x = row.get(i,0)
                require((x+1)*a*b != x*a*b,"edit undetected")
                edits += 1
                if x:
                    require((-x)*a*b != x*a*b,"sign undetected")
                    signs += 1
    # Recompute all coefficients from scratch on an explicit corrupted
    # sample per factor, with both changes tested on each sample.
    for mode in range(3):
        row = terms[0][mode]
        pos = next(iter(row))
        before = row[pos]
        for change in [before+1,-before]:
            row[pos] = change
            require(not exact(terms,m,n,p,d), "corrupted factor accepted")
        row[pos] = before
    print(f"all single-site residual tests {edits} + {signs} sign flips, six full negative replays")


def verify_dense(path,factors,unit):
    dense = json.loads(path.read_bytes(),object_pairs_hook=no_duplicates)
    require(dense.get("dimension",dense.get("n")) == [9,11,11] and
            dense.get("rank",dense.get("m")) == 702, "dense header")
    counts = 0
    for axis,key in enumerate("uvw"):
        for actual,reference in zip(dense[key],factors,strict=True):
            require(len(actual) == (121 if axis == 1 else 99), "dense width")
            for i,value in enumerate(actual):
                j = (i%9)*11+i//9 if axis == 2 else i
                c = Fraction(value)
                counts += int(c != 0)
                require(c*(unit if axis == 2 else 1) == reference[axis].get(j,0),
                        "wrong value or orientation")
    require(counts == 39287 and dense.get("nnz",counts) == counts, "wrong support")
    print(f"dense orientation agrees in all 223938 sites, {counts} nonzeros")


def main():
    name = "9x11x11_m702_dyadic.json.gz"
    paths = [Path("seeds/oblique")/name,
             Path("peer_contributions/oblique/schemes_classic_le16")/name]
    for file,den,ceiling,count in zip(paths,[256,16],[176,16],[465,466],strict=True):
        factors,high,bad = read(file,den)
        require((high,bad) == (ceiling,count),"height mismatch")
        require(exact(factors,9,11,11,den), "9x11x11 tensor")
        print(f"9x11x11 terms 702 denominator {den} numerator {high} nonintegral {bad} exact {99*121*99}")
        if den == 16:
            verify_dense(Path("peer_contributions/oblique/dense/9x11x11_m702_Q.json"),factors,den)
            tamper(factors,9,11,11,den)
    projected = seed(Path("seeds/oblique.fac"))
    require(exact(projected,2,3,3,8),"2x3x3 tensor")
    print("2x3x3 terms 24 denominator 8 exact 324")
    tamper(projected,2,3,3,8)


if __name__ == "__main__":
    main()
