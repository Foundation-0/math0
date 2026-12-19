"""Separate certificate verifier. No imports from the generator or C++ search."""
from collections import Counter
from itertools import product
from json import loads
from pathlib import Path


def test_order(p, entry, primes):
    g, decomposition = entry
    left = p - 1
    for factor in decomposition:
        if factor not in primes or left % factor or factor >= p:
            raise ValueError("invalid factor")
        left //= factor
    if left != 1 or pow(g, p-1, p) != 1:
        raise ValueError("wrong exponent")
    for factor in decomposition:
        if pow(g, (p-1)//factor, p) == 1:
            raise ValueError("short multiplicative order")


def audit_case(data, required_n, primes):
    n, top, lists = data
    if n != required_n or top not in primes or not (n//2 < top < n-2):
        raise ValueError("bad number or upper prime")
    if len(lists) != 3:
        raise ValueError("missing constraint")
    modulus = 1
    constraints = []
    for i, factors in enumerate(lists):
        z = n-i
        for f, power in Counter(factors).items():
            if f not in primes:
                raise ValueError("uncertified prime")
            w = f**power
            z, rem = divmod(z, w)
            if rem:
                raise ValueError("inexact division")
            if f + top > n:
                constraints.append((w, i))
                modulus *= w
        if z != 1:
            raise ValueError("partial factorization")
    if modulus <= n:
        raise ValueError("small modulus")
    terms = []
    for w,i in constraints:
        cofactor = modulus // w
        unit = cofactor * pow(cofactor,-1,w)
        terms.append([unit*b for b in range(i+1)])
    total = 0
    for values in product(*terms):
        residue = sum(values) % modulus
        if 3 < residue and 2*residue <= n:
            raise ValueError("uncovered j")
        total += 1
    return total


def must_fail(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise ValueError("accepted invalid certificate")


def main():
    orders, samples = loads(Path(__file__).with_name("lucas.json").read_text())
    primes = {2}
    negatives = 0
    for index, (p, entry) in enumerate(sorted((int(k),v) for k,v in orders.items())):
        test_order(p, entry, primes)
        if index < 16:
            negatives += must_fail(test_order,p,(1,entry[1]),primes)
        primes.add(p)
    seeds = [(61,83099651),(66,68596993),(71,89632199),(76,25824307)]
    expected = [(a + 98232750*t) << b for b,a in seeds for t in range(1,33)]
    if len(samples) != len(expected):
        raise ValueError("wrong sample count")
    tuples = 0
    for index, (sample,n) in enumerate(zip(samples, expected)):
        tuples += audit_case(sample,n,primes)
        if index%8 == 0:
            _,p,lists = sample
            truncated = [lists[0],lists[1][1:],lists[2]]
            negatives += must_fail(audit_case,(n,p,truncated),n,primes)
            negatives += must_fail(audit_case,(n,n,lists),n,primes)
    print("prime_count",len(primes),"sample_count",len(samples),
          "CRT_residue_vectors",tuples,"survivors",0,"negative_rejections",negatives)


if __name__ == "__main__":
    main()
