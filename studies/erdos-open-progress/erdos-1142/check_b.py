"""Independent checker for the direct-cofactor run and all extremal residues."""
from pathlib import Path
from sys import argv, exit, stderr
from json import loads


def check(condition):
    if not condition:
        raise ArithmeticError


def obj(items):
    result = {}
    for name, value in items:
        check(name not in result)
        result[name] = value
    return result


def no_number(_):
    raise ArithmeticError


def validate():
    claim = loads(Path(argv[1]).read_text(encoding='ascii'), object_pairs_hook=obj,
                  parse_float=no_number, parse_constant=no_number)
    check(isinstance(claim, dict))
    def check_number(name, value):
        item = claim.pop(name)
        check(type(item) is int and item == value)

    def check_list(items, length):
        check(isinstance(items,list) and len(items)==length)
        check(all(type(a) is int for a in items))

    check_number('first_n',3)
    check_number('version',1)
    check_number('padding',1<<12)
    check_number('through',2**150+2**12)
    check_number('first_k',1)
    check_number('limit',509)
    # Use a prime table for the prefix and primitive-root tests.
    sieve = [False,False]+[True]*508
    for v in range(2,510):
        if sieve[v]:
            for w in range(v*v,510,v):
                sieve[w] = False
    ns = [n for n in range(3,106) if all(sieve[n-a] for a in (2,4,8,16,32,64) if a<n)]
    small = claim.pop('known')
    check_list(small,len(ns))
    check(small==ns)
    primes = [i for i,t in enumerate(sieve) if t]
    required = []
    for p in primes[1:]:
        if p>150:
            break
        if all(pow(2,(p-1)//v,p)!=1 for v in primes if (p-1)%v==0):
            required.append(p)
    blocks = claim.pop('rows')
    check(type(blocks) is list and len(blocks)==134)
    totals = [0,0,0]
    record = -1
    with Path(__file__).with_name('trace_b.txt').open(encoding='ascii') as source:
        for power in range(16,150):
            vals = blocks[power-16]
            check_list(vals,8)
            native = list(map(int,source.readline().split()))
            check(vals==native)
            e,modulus,first,size,left,rem,prime,rank = vals
            check(e==power)
            forced = 1
            for divisor in required:
                if divisor-1<=power:
                    forced *= divisor
            check(modulus==forced)
            lo = ((2**power+4096)//forced+1)//2
            hi = ((2**(power+1)+4096)//forced+1)//2
            check(size==hi-lo and first==forced*(2*lo+1))
            check(0<=rem<=left<=size)
            for j in range(3):
                totals[j] += vals[j+3]
            if rem==0:
                check((prime,rank)==(0,0))
                continue
            check(0<=rank<size and prime>251 and prime in primes)
            candidate = forced*(2*(rank+lo)+1)
            # Work from the largest tested power down.
            found = next(p for p in primes if any((candidate-2**k)%p==0
                         for k in range(power,0,-1)))
            check(found==prime)
            if prime>record:
                record=prime
                hard=candidate
        check(source.read()=='')
    check_number('extend_to',forced*(1+2*hi)-1)
    sums=claim.pop('totals')
    check_list(sums,3)
    check(totals==sums)
    witness=claim.pop('witness')
    check_list(witness,4)
    z,j,p,cofactor=witness
    check(record==p==509 and z==hard and not claim)
    hits=[]
    shift=2
    while shift<z:
        for f in range(2,510):
            if (z-shift)%f==0:
                hits.append((shift.bit_length()-1,f,(z-shift)//f))
        shift+=shift
    check(hits==[(j,p,cofactor)] and cofactor>=2)


try:
    validate()
except (ArithmeticError, ValueError, TypeError, IndexError, KeyError, StopIteration):
    stderr.write('REJECT\n')
    exit(1)
print('PASS')
