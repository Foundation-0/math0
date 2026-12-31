"""Set supports, all triple counters and exhaustive degree-profile elimination."""
import ast
import os
from collections import defaultdict
from itertools import product

here = os.path.dirname(os.path.abspath(__file__))
cases = [(6, 20, 78, 79), (7, 12, 61, 61), (7, 13, 65, 65),
         (7, 14, 68, 69), (7, 15, 72, 72)]


def fail(reason):
    raise ArithmeticError(reason)


def choose(a, b):
    result = 1
    for j in range(1, b+1):
        result = result*(a+1-j)//j
    return result


def count(v, columns):
    loads = {x: 0 for x in range(2**v) if bin(x).count('1') == 3}
    weight = 0
    for c in columns:
        if type(c) is not int or c < 0 or c >= 1 << v:
            fail('noncanonical mask')
        weight += c.bit_count()
        x = c
        while x:
            if x in loads:
                loads[x] += 1
            x = (x-1) & c
    buckets = defaultdict(int)
    for h in loads.values():
        buckets[h] += 1
    if sum(buckets.values()) != choose(v, 3):
        fail('missing triples')
    return weight, dict(sorted(buckets.items()))


def profiles(v, width, target):
    # The affine part is q copies of every column of size r.
    # Subtract the line through the costs at r-1 and r. Enumerate every
    # remaining weight of positive penalty, including zero-weight columns.
    r = v-2
    step = choose(v-3, r-3)
    slope = choose(r-1, 2)
    intercept = choose(r, 3)-slope*r
    slack = 4*choose(v, 3)-slope*target-intercept*width
    if step*choose(v, 3) != choose(v, r)*(slope*r+intercept) or slack < 0:
        fail('incorrect slack')
    weights = [i for i in range(v+1) if i not in (r-1, r)]
    cost = [choose(i, 3)-slope*i-intercept for i in weights]
    if min(cost) <= 0:
        fail('nonpositive cost')
    for counts in product(*(range(slack//x+1) for x in cost)):
        if sum(p*x for p, x in zip(cost, counts)) > slack:
            continue
        vector = [0]*(v+1)
        for i, a in zip(weights, counts):
            vector[i] = a
        # r-1 count is independent of q. Even a negative r intercept must
        # be retained, as the corresponding profile can exist for large q.
        deficit = r*width-target
        vector[r-1] = deficit-sum((r-i)*vector[i] for i in weights)
        if vector[r-1] < 0:
            continue
        vector[r] = width-sum(vector)
        if sum(i*x for i, x in enumerate(vector)) != target:
            fail('balance')
        yield vector


def refute(v, vector):
    # Keep weight-r columns and mark one or two columns of size j.
    # For a pair in the marked column, j-2 slots have already been used.
    r = v-2
    cap = (v-2)*4
    pair_gain, rem = divmod((v-2)*choose(v-3, r-3), r-2)
    row_gain, rem2 = divmod((v-1)*pair_gain, r-1)
    if rem or rem2 or v*row_gain != r*choose(v, r):
        fail('nonconstant rounding loss')
    ordinary = cap//(r-2)
    for j in [0]+[d for d in range(3, v+1) if d != r and vector[d] > 0]:
        local = (cap-max(0, j-2))//(r-2)
        outside = (v-1)*ordinary//(r-1)
        inside = ((j-1)*local+(v-j)*ordinary)//(r-1)
        budget = (v-j)*outside+j*inside
        if vector[r]*r > budget:
            return j, vector[r]*r-budget
    # Two sixes in seven rows. With h marked columns on a pair,
    # at most 6-h ordinary columns fit. Round the aggregate at each
    # row and charge each marked row incidence twice the average loss.
    if v == 7 and vector[6] == 2:
        if any((cap-4*h)//3 > ordinary-h for h in range(3)):
            fail('two marks on pair')
        baseline = 6*ordinary//4
        twice = min(2*(baseline-(6*ordinary-5*h)//4)//h for h in (1, 2))
        gap = 2*vector[5]*5 - (2*7*baseline - 12*twice)
        if gap > 0:
            return (6, 6), gap//2
    fail(('surviving profile', vector))


def published(v, width, old, parity):
    # Independently clear the denominators of Theorem 1.2.
    # Prove the printed floor by a scaled dual and an integer profile.
    r = v-2
    if v == 6:
        freq = {3: 1, 4: 19}
        scale, flat, tri, extra = 7, 20, 1, 1
    else:
        freq = {4: 2, 5: 11, 6: 1}
        scale, flat, tri, extra = 70, 260, 5, 4
    # For cells attained exactly the actual witness supplies feasibility.
    if width not in (20, 14):
        freq = defaultdict(int)
        for x in matrices[width]:
            freq[x.bit_count()] += 1
    if sum(freq.values()) != width or sum(i*t for i, t in freq.items()) != old:
        fail('LP mass or objective')
    # For each parity of q, compare with the profile obtained two layers
    # later. The left coefficients repeat and the right side is affine.
    add = choose(v, 2)
    inc = choose(v-3, 2)
    freq[r] += parity*add
    width += parity*add
    old += parity*add*r
    lam = 4+parity*inc
    budget = lam*choose(v, 3)
    if add*choose(r, 3) != inc*choose(v, 3):
        fail('LP triple slope')
    if sum(choose(i, 3)*t for i, t in freq.items()) > budget:
        fail('LP triples')
    for a in [1, 2]:
        for k in range(3, v+1):
            mod = choose(k-a, 3-a)
            quotient, residue = divmod(lam*choose(v-a, 3-a), mod)
            jump, delta = divmod(2*inc*choose(v-a, 3-a), mod)
            if delta:
                fail('LP coefficient period')
            factor = mod-residue
            rhs = choose(v, a)*quotient*factor
            coeff = {d: choose(d, a)*min(factor, choose(d-a, 3-a)-residue)
                     for d in range(2, v+1)}
            if sum(coeff[d]*t for d, t in freq.items()) > rhs:
                fail('LP profile')
            increase = choose(v, a)*jump*factor
            if coeff[r]*2*add > increase:
                fail('LP slack shrinks')
            if a == v-5 and k == r:
                if (flat*2*add+tri*2*inc*choose(v, 3))*factor+extra*increase != scale*factor*2*add*r:
                    fail('LP objective slope')
                for d, coef in coeff.items():
                    if (flat+tri*choose(d, 3)-scale*d)*factor + extra*coef < 0:
                        fail('invalid dual majorant')
                if ((flat*width+tri*budget)*factor+extra*rhs)//(scale*factor) != old:
                    fail('wrong floor')


with open(os.path.join(here, 'lean', 'Blitz.lean'), encoding='utf-8') as src:
    embedded = {s.split()[1]: ast.literal_eval(s.split(':=')[1].strip()) for s in src
                if s.startswith('def ') and ' : L := [' in s}
matrices = {}
with open(os.path.join(here, 'witnesses.dat'), 'rb') as stream:
    for v, n, e, old in cases:
        line = stream.readline().split()
        if line[:2] != [str(v).encode(), str(n).encode()] or len(line) != n+2:
            fail('unexpected dimensions')
        data = [int(token) for token in line[2:]]
        if data != embedded['a%d' % n]:
            fail('masks disagree')
        matrices[n] = data
        size, dist = count(v, data)
        if size != e or max(dist) > 4:
            fail('failed lower bound')
        layer = embedded['add%d' % v]
        if len(set(layer)) != len(layer) or len(layer) != choose(v, 2):
            fail('bad extra layer')
        if any(c.bit_count() != v-2 for c in layer):
            fail('wrong layer sizes')
        if count(v, layer) != ((v-2)*len(layer), {choose(v-3, 2): choose(v, 3)}):
            fail('bad extension')
        for parity in (0, 1):
            published(v, n, old, parity)
        found = list(profiles(v, n, e+1))
        if not found:
            fail('missing candidates')
        cuts = [refute(v, a) for a in found]
        print('B', v, n, 'ones', size, 'histogram', dist, 'floor', old,
              'at', e+1, 'profiles', len(found), 'marks and margins', cuts)
    if stream.read():
        fail('extra input')
print('B PASS all normalized profiles excluded for every q >= 0')
