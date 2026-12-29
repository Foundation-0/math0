"""Exact Z8 path sums on emitted QASM versus reversible reference."""
from collections import Counter, defaultdict
from itertools import combinations
import re


class Invalid(ValueError):
    pass


def require(truth, msg):
    if not truth:
        raise Invalid(msg)


def read_qasm(data, ref=False):
    lines = data.splitlines()
    require(lines[:2] == ['OPENQASM 2.0;', 'include "qelib1.inc";'], 'QASM header')
    reg = 'qubits' if ref else 'q'
    m = re.fullmatch(r'qreg '+reg+r'\[([1-9]\d*)\];', lines[2])
    require(m, 'qreg')
    n = int(m[1])
    arity = {'cx':2, 'x':1,'h':1}
    arity.update({'ccx':3} if ref else {'t':1,'tdg':1,'z':1,'s':1,'sdg':1})
    ops = []
    for row in lines[3:]:
        g,sep,args = row.partition(' ')
        require(sep and g in arity and args.endswith(';'), 'unsupported gate')
        ix = []
        for q in args[:-1].split(','):
            m = re.fullmatch(reg + r'\[(0|[1-9]\d*)\]', q.strip())
            require(m and int(m[1]) < n,'unbound wire')
            ix.append(int(m[1]))
        require(len(ix)==arity[g]==len(set(ix)), 'invalid operands')
        ops.append((g,*ix))
    return n,ops


def read_qc(data, ref=False):
    rows = [l.split() for l in data.splitlines() if l.strip() and not l.startswith('#')]
    require(rows[0][0]=='.v' and rows[1][0]=='.i' and rows[-1]==['END'], 'QC header')
    names,inputs = rows[0][1:], rows[1][1:]
    require(len(set(names))==len(names) and set(inputs)<=set(names), 'QC names')
    require(ref or inputs==names,'candidate must expose every input')
    mapping = {'X':'x','H':'h','tof':'cx','T':'t','T*':'tdg','P':'s','P*':'sdg','Z':'z'}
    ops = []
    for gate,*args in rows[rows.index(['BEGIN'])+1:-1]:
        qs = [names.index(a) for a in args]
        if ref and gate in ('Z','Zd') and len(qs)==3:
            ops.extend([('h',qs[-1]),('ccx',*qs),('h',qs[-1])])
        else:
            require(gate in mapping, 'bad QC gate')
            ops.append((mapping[gate],*qs))
    return names,[names.index(x) for x in inputs],ops


def reversible(ops):
    frame, gates = set(), []
    for g,*q in ops:
        if g == 'h':
            frame.symmetric_difference_update(q)
        else:
            require(g in ('x','cx','ccx') and frame.isdisjoint(q), 'reference frame')
            gates.append((g,*q))
    require(not frame,'unclosed H')
    return gates


def product(left,right):
    s = set()
    for i in left:
        for j in right:
            s.symmetric_difference_update((i|j,))
    return frozenset(s)


def path_system(n, ops):
    """Each wire is an XOR-mask (index 0 is constant 1)."""
    bits = [1<<(i+1) for i in range(n)]
    fresh = n+1
    phase = defaultdict(int)
    open_h, pairs = {}, []
    for g,*qs in ops:
        t = qs[-1]
        v = bits[t]
        if g == 'cx':
            bits[t] ^= bits[qs[0]]
        elif g == 'x':
            bits[t] ^= 1
        elif g == 'h':
            for i in range(v.bit_length()):
                if v>>i & 1:
                    phase[(i,fresh) if i else (fresh,)] += 4
            if t in open_h:
                pairs.append((open_h.pop(t),fresh))
            else:
                open_h[t] = fresh
            bits[t] = 1<<fresh
            fresh += 1
        else:
            amount = {'t':1,'tdg':-1,'z':4,'s':2,'sdg':-2}[g]
            if v&1:
                phase[()] += amount
                amount *= -1
            indices = [i for i in range(1,v.bit_length()) if v>>i&1]
            for k in (1,2,3):
                for group in combinations(indices,k):
                    phase[group] += amount * (-2)**(k-1)
    require(not open_h, 'odd number of H gates on a wire')
    deltas = {x:[] for x,y in pairs}
    residue = {}
    for term,value in phase.items():
        if not value%8:
            continue
        used = deltas.keys() & term
        if not used:
            residue[term] = value%8
        else:
            require(value%8 == 4 and len(used)==1, 'non-Fourier phase')
            x = used.pop()
            deltas[x].append(tuple(i for i in term if i!=x))
    defined = set(range(n+1))
    equations = []
    for x,y in pairs:
        rhs = deltas[x]
        require((y,) in rhs,'missing Hadamard link')
        rhs.remove((y,))
        require(all(defined.issuperset(m) for m in rhs),'non-triangular constraint')
        equations.append((y,rhs))
        defined.add(y)
    outputs = [[j for j in range(fresh) if v>>j&1] for v in bits]
    require(all(defined.issuperset(o) for o in outputs), 'live Fourier variable')
    return equations,outputs,residue


def evaluate(reference,system,start,one,times):
    """Over either the Boolean polynomial ring or parallel truth-table bitsets."""
    ref = list(start)
    for g,*qs in reference:
        u = one
        for i in qs[:-1]:
            u = times(u,ref[i])
        ref[qs[-1]] ^= u
    equations,outputs,residue = system
    variables = dict(enumerate([one]+start))
    def monomial(indices):
        v = one
        for j in indices:
            v = times(v,variables[j])
        return v
    zero = one ^ one
    for y,rhs in equations:
        value = zero
        for group in rhs:
            value ^= monomial(group)
        variables[y] = value
    phases = Counter()
    for group,amount in residue.items():
        phases[monomial(group)] += amount
    require(all(k==zero or v%8==0 for k,v in phases.items()), 'residual phase')
    for i,args in enumerate(outputs):
        value = zero
        for a in args:
            value ^= variables[a]
        require(value==ref[i], f'wire {i} mismatch')
    return ref


def verify(n, reference, ops, logical=None):
    system = path_system(n,ops)
    anfs = evaluate(reference,system,[frozenset([1<<i]) for i in range(n)],frozenset([0]),product)
    if logical is not None:
        size = 1<<len(logical)
        ones = (1<<size)-1
        inputs = [0]*n
        for j,i in enumerate(logical):
            span = 1<<j
            inputs[i] = (ones//((1<<span)+1))<<span
        evaluate(reference,system,inputs,ones,int.__and__)
    return len(system[0]),sum(map(len,anfs))


def adder_signature(n,ops):
    """Compute binary flattening rank from actual T/Tdg axes on formal paths."""
    from itertools import permutations
    live = [1<<i for i in range(n)]
    size = n
    parity = []
    for op,*q in ops:
        y = q[-1]
        if op == 'h':
            live[y] = 1<<size
            size += 1
        elif op == 'cx':
            live[y] ^= live[q[0]]
        elif op in ('t','tdg'):
            parity.append(live[y])
        else:
            require(False, 'unexpected adder instruction')
    rows = [0]*size
    for j,p in enumerate(parity):
        for i in range(size):
            if p>>i&1:
                rows[i] |= 1<<j
    require(all((a&b).bit_count()%2==0 for a in rows for b in rows), 'nonalternating')
    slices = [0]*size
    for i,j,k in combinations(range(size),3):
        if (rows[i]&rows[j]&rows[k]).bit_count()%2:
            for a,b,c in permutations((i,j,k)):
                slices[a] |= 1<<(size*b+c)
    pivots = {}
    for v in slices:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    r = len(pivots)
    require(2*r+1==len(parity)==79, 'rank and witness do not match')
    return r


def check_small(n,reference,ops):
    """Enumerate residual phases when Clifford corrections cancel nonlocally."""
    require(n<=10,'small enumeration width')
    eq,outputs,residue = path_system(n,ops)
    for input_bits in range(1<<n):
        values = {0:1}
        for i in range(n):
            values[i+1] = (input_bits>>i)&1
        for y,rhs in eq:
            values[y] = sum(all(values[i] for i in m) for m in rhs)%2
        total = sum(weight for m,weight in residue.items() if all(values[i] for i in m))
        require(total%8==0,'nonzero phase')
        expected = input_bits
        for g,*q in reference:
            if all(expected>>j&1 for j in q[:-1]):
                expected ^= 1<<q[-1]
        actual = sum((sum(values[i] for i in form)%2)<<j for j,form in enumerate(outputs))
        require(expected==actual,'small matrix mismatch')
