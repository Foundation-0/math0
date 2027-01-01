"""CPU-only, deterministic full-space circuit constructors."""
import os
from collections import Counter
from itertools import combinations
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
HERE = Path(__file__).resolve().parent


def inverse(gates):
    conjugate = {'t':'tdg', 'tdg':'t', 's':'sdg', 'sdg':'s'}
    return [(conjugate.get(g, g), *args) for g, *args in reversed(gates)]


def parity_gates(raw):
    """Choose a parity accumulator and visit pending masks on it."""
    phases = {k:v % 8 for k,v in raw.items() if k and v % 8}
    instructions = [(), ('t',), ('s',), ('s','t'), ('z',), ('sdg','tdg'), ('sdg',), ('tdg',)]
    out = []
    while phases:
        frequency = Counter(x for term in phases for x in term)
        pivot = min(frequency, key=lambda p: (-frequency[p], p))
        start = frozenset([pivot])
        prev = start
        candidates = [p for p in phases if pivot in p]
        while candidates:
            now = min(candidates, key=lambda p:(len(p ^ prev), sorted(p)))
            out += [('cx', q, pivot) for q in sorted(prev ^ now)]
            out += [(g, pivot) for g in instructions[phases.pop(now)]]
            candidates.remove(now)
            prev = now
        out += [('cx', q, pivot) for q in sorted(prev ^ start)]
    return out


def atoms(*names):
    return [frozenset([x]) for x in names]


def sphere(poly, offset, edges, sign):
    """Translate the seven-term CCZ by a parity and retain the offset term."""
    for size in range(4):
        for part in combinations(edges, size):
            term = offset
            for v in part:
                term ^= v
            poly[term] += sign if size % 2 else -sign


def products(target, pairs, relative=False):
    """XOR products into a single target, sharing one edge per extra pair."""
    t = frozenset([target])
    phase = Counter()
    shift, sign = frozenset(), 1
    for i, (a,b) in enumerate(pairs):
        if i:
            choices = [x for x in phase if target not in x and x and
                       abs(phase[x]) == 1 and phase[x^t] == -phase[x]]
            shift = min(choices, key=lambda x:(len(x),sorted(x)))
            sign = phase[shift]
        sphere(phase, shift, (a,b,t), sign)
    if relative:
        phase = {p:k for p,k in phase.items() if target in p}
    return [('h',target)] + parity_gates(phase) + [('h',target)]


def adder8():
    # B_i holds x_i = A_i + B_i.  Odd A wires hold A_i + even carry.
    out = [('cx', f'a{i}', f'b{i}') for i in range(8)]
    reverse = []
    for i in range(0,8,2):
        odd = i + 1
        prev = f'c{i-1}'
        a, b = atoms(f'a{i}', f'b{i}')
        temp = f'a{odd}'
        dest = f'c{odd}' if odd < 7 else 'z'
        if i:
            a ^= frozenset([prev])
        # Compute even carry directly on temp, accounting for dirty prev.
        stage = [('cx', temp, dest), ('cx', f'a{i}', temp)]
        stage += products(temp, [(a,b)], True)
        out.extend(stage)
        pairs = [atoms(temp, f'b{odd}')]
        if i:
            pairs.append(atoms(prev, f'd{odd}' if odd < 7 else 'c7'))
        if odd == 7:
            pairs.append(atoms('c3','e5'))
        carry = products(dest, pairs, odd < 7)
        out.extend(carry)
        # Undo each carry calculation before destroying either control.
        body = inverse(carry) if odd < 7 else []
        body.append(('cx', temp, f'b{odd}'))
        body.extend(inverse(stage[1:]))
        body.append(('cx', temp, f'b{odd}'))
        if odd < 7:
            body.append(('cx', temp, dest))
        if i:
            body.append(('cx', prev, f'b{i}'))
        reverse = body + reverse
    return out + reverse


def csla():
    x0, x1, x2, cin, r0, r1, r2, c0, c1, c2, a0, a1, a2, p, q = atoms(
        'b0','b1','b2','cin','d0','e1','e2','c0','c1','c2','a0','a1','a2','d1','d2')
    # D0, E1 and E2 carry the XOR of the two carry branches.
    seq = [('cx',f'a{i}',f'b{i}') for i in range(3)]
    seq += [('cx','b0','d0'),('cx','b0','c0')]
    seq += [('cx',f'a{i}',f'c{i}') for i in range(3)]
    phase = Counter()
    sphere(phase, frozenset(), (x0,c0,a0), 1)
    del phase[x0]  # cancelled by -x0 in the next block
    seq += [('h','c0')] + parity_gates(phase) + [('h','c0')]

    w = x0
    phase = Counter()
    sphere(phase, w, (x1, c1, a1^c0), 1)
    sphere(phase, w^c1, (x1,r0,r1), 1)
    del phase[w]
    w ^= a1^c0
    del phase[w]
    seq += [('h','c1'),('h','e1')] + parity_gates(phase) + [('h','e1'),('h','c1')]

    phase = Counter()
    sphere(phase, w, (x2,c2,a2^c1), 1)
    sphere(phase, w^c2, (x2,r1,r2), 1)
    del phase[w]
    w ^= a2^c1
    del phase[w], phase[w^c2]
    seq += [('h','c2'),('h','e2')] + parity_gates(phase) + [('h','e2')]
    seq += [('cx','c0','b1'),('cx','c1','b2'),('cx','d0','d1'),('cx','e1','d2')]

    phase = Counter()
    sphere(phase,w,(cin,c2,r2),1)
    del phase[w],phase[w^c2]
    sphere(phase,w^r2,(cin,p,x1),1)
    sphere(phase,w^r2^p,(cin,q,x2),1)
    seq += [('h','b1'),('h','b2')] + parity_gates(phase)
    seq += [('h','b2'),('h','b1'),('h','c2')]
    seq += [('cx','c1','e1'),('cx','c2','e2'),('cx','b1','d1'),
            ('cx','b2','d2'),('cx','c0','d0'),('cx','cin','b0')]
    return seq


def qcla_mod():
    g = ['d0','d1','d2','c3','d4','d5','e']
    setup = [('cx', f'a{i}', f'b{i}') for i in range(7)]
    setup += [('cx', f'a{i}', v) for i,v in enumerate(g)]
    def stage(i, actual, to=None):
        t = g[i] if to is None else to
        d,x = atoms(f'a{i}', f'b{i}')
        if i or actual:
            d ^= frozenset([g[i-1]])
        pairs = [(d,x)]
        if i==3:
            pairs.append(atoms('c2','d1'))
        elif i==5:
            pairs.append(atoms('c4','c3'))
        elif i==6:
            pairs.append(atoms('c5','c3'))
        if actual and i in (1,3):
            pairs.append(atoms('e','c0' if i==1 else 'c1'))
        # Use d (never x) to shift every extra cube. Only the residual
        # of the primary product depends on x and it vanishes when d=0.
        phase = Counter()
        y = frozenset([t])
        for j,(a,b) in enumerate(pairs):
            offset = [frozenset(),d,d^pairs[1][0] if len(pairs)>1 else d][j]
            sphere(phase,offset,(a,b,y),1)
        if i==6:
            # Choose c5 as the first control.  Both sides have the same
            # +c5 coefficient and the second side is applied in reverse.
            phase = Counter()
            sphere(phase,frozenset(),(*pairs[1],y),1)
            sphere(phase,pairs[1][1],(*pairs[0],y),1)
            del phase[pairs[1][0]]
        if i<6 and to is None:
            phase = {p:k for p,k in phase.items() if t in p}
        return [('h',t)] + parity_gates(phase) + [('h',t)]
    def side(u):
        seed = {0:'b0',1:'c0',3:'c1'} if u else {}
        provisional = []
        for i in range(6):
            provisional += stage(i,False)
            if i in seed:
                provisional.append(('cx',seed[i],g[i]))
        actual = []
        for i in range(5):
            actual += stage(i,True)
        # The inverse provisional stage 0 and actual stage 0 are adjacent.
        # Their phase difference has just four odd coefficients.
        t,a,x,e = atoms('d0','a0','b0','e')
        w = t^a
        boundary = [('h','d0')] + parity_gates(
            {w:1,w^x:-1,w^e:-1,w^x^e:1}) + [('h','d0')]
        k = len(stage(0,False))
        l = len(stage(0,True))
        return provisional + stage(6,False) + inverse(provisional[k:]) + boundary + actual[l:]
    center = stage(5,True,to='b6')
    for i in range(7):
        center += [('cx',g[i-1],f'b{i}'),('cx',f'a{i}',f'b{i}'),('x',f'b{i}')]
    return setup + side(1) + center + inverse(side(0)) + inverse(setup)


def source(name):
    """Read the NCT subset of the pinned Hamming files."""
    text = (HERE/'reference'/f'{name}.qc').read_text().splitlines()
    rows = [x.split() for x in text[text.index('BEGIN')+1:text.index('END')] if x.strip()]
    out = []
    while rows:
        row = rows.pop(0)
        if row[0]=='H':
            diag,back = rows[:2]
            del rows[:2]
            if diag[0] not in ('Z','Zd') or back!=row or diag[-1]!=row[-1]:
                raise ValueError('unexpected source block')
            out.append(''.join(diag[1:]))
        elif row[0]=='tof' and len(row)==3:
            out.append(''.join(row[1:]))
        else:
            raise ValueError('unexpected source gate')
    return ' '.join(out)


def clifford_repair(ops, stop, controls):
    """Factor the sign defect over the available Boolean wire values.
    A 4-T relative Toffoli with conjugate target S gates leaves (-1)^(abt).
    Insert Z or CZ on intermediate values to make the net sign +1."""
    d = {a:sum(1<<j for j in range(1<<len(controls)) if (j>>i)&1)
         for i,a in enumerate(controls)}
    basis = {}
    def reduce(v, keys):
        while v and v.bit_length() in basis:
            other, support = basis[v.bit_length()]
            v ^= other
            keys ^= support
        return v,keys
    def extend(i):
        for size in (1,2):
            for group in combinations(controls,size):
                col = d[group[0]] & d[group[-1]]
                v,keys = reduce(col,{(i,*group)})
                if v:
                    basis[v.bit_length()] = v,keys
    err = 0
    extend(0)
    for i,g in enumerate(ops[:stop]):
        t = g[-1]
        if t not in d:
            continue
        if len(g)==1:
            d[t] ^= (1<<(1<<len(controls)))-1
        elif len(g)==2:
            d[t] ^= d[g[0]]
        else:
            p = d[g[0]] & d[g[1]]
            err ^= d[t] & p
            d[t] ^= p
            extend(i+1)
    defect,repair = reduce(err,set())
    if defect:
        raise ValueError('unrepaired sign')
    result = {}
    for i,*args in sorted(repair):
        block = result.setdefault(i,[])
        if len(args)==1:
            block.append(('z',args[0]))
        else:
            a,b = args
            block += [('s',a),('s',b),('cx',a,b),('sdg',b),('cx',a,b)]
    return result


def ham_low():
    # Keep the dirty bit 0 across two pairs of uses. Update its encoded
    # product whenever one of its factors has changed.
    text = source('ham15-low')
    text = text.replace('mn0 kf lk mh nk lm mn0','kf lk mh nk lm ln0')
    text = text.replace('0on lm0 nk','0on nk').replace('ma lom mh','ma m0 lom m0 mh')
    text = text.replace('og lm0 0no','og 0no')
    ops = text.split()
    controls = 'lmno01'
    repair = clifford_repair(ops,ops.index('ko'),controls)
    seq = []
    for i,g in enumerate(ops):
        seq.extend(repair.get(i,[]))
        t = g[-1]
        if len(g)==2:
            seq.append(('cx',*g))
        elif t in controls:
            seq += [('sdg',t)] + products(t,[atoms(*g[:2])],True) + [('s',t)]
        elif g in ('lmi','0ok'):
            phase = Counter()
            w = frozenset(['l'])
            sphere(phase, frozenset() if g=='lmi' else w, atoms(*g), 1)
            del phase[w]
            seq += [('h',t)] + parity_gates(phase) + [('h',t)]
        else:
            raise ValueError('unhandled payload')
    return seq


def ham_med():
    # Controls l,m,n,o,0,1 form a six-bit permutation. The first run
    # accumulates on a..k, followed by a purely linear tail. See README.
    ops = (
        'oj no lm1 1n0 0oe 1n0 ol mo1 mno lon 1n0 0ob ok lm1 10 0no 10 '
        'la na lc nc fa 0of fa ml ja loj ja ml nm moc nm oc ln0 dc 0od dc '
        'm lm1 1n0 lm1 m om 0n nl lmn nl lon nol nl lmn nl 0n '
        'nl lm1 nl 1l0 nl lm1 nl 0og nl 1l0 nl 10 lm1 10 0oh 1n0 lm1 oj '
        '0k ln0 0k 0om ln0 lm1 1n0 kj 0ok kj la na lc nc '
        'lmo 10 0oi 10 1n0 lm1 on'
    ).split()
    controls = 'lmno01'
    repair = clifford_repair(ops,len(ops),controls)
    seq = []
    def had(wires):
        seq.extend(('h',t) for t in wires)
    # Keep the following seven controls-on-o operations as one phase
    # polynomial, with shared boundaries in the Fourier basis.
    targets = 'afjcdghk'
    masks = {'f':'fa', 'j':'ja', 'c':'c', 'd':'dc', 'g':'g', 'h':'h', 'k':'kj'}
    active = False
    w = frozenset()
    for i,g in enumerate(ops):
        seq.extend(repair.get(i,[]))
        t = g[-1]
        if len(g)==1:
            seq.append(('x',t))
        elif len(g)==2:
            if g in ('fa','ja','dc','kj'):
                continue # fanout is absorbed into the masks
            if active and t in targets:
                a = g[0]
                seq += [('s',a),('s',t),('cx',a,t),('sdg',t),('cx',a,t)]
            else:
                seq.append(('cx',*g))
        elif t in controls:
            seq += [('sdg',t)] + products(t,[atoms(*g[:2])],True) + [('s',t)]
        elif t in ('e','b','i'):
            seq += products(t,[atoms(*g[:2])])
        else:
            if t=='f':
                had(targets)
                active = True
            phase = Counter()
            a,o = atoms(*g[:2])
            v = frozenset(masks[t])
            sphere(phase,w,(a,o,v),1)
            if t!='f':
                del phase[w],phase[w^o]
            w ^= v
            if t!='k':
                del phase[w],phase[w^o]
            seq += parity_gates(phase)
            if t=='k':
                had(targets[::-1])
                active = False
    seq.extend(repair.get(len(ops),[]))
    original = source('ham15-med').split()
    seq.extend(('cx',*g) for g in original[original.index('mn'):])
    return seq


def mod_mult():
    # a,b,c = x0,x1,x2.  d = t+u+a+c, v = u+c.
    a,b,c,p,q,r,s,t,u = 'x0 x1 x2 y0 y1 y2 y3 y4 y5'.split()
    seq = [('cx',u,t),('cx',a,t),('cx',c,t),('cx',c,u),
           ('cx',s,p),('cx',s,r),('cx',r,p),('cx',u,s)]
    phase = Counter()
    A,B,C,D,Q,Y = atoms(a,b,c,t,r,u)
    sphere(phase,A,(A,C,Y),1)
    phase = {k:v for k,v in phase.items() if Y<=k}
    seq += [('h',u)] + parity_gates(phase) + [('h',u),('cx',u,s)]
    phase = Counter()
    sphere(phase,D,(B,Y,Q),-1)
    del phase[D],phase[D^B]
    seq += [('h',r)] + parity_gates(phase) + [('h',r)]
    phase = Counter()
    sphere(phase,A,(A,C,Y),-1)
    phase = Counter({k:v for k,v in phase.items() if Y<=k})
    sphere(phase,frozenset(),(B,D,Y),-1)
    del phase[D],phase[D^B]
    seq += [('h',u)] + parity_gates(phase) + [('h',u)]
    seq += [('cx',r,p),('cx',u,s),('cx',s,q),('cx',c,u),('cx',b,u),
            ('cx',b,r),('cx',b,p),('cx',t,p),('x',p)]
    return seq


def ripple():
    rows = (HERE/'reference'/'rc_adder_6.qc').read_text().splitlines()
    seq = []
    i = 0
    for row in rows[rows.index('BEGIN')+1:rows.index('END')]:
        if not row.strip():
            continue
        g,*q = row.split()
        if g in ('Z','Zd'):
            block = products(q[-1],[atoms(*q[:2])],i!=5)
            seq += inverse(block) if i>5 else block
            i += 1
        elif g!='H':
            seq.append(('cx' if g=='tof' else 'x',*q))
    return seq


def ham_high():
    pending = source('ham15-high').split()
    groups = []
    while pending:
        first = []
        while pending[0][-1].isdigit():
            first.append(pending.pop(0))
        body = pending.pop(0)
        if first[::-1]!=pending[:len(first)]:
            raise ValueError('bad uncompute')
        del pending[:len(first)]
        groups.append((first,body))
    # Pair adjacent bodies with a common stable control and output. The
    # inverse sign cancels all phases independent of their dirty control.
    paired = {}
    for i in range(len(groups)-1):
        if i in paired:
            continue
        a,u = groups[i]
        b,v = groups[i+1]
        if a and b and u==v and u[0]=='0' and u[1] not in ''.join(b):
            paired[i],paired[i+1] = 1,-1
    out = []
    for i,(prefix,body) in enumerate(groups):
        p = []
        for g in prefix:
            p += products(g[2],[atoms(*g[:2])],True)
        out.extend(p)
        if i in paired:
            terms = Counter()
            sphere(terms,frozenset(),atoms(*body),paired[i])
            h = ('h',body[2])
            if paired[i]==1:
                out.append(h)
            out += parity_gates({k:v for k,v in terms.items() if '0' in k})
            if paired[i]==-1:
                out.append(h)
        elif len(body)==3:
            out += products(body[2],[atoms(*body[:2])])
        else:
            out.append(('cx',*body))
        out.extend(inverse(p))
    return out


BUILDERS = {'ham15-high':ham_high, 'mod_mult_55':mod_mult, 'rc_adder_6':ripple, 'ham15-med':ham_med, 'ham15-low':ham_low, 'qcla_mod_7':qcla_mod, 'adder_8':adder8, 'csla_mux_3':csla}


def render(name):
    head = next(s for s in (HERE/'reference'/f'{name}.qc').read_text().splitlines()
                if s.startswith('.v '))
    wires = head.split()[1:]
    seq = BUILDERS[name]()
    qc = [head, '.i '+' '.join(wires), '', 'BEGIN']
    qasm = ['OPENQASM 2.0;', 'include "qelib1.inc";', f'qreg q[{len(wires)}];']
    for op, *args in seq:
        opcode = {'cx':'tof', 'tdg':'T*', 'sdg':'P*','s':'P'}.get(op, op.upper())
        qc.append(' '.join((opcode,*args)))
        qasm.append(op+' '+','.join(f'q[{wires.index(w)}]' for w in args)+';')
    return {'qc':'\n'.join(qc+['END','']), 'qasm':'\n'.join(qasm+[''])}


def write_files(location):
    location.mkdir(exist_ok=True, parents=True)
    for name, func in BUILDERS.items():
        for ext, data in render(name).items():
            (location/f'{name}.{ext}').write_text(data)
        print(name, dict(Counter(x[0] for x in func())))


if __name__ == '__main__':
    write_files(HERE/'circuits')
