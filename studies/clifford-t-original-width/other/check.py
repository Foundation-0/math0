"""Exhaustive exact packed verifier. No import of the circuit generator."""
import hashlib
import os
import re
import sys
from collections import Counter
from itertools import chain
from pathlib import Path

os.environ['CUDA_VISIBLE_DEVICES'] = ''
HERE = Path(__file__).resolve().parent
HASHES = {
    'ham15-high':'600736d41b08af7ab2fdec1f224ba33704c6b3863fd84090f0fb5275ca769812',
    'mod_mult_55':'353063b69de6db4c1902611c2480fa47851a9a5ec946bc7747161ccae4d8121f',
    'rc_adder_6':'1e9ec1c095cfe62143259c58e76f9494fa21ad248d5dd60ec0dce4f68aa1d246',
    'ham15-med':'f542c1d7363ce0955e285823468de84270fe8c2b7fb262be0ed190277c551b95',
    'ham15-low':'8894bfbebc21b42bcf473bea53225c7f6a9b30ac58f43ee67e319c8c08e1c77e',
    'qcla_mod_7':'296f126942aeecb75fa4a34deced6dde6cee9bc1db3608c8a11577424ca9829b',
    'csla_mux_3':'c7efd4da4994e05dc1f8e797ae26090cb3d8e626338dc93db5ab7d3d0eb64de0',
    'adder_8':'a1853896f8f51ed4829fc8d0d529fc727c4988dd19740644af40c8ba0763cb5a',
}
PHASE = {'t':1, 'tdg':-1, 's':2, 'sdg':-2, 'z':4}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_qc(filename, reference=False):
    rows = [s.split() for s in filename.read_text().splitlines()
            if s.strip() and not s.startswith('#')]
    require(rows[0][0] == '.v', 'missing wire order')
    wires = rows[0][1:]
    require(len(set(wires)) == len(wires), 'repeated wire')
    if not reference:
        require(rows[1:3] == [['.i', *wires], ['BEGIN']], 'qc interface')
    first = rows.index(['BEGIN'])
    require(rows[-1] == ['END'], 'missing END')
    gates = []
    for name, *args in rows[first+1:-1]:
        require(len(set(args)) == len(args), 'repeated operand')
        gate = {'tof':'cx','H':'h','T':'t','T*':'tdg','X':'x',
                'P':'s','P*':'sdg','Z':'z','Zd':'zd'}[name]
        if reference and gate in ('z','zd'):
            gate = 'ccz'
        n = {'cx':2,'ccz':3}.get(gate,1)
        require(len(args)==n, 'arity')
        gates.append((gate,*(wires.index(a) for a in args)))
    return wires, gates


def read_qasm(filename, n):
    rows = filename.read_text().splitlines()
    require(rows[:3]==['OPENQASM 2.0;', 'include "qelib1.inc";', f'qreg q[{n}];'],
            'unexpected OpenQASM header')
    gates = []
    for row in rows[3:]:
        match = re.fullmatch(r'(cx|h|t|tdg|s|sdg|x|z) q\[(\d+)\](?:,q\[(\d+)\])?;', row)
        require(match is not None, 'OpenQASM dialect')
        g, a, b = match.groups()
        args = [int(a)] + ([] if b is None else [int(b)])
        require((len(args) == (2 if g=='cx' else 1)) and max(args)<n and
                len(set(args))==len(args), 'invalid operand')
        gates.append((g,*args))
    return gates


def classical(gates):
    """Fold the source Hadamards through disjoint gates. Every CCZ must
    have exactly one active H frame. CX cannot touch a Fourier wire."""
    live = set()
    out = []
    for gate, *args in gates:
        if gate == 'h':
            live.symmetric_difference_update(args)
        elif gate == 'ccz':
            targets = live.intersection(args)
            require(len(targets)==1, 'ambiguous Toffoli frame')
            target = targets.pop()
            out.append(('xor', target, [tuple(x for x in args if x!=target)], []))
        else:
            require(gate in ('cx','x') and live.isdisjoint(args), 'source Clifford frame')
            out.append(('xor', args[-1], [tuple(args[:-1])], []))
    require(not live, 'source has open frames')
    return out


def mobius(values, controls, modulus):
    """Unique square-free multilinear polynomial over Z/modulus."""
    v = list(values)
    for i in range(len(controls)):
        for j in range(len(v)):
            if (j>>i)&1:
                v[j] = (v[j] - v[j^(1<<i)]) % modulus
    return [(coef, tuple(x for i,x in enumerate(controls) if (j>>i)&1))
            for j,coef in enumerate(v) if coef]


def decode_block(target, interior):
    # Exact local sum of the two Walsh paths, including their common phase.
    controls = sorted(set(chain.from_iterable(g[1:] for g in interior)) - {target})
    require(len(controls)<=10, 'block too wide')
    toggles, phases = [], []
    for mask in range(1<<len(controls)):
        phi = []
        for y in (0,1):
            x = {q:(mask>>i)&1 for i,q in enumerate(controls)}
            x[target] = y
            old = x.copy()
            w = 0
            for op,*a in interior:
                if op == 'cx':
                    x[a[1]] ^= x[a[0]]
                else:
                    w += PHASE[op]*x[a[0]]
            require(x==old,'nonidentity parity network')
            phi.append(w%8)
        delta = (phi[1]-phi[0])%8
        require(delta in (0,4), 'residual superposition')
        toggles.append(delta//4)
        phases.append(phi[0])
    return ('xor',target,[p for c,p in mobius(toggles,controls,2)],
            mobius(phases,controls,8))


def decode(gates):
    result = []
    i = 0
    while i<len(gates):
        op,*args = gates[i]
        if op in ('cx','x'):
            result.append(('xor',args[-1],[tuple(args[:-1])],[]))
            i += 1
        elif op == 'h':
            j = i+1
            while j<len(gates) and gates[j][0]!='h':
                j += 1
            require(j<len(gates) and gates[j]==gates[i], 'unclosed Walsh block')
            result.append(decode_block(args[0],gates[i+1:j]))
            i = j+1
        else:
            raise ValueError('unexpected external phase')
    return result


def evaluate(program, start, all_ones):
    x = list(start)
    w = [0,0,0]
    def conjunction(indices):
        z = all_ones
        for q in indices:
            z &= x[q]
        return z
    for _,target,terms,phase in program:
        for coeff,mask in phase:
            y = conjunction(mask)
            for i in range(3):
                if (coeff>>i)&1:
                    carry = y
                    for j in range(i,3):
                        w[j],carry = w[j]^carry, w[j]&carry
        for mask in terms:
            x[target] ^= conjunction(mask)
    return x,w


def path_sum(gates, initial, ones):
    """Propagate all open Fourier variables. For a matched H, exactly
    sum the two incoming amplitudes and require a computational output."""
    branches = {0:(initial.copy(), [0,0,0])}
    live = set()
    for gate,*args in gates:
        q = args[-1]
        bit = 1<<q
        if gate == 'h':
            if q not in live:
                live.add(q)
                for mask, (x,w) in list(branches.items()):
                    y = x.copy()
                    y[q] = ones
                    branches[mask|bit] = (y,[w[0], w[1], w[2]^x[q]])
                    x[q] = 0
            else:
                live.remove(q)
                for mask in list(branches):
                    if mask & bit:
                        continue
                    x,w = branches[mask]
                    y,v = branches.pop(mask|bit)
                    require(x[q]==0 and y[q]==ones and x[:q]==y[:q] and x[q+1:]==y[q+1:],
                            'mismatched Fourier paths')
                    require(w[:2]==v[:2], 'nonclassical relative phase')
                    x[q] = w[2]^v[2]
        else:
            for x,w in branches.values():
                if gate == 'cx':
                    x[q] ^= x[args[0]]
                elif gate == 'x':
                    x[q] ^= ones
                else:
                    for i in range(3):
                        if PHASE[gate]>>i & 1:
                            carry = x[q]
                            for j in range(i,3):
                                carry,w[j] = carry&w[j],carry^w[j]
    require(not live and branches.keys()=={0}, 'open Fourier variables')
    return branches[0]


def exhaustive(n, source, candidate):
    # Wire i is bit i of the input number. Partition to bound peak memory.
    low = min(19,n)
    ones = (1<<(1<<low))-1
    patterns = []
    for i in range(low):
        v = ((1<<(1<<i))-1) << (1<<i)
        for j in range(i+1,low):
            v |= v << (1<<j)
        patterns.append(v)
    program = decode(candidate) if n>20 else None
    for high in range(1<<(n-low)):
        init = patterns+[ones if (high>>i)&1 else 0 for i in range(n-low)]
        expected, _ = evaluate(source, init, ones)
        actual, phase = (evaluate(program, init, ones) if program is not None
                         else path_sum(candidate, init, ones))
        for q,(a,b) in enumerate(zip(expected,actual)):
            if a!=b:
                bad = a^b
                raise ValueError(f'wire {q}, input {(high<<low)+((bad&-bad).bit_length()-1)}')
        require(not any(phase), f'nonzero phase in chunk {high}')


def main():
    root = Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'circuits'
    for name,expected in HASHES.items():
        ref = HERE/'reference'/f'{name}.qc'
        require(digest(ref)==expected, 'reference SHA-256')
        wires, original = read_qc(ref, True)
        n = len(wires)
        qc, qasm = (root/f'{name}.{ext}' for ext in ('qc','qasm'))
        w, gates = read_qc(qc)
        require(w==wires and gates==read_qasm(qasm,n), 'interface or gate-list mismatch')
        exhaustive(n,classical(original),gates)
        counts = Counter(g[0] for g in gates)
        print(f'{name} n={n} T={counts["t"]+counts["tdg"]} CX={counts["cx"]} '
              f'EXACT permutation and phase on {1<<n} states')
        print('qc',digest(qc),'qasm',digest(qasm))


if __name__=='__main__':
    main()
