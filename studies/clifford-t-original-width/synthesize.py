"""Deterministic construction for Feynman's full-space QCLA unitaries."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import os

os.environ["CUDA_VISIBLE_DEVICES"] = ""
BASE = Path(__file__).resolve().parent
NAMES = ('qcla_adder_10', 'qcla_com_7')


def cube(out, w, a, b, c, orientation=1):
    """Add 4abc, translated by a freely chosen XOR form w."""
    for size in range(4):
        for subset in combinations((a, b, c), size):
            parity = w
            for x in subset:
                parity ^= x
            if parity:
                out[parity] += orientation * (-1 if size % 2 == 0 else 1)


def attach(out, common, a, b, offset):
    """The two terms at offset and offset^common will disappear."""
    sign = out[offset]
    if abs(sign) != 1 or out[offset ^ common] != -sign:
        raise ValueError('missing attachment edge')
    cube(out, offset, common, a, b, sign)


def emit(poly, reverse=False):
    """Group terms by pivot, visiting the closest pending parity on that pivot."""
    gates = []
    pending = {k: v for k,v in poly.items() if v}
    while pending:
        support = Counter(x for p in pending for x in p)
        pivot = min(support, key=lambda x: (-support[x], x))
        cur = frozenset([pivot])
        todo = {k for k in pending if pivot in k}
        while todo:
            p = min(todo, key=lambda k: (len(cur ^ k), sorted(k)))
            gates.extend(('cx', x, pivot) for x in sorted(cur ^ p))
            phase = pending.pop(p)
            if abs(phase) != 1:
                raise ValueError('non-unit term')
            gates.append(('t' if phase == 1 else 'tdg', pivot))
            todo.remove(p)
            cur = p
        gates.extend(('cx', x, pivot) for x in sorted(cur - {pivot}))
    return inverse(gates) if reverse else gates


def inverse(gates):
    return [({'t': 'tdg', 'tdg': 't'}.get(g,g), *qs) for g,*qs in reversed(gates)]


def atom(wire):
    return frozenset((wire,))


def make(name):
    comp = name == NAMES[1]
    n = 7 if comp else 10
    carry = ('c0 c1 d2 c3 d4 d5 c6' if comp else 'c0 c1 d2 c3 d4 d5 d6 c7 d8 c9').split()
    x = list(map(atom,carry))
    p = [atom(f'b{i}') for i in range(n)]
    d = [atom('a0')] + [atom(f'a{i}') ^ x[i-1] for i in range(1,n)]
    empty = frozenset()
    neg = [('x', f'a{i}') for i in range(n)] if comp else []
    prop = [('cx', f'a{i}', f'b{i}') for i in range(1,n)]
    setup = [('cx', f'a{i}', carry[i]) for i in range(1,n)]
    had = [('h', c) for c in carry]
    if comp:
        forward = []
        for i in range(7):
            poly = Counter()
            cube(poly, empty, p[i], x[i], d[i])
            if i in (3,5,6):
                j,k = {3:(1,'c2'), 5:(3,'c4'), 6:(3,'c5')}[i]
                attach(poly, x[i], x[j], atom(k), p[i])
            # Omitting every term independent of x_i only changes a control phase.
            if i < 6:
                block = {k:v for k,v in poly.items() if carry[i] in k}
                forward += [had[i]] + emit(block) + [had[i]]
            else:
                centre = [had[i]] + emit(poly) + [had[i]]
        return ([('h','c5')] + neg + prop + setup + forward + centre + inverse(forward)
                + inverse(setup[:-1]) + inverse(prop) + neg + [('x','c6')])

    layers = [Counter() for _ in range(n)]
    w = empty
    previous = None
    for i in range(10):
        if i == 7:
            continue
        poly = layers[i]
        if i != 5:
            anchor = p[i]
            cube(poly, w, anchor, x[i], d[i])
            if i in (3,9):
                attach(poly, x[i], x[i-2], atom('c'+str(i-1)), w ^ d[i])
        else:
            # At step 5, c7 is still in the Fourier basis. Split the tree
            # at c3 * c5 * x7, and keep the x7 branch live until step 7.
            anchor = atom('c5')
            cube(poly, w, anchor, x[3], x[7])
            attach(poly, x[3], x[5], atom('c4'), w ^ x[7])
            attach(poly, x[5], d[5], p[5], w ^ x[7] ^ atom('c4'))
            u = w ^ anchor ^ x[3]
            later = layers[7]
            for v in (u, u ^ x[7]):
                later[v] = poly.pop(v)
            attach(later, x[7], x[5], atom('c6'), u)
            attach(later, x[7], p[7], d[7], u ^ atom('c6'))
        if w:
            if poly[w] != -1 or previous[w] != 1:
                raise ValueError('chain mismatch')
            del poly[w], previous[w]
        w ^= anchor
        previous = poly
    gates = prop + setup + had
    for i,layer in enumerate(layers):
        gates += emit(layer) + [had[i]]
    # The benchmark deliberately remains byte-semantics specific at bit 9.
    gates += [('cx','b0','e')]
    gates += [('cx', f'b{i}', carry[i-1] if i != 9 else 'c8') for i in range(1,10)]
    return gates + [('cx','a0','e')] + prop


def render(name):
    wire_line = (BASE / 'reference' / 'qc' / (name+'.qc')).read_text().splitlines()[0]
    wires = wire_line.split()[1:]
    gates = make(name)
    qc = [wire_line, '.i ' + ' '.join(wires), '', 'BEGIN']
    qasm = ['OPENQASM 2.0;', 'include "qelib1.inc";', f'qreg q[{len(wires)}];']
    for g,*args in gates:
        qc.append(' '.join([{'cx':'tof','t':'T','tdg':'T*','x':'X','h':'H'}[g],*args]))
        qasm.append(g+' '+','.join(f'q[{wires.index(w)}]' for w in args)+';')
    return {'qc':'\n'.join(qc+['END','']), 'qasm':'\n'.join(qasm+[''])}


def write_files(directory):
    directory.mkdir(exist_ok=True, parents=True)
    for name in NAMES:
        for ext, content in render(name).items():
            (directory / f'{name}.{ext}').write_text(content)
        print(name, Counter(g[0] for g in make(name)))


if __name__ == '__main__':
    write_files(BASE/'circuits')
