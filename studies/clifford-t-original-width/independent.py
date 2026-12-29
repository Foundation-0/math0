"""Independent DotQC checker via multi-terminal decision diagrams."""
from functools import cache
from pathlib import Path
import os

os.environ['CUDA_VISIBLE_DEVICES'] = ''
ROOT = Path(__file__).resolve().parent


class Diagrams:
    def __init__(self):
        self.nodes = [(10**9,t,t) for t in range(8)]
        self.unique = {}

    def split(self,i,lo,hi):
        if lo==hi:
            return lo
        if i >= min(self.nodes[lo][0],self.nodes[hi][0]):
            raise ValueError('unordered DD')
        key = i,lo,hi
        if key not in self.unique:
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    @cache
    def op(self,f,u,v):
        if u<8 and v<8:
            if f == 'sign':
                if u not in (0,4):
                    raise ValueError('non-classical H output')
                return u//4
            return {'^':u^v,'&':u&v,'+':(u+v)%8,'-':(u-v)%8,'*':(u*v)%8}[f]
        iu,lu,hu = self.nodes[u]
        iv,lv,hv = self.nodes[v]
        first = min(iu,iv)
        if iu > first:
            lu = hu = u
        if iv > first:
            lv = hv = v
        return self.split(first,self.op(f,lu,lv),self.op(f,hu,hv))

    @cache
    def restrict(self,u,label,value):
        k,lo,hi = self.nodes[u]
        if k > label:
            return u
        if k == label:
            return (lo,hi)[value]
        return self.split(k,self.restrict(lo,label,value),self.restrict(hi,label,value))

    def simulate(self,path,input_h):
        lines = path.read_text('ascii').splitlines()
        ordering = next(r.split()[1:] for r in lines if r.startswith('.v '))
        if len(set(ordering)) != len(ordering):
            raise ValueError('bad wire declarations')
        q = {name:self.split(2*i+1,0,1) for i,name in enumerate(ordering)}
        code = [r.split() for r in lines[lines.index('BEGIN')+1:lines.index('END')]
                if r.strip() and not r.startswith('#')]
        if input_h is not None:
            code.insert(0,['H',input_h])
        phase = 0
        opened = {}
        for g,*args in code:
            w = args[-1]
            if g == 'H':
                # Defer the sign from the first H to the second H.
                label = 2*ordering.index(w)
                var = self.split(label,0,1)
                if w not in opened:
                    opened[w], q[w] = q[w], var
                    continue
                if (q[w] != var or any(self.restrict(v,label,0)!=v for k,v in q.items() if k!=w)
                        or any(self.restrict(old,label,0)!=old for old in opened.values())):
                    raise ValueError('leaking Fourier bit')
                low,high = [self.restrict(phase,label,z) for z in range(2)]
                change = self.op('sign', self.op('-',high,low),0)
                q[w] = self.op('^',opened.pop(w),change)
                phase = low
            elif g in ('tof','X','CNOT'):
                delta = 1
                for control in args[:-1]:
                    delta = self.op('&',delta,q[control])
                q[w] = self.op('^', q[w], delta)
            else:
                coeff = {'T':1,'T*':7,'P':2,'P*':6,'S':2,'S*':6,'Z':4,'Zd':4}[g]
                mask = 1
                for a in args:
                    mask = self.op('&',mask,q[a])
                phase = self.op('+', phase,self.op('*',mask,coeff))
        if opened:
            raise ValueError(f'nonempty terminal frame: {opened.keys()}')
        return ordering,q,phase

    def check(self,name,ref,candidate,input_h=None):
        a = self.simulate(ref,input_h)
        b = self.simulate(candidate,input_h)
        if a != b or a[-1]!=0:
            raise ValueError(f'{name} decision diagram mismatch')
        print(f'{name} DD PASS, {len(a[0])} unrestricted inputs, {len(self.nodes)} nodes, phase 0')
        self.restrict.cache_clear()
        self.op.cache_clear()


if __name__=='__main__':
    for item,basis in [('qcla_adder_10',None),('qcla_com_7','c5')]:
        Diagrams().check(item,ROOT/'reference'/'qc'/f'{item}.qc',ROOT/'circuits'/f'{item}.qc',basis)
    for item in ['adder_8']:
        Diagrams().check(item,ROOT/'other'/'reference'/f'{item}.qc',ROOT/'other'/'circuits'/f'{item}.qc')
