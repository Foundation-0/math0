"""Recreate the Lean data and theorems from the plain-text blocks."""
from pathlib import Path
import itertools
import math
import sys


def field(values,w,offset=0):
    if len(values)<=1024:
        packed=sum(x<<(w*i) for i,x in enumerate(values))
        return f'field 0x{packed:x} {w} (Nat.sub i {offset})'
    m=len(values)//2
    return f'(bif Nat.ble {offset+m} i then {field(values[m:],w,offset+m)} else {field(values[:m],w,offset)})'


def gen(f):
    v,k,t,b=map(int,Path(f).stem.split('_'))
    name=f'D{v}_{k}_{t}'
    bs=[tuple(map(int,s.split())) for s in Path(f).read_text().splitlines()]
    indices=[None]*math.comb(v,t)
    for j,block in enumerate(bs):
        for x in itertools.combinations(block,t):
            rank=sum(math.comb(a,d+1) for d,a in enumerate(x))
            indices[rank]=j
    masks=[sum(1<<a for a in block) for block in bs]
    offset=[math.comb(i,d+1) for d in range(t) for i in range(v)]
    h=f'noncomputable def sizeOK (j : Nat) := Nat.beq (weight (blocks j) {v}) {k}\n'
    prev=min(320,b)
    h+=f'theorem sz{prev} : every sizeOK {prev} = true := by decide +kernel\n'
    while prev<b:
        now=min(prev+320,b)
        h+=f'theorem sz{now} : every sizeOK {now} = true := extend (m := {now-prev}) sz{prev} (by decide +kernel)\n'
        prev=now
    top=v
    while math.comb(top,t)>5000:top-=1
    h+=f'theorem part{top} : scan blocks hint offset {b} {t} {top} 0 [] = true := by decide +kernel\n'
    for i in range(top,v):
        h+=f'theorem part{i+1} : scan blocks hint offset {b} {t} {i+1} 0 [] = true :=\n  stepScan (by decide +kernel) part{i}\n'
    return f'''
namespace {name}

def blocks (i : Nat) : Nat := {field(masks,v)}
def hint (i : Nat) : Nat := {field(indices,b.bit_length())}
def offset (d x : Nat) : Nat :=
  let i := Nat.add (Nat.mul d {v}) x
  {field(offset,16)}

{h}
theorem explicitCover : Covers {v} {k} {t} {b} blocks :=
  certify blocks hint offset sz{b} part{v}

theorem upper : C_le {v} {k} {t} {b} := ⟨blocks, explicitCover⟩
#print axioms explicitCover
#print axioms upper
end {name}
'''

root = Path(__file__).resolve().parent
source = (root / 'lean' / 'Coverings.lean').read_text(encoding='utf8')
header = source[:source.index('\nnamespace D')]
generated = header + ''.join(gen(f) for f in sorted((root / 'blocks').glob('*.txt')))
if sys.argv[1:] == ['--emit']:
    sys.stdout.write(generated)
elif generated != source:
    sys.exit('The embedded data or theorem text differs')
else:
    print('The Lean data and theorem text match the block files')
