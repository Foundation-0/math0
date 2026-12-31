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
  {field(offset,max(16,max(offset).bit_length()))}

{h}
theorem explicitCover : Covers {v} {k} {t} {b} blocks :=
  certify blocks hint offset sz{b} part{v}

theorem upper : C_le {v} {k} {t} {b} := ⟨blocks, explicitCover⟩
#print axioms explicitCover
#print axioms upper
end {name}
'''

root = Path(__file__).resolve().parent
groups = {'Coverings': ['19_9_6', '55_9_3'], 'Repairs': ['35_6_4'], 'Triples': ['47_8_3', '53_15_3', '45_14_3', '55_10_3'], 'Quads': ['31_8_4', '35_10_4'], 'Larger': ['62_14_3', '63_8_3'], 'Sixes': ['38_6_4'], 'Sevens': ['38_7_4'], 'Tens': ['38_10_4']}
header = (root/'lean/Coverings.lean').read_text().split('\nnamespace D')[0]
seen = set()
for mod, group in groups.items():
    files = []
    for key in group:
        f, = (root/'blocks').glob(key+'_*.txt')
        files.append(f)
        seen.add(f.name)
    generated = header + ''.join(gen(f) for f in files)
    target = root/'lean'/(mod+'.lean')
    if sys.argv[1:] == ['--emit', mod]:
        sys.stdout.write(generated)
        sys.exit(0)
    if not sys.argv[1:] and generated != target.read_text():
        sys.exit('The embedded data or theorem text differs in ' + mod)
if sys.argv[1:] or seen != {p.name for p in (root/'blocks').iterdir()}:
    sys.exit('Unknown module or unexpected block files')
print('All embedded data and theorem statements match')
