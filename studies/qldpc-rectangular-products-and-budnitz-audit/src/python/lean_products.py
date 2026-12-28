"""Bind the formal classical masks to the exact product witnesses."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
marker = '-- Concrete layer certificates\n'
file = ROOT/'lean/Products.lean'
items = json.loads((ROOT/'data/products.json').read_text())
records = list(map(json.loads,(ROOT/'results/products.jsonl').read_text().splitlines()))
suffix = ''
for t,r in zip(items,records,strict=True):
    name = 'p'+str(r['p'])+'d'+str(r['dZ'])
    middle = str(t['w']==8).lower()
    rev = str(t['sign']==-1).lower()
    mask = sum(1<<i for i in r['word'])
    d = t['d']
    suffix += f"""
def {name}H : Factor := ⟨{t['p']}, {t['shifts']}, {middle}⟩
def {name}S : Stripe := ⟨{rev}, {mask}, {r['anchor']}⟩

theorem {name}_pair : productWitnesses {name}H {name}S {d} := by
  apply sound
  decide +kernel

theorem {name}_score : {r['k']} * {d}^2 ≥ {65 if t['w']==6 else 150} * {r['n']} := by
  decide +kernel
#print axioms {name}_pair
"""
suffix += '\nend Products\n'
before,mark,after = file.read_text().partition(marker)
if not mark:
    raise ValueError('missing certificate section')
if '--write' in sys.argv:
    file.write_text(before+marker+suffix)
elif after != suffix:
    raise ValueError('Lean product masks differ')
print('Product masks:',len(items))
