"""Match every named theorem to the build's kernel dependency report."""
from collections import Counter
from pathlib import Path
import re
import sys

source=Path('lean/CyclicChecks.lean').read_text()
if re.findall(r'^import .+$',source,re.M)!=['import Init']:
    raise ValueError('dependencies')
if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source):
    raise ValueError('untrusted declaration')
proofs=re.findall(r'^theorem (\w+)',source,re.M)
prints=re.findall(r'^#print axioms (\w+)',source,re.M)
if Counter(proofs)!=Counter(prints):
    raise ValueError('audit coverage')
log=Path(sys.argv[1]).read_text()
rows=re.findall(r"'(CyclicChecks\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
if len(set(name for name,_ in rows))!=len(proofs) or Counter(name.split('.')[-1] for name,_ in rows)!=Counter(proofs):
    raise ValueError('audit count')
print('theorem,axioms')
for name,ax in sorted(rows):
    if ax and set(ax.split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise ValueError(name)
    print(name,ax.replace(', ',' ') or 'none',sep=',')
