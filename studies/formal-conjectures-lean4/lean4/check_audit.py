"""Check public theorem coverage, axiom closure and proof source hygiene."""
from pathlib import Path
import re

folder = Path(__file__).parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
public = set()
for path in folder.glob('*.lean'):
    source = path.read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', source):
        raise ValueError(f'prohibited token in {path.name}')
    for name in re.findall(r'^theorem\s+(\S+)', source, re.M):
        namespace = re.search(r'^namespace\s+(\S+)', source, re.M)
        if namespace is None:
            raise ValueError(f'missing namespace for {name}')
        public.add(f'{namespace[1]}.{name}')

text = (folder / 'AXIOM_AUDIT.txt').read_text()
record = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
if record.sub('', text).strip():
    raise ValueError('unexpected axiom audit output')
seen = set()
for name, content in record.findall(text):
    axioms = {item.strip() for item in content.split(',')}
    if name in seen or not axioms <= allowed:
        raise ValueError((name, axioms))
    seen.add(name)
if not public or public != seen:
    raise ValueError(('audit mismatch', public ^ seen))
print(f'All {len(seen)} public theorem reports use only standard axioms.')
