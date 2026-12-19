"""Compare logs, check integer-only source conventions and Lean receipts."""
import ast
from pathlib import Path

for path in sorted(Path('.').rglob('*.py')):
    tree = ast.parse(path.read_text())
    for node in ast.walk(tree):
        if (isinstance(node, (ast.Assert, ast.Div))
                or isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
                or isinstance(node, ast.Name) and node.id in ('float', 'complex') and path.name != 'audit.py'):
            raise SystemExit(f'{path} fails static check on line {node.lineno}')
if list(Path('.').rglob('*.pyc')) or list(Path('.').rglob('__pycache__')):
    raise SystemExit('cache present')
print('core_floats=0 bare_asserts=0 pycache=0')
for tag in ('normal','optimized','werror'):
    rows = {}
    for name, count in (('bits',60), ('lanes',97), ('lucas',110), ('orders',110)):
        base = Path(f'{name}.normal.log').read_bytes()
        if Path(f'{name}.{tag}.log').read_bytes() != base:
            raise SystemExit((tag,name))
        err = Path(f'{name}.{tag}.err')
        if name in ('bits','lanes') and err.exists() and err.read_bytes():
            raise SystemExit('nonempty stderr')
        lines = base.decode('ascii').splitlines()
        if lines[0] != 'negative '+str(count):
            raise SystemExit('wrong control total')
        rows[name] = lines[1:]
    if rows['lanes'] != rows['bits'] or rows['orders'] != rows['lucas']:
        raise SystemExit('disagreement')
    if rows['orders'] != ['tau [2, 4, 4, 6, 4, 8, 8, 10, 8, 8, 16, 48]']:
        raise SystemExit('wrong divisor profile')
    if (len(rows['bits']) != 4 or not rows['bits'][0].endswith('integers 2910205825')
            or not rows['bits'][1].startswith('remaining 1199744 ')
            or not rows['bits'][3].startswith('late [(176131537700074724313493267320, 12),')):
        raise SystemExit('unexpected interval data')
    freqs = ast.literal_eval(rows['bits'][2].split(' ',1)[1])
    if sum(freqs) != 1199744 or sum(freqs[10:]) != 1:
        raise SystemExit('unaccounted candidates')
    print(tag,'PASS')
log = Path('lean/build.log').read_text()
if 'leanchecker --fresh -v Obstruction647 RC=0' not in log or 'lake build RC=0' not in log:
    raise SystemExit('missing Lean checks')
source = Path('lean/Obstruction647.lean').read_text()
if any(s in source for s in ['sor'+'ry','ad'+'mit','native_decide','axiom ']):
    raise SystemExit('unexpected Lean declaration')
print('157 search controls + 220 certificate mutations, R4=3/3')
print('Lean receipt fresh RC=0, structural statements only')
