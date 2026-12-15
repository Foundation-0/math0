"""Check source coverage, import closure and the axiom reports in the Lake log."""
from collections import Counter
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise SystemExit(f"Audit failed: {message}")


sources = sorted(Path('Bala').rglob('*.lean')) + sorted(p for p in Path('.').glob('*.lean') if p.stem not in {'Challenge', 'Solution'})
declared, imports, queries = {}, {}, []
for path in sources:
    code = path.read_text()
    module = '.'.join(path.with_suffix('').parts)
    imports[module] = re.findall(r'^public import (\S+)', code, re.M)
    for private, name in re.findall(r'^(private )?theorem (\S+)', code, re.M):
        require(name not in declared, f"duplicate declaration {name}")
        declared[name] = 'private' if private else 'public'
    queries.extend(re.findall(r'^#print axioms Bala\.(\S+)', code, re.M))
    banned = re.search(r'\b(sorry|admit|axiom|native_decide)\b|Classical\.choice|Quot\.sound', code)
    require(not banned, f"disallowed source in {path}")

pending = ['Bala']
seen = set()
while pending:
    module = pending.pop()
    if module in seen or module == 'Init':
        continue
    require(module in imports, f"unexpected import {module}")
    seen.add(module)
    pending.extend(imports[module])
require(seen == imports.keys(), f"unreachable from Bala: {imports.keys() - seen}")

log = Path('build.log').read_text()
require('Build completed successfully' in log, 'incomplete build')
require(not re.search(r'warning:|error:', log), 'build diagnostics')
require(Counter(queries) == Counter(declared.keys()), 'declaration/query mismatch')
results, lines, counts = [], [], Counter()
reports = {'does not depend on any axioms': '[]', 'depends on axioms: [propext]': '[propext]'}
for line in log.splitlines():
    if 'axioms' not in line:
        continue
    statement = line[line.index("'"):]
    name, report = statement[1:].split("' ", 1)
    private = name.startswith('_private.')
    key = name.rsplit('.Bala.', 1)[1] if private else name.removeprefix('Bala.')
    require(report in reports, statement)
    require(key in declared and (declared[key] == 'private') == private, name)
    results.append(key)
    counts[declared[key], reports[report]] += 1
    lines.append(statement)
require(Counter(results) == Counter(declared.keys()), 'declaration/report mismatch')
require(len(results) == 274 and (sum(v for (vis, label), v in counts.items() if label == '[]'), sum(v for (vis, label), v in counts.items() if label == '[propext]')) == (11, 263), 'unexpected theorem or axiom totals')
Path('axioms.log').write_text('\n'.join(lines) + '\n')
print(f"{len(seen)} modules under Bala, {len(results)} theorem reports")
for visibility in ('public', 'private'):
    print(visibility, *(f"{counts[visibility, label]} {label}" for label in reports.values()))
