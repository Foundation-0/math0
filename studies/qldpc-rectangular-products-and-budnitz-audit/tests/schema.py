"""Validate the supplied files against the unmodified draft 2020-12 schema."""
import hashlib
import json
from pathlib import Path
import jsonschema

D = Path(__file__).resolve().parents[1] / 'data'
schema = (D/'code.schema.json').read_bytes()
if hashlib.sha256(schema).hexdigest() != '66c3106cd46811239776ff64ce1e20031f447a86f11ada94b9995af5afa31306':
    raise ValueError('unknown schema')
validator = jsonschema.Draft202012Validator(json.loads(schema))
for file in sorted((D/'codes').glob('*.json')):
    item = json.loads(file.read_bytes())
    issues = [(list(e.path),e.validator,e.validator_value) for e in validator.iter_errors(item)]
    expected = [] if item['n'] <= 1000 else [(['n'],'maximum',1000)]
    if item['family'] == 'cyclic-layer-product':
        expected.extend([(['checks',s],'maxItems',10000) for s in 'XZ'])
    if issues != expected:
        raise ValueError(file.name,issues)
    print(file.name, ' '.join('.'.join(path)+'>'+str(bound) for path,_,bound in issues) or 'valid', flush=True)
    del item
