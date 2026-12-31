"""Optional validation against the exact public schema used for this study."""
from pathlib import Path
import hashlib
import sys
import json
import jsonschema

schema=Path(sys.argv[1]).read_bytes()
if hashlib.sha256(schema).hexdigest()!='66c3106cd46811239776ff64ce1e20031f447a86f11ada94b9995af5afa31306':
    raise ValueError('unexpected schema version')
validator=jsonschema.Draft202012Validator(json.loads(schema))
for file in sorted(Path('data/codes').glob('*.json')):
    validator.validate(json.loads(file.read_bytes()))
    print(file.stem,'valid')
