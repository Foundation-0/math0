"""Prepare input for the C++ lift and excision program."""
import json
from pathlib import Path
folder=Path(__file__).resolve().parent.parent/'results'/'cages'
for e in json.loads((folder/'bases.json').read_text()):
    print(e['k'],e['g'],e['order'],e['first'])
