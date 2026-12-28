"""Check malformed support, parameter, pairing, syndrome and enumeration inputs."""
import copy
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'src/python'))
import replay
import products
import search_witness
import search_witness6

root = replay.ROOT
cases = json.loads((root/'data/witnesses.json').read_text())
count = 0


def rejected(f,*args):
    global count
    try:
        f(*args)
    except ValueError:
        count += 1
    else:
        raise RuntimeError('damaged certificate accepted')


def test():
    for name,c in cases.items():
        spec = c['spec']
        obj,_ = replay.check(spec,c)
        for key in ['X','Z','dualX','dualZ','spec']:
            q = copy.deepcopy(c)
            q[key][0] = q[key][1]
            rejected(replay.check,spec,q)
        for key in ['X','Z']:
            m = obj['checks'][key]
            m[0][0] ^= 1
            rejected(replay.compare_file,obj,False)
            m[0][0] ^= 1
        expected = '{}-{}-{}.json'.format(obj['n'],obj['k'],obj['distance']['d'])
        obj['k'] -= 1
        rejected(replay.compare_file,obj,False,expected)

    for row in json.loads((root/'data/products.json').read_text()):
        rejected(products.generate,dict(row,d=row['d']+1),False)
        rejected(products.generate,dict(row,seed=0),False)
    for check, factory in [(search_witness.validate, search_witness.witness),
                           (search_witness6.validate, search_witness6.build),
                           (search_witness6.validate, lambda: search_witness6.build(True))]:
        original, X, Z = factory()
        for side in 'XZ':
            bad = copy.deepcopy(original)
            bad[side][0] = bad[side][1]
            rejected(check, bad, X, Z)
            bad = copy.deepcopy(original)
            key = ('dual' if 'dualX' in bad else 'blocks') + side
            bad[key] = []
            rejected(check, bad, X, Z)
    # Reflection alone: commuting fails for X rows {0,1} and {0,2}
    # under the identity reflection at period one.
    if replay.orthogonal(3,[5]):
        raise RuntimeError('counterexample lost')
    print('Rejected',count,'altered certificates, plus the unpaired reflection')


if __name__=='__main__':
    test()
