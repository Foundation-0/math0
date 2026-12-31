"""Use a validated baseline and require a specific rejection for every fault."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


PIN = 108


def ensure(flag,message):
    if not flag:
        raise ValueError(message)


def corrupt(value):
    if isinstance(value,list) and value:
        value[0] = corrupt(value[0])
        return value
    if type(value) is int:
        return value+1
    if isinstance(value,str):
        return value+'0'
    raise ValueError('data shape')


def faults(r):
    primary,other = r['PRIMARY'],r['OTHER']
    for name in r['TEXT']:
        for old,new in [('-512h^3','-521h^3'),('-8192h^3','-8912h^3'),
                        ('(51, 723)','(53, 723)'),('196608','196609'),('630','640'),
                        ('29 continuous','28 continuous'),('(3, 4, 8, 12)','(3, 4, 9, 12)'),
                        ('(1-x^s y)','(1+x^s y)'),('Four suffice','Five suffice')]:
            yield name,old,new,'document '+name
    logic = [
        [('The construction commutes','The construction never commutes'),
         ('Its determinant is real','Its determinant is imaginary'),
         ('One block forces it','One block excludes it'),
         ('The distinct primes multiply','The distinct primes cancel')],
        [('A unit reads','A unit never reads'),
         ('cannot select the order','always select the order'),
         ('is equivalent to agreement','is equivalent to disagreement'),
         ('unique primitive difference','nonunique primitive difference')]]
    for name,batch in zip(r['TEXT'],logic):
        for old,new in batch:
            yield name,old,new,'document '+name
    for name,old,new in [
        (primary,'for u in (1,2)]\n    orbit','for u in (1,1)]\n    orbit'),
        (primary,'facets=3*2**16','facets=3*2**15'),
        (primary,'return dict(coeff=poly,mixed=math.gcd(*scalars))',
         'return dict(coeff=poly,mixed=math.gcd(*scalars)*2)'),
        (primary,'F(6*i*i,5)-40*i','F(6*i*i,5)-39*i'),
        (primary,'readings({0:1,5:1,15:1,25:1})','readings({0:1,5:2,15:1,25:1})'),
        (primary,'(-1,2),(-1,3)','(-1,2),(-1,2)'),
        (other,'for i in range(3) for v in V','for i in range(2) for v in V'),
        (other,'for z in range(2)]','for z in range(1)]'),
        (other,'minimum=rank,','minimum=rank-1,'),
        (other,'range(1<<12)','range(1<<11)'),
        (other,'2*j-i,3*j-i','2*j-i,4*j-i'),
        (other,'R(4*l*l,5)-115*l','R(4*l*l,5)-114*l')]:
        reason = 'document MANUSCRIPT.md' if name==primary and old.startswith(
            ('for u','facets=','return dict(coeff','F(6*')) else 'arithmetic mismatch'
        if old.startswith('readings('):
            reason = 'unit Gram'
        yield name,old,new,reason
    yield primary,'15,23,24,25,26)]','15,23,24,25)]','reading ranks'
    yield primary,'span(incident)','span(incident[:5])','facet ranks'
    yield other,'coords.extend((3,i) for i in range(27))','coords.extend((3,i) for i in range(1,27))','independent invariant'
    yield other,'dimension(face),affine(face)','dimension(face[:5]),affine(face)','independent invariant'


def outcome(proc,why,unchanged):
    if proc.returncode==0 or b'nested mutant' in proc.stderr:
        return 'survivors'
    if (not proc.stderr.startswith(b'FAIL ') or proc.stderr.startswith(b'FAIL process ')
            or b'Traceback' in proc.stderr):
        return 'exception_only'
    if (proc.returncode!=1 or proc.stderr!=('FAIL '+why+'\n').encode()
            or proc.stdout or not unchanged):
        return 'misattributed'
    return 'killed'


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--candidate',action='store_true')
    ap.add_argument('--jobs',type=int,choices=(1,2),default=2)
    args = ap.parse_args()
    ensure('MUTATION_CHILD' not in os.environ,'nested mutant')
    r = runpy.run_path('run_r4.py')
    mode = r['MODES'][1 if sys.flags.optimize else 2 if sys.warnoptions else 0]
    raw = sys.stdin.buffer.read() if args.candidate else Path(r['DATA']).read_bytes()
    for script in (r['PRIMARY'],r['OTHER']):
        ensure(r['invoke'](mode,script,['--emit'])==raw,'baseline mismatch')
    baseline = json.loads(raw)
    sources = {name:Path(name).read_bytes() for name in r['SOURCES']}
    observations = []
    for group,block in baseline.items():
        if group=='classification':
            continue
        for field in block:
            mutant = copy.deepcopy(baseline)
            mutant[group][field] = corrupt(mutant[group][field])
            try:
                r['compare'](r['encode'](mutant),raw)
            except ValueError as error:
                result = 'killed' if str(error)=='certificate mismatch' else 'misattributed'
            except Exception:
                result = 'exception_only'
            else:
                result = 'survivors'
            observations.append(('json_value_mutants',result,group+'.'+field))
    cases = list(faults(r))
    ensure(len(cases)==len(set(cases)),'duplicate fault')

    def run(case):
        name,old,new,why = case
        with TemporaryDirectory() as folder:
            staged = {}
            for fn,data in sources.items():
                if fn==name:
                    ensure(old.encode() in data,'fault target '+old)
                    data = data.replace(old.encode(),new.encode(),1)
                Path(folder,fn).write_bytes(data)
                staged[fn] = data
            proc = subprocess.run([sys.executable,*mode,'run_r4.py','--write','--jobs','1'],
                                  cwd=folder,capture_output=True,env=dict(os.environ,MUTATION_CHILD='1'))
            intact = ({p.name for p in Path(folder).iterdir()}==set(staged)
                      and all(Path(folder,k).read_bytes()==v for k,v in staged.items()))
            category = 'prose_mutants' if name in r['TEXT'] else 'math_code_mutants'
            return category,outcome(proc,why,intact),name+' '+old+' '+proc.stderr.decode('ascii','replace').strip()

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        observations.extend(pool.map(run,cases))
    groups = Counter(category for category,_,_ in observations)
    results = Counter(result for _,result,_ in observations)
    stats = {k:results[k] for k in ('killed','survivors','misattributed','exception_only')}
    stats.update(groups,total=len(observations),fresh_write_refusal_probes=len(cases))
    failures = [label for _,result,label in observations if result!='killed']
    ensure(stats['total']==PIN,'mutant count')
    ensure(stats['killed']==PIN and not failures,json.dumps(stats)+' '+repr(failures))
    print(json.dumps(stats,sort_keys=True))


if __name__=='__main__':
    try:
        main()
    except (ValueError,OSError,LookupError,TypeError,ArithmeticError,SyntaxError) as exc:
        print('FAIL mutation baseline or test',str(exc),file=sys.stderr)
        sys.exit(1)
