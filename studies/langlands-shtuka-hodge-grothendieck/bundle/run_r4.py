"""Reproducible two-process comparison and fail-closed release."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile


PRIMARY = 'verify_langlands_hg.py'
OTHER = 'independent_checks.py'
MUTATE = 'mutate_langlands_hg.py'
DATA = 'langlands_hg_certificates.json'
RECEIPT = 'R4_RECEIPT.json'
MANIFEST = 'SHA256SUMS.txt'
TEXT = ['MANUSCRIPT.md','STUDY_REPORT.md']
SCRIPTS = [PRIMARY,OTHER,MUTATE,'run_r4.py']
SOURCES = TEXT+SCRIPTS
MODES = [['-I','-B'],['-I','-B','-O'],['-I','-B','-W','error']]
EXPECTED = dict(json_value_mutants=66,prose_mutants=26,math_code_mutants=16,
                fresh_write_refusal_probes=42)


def require(ok,message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def encode(obj):
    return (json.dumps(obj,sort_keys=True,indent=2)+'\n').encode('ascii')


def compare(candidate,expected):
    require(candidate==expected,'certificate mismatch')


def formatted(s):
    require(s.isascii() and all(c.isprintable() or c in '\n\t' for c in s),'format characters')
    for pat in (r'(?:^|[\s"(\x27])(?:[/~]|[A-Za-z]:[\\/])(?:[\w.~-]+[/\\]){2}',
                r'\b[\w.+-]+@[\w.-]+\.[A-Za-z]{2,}\b',r'\b[A-Z]{2,}[\-_]\d{3,}\b',
                r'(?<!\w)@[a-zA-Z0-9_]+(?![\w@])',r'\b[a-z]+://'):
        require(not re.search(pat,s),'format structure')


def folded(node):
    if isinstance(node,ast.Constant) and isinstance(node.value,str):
        return node.value
    if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Add):
        x,y = folded(node.left),folded(node.right)
        if x is not None and y is not None:
            return x+y
    if isinstance(node,ast.Call) and isinstance(node.func,ast.Attribute) and node.func.attr=='join':
        sep = folded(node.func.value)
        if sep is not None and len(node.args)==1 and isinstance(node.args[0],(ast.List,ast.Tuple)):
            parts = [folded(n) for n in node.args[0].elts]
            if all(isinstance(z,str) for z in parts):
                return sep.join(parts)
    return None


def lint(files):
    for name,raw in files.items():
        s = raw.decode('ascii')
        formatted(s)
        if name not in SCRIPTS:
            continue
        tree = ast.parse(s)
        for node in ast.walk(tree):
            require(not isinstance(node,(ast.Assert,ast.Div)),'arithmetic syntax')
            if isinstance(node,ast.Constant):
                require(type(node.value).__name__ not in ('float','complex'),'inexact constant')
            if isinstance(node,ast.Call):
                require(getattr(node.func,'id',getattr(node.func,'attr','')) not in
                        ('float','complex','eval','exec'),'inexact call')
            value = folded(node)
            if value is not None:
                formatted(value)


def no_cache():
    require(not any(p.name=='__pycache__' or p.suffix in ('.pyc','.pyo') for p in Path('.').rglob('*')),
            'bytecode')


def invoke(mode,name,params,stdin=None):
    proc = subprocess.run([sys.executable,*mode,name,*params],input=stdin,capture_output=True)
    if proc.returncode or proc.stderr:
        reason = proc.stderr.decode('ascii','replace').strip()
        if reason.startswith('FAIL ') and '\n' not in reason:
            raise ValueError(reason[5:])
        raise ValueError('process '+name)
    return proc.stdout


def publish(name,raw):
    # Write mode only. Atomic replacement needs a file on the target volume.
    with NamedTemporaryFile(dir='.',delete=False) as out:
        staged = Path(out.name)
        try:
            out.write(raw)
            out.flush()
            require(staged.read_bytes()==raw,'staging')
            staged.chmod(0o644)
            os.replace(staged,name)
        finally:
            staged.unlink(missing_ok=True)


def install(outputs):
    # Publish the manifest last as the commit record. Restore on I/O errors.
    before = {k:Path(k).read_bytes() if Path(k).exists() else None for k in outputs}
    done = []
    try:
        for name,raw in outputs.items():
            publish(name,raw)
            done.append(name)
    except BaseException:
        for name in reversed(done):
            if before[name] is None:
                Path(name).unlink()
            else:
                publish(name,before[name])
        raise


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--write',action='store_true')
    g.add_argument('--check',action='store_true')
    ap.add_argument('--jobs',type=int,choices=(1,2),default=2)
    args = ap.parse_args()
    no_cache()
    files = {n:Path(n).read_bytes() for n in SOURCES}
    lint(files)
    data = None
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for mode in MODES:
            if args.jobs==1:
                left,right = (invoke(mode,k,['--emit']) for k in (OTHER,PRIMARY))
            else:
                pair = [pool.submit(invoke,mode,k,['--emit']) for k in (PRIMARY,OTHER)]
                left,right = [job.result() for job in pair]
            require(left==right,'arithmetic mismatch')
            if data is None:
                data = left
            require(data==left,'mode mismatch')
    if args.check:
        compare(Path(DATA).read_bytes(),data)
    obj = json.loads(data)
    classification = obj.pop('classification')
    counts = {k:len(v) for k,v in obj.items()}
    fields = {group+'.'+key for group in obj for key in obj[group]}
    given = set(classification['inputs_or_proof_constants'])
    require(given<=fields and len(given)==classification['specification_count']==11
            and len(fields-given)==classification['computed_count']==55
            and len(fields)==EXPECTED['json_value_mutants'],'field count')
    results = []
    for mode in MODES:
        result = invoke(mode,MUTATE,['--candidate','--jobs',str(args.jobs)],data)
        results.append(result)
        require(result==results[0],'mutation parity')
    stats = json.loads(results[0])
    require(all(stats.get(k)==v for k,v in EXPECTED.items()),'mutation breakdown')
    total = sum(stats[k] for k in EXPECTED if k.endswith('_mutants'))
    require(stats.get('killed')==stats.get('total')==total and stats.get('survivors')==0
            and stats.get('misattributed')==0 and stats.get('exception_only')==0,'mutations')
    receipt = dict(status='PASS',fields=counts,field_count=len(fields),classification=classification,
                   documents=len(TEXT),
                   modes=MODES,byte_parity=True,mutations=stats,ast_folded='PASS',PYCACHE=0,
                   certificate_sha256=digest(data),manifest_entries=8)
    encoded = encode(receipt)
    files.update({DATA:data,RECEIPT:encoded})
    sums = ''.join(digest(files[k])+'  '+k+'\n' for k in sorted(files)).encode('ascii')
    lint({DATA:data,RECEIPT:encoded,MANIFEST:sums})
    no_cache()
    require(all(Path(n).read_bytes()==files[n] for n in SOURCES),'source changed')
    outputs = {DATA:data,RECEIPT:encoded,MANIFEST:sums}
    if args.write:
        install(outputs)
    else:
        require(all(Path(k).read_bytes()==v for k,v in outputs.items()),'seal mismatch')
    print('PASS computed='+str(len(fields-given)),'specification='+str(len(given)),
          'documents=2 modes=3',*(k+'='+str(v) for k,v in stats.items()))
    print('AST-folded=PASS PYCACHE=0 files=8', 'WRITE' if args.write else 'CHECK')


if __name__=='__main__':
    try:
        main()
    except (ValueError,ArithmeticError,LookupError,TypeError,OSError,SyntaxError) as error:
        print('FAIL',str(error),file=sys.stderr)
        sys.exit(1)
