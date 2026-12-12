"""CPU-only isolated cross-checks. No network, caches or generated worktree files."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import resource
import subprocess
import sys


os.environ.update(CUDA_VISIBLE_DEVICES='', LC_ALL='C',
                  ASAN_OPTIONS='detect_leaks=1:quarantine_size_mb=12:halt_on_error=1',
                  UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')


def need(test, msg):
    if not test:
        raise RuntimeError(msg)


def run(*cmd, data=None):
    p = subprocess.run(cmd, input=data, capture_output=True)
    if p.returncode or p.stderr:
        raise RuntimeError(f'{cmd!r} returned {p.returncode}\n{p.stderr.decode(errors="replace")}')
    return p.stdout


def compile_all(tmp, san):
    flags = ['-std=c11','-Wall','-Wextra','-Werror','-march=native']
    flags += (['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer','-no-pie']
              if san else ['-O3'])
    for name in ('check','search','rows','border'):
        libs = ['-lgmp'] if name in ('check','border') else []
        run('gcc',*flags,name+'.c',*libs,'-o',tmp/name)


def validate(tmp, flags):
    def py(*args):
        return run(sys.executable,*flags,*args)

    buf = bytearray()
    def emit(x):
        buf.extend(x)

    def both(mode,path):
        x = py('check.py',mode,path)
        need(x == run(tmp/'check',mode,path),f'checker disagreement on {path}')
        emit(x)

    archive = run(tmp/'search','--archive')
    need(sha256(archive).hexdigest()=='420841d7428e705ae4e4dc010c6c8edc7ddaafffa5bddb684cf6a0137d78352f','archive')
    (tmp/'archive').write_bytes(archive)
    need(run(tmp/'search') == Path('hunt.txt').read_bytes(),'search mismatch')
    for file in ('controls.txt','hunt.txt',tmp/'archive'):
        both('sign',file)
    emit(py('neighborhood.py','hunt.txt'))
    emit(py('mutants.py',tmp/'check'))

    need(run(tmp/'border')==Path('data/borders.txt').read_bytes(),'border discrepancy')
    for name in ('squares','high'):
        args = [tmp/'graphs'] if name == 'high' else []
        lines = run(tmp/'border','--'+name,*args).splitlines(keepends=True)
        need(b''.join(sorted(lines))==Path('data/'+name+'.txt').read_bytes(),name)
        emit(f'{name} verified {len(lines)}\n'.encode())

    file = Path('data/gram.txt')
    both('gram',file)
    emit(py('bounds.py',file))
    passed = b''.join(line for line in file.read_bytes().splitlines(keepends=True) if line.endswith(b' P\n'))
    emit(run(tmp/'check','dual','-',data=passed))
    pairs = py('rowpairs.py',file)
    need(pairs==run(tmp/'check','parity','-',data=passed),'row pair discrepancy')
    emit(pairs)
    emit(py('obstruction.py'))

    aux = tmp/'cross'
    aux.write_bytes(py('spectrum.py','--cross',tmp/'graphs'))
    both('gram',aux)
    for path in (file,aux):
        scores = py('rows.py',path,tmp/'proof')
        need(run(tmp/'rows',data=(tmp/'proof').read_bytes())==scores,'row discrepancy')
        emit(scores)
    return bytes(buf)


def replay(root):
    release = root/'release'
    release.mkdir()
    compile_all(release,False)
    results = []
    for i,flags in enumerate((['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error'])):
        tmp = release
        if i==1:
            tmp = root/'san'
            tmp.mkdir()
            compile_all(tmp,True)
        output = validate(tmp,flags)
        need(not results or results[0]==output,'nondeterministic transcript')
        results.append(output)
        print(' '.join(flags),sha256(output).hexdigest(),flush=True)
    sys.stdout.buffer.write(results[0])
    sys.stdout.flush()
    if '--deep' in sys.argv:
        file = root/'deep'
        with file.open('wb') as f:
            subprocess.run([release/'search','--deep','--archive'],stdout=f,check=True)
        need(sha256(file.read_bytes()).hexdigest()=='315866138f40f02f06c3ffcbe3a6696c2f4be14febf4c890eb85e6dddbb3d9e6','deep stream')
        cert = run(release/'check','sign',file)
        need(cert==run(sys.executable,'-I','-B','check.py','sign',file),'deep check')
        print(cert.decode().strip())
    if '--regenerate' in sys.argv:
        out = root/'regenerated'
        out.mkdir()
        report = run(sys.executable,'-I','-B','spectrum.py',out)
        for f in out.iterdir():
            need(f.read_bytes()==(Path('data')/f.name).read_bytes(),f.name)
        need(report==Path('data/report.txt').read_bytes(),'report mismatch')
        print('Python regeneration verified')


if __name__=='__main__':
    if set(sys.argv[1:])-{'--deep','--regenerate'}:
        sys.exit('usage: replay.py [--deep] [--regenerate]')
    with TemporaryDirectory() as temp:
        replay(Path(temp))
    peak = max(resource.getrusage(who).ru_maxrss for who in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))
    need(peak < 300*1024, 'peak RSS')
    print('peak process RSS',peak,'KiB',file=sys.stderr)
    run('sha256sum','-c','SHA256SUMS')
    print('SHA256SUMS verified')
