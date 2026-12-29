#!/usr/bin/env python3
"""Offline CPU-only build and exact verification. All tests run under -O too."""
import argparse
import ast
from collections import Counter
import csv
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

os.environ['CUDA_VISIBLE_DEVICES'] = ''
ROOT = Path(__file__).resolve().parent


def load(rel):
    path = ROOT/rel
    spec = importlib.util.spec_from_file_location(path.stem,path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


P = load('pathcheck.py')
D = load('independent.py')
B = load('bounds.py')
require = P.require
with (ROOT/'literature/snapshot.tsv').open() as f:
    SOURCES = {r['name']:r for r in csv.DictReader(f,delimiter='\t')}
EXPECTED = {'qcla_adder_10':79,'qcla_com_7':67,'gf2^8_mult':115,'gf2^16_mult':267,
            'adder_8':79,'csla_mux_3':39,'qcla_mod_7':187,'ham15-low':85,'ham15-med':180,'mod_mult_55':17,'rc_adder_6':47,
            'ham15-high':1587,'hwb6':67}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(rel):
    options = ['-I','-B']
    if sys.flags.optimize:
        options.append('-O')
    if 'error' in sys.warnoptions:
        options.extend(['-W','error'])
    sys.stdout.flush()
    subprocess.run([sys.executable,*options,str(ROOT/rel)],cwd=ROOT,check=True)


def pins(name,reference):
    for path in reference:
        require(digest(path)==SOURCES[name][path.suffix[1:].upper()+'_sha256'],
                'source mismatch '+name)


def pair(name,where,fresh):
    qc,asm = [where/f'{name}.{ext}' for ext in ('qc','qasm')]
    for path in [qc,asm]:
        require((fresh/path.name).read_bytes()==path.read_bytes(),
                'synthesis did not replay for '+str(path))
    names,_,qops = P.read_qc(qc.read_text())
    n,ops = P.read_qasm(asm.read_text())
    require(len(names)==n==int(SOURCES[name]['width']) and ops==qops,
            'format/width mismatch')
    c = Counter(g[0] for g in ops)
    cost = c['t']+c['tdg']
    require(cost==EXPECTED[name],f'cost of {name} is {cost}')
    print(f'{name} n={n} T={cost} (T {c["t"]}, Tdg {c["tdg"]}) CX={c["cx"]} H={c["h"]}')
    print(f'qc {digest(qc)} qasm {digest(asm)}')
    if name in {'adder_8','qcla_mod_7','qcla_adder_10','qcla_com_7',
                'rc_adder_6','csla_mux_3','mod_mult_55'}:
        proof = B.certificate(n,ops[1:] if name=='qcla_com_7' else ops)
        bound = max(proof['unrestricted_parity_floor'],proof.get('one_selector_floor',0))
        require(bound==(185 if name=='qcla_mod_7' else cost),'wrong tensor bound')
        print('fixed signature',proof)
    return names,ops


def main_case(name,where,fresh):
    names,ops = pair(name,where,fresh)
    qc = ROOT/'reference/qc'/f'{name}.qc'
    asm = ROOT/'reference/qasm'/f'{name}.qasm'
    pins(name,[qc,asm])
    wires,logical,src = P.read_qc(qc.read_text(),True)
    n,gates = P.read_qasm(asm.read_text(),True)
    require(n==len(names) and wires==names and src==gates, 'reference file disagreement')
    initial = 'c5' if name=='qcla_com_7' else None
    if initial:
        basis = ('h',wires.index(initial))
        require(ops[0]==basis,'wrong input frame')
        gates = [basis]+gates
        ops = ops[1:]
        logical += [wires.index(initial)]  # cover both branches of original clean c5
    else:
        rank = P.adder_signature(n,ops)
        print(f'Adder signature slice span rank {rank}, exact fixed polynomial T={2*rank+1}')
    ref = P.reversible(gates)
    require(7*sum(g[0]=='ccx' for g in ref)==int(SOURCES[name]['expanded_T']),'CCX count')
    pairs,terms = P.verify(n,ref,ops,logical)
    print(f'All {1<<n} columns, {pairs} H pairs, {terms} ANF monomials, phase 0, '
          f'{1<<len(logical)} packed logical/basis inputs PASS')
    D.Diagrams().check(name,qc,where/qc.name,initial)
    return n,ref,ops


def adversarial(n,ref,ops,sandbox):
    # Mutants enter the semantic checker directly, bypassing all digest,
    # deterministic reconstruction, expected count and file-comparison checks.
    t = next(i for i,g in enumerate(ops) if g[0]=='t')
    cx = max(i for i,g in enumerate(ops) if g[0]=='cx')
    ccx = next(i for i,g in enumerate(ref) if g[0]=='ccx')
    def replace(i,g):
        return ops[:i]+[g]+ops[i+1:]
    attacks = [
        ('drop T',ref,ops[:t]+ops[t+1:]),
        ('conjugate T',ref,replace(t,('tdg',ops[t][1]))),
        ('retarget T',ref,replace(t,('t',35))),
        ('retarget CX',ref,replace(cx,('cx',ops[cx][1],35))),
        ('leak into work wire',ref,ops+[('cx',0,15)]),
        ('dirty input only',ref,ops+[('cx',8,15)]),
        ('remove CCZ cubic',ref[:ccx]+ref[ccx+1:],ops),
        ('wrong relative sign',ref,ops+[('z',0)]),
        ('global minus sign',ref,ops+[('x',0),('z',0)]*2),
        ('open Fourier frame',ref,ops+[('h',0)]),
        ('wrong bit-9 sum',ref,ops+[('cx',33,30),('cx',33,31)])]
    for label,source,mutant in attacks:
        try:
            P.verify(n,source,mutant)
        except P.Invalid as err:
            print(f'REJECT {label} ({err})')
        else:
            raise RuntimeError('unexpectedly accepted '+label)
    # Negative regression for DD caching of a Fourier bit inside another H pair.
    bad = sandbox/'deferred.qc'
    bad.write_text('.v a b\n.i a b\nBEGIN\nH a\ntof a b\nH b\nH a\nH b\nT a\n'
                   'H a\ntof a b\nH a\nT* a\nEND\n')
    try:
        D.Diagrams().simulate(bad,None)
    except ValueError as err:
        require(str(err)=='leaking Fourier bit','unexpected DD error')
        print('REJECT hidden Fourier bit')
    else:
        raise RuntimeError('DD accepted latent Fourier dependence')
    bad.unlink()
    print(f'{len(attacks)+1}/{len(attacks)+1} semantic corruption tests passed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',type=Path,help='also export verified benchmark and algebra pairs here')
    args = parser.parse_args()
    print('CPU only, Python',sys.version.split()[0], 'optimize',sys.flags.optimize,
          'isolated',sys.flags.isolated, 'no bytecode',sys.dont_write_bytecode,
          'warnings',sys.warnoptions)
    for path in ROOT.rglob('*.py'):
        require(not any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(path.read_bytes()))),
                f'bare assertion in {path}')
    with TemporaryDirectory() as tmp:
        fresh = Path(tmp)
        main_build = load('synthesize.py')
        main_build.write_files(fresh)
        for name in main_build.NAMES:
            case = main_case(name,ROOT/'circuits',fresh)
            if name=='qcla_adder_10':
                adversarial(*case,fresh)
        mult = load('field/build.py')
        require(load('field/orbits.py').search()==mult.SEED,'field seed search did not replay')
        mult.write_files(fresh)
        for name in ['gf2^8_mult','gf2^16_mult']:
            names,ops = pair(name,ROOT/'field/circuits',fresh)
            asm = ROOT/'reference/qasm'/f'{name}.qasm'
            pins(name,[asm])
            n,src = P.read_qasm(asm.read_text(),True)
            require(n==len(names),'field width')
            P.verify(n,P.reversible(src),ops)
            print(f'{name} all {1<<n} columns and phase PASS')
        run('field/check.py')
        extra = load('other/synth.py')
        extra.write_files(fresh)
        for name in extra.BUILDERS:
            path = ROOT/'other/reference'/f'{name}.qc'
            pins(name,[path])
            names,ops = pair(name,ROOT/'other/circuits',fresh)
            if name=='ham15-high':
                wires,_,src = P.read_qc(path.read_text(),True)
                require(wires==names,'ham wire labels')
                ones = (1<<(1<<20))-1
                inputs = [(ones//((1<<j)+1))<<j for j in (1<<i for i in range(20))]
                P.evaluate(P.reversible(src),P.path_system(20,ops),inputs,ones,int.__and__)
                print('High Hamming packed formal path check PASS')
            else:
                D.Diagrams().check(name,path,ROOT/'other/circuits'/path.name)
        run('other/check.py')
        src = ROOT/'hwb/reference.qasm'
        pins('hwb6',[src])
        with TemporaryDirectory() as work:
            builder = Path(work)/'build.py'
            builder.write_bytes((ROOT/'hwb/build.py').read_bytes())
            (Path(work)/src.name).write_bytes(src.read_bytes())
            run(builder)
            for ext in ['qc','qasm']:
                file = 'hwb6.'+ext
                (fresh/file).write_bytes((Path(work)/file).read_bytes())
        names,ops = pair('hwb6',ROOT/'hwb',fresh)
        n,raw = P.read_qasm(src.read_text(),True)
        P.check_small(n,P.reversible(raw),ops)
        print('HWB all-column path check PASS')
        run('hwb/check.py')
        run('algebra/check.py')
        require(set(p.stem for p in fresh.glob('*.qc'))==set(EXPECTED),'missing circuit')
        require(set(EXPECTED)==set(SOURCES),'coverage of the reference table')
        with TemporaryDirectory() as work:
            for file in ['emit.py','certificates.json']:
                (Path(work)/file).write_bytes((ROOT/'algebra'/file).read_bytes())
            run(Path(work)/'emit.py')
            for file in (ROOT/'algebra/circuits').iterdir():
                data = (Path(work)/'circuits'/file.name).read_bytes()
                require(file.read_bytes()==data,'algebra regeneration mismatch')
                (fresh/file.name).write_bytes(data)
        require(len(list(fresh.glob('*.qasm')))==23,'missing export')
        if args.emit:
            args.emit.mkdir(parents=True,exist_ok=True)
            for p in sorted(fresh.iterdir()):
                target = args.emit/p.name
                if target.exists():
                    require(target.read_bytes()==p.read_bytes(),f'different file at {target}')
                else:
                    with target.open('xb') as f:
                        f.write(p.read_bytes())
        print('ALL EXACT CHECKS PASS')


if __name__=='__main__':
    main()
