"""Demonstrate sensitivity of selected refusal sites by weakening one at a time."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys


def examples():
    control = Path('controls.txt').read_bytes().splitlines(keepends=True)[0]
    pure = next(x for x in Path('data/gram.txt').read_bytes().splitlines(keepends=True)
                if x.startswith(b'15 4,4,4,3 - '))
    even = next(x for x in Path('data/gram.txt').read_bytes().splitlines(keepends=True)
                if x.startswith(b'22 11,11 - '))
    odd = next(x for x in Path('data/gram.txt').read_bytes().splitlines(keepends=True)
               if x.startswith(b'11 11 - '))
    switch = b','.join(f'0:{j}:-3'.encode() for j in range(1,11))
    yield 'sign',control,b'0'+control,'str(value) == token',"*s != '0' || !s[1]"
    yield 'sign',control,control.replace(b'25515',b'25514'),'abs_det(b) == number(value)','mpz_cmp(minor[n], tmp) == 0'
    yield 'gram',pure,pure.replace(b'4,4,4,3',b'3,4,4,4'),'sizes == sorted(sizes, reverse=True)','partition'
    yield 'gram',pure,pure.replace(b' - ',b' 0:1:3 ',1),' and diff and ','delta != 0'
    yield 'gram',odd,odd.replace(b' - ',b' '+switch+b' ',1),'diff % 4 == 0','delta % 4 == 0'
    digits = pure.split()[3]
    yield 'gram',pure,pure.replace(digits,str(int(digits)+1).encode()),'det == number(determinant)','mpz_cmp(claimed, minor[n]) == 0'
    yield 'gram',pure,pure.replace(b'2,3,5,7',b'2,3,5'),'residue == 1','mpz_cmp_ui(scratch, 1) == 0'
    yield 'gram',even,even.replace(b'3,7 H',b'2,5 H'),'bad == (",".join(map(str, negative)) or "-")',"p == number(field(&bad, ','), ULONG_MAX)"
    yield 'gram',even,even.replace(b' H\n',b' P\n'),'status == result','*s == status'
    patch = next(x for x in Path('data/gram.txt').read_bytes().splitlines(keepends=True)
                 if x.startswith(b'22 11,11 0:1:-2,11:12:-2 '))
    rev = patch.replace(b'0:1:-2,11:12:-2', b'11:12:-2,0:1:-2')
    yield 'gram',patch,rev,'(i, j) > prev','i*n+j > prev'


def edit(src, old, new):
    if src.count(old) != 1:
        raise ValueError(old)
    return src.replace(old,new)


def check(cmd,mode,data,accept):
    p = subprocess.run([*cmd,mode,'-'],input=data,capture_output=True)
    if p.returncode != (0 if accept else 1) or (accept and (p.stderr or p.stdout != f'{mode} verified 1\n'.encode())):
        raise ValueError((cmd,mode,data[:100],accept,p.stderr[:200]))


def build(source,target):
    subprocess.run(['gcc','-std=c11','-O0','-Wall','-Wextra','-Werror',source,'-lgmp','-o',target],check=True)


def main(tmp):
    py, c = Path('check.py').read_text(), Path('check.c').read_text()
    build('check.c',tmp/'normal')
    changed = tmp/'changed.py'
    variants = [['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
    total = 0
    for mode,good,bad,a,b in examples():
        if good == bad:
            raise ValueError('empty mutation')
        p = edit(py,a,' and ' if a==' and diff and ' else f'({a} or True)')
        if b=='partition':
            s = edit(c,"number(field(&parts, ','), prev)","number(field(&parts, ','), n + 0*prev)")
        else:
            s = edit(c,b,'(('+b+') || 1)')
        changed.write_text(p)
        (tmp/'changed.c').write_text(s)
        build(tmp/'changed.c',tmp/'mutated')
        comparisons = [([tmp/'normal'],[tmp/'mutated'])]
        comparisons.extend(([sys.executable,*opts,'check.py'],[sys.executable,*opts,changed]) for opts in variants)
        for normal, mutant in comparisons:
            check(normal,mode,bad,False)
            check(mutant,mode,bad,True)
            check(mutant,mode,good,True)
        total += 1
    print('paired source faults detected',total)


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        main(Path(directory))
