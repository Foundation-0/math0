"""Adversarial controls and audit of the frozen evidence."""
import ast
from fractions import Fraction as F
from pathlib import Path
import re
import runpy


def check(value, desc):
    if not value:
        raise ArithmeticError(desc)


def run():
    first = runpy.run_path("hull/fraction_check.py")["incompatible"]
    second = runpy.run_path("hull/integer_check.py")["test"]
    tails = Path("hull/tails.log").read_text().splitlines()
    check([s.split()[0] for s in tails] == list(map(str,range(4,500)))+['large'], "rows")
    lean = Path("hull/TailCheck.lean").read_text()
    prev = off = 0
    for row in tails[:-1]:
        n,*vals = row.split()
        check(f'at_{n} : small {n} [{",".join(vals)}] = true' in lean, n)
    vals = tails[-1].split()[1:]
    check(len(vals)==16 and f'[{",".join(vals)}] = true' in lean, 'large')
    for j,s in enumerate(vals):
        a = 190 - 10*j
        r = int(s)
        for upper,want in [(r,True),(r+1,False)]:
            u = first(F(a,1000),F(prev,1000),F(upper,1000),F(off,10**6),F(11,1000),F(9050,10**6))
            v = second(1000,a,upper,11,9050,9050-prev*a-off)
            check(u==v==want, (a,upper))
        prev = r
        off += 10*r
    check(off+30*prev==9120,'integral')
    for label,fn in [('a','trial'),('b','verify')]:
        orb = runpy.run_path(f"algebra/orbit_{label}.py")[fn]
        for m,e in [(m,e) for m in (-1,0,1,89,90) for e in (0,1)]+[(2,-1),(2,2),(22,9),(88,8),(11,True),(False,1)]:
            try:
                orb(m,e)
            except ValueError:
                continue
            raise ArithmeticError(('unexpected acceptance',label,m,e))
        rows = [list(map(int,line.split())) for line in Path(f'algebra/oracle_{label}.log').read_text().splitlines()]
        check([(m,e) for m,e,c in rows]==[(i,j) for i in range(2,89) for j in (0,1)], 'orbit rows')
        check(all(c>=0 for m,e,c in rows) and sum(c for m,e,c in rows)==(174353 if label=='a' else 224328), 'tests')
    for code in Path('.').rglob('*.py'):
        for node in ast.walk(ast.parse(code.read_text())):
            if isinstance(node,ast.Assert) or isinstance(node,ast.Constant) and type(node.value).__name__ in ("float","complex") or isinstance(node,ast.Name) and node.id in ('float','complex'):
                raise ValueError((code,node.lineno))
    for cpp in Path('.').rglob('*.cpp'):
        check(not re.search(r'\b(float|double|assert)\b|\d+\.\d+',cpp.read_text()),'C++ code')
    for file in Path('.').rglob('*.lean'):
        check(not re.search(r'\b(sorry|admit|axiom)\b',file.read_text()),file)
    check(not any(Path('.').rglob('*.pyc')) and not any(Path('.').rglob('__pycache__')), 'bytecode')
    print('PASS 16/16 overstated thresholds rejected, 16/16 invalid orbits rejected, 16/16 thresholds accepted per oracle')
    print('PASS 497 certificate rows agree with Lean data, 174 orbit decisions per oracle, no floats, bare asserts, proof holes or bytecode')


if __name__=='__main__':
    run()
