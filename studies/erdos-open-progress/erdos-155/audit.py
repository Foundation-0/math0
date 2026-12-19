"""Static audit of the checkers and Lean sources in this directory.

Python: no assert statements, no true division, no float or complex
literals or conversions. C and C++: no floating types, assert or float
literals outside comments and strings. Lean: no proof holes, axiom
declarations or native_decide. No cached bytecode anywhere.
"""
import ast
import hashlib
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent
if not sys.dont_write_bytecode:
    raise SystemExit('run with python3 -I -B')

pys = sorted(root.rglob('*.py'))
for py in pys:
    for node in ast.walk(ast.parse(py.read_text())):
        if isinstance(node, (ast.Assert, ast.Div)):
            raise SystemExit('%s:%d %s' % (py.relative_to(root), node.lineno, type(node).__name__))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise SystemExit('%s:%d float literal' % (py.relative_to(root), node.lineno))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ('float', 'complex'):
            raise SystemExit('%s:%d float call' % (py.relative_to(root), node.lineno))

natives = sorted([*root.rglob('*.c'), *root.rglob('*.cpp')])
for src in natives:
    raw = re.sub(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"', '', src.read_text(), flags=re.S)
    if re.search(r'\b(?:float|double|assert|atof|strtod)\b|\b\d+\.\d*|\.\d+\b|\b\d+[eE][+-]?\d+', raw):
        raise SystemExit('%s: inexact or assert token' % src.relative_to(root))

leans = sorted(root.joinpath('lean').glob('*.lean'))
for lean in leans:
    if re.search(r'\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\b', lean.read_text(), flags=re.M):
        raise SystemExit(str(lean.relative_to(root)))

for path in root.rglob('*'):
    if path.name == '__pycache__' or path.suffix in ('.pyc', '.pyo'):
        raise SystemExit(str(path.relative_to(root)))

print('python=%d native=%d lean=%d' % (len(pys), len(natives), len(leans)))
print('CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0 SORRY=0')
for f in [*pys, *natives, *leans]:
    print(hashlib.sha256(f.read_bytes()).hexdigest(), f.relative_to(root).as_posix())
