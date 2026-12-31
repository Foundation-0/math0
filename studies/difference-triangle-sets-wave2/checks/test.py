"""Compile the independent programs. Compare their complete distance complements."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
from collections import Counter
import ast
import itertools
import json
import re
import sys

root = Path(__file__).resolve().parent.parent
modes = (['-I', '-B'], ['-I', '-O', '-B'], ['-I', '-B', '-W', 'error'])


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def encode(rows):
    return ''.join(' '.join(map(str, row))+'\n' for row in rows).encode()


def damage(rows, k, scope):
    raw = encode(rows)
    yield 'short family', encode(rows[:-1])
    yield 'long family', raw + encode(rows[:1])
    yield 'narrow', encode([rows[0][:-1]] + rows[1:])
    yield 'wide', encode([rows[0] + [scope+1]] + rows[1:])
    yield 'negative', b'-1' + raw[1:]
    yield 'translated', b'1' + raw[1:]
    yield 'overflow', b'9'*50 + raw[1:]
    yield 'leading zero', b'0' + raw
    yield 'truncated', raw[:-1]
    yield 'junk', raw + b'!\n'
    yield 'binary', raw.replace(b' ', b'\x00', 1)
    yield 'empty field', raw.replace(b' ', b'  ', 1)
    yield 'two equal marks', encode([[0, 0] + rows[0][2:]] + rows[1:])
    yield 'decrease', encode([[0, rows[0][2], rows[0][1]] + rows[0][3:]] + rows[1:])
    peak = next(i for i, r in enumerate(rows) if r[-1] == scope)
    others = rows[:peak] + rows[peak+1:]
    yield 'out of scope', encode([rows[peak][:-1] + [scope+1]] + others)
    yield 'too short', encode(others + [others[0]])
    yield 'two equal rulers', encode([rows[peak]] + others[1:] + [rows[peak]])
    yield 'internal collision', encode([list(range(k+1))] + others[1:] + [rows[peak]])
    # Reflect a different ruler. Each row is still a Golomb ruler, with
    # distinct coordinates, and the family still attains the claimed scope.
    src = others[0]
    reflected = [src[-1]-x for x in reversed(src)]
    yield 'across rows', encode([rows[peak], reflected] + others[:-1])
    # Change a single interior mark, keeping every row individually legal.
    for i, r in enumerate(rows):
        for j in range(1, k):
            for t in range(r[j-1]+1, r[j+1]):
                if t == r[j]:
                    continue
                s = r[:j]+[t]+r[j+1:]
                if len({b-a for a,b in itertools.combinations(s,2)}) != k*(k+1)//2:
                    continue
                other = {b-a for h, u in enumerate(rows) if h != i
                         for a,b in itertools.combinations(u,2)}
                if any(b-a in other for a,b in itertools.combinations(s,2)):
                    yield 'one moved mark', encode(rows[:i]+[s]+rows[i+1:])
                    return
    raise ValueError("missing mutation")


def check_codes(rows, m):
    # For each pair, count overlaps at every cyclic shift directly.
    length = 2*m + 1
    for i, r in enumerate(rows):
        for j, s in enumerate(rows[:i+1]):
            counts = Counter((y-x) % length for x in r for y in s)
            if i == j:
                require(counts.pop(0) == len(r), 'autocorrelation')
            require(max(counts.values()) == 1, 'cyclic collision')


def main(work):
    binary = work/'check'
    replay = work/'replay'
    for src, out in [(root/'checks/check.cpp', binary),
                     (root/'construction/replay.cpp', replay)]:
        run(['g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
             str(src), '-o', str(out)], check=True)
    lean = (root/'lean/Rulers.lean').read_text()
    table = [tuple(map(int, line.split())) for line in
             (root/'bounds.tsv').read_text().splitlines()[1:]]
    require(len(set(t[:2] for t in table)) == len(table), 'duplicate cell')
    names = {f'n{n}k{k}' for n,k,*_ in table}
    require(names == {f.stem for f in (root/'data').glob('*.txt')}, 'file set')
    require(names == set(re.findall(r'^theorem (n\d+k\d+) :', lean, re.M)), 'theorem set')
    claims = json.loads((root/'sources.json').read_text())['families']
    require(table == [(x['n'], x['k'], x['scope'], x['total'], x['distances'])
                      for x in claims], 'metadata')
    yes, no = [], []
    categories = Counter()
    for n,k,m,total,size in table:
        tag = f'n{n}k{k}'
        path = root/'data'/(tag+'.txt')
        recipe = root/'construction/recipes'/(tag+'.txt')
        data = path.read_bytes()
        result = run([str(replay)], input=recipe.read_bytes(), stdout=PIPE, check=True)
        require(result.stdout == data, 'replay '+tag)
        rows = [list(map(int, line.split())) for line in data.splitlines()]
        literal = lean.split('def rows_'+tag+' : List (List Nat) :=',1)[1].split('theorem',1)[0]
        require(ast.literal_eval(literal.strip()) == rows, 'proof data '+tag)
        require(f'theorem {tag} : DTS {n} {k} {m} :=' in lean, 'statement '+tag)
        check_codes(rows,m)
        yes.extend(map(str, (n,k,m,path)))
        seen = set()
        for reason, bad in damage(rows,k,m):
            require(bad != data and bad not in seen, 'duplicate damage '+reason)
            seen.add(bad)
            categories[reason] += 1
            damaged = work/('case'+str(len(no)//4))
            damaged.write_bytes(bad)
            no.extend(map(str,(n,k,m,damaged)))

    programs = [[str(binary)]]
    for script in ['sums.py','bits.py']:
        for mode in modes:
            programs.append([sys.executable,*mode,str(root/'checks'/script)])
    ref = None
    for command in programs:
        good = run(command+yes, stdout=PIPE, stderr=PIPE)
        require(good.returncode == 0 and not good.stderr, (command,good.stderr))
        if ref is None:
            ref = good.stdout
            require(len(ref.splitlines()) == len(table), 'line count')
            for line, expected in zip(ref.splitlines(), table):
                v = list(map(int,line.split()))
                require(tuple(v[:5]) == expected, 'bound totals')
                require(len(v[5:]) == v[2]-v[4], 'complement size')
        require(ref == good.stdout, 'parity')
        wrong = run(command+no, stdout=PIPE, stderr=PIPE)
        require(wrong.returncode == 1 and not wrong.stderr and
                wrong.stdout == b'INVALID\n'*(len(no)//4), ('tamper',command,wrong.stderr))
    print(len(table), 'families reproduced byte for byte and matched to theorem inputs')
    print(sum(t[0] for t in table), 'rulers,',sum(t[4] for t in table),'positive distances')
    print(len(table), 'cyclic codes passed direct shift counts')
    print(len(programs), 'runs agreed on all totals and missing distances')
    print(len(categories),'damage classes,',len(no)//4,'distinct damaged files,',
          len(programs)*len(no)//4,'rejections, 0 accepted')


with TemporaryDirectory(dir=root) as temp:
    main(Path(temp))
