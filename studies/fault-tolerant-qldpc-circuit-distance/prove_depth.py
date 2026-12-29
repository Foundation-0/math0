"""Optional generation of the degree-six impossibility proof.

Requires python-sat 1.9.dev28 and drat-trim. Verification only requires
the standard library. Run from the project root with the path to drat-trim
as the first argument. Generated artifacts go into work/depth.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from pysat.solvers import Solver

from schedule import search


def pack(lits):
    a = b = 0
    for i in lits:
        if i > 0:
            a |= 1 << i
        else:
            b |= 1 << -i
    return a, b


def proof_lines(formula, proof):
    roots = [tuple(sorted(row)) for row in formula]
    ids = {row: i+1 for i, row in enumerate(sorted(roots))}
    alias = {i+1: ids[row] for i, row in enumerate(roots)}
    clauses = [None] + list(map(pack, sorted(roots)))
    for line in proof:
        if b'd' in line:
            continue
        k = line.index(b' 0 ')
        number, *lits = map(int, line[:k].split())
        # Propagate the indicated reasons under the negation of the lemma.
        fa, fb = pack(lits)
        used = []
        for j in map(int, line[k+3:].split()):
            if j <= 0:
                raise ValueError('expected propagation conflict')
            i = alias[j]
            x, y = clauses[i]
            left = (x & ~fa) | (y & ~fb)
            if not left:
                used.append(i)
                break
            if (x & fb) | (y & fa):
                continue
            if left.bit_count() != 1:
                raise ValueError('invalid propagation step')
            used.append(i)
            fa |= left & y
            fb |= left & x
        # Walk back from the conflict and resolve away propagated bits.
        path = [used.pop()]
        a, b = clauses[path[0]]
        for i in reversed(used):
            x, y = clauses[i]
            pivot = (a & y) | (b & x)
            if not pivot:
                continue
            if pivot.bit_count() != 1:
                raise ValueError('invalid resolution step')
            a, b = (a | x) ^ pivot, (b | y) ^ pivot
            path.append(i)
        if len(path) == 1:
            alias[number] = path[0]
            continue
        alias[number] = len(clauses)
        clauses.append((a, b))
        yield (','.join(map(str, path)) + '\n').encode('ascii')
        if not (a or b):
            return
    raise ValueError('empty clause not produced')


def split_csv(lines, target):
    target.mkdir(parents=True, exist_ok=True)
    part = 0
    while first := next(lines, None):
        with (target/f'{part:03}.csv').open('wb') as stream:
            stream.write(first)
            for _ in range(49999):
                line = next(lines, None)
                if line is None:
                    return
                stream.write(line)
        part += 1


def generate(trimmer):
    work = Path('work/depth')
    work.mkdir(parents=True, exist_ok=True)
    tempfile.tempdir = str(work.resolve())
    formula = next(search('113-10-9', 0, 1, full=True, formula=True))
    # Reverse time when needed to put the first edge in the first half.
    formula.append((1, 2, 3))
    cnf = work/'problem.cnf'
    raw = work/'raw.drat'
    proof = work/'trim.lrat'
    with cnf.open('w') as out:
        n = max(abs(v) for cl in formula for v in cl)
        print('p cnf', n, len(formula), file=out)
        for cl in formula:
            print(*cl, 0, file=out)
    with Solver('cadical300', bootstrap_with=formula, with_proof=True) as solver:
        if solver.solve() is not False:
            raise ValueError('expected unsatisfiability')
        solver.solver.prfile.seek(0)
        with raw.open('wb') as out:
            shutil.copyfileobj(solver.solver.prfile, out)
    # Some builds emit a trailing partial sequence of propagated units.
    # Only the verified resolution chains are used as the certificate.
    proc = subprocess.run(
        [trimmer, cnf, raw, '-L', proof, '-l', work/'trim.drat', '-c', work/'core.cnf', '-U'],
        stdout=subprocess.PIPE)

    if b's VERIFIED' not in proc.stdout:
        raise ValueError('failed to trim proof')
    with proof.open('rb') as f:
        split_csv(proof_lines(formula, f), work/'resolution')


if __name__ == '__main__':
    generate(sys.argv[1])
