"""Render the obstruction statements and their exact witnesses."""
from pathlib import Path
import sys

def triple(values):
    return '(' + ','.join(map(str, values)) + ')'

def section(seed, folder):
    data = Path('seeds', seed + '.fac').read_text().splitlines()
    n,rank = (5,60) if seed.endswith('f445') else (4,47)
    width = 4*n
    if data[0].split() != f'4 4 {n} 0 2 {rank} 1'.split() or len(data) != rank+1:
        raise ValueError(seed)
    terms = []
    for line in data[1:]:
        bits = line.split()
        if len(bits) != 16+2*width or set(bits) - {'0', '1'}:
            raise ValueError('malformed factor')
        terms.append(triple(int(''.join(part[::-1]), 2) for part in (bits[:16], bits[16:16+width], bits[16+width:])))
    ids = list(map(int, (folder / f'lift_{seed}.rows').read_text().split()))
    rows = [triple((k // (width*width), k // width % width, k % width)) for k in ids]
    term_lines = ',\n  '.join(terms)
    row_lines = ',\n  '.join(', '.join(rows[i:i+6]) for i in range(0,len(rows),6))
    return f'''
namespace {seed}
def terms : List Term := [
  {term_lines}]
def selected : List Row := [
  {row_lines}]

theorem certificate :
    terms.length = {rank} ∧ selected.length = {len(rows)} ∧
    selected.all (ok {n}) = true ∧ terms.all (vanishes selected) = true ∧
    S selected (base terms) % 4 ≠ S selected (matmul {n}) % 4 ∧
    S selected (matmul {n}) % 4 = 0 := by decide +kernel

theorem noLift (d : Nat → Delta) (extra : Row → Int)
    (h : S selected extra % 4 = 0) :
    ¬ ∀ r, ok {n} r = true → (lifted terms d r + extra r) % 4 = matmul {n} r % 4 :=
  obstruction terms selected (matmul {n}) certificate.2.2.1 certificate.2.2.2.1
    certificate.2.2.2.2.1 d extra h

theorem noPartialLift (d : Nat → Delta) (scale : Int) :
    ¬ ∀ r ∈ selected, lifted terms d r % 4 = scale * matmul {n} r % 4 :=
  sparse terms selected (matmul {n}) certificate.2.2.1 certificate.2.2.2.1
    certificate.2.2.2.2.1 certificate.2.2.2.2.2 d scale

#print axioms noLift
#print axioms noPartialLift
end {seed}
'''

src = Path('src/lift.in').read_text()
for name in ('f444', 'c3', 'atgl', 'path47', 'f445', 'optf444', 'optf445'):
    src += section(name, Path(sys.argv[1]))
Path(sys.argv[2]).write_text(src + '\nend Lifting\n')
