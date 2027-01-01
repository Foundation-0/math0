"""Recreate the checkpoint section of BinaryCertificate.lean on stdout.

The bootstrapping definitions and block composition lemma are handwritten.
Every generated equality is proved independently by Lean's kernel.
"""
from pathlib import Path

MAX_WIDTH = 20
MODULUS = 2**68
BLOCK = 2048
DIGITS = 23
BITS = 1600


def emit_row(q):
    size = 2**q
    x = 1
    sums = [0] * DIGITS
    start = 0
    name = f'c{q}_0'
    print(f'private theorem {name} : walk {size} 0 0 (1,0) = (1,0) := rfl')
    for i in range(1, size // 2 + 1):
        # Accumulate coefficient i-1 before advancing to coefficient i.
        delta = (x*x - 1) % MODULUS
        power = x
        for j in range(DIGITS):
            sums[j] += power
            power *= delta
        g = i & -i
        x = x * ((size - i) // g) * pow(i // g, -1, MODULUS) % MODULUS
        if i % BLOCK and i != size // 2:
            continue
        if max(sums).bit_length() > BITS:
            raise ArithmeticError('digit overflow')
        total = sum(z << (BITS * (DIGITS - 1 - j)) for j, z in enumerate(sums))
        state = f's{q}_{i}'
        prev = f's{q}_{start}' if start else '(1,0)'
        print(f'private def {state} : Nat × Nat := ({x}, {hex(total)})')
        print(f'private theorem block{q}_{i} : walk {size} {start} {i-start} '
              f'{prev} = {state} := by decide +kernel')
        print(f'private theorem c{q}_{i} : walk {size} 0 {i} (1,0) = {state} :=\n'
              f'  join (i:={start}) (k:={i-start}) (j:={i}) rfl {name} block{q}_{i}')
        start = i
        name = f'c{q}_{i}'
    print(f'private theorem v{q} : valid {q} (total {q}) :=\n'
          f'  finish (p:={size}) (n:={i}) rfl rfl {name} (by decide +kernel)')


def main():
    path = Path(__file__).with_name('BinaryCertificate.lean')
    header, marker, _ = path.read_text().partition('private theorem c5_0')
    if not marker:
        raise ValueError('missing checkpoint marker')
    print(header.rstrip() + '\n')
    for q in range(5, MAX_WIDTH + 1):
        emit_row(q)
    print('theorem checks (q : Nat) (hl : 5 ≤ q) (hu : q ≤ 20) : valid q (total q) := by')
    for i in range(5, MAX_WIDTH):
        print(f'  by_cases h{i} : q = {i}\n  · subst q; exact v{i}')
    print(f'  have h : q = {MAX_WIDTH} := by omega\n  subst q; exact v{MAX_WIDTH}')
    print('end BinaryCertificate')


if __name__ == '__main__':
    main()
