# Witt Carry Obstruction

Pure-prelude Lean 4.37.1 formalization of length-2 and length-3 Witt vector carry obstructions (how carrying digits during addition prevents a linear lift modulo prime powers) with no imports, paired with a deterministic Python verifier.

## Contents

- `WittCarryObstruction.lean`: 788 lines, 117 theorems, zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Defines the truncated Witt vector rings `W2` and `W3` with explicit addition, negation, and multiplication laws.

  - Proves `no_additive_section`: no additive section lifts modulo a prime power `p^2` for any `p >= 2`.

  - Proves carry-cocycle identities and modular obstructions (`excess3_mod9_obstruction`, `excess5_mod25_obstruction`, `excess7_mod49_obstruction`).

  - Proves `seidel_trace_mod4` and `seidel_trace96_obstruction`.

- `verify_witt_carry.py`: Standalone Python standard library verifier with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 and `leanchecker --fresh` (isolated directory, zero errors, zero warnings):

```bash
lean --root=. -o WittCarryObstruction.olean WittCarryObstruction.lean
LEAN_PATH=. leanchecker --fresh WittCarryObstruction
```

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_witt_carry.py
python3 -I -O -B verify_witt_carry.py
python3 -I -B -W error verify_witt_carry.py
```

Output SHA-256 across all three modes: `bdb17f63c408bb830d34c4997cc7966aede744daf7c7a5078b280950116b5f36`.
