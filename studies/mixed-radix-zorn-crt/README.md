# Mixed-Radix Zorn Split-Octonion CRT

This study contains a pure `Init` Lean 4.37.1 proof module and three standalone Python standard library engines for mixed-radix residue-number arithmetic combining a hardware `2^k` channel (`m0 = 256`) with odd moduli, Hurwitz `D_4` mod-2 nilpotency obstructions, and Zorn split-octonion algebra modulo `2` and `256`.

## Contents

- `MixedRadixZornCrt.lean`: 96 theorems in pure `Init` Lean 4.37.1, with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.

- Proves coprimality of `2^k` with every odd modulus, Garner mixed-radix reconstruction, balanced representative recovery, and bitmask equivalence (`x & 0xFF = x mod 256`).

- Proves the Hurwitz `O_{D_4}/(2)` nilpotent sandwich obstruction establishing non-isomorphism to `F_4` and `M_2(F_2)` (not ruling out quotient maps), Zorn norm multiplicativity, simplicity of `Zorn(F_2)`, the Artin-Hensel lift `3e^2 - 2e^3`, and two INT32 endpoint checks (`131056 * 128^2 < 2^31` versus `131072 * 128^2 = 2^31`). The exact integer cutoff for K satisfying this inequality is 131071, computed by division; 131056 is the largest multiple of 16 within it. The Lean checks are endpoint inequalities, not a proof of sharpness. The split-rank table uses aligned example values and its conservation identity is arithmetic only, not a maximality theorem.

- `verify_mixed_radix_crt.py`: standalone Python verifier with zero bare `assert` statements checking `F_4` reducedness, Zorn norm multiplicativity, mod-2 and mod-256 homomorphisms, Artin-Hensel lifting, and INT32 accumulator bounds.

- `mixed_radix_zorn_crt.py`: standalone mixed-radix `2^8` plus odd-prime CRT and Zorn matrix-multiplication engine verifying 64-bit and 180-bit exact arithmetic with zero discrepancies.

- `hypercomplex_rns_layers.py`: standalone layer-footprint and accumulator-rank verifier comparing split-algebra RNS layers (`Spin(6)` / `Cl(0,6)` and Zorn `E_8`) against dense baselines.

- `SHA256SUMS.txt`: SHA-256 checksums for the verified files in this directory.

## Verification

Compile and check the Lean module with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh`:

```bash
lean -DwarningAsError=true -R . -o MixedRadixZornCrt.olean MixedRadixZornCrt.lean
LEAN_PATH=. leanchecker --fresh MixedRadixZornCrt
```

Run the Python verifier and engines across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm identical stdout with empty stderr:

```bash
python3 -I -B verify_mixed_radix_crt.py
python3 -I -B mixed_radix_zorn_crt.py
python3 -I -B hypercomplex_rns_layers.py
```
