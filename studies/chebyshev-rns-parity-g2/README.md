# Chebyshev Single-Byte RNS Ceiling, Mod-2 Ramification, Affine SRAM Swizzle, and Infinite-Order G_2(Q) Automorphism

Standalone Lean 4.37.1 (`import Init` only) formalization and exact Python verifier for four linked algebraic constraints on exact arithmetic hardware and symmetry-invariant routing.

This study proves that replacing the five smallest odd primes in an 8-bit residue number system with maximal prime powers below 256 raises capacity from 341.88 to 362.83 bits with zero extra channels, equals `lcm(1..256)`, and bounds every pairwise-coprime single-byte pool.

It also formalizes the mod-2 Cartan ramification split between `D_4` and `E_8`, proves modular arithmetic and injectivity lemmas for affine bank maps, and checks concrete bank-multiplicity grids in the independent Python engine, and constructs an infinite-order rational `G_2` octonion automorphism preserving the associative 3-form.

## Contents

- `ChebyshevRnsParityG2.lean`: 723 lines, 56 public theorems (60 total with 4 private helpers), `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` or `exponentiation.threshold` overrides.

  - Section 1 (Chebyshev single-byte RNS ceiling): proves `chebyshevPool256_len` (54 channels), bit brackets `[2^333, 2^334)`, `[2^341, 2^342)`, and `[2^362, 2^363)`, exact gain `2,027,025x` (`chebyshev_exact_lift_factor`), pairwise coprimality, coprimality to 8, balanced signed `int8` residues (`<= 125`), universal LCM optimality (`chebyshev_single_byte_rns_optimal`), and `s32_accum_limits`.

  - Section 2 (Mod-2 Cartan ramification): proves `det_cD4` (`4`), `det_cE8` (`1`), `cartan_mod2_dichotomy`, `e8_left_inverse`, `e8_right_inverse`, `e8_radical_trivial`, `d4_radical_two_bits`, and `d4_radical_nontrivial`.

  - Section 2b (Affine SRAM swizzle): proves `even_bank_odd_slope_obstruction`, `bank32_affine_lower_bound` (odd-slope gcd maximum `>= 4`, product `>= 8`), `bank32_xor_diag_crash` (all diagonal indices map to zero), the `a = 3` row/column injectivity and gcd identities (4 and 2), universal 4-axis injectivity at `a = 2` for every `N` coprime to 6, and `kishnawi_31_all_four_axes`. The actual `(1,1,4,2)` multiplicities for slope 3 and `(1,1,1,1)` for 31 banks are concrete Python grid checks, not Lean conflict-count optimality theorems. No hardware performance or conflict timing is claimed.

  - Section 3 (Infinite-order `G_2(Q)` automorphism and `S4M-03`): proves `g2Rot5_mul_hom`, `g2Rot5_normSq`, `g2Rot5_re_invariant`, `g2Rot5_phi3_invariant`, `g2Shift_mul_hom`, the mod-5 induction (`g2Rot5Pow_mod5`) yielding `g2Rot5_infinite_order`, `phi3_chiral_separation`, and norm preservation for the implemented unitary generators. `s4m03_quotient_dimensions` checks subtraction on literal dimension values only; no group action, orbit or quotient dimension is proved by that lemma.

- `check_axioms.lean`: 58 lines, standalone axiom audit printing axioms for all 56 public theorems without modifying the main Lean file.

- `chebyshev_rns_parity_g2_engine.py`: 294 lines, Python standard library (`int`, `fractions.Fraction`, `hashlib`) verifier with zero bare `assert` statements checking all four algebraic claims independently.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o ChebyshevRnsParityG2.olean ChebyshevRnsParityG2.lean
LEAN_PATH=. leanchecker --fresh ChebyshevRnsParityG2
LEAN_PATH=. lean check_axioms.lean
```

All 56 public theorems passed `#print axioms`: 13 depend on no axioms, and 43 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Python engine run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B chebyshev_rns_parity_g2_engine.py
python3 -I -O -B chebyshev_rns_parity_g2_engine.py
python3 -I -B -W error chebyshev_rns_parity_g2_engine.py
```

Output SHA-256 across all three modes: `99bc1471eca9` (receipt body SHA-256 `29c8784fbae8339a`, status `CHEBYSHEV_RNS_PARITY_G2_PASS`).
