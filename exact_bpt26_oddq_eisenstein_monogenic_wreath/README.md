# Exact BPT > 25 qLDPC Frontier, Odd-q Eisenstein Overshoot Census, and Monogenic Wreath Galois Factors

Verification suite: `verify_bpt25_q3_q5_obstruction_monogenic_wreath.py` (pure Python
stdlib; exact integer, `Fraction`, and bit-packed F_2 arithmetic; zero floats, zero
bare asserts, zero external dependencies, fully deterministic). Running it regenerates
`results.json` byte-identically under all three invocation modes:

```
python3 -I -B verify_bpt25_q3_q5_obstruction_monogenic_wreath.py
python3 -I -O -B verify_bpt25_q3_q5_obstruction_monogenic_wreath.py
python3 -I -B -W error verify_bpt25_q3_q5_obstruction_monogenic_wreath.py
```

Every mode reports `VERIFICATION PASS: checks=10/10, traps=8/8` with identical
`results.json` SHA256. `SHA256SUMS.txt` records the digests of all files in this
directory.

## Pillar 1: Weight-8 girth-6 exact-distance BPT codes above 25

- Abelian `Z_24 x Z_4` `[[192, 20, 16]]`: `d_X = d_Z = 16` proved via 4-stage central
  binary lifting `Z_6xZ_2 -> Z_12xZ_2 -> Z_24xZ_2 -> Z_24xZ_4` plus an entrywise
  `H_X <-> H_Z` isometry; exact BPT = 80/3 = 26.67 > 25.
- Non-abelian left-right 2BGA `D_4 x Z_12` `[[192, 16, 16]]`: `d_X = d_Z = 16` proved
  independently on both `H_X` and `H_Z` via 4-stage central lifting
  `(D_4/Z)xZ_3 -> D_4xZ_3 -> D_4xZ_6 -> D_4xZ_12`; exact BPT = 64/3 = 21.33 > 20.
  Nontransitive row orbits `[24, 24, 48]` exclude any abelian BB presentation while
  confirming the left-right 2BGA realization.
- Complete verified parity-check specs (`H_X`, `H_Z`) and logical witnesses exported
  for `Z_14xZ_6` `[[168, 18, 14]]`, `Z_24xZ_4` `[[192, 20, 16]]`, and `D_4xZ_12`
  `[[192, 16, 16]]` as GPU decoding handoff specs.

## Pillar 2: Odd-q Eisenstein overshoot census (q = 3, 5)

- q = 3: across all 64 prime levels `p == 1 (mod 9)` with `p <= 2600`, 62/64 hit
  exact 1x; only `p = 307` (3x) and `p = 2089` (9x) overshoot. At `p = 2089` an exact
  Newton-lifted 3-adic Eisenstein eigenpair resolves `local_mE = 1` vs other = 2 at
  `ell = 59` via a mod-3 congruent EC pair, cured by the generator
  `G = (T_5 - 6) + (T_2 - 3)` with `v_3 = 1`, alongside a Newton-lifted 3-adic
  Gorenstein DVR analysis and the Mazur local law.
- q = 5: across all 79 prime levels `p == 1 (mod 5)` with `p <= 2200`, 79/79 hit
  exact 1x (zero overshoots), reflecting the 3-residue good-prime obstruction
  (`ell == 2, 3, 4 mod 5`).
- Richaud-Degert `p = 1297 = 36^2 + 1`: class group `Cl = <[p_2]> = Z/11Z` with
  length-6 principal cycle `[1, 18]`, plus a Z_2-saturated 10-dimensional F_1024
  dihedral Hecke module `ker(Phi_11(T_2))` matching 9/9 primes.
- Exact hypothesis boundaries at `p = 1129` (split nonunit `ell = 3` on `Phi_3` vs
  unit on `Phi_9`) and `p = 2089` (principal `[p_2] = 1` gives a missing mod-2
  dihedral module).

## Pillar 3: Unconditionally monogenic S_d fields and wreath Galois factors

- First unconditionally monogenic `S_16` field (569a, disc = 73 * P_24 with a
  Pocklington-proved 24-digit prime cofactor).
- Monogenic `S_14` (521a, prime discriminant P_22 certified by Pocklington) and
  ramified-square monogenic `S_14` (509a, `2^4 * 3^3 | disc`, Dedekind-maximal at
  2 and 3).
- Sharpest prime-level wreath Galois factors: `p = 491` degree 10 with exact
  `Gal = S_5 wr C_2` (`|G| = 28800`, index 126 in `S_10`, via
  `4*f_10 = A^2 - 5*B^2` over `Q(sqrt(5))`) and `p = 293` degree 8 with exact
  `Gal = C_2 wr S_4` (`|G| = 384`, index 105 in `S_8`, via an exact `K_8/K_4`
  tower), plus `D_4` (`p = 137, 173`) and `C_3` (`p = 97, 127`) hierarchy members.
- 9-digit Dedekind index obstructions on 701a (`S_21`: exact index 103597411) and
  631a (`S_20`: 182645809 divides the index), proving bounded small-prime checks
  cannot certify monogenicity.

## Files

- `verify_bpt25_q3_q5_obstruction_monogenic_wreath.py`: the exact-arithmetic
  verification suite (10 checks C01-C10, 8 negative traps T01-T08).
- `results.json`: deterministic machine-readable output of a full run.
- `SHA256SUMS.txt`: SHA256 digests of the files in this directory.
