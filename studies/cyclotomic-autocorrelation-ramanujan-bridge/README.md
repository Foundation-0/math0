# Cyclotomic autocorrelation bridge

This study applies one operator, the periodic autocorrelation `C_f = f f*` in a finite group algebra, to problems that look unrelated: designs, quantum frame overlaps, Ramanujan Cayley graphs, and a restricted nonexistence result for circulant weighing matrices. Every count is reproduced by a standard-library Python verifier, and the shared identities are proved in Lean.

## Lean results

`CyclotomicAutocorrBridge.lean` imports only `Init`. It has 23 theorems and no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` declarations.

- `Table.invert`, `Table.inject` and `Table.parseval` prove unnormalized Fourier inversion, injectivity and the bilinear Parseval identity over any commutative ring with involution, from an abstract character table.
- `Table.power`, `Table.quartic` and `Table.flat_iff` prove that the transform of the autocorrelation is the squared modulus, the fourth-moment identity, and both directions of the equivalence between a flat spectrum and vanishing off-peak autocorrelation.
- `Table.amb_paf`, `Table.wh_fourier` and `Table.wh_iff` prove the quartic overlap expansion and the two-way scaled overlap equations used for the quantum frame checks.
- `Blocks.goethals_seidel` and `Blocks.eight_square` check every block Gram entry of the Goethals-Seidel four-block array and the commuting eight-square identity in the reversal algebra.
- `Descent.norm_div` and `Descent.odd_obstruction` prove that a norm `x * bar x` cannot have odd valuation at a prime fixed by conjugation, the engine behind the Butson exclusions.

The finite classifications (the order-732 enumeration, the dimension-199 table, the Sturm spectral tails, the 1728-word census) are not formalized in Lean. They are replayed by the Python verifier at the stated level of evidence.

## Exact Python checks

`verify_meta07_exact.py` uses only integers and exact fractions from the standard library, and every failed check raises an error. `run_r4.py` launches it under three isolated modes and requires byte-identical output.

- 1,728 distinct perfect phase words of length 54, falling into 333 sequence orbits under decimation, conjugation, rotation and global phase. Every word has essential phase order 36, so no equivalent Butson alphabet has order coprime to 36. These are sequence orbits, not classes under arbitrary monomial operations.
- In dimension 199, an algebraic frame over `Q(sqrt 2)` gives, for each of the 198 nonzero shifts, a scaled unitary circulant of order 199. The generating row has exactly two entry magnitudes, and entrywise phase extraction to a circulant complex Hadamard fails because flattening the two exceptional entries cannot cancel at the aligning lag. No claim of 198 inequivalent matrices is made.
- Six signed cyclic rows give six connected Ramanujan Cayley graphs of orders 52 to 348 through a sign-preserving reflection lift. Counts include repeated and isomorphic graphs. A seventh row of length 366 gives 14 strict spectral violations on each side and is reported as a failure.
- A restricted nonexistence result at order 732: a ternary circulant weighing matrix of weight 169 whose 169 occupied residues project injectively modulo 183 cannot be proper. The argument classifies 40 projected hole sets, reduces to two real signings, and eliminates all 16 fourth-root lifts. A solution whose support collides modulo 183 is not excluded.
- Four unrestricted Butson exclusions and four symmetry exclusions at order 30 from the character-norm obstruction. There is no unrestricted resolution of `BH(30,5)`.
- The equal-score tournament total for 11 teams, 16892685077134956432626821285067206614729, extracted from archived bin sums and checked against direct group-ring multiplication at small `n`.

## Reproduction

From this directory:

```bash
python3 -I -B run_r4.py
lake build
lake env leanchecker --fresh CyclotomicAutocorrBridge
```

`run_r4.py` runs the verifier under `-I -B`, `-I -O -B` and `-I -B -W error`, compares stdout byte for byte, requires empty stderr and unchanged inputs, and checks the published receipt `R4.txt`. All three modes exit 0 with identical output. The Lean build and the fresh kernel replay both exit 0. `SHA256SUMS` covers the committed files.

Stdout SHA-256: `0ec66dcff29777799957dffc00ef23dc2dcd6aef371c49e7d675cd413c88f36b`. Certificates SHA-256: `f3687ea2a02bf22ac6759ba898d93a9f7386e867c46dbc79241a09a993ba7253`.
