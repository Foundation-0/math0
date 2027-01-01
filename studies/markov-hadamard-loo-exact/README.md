# Markov MVT Polynomial Balls, 16-Point Walsh-Hadamard, and Exact LOO Identities

The Lean module contains 45 public declarations and one private helper, and uses integer and natural-number arithmetic. Two Python verifiers cover finite numerical examples.

- Part I proves ball arithmetic and a conditional enclosure transfer. `markov_mvt_ball_sound` assumes the enclosure inequality, rather than deriving it from a derivative bound. The Markov slope declarations compare supplied integer polynomial constants; they do not formalize Legendre/Chebyshev polynomials, derivatives or sharp extremal inequalities. Rump perturbation transfer is algebraic. `lehmann_temple_lower_bound` rearranges an assumed nonnegative spectral residual; it does not prove the spectral premise or define an operator/eigenvalue.
- Part II proves the scaled 16-point WHT involution, inner product and Parseval identities, and injectivity for the defined butterflies.
- Part III proves the 2D/3D Cholesky quadratic cancellation and dimension-n LOO residual algebraic identity.
- `markov_legendre_ball.py` implements and benchmarks interval enclosures and cited Markov/Rump/Temple formulas through degree 100. `hadamard_cholesky_loo_r4.py` checks exact integer/rational WHT, Cholesky and a finite LOO ridge example. Neither replaces the missing analytic formalization of Part I.
- `check_axioms.lean` audits the declarations, and `SHA256SUMS.txt` seals the files.

## Verification

Compiled and verified under Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o MarkovHadamardLoo.olean MarkovHadamardLoo.lean
LEAN_PATH=. leanchecker --fresh MarkovHadamardLoo
LEAN_PATH=. lean check_axioms.lean
```

All 45 public theorems passed `#print axioms`, depending only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Python engines run across all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical stdout, empty stderr):

- `hadamard_cholesky_loo_r4.py`: stdout SHA-256 `d1a04977bb60` (body SHA-256 `3c0b1fa8eb546783`, `HADAMARD_CHOLESKY_LOO_R4_PASS`).
- `markov_legendre_ball.py`: stdout SHA-256 `53aa2e5ff8eb` (`STATUS PASS`).
