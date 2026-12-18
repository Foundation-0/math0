# Scope of the Lean verification

Two files, both compiled with Lean 4.36.0 by [run.sh](run.sh) with warnings as errors. [Obstruction.lean](Obstruction.lean) imports Mathlib, pinned at v4.36.0 in [../../lean-env](../../lean-env) (`lake exe cache get` there once, or point `LEAN_PATH_OVERRIDE` at an existing Mathlib v4.36.0 build). [Backward.lean](Backward.lean) imports only core Lean. Neither contains `sorry`, `admit` or a custom axiom, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound` (recorded in the Lean section of [../logs/replay.txt](../logs/replay.txt); `../replay.sh --lean` also writes it to `build.log`, an untracked scratch file because the repository ignores `*.log`).

`Obstruction.lean`, for [TAIL.md](../TAIL.md):

- `plus_one_run_lt`: Lemma 3. If $c_{n+1}=c_n+1$ and $d_{n+1}=d_na_n$ for $N\le n<N+L$, and $\gcd(c_n,d_n)=1$ for $N<n\le N+L$, then $L<\ell$ for every prime $\ell\mid a_N$.
- `no_infinite_plus_one_run`: the pattern cannot hold for all $n\ge N$ when $a_N\ge2$.
- `zero_error_absorbing`: if $C\mid D$, $C\mid D-E$ and $|2E|<C$ then $E=0$ (Lemma 4).
- `sylvester_of_zero_error`: a constant nonzero numerator with $D_n=(a_n-1)C$, $D_{n+1}=a_nD_n$, $D_{n+1}=(a_{n+1}-1)C$ gives $a_{n+1}=a_n^2-a_n+1$ (Lemma 4).

`Backward.lean`, for [BACKWARD.md](../BACKWARD.md): `finite_table` (the discriminant enumeration over digits $1,\dots,8$ and both pruning rounds), `test_square` (correctness of the integer square test), `switch_pattern` (two overlapping surviving triples ending in a change have digits $b,b,b,3b$), `prime_test_157` and `no_switch_mod_157` (the three scaled equations at such a change have no solution modulo 157).

Not formalised: Lemmas 1 and 2, Theorem A (Cook's repository has a Lean proof of its integer-state form), every result in RISES, VARIATION, ORDERS, SIEVE and RECURSIONS, and the passage from a rational tail to the congruences in BACKWARD.
