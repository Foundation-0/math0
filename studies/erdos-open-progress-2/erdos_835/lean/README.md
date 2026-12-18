# Scope of the Lean file

`Erdos835.lean` checks the finite arithmetic on which the notes rely, together with the one field lemma that closes the determinant obstruction. It says nothing about the existence of a colouring, and the combinatorial and group-theoretic arguments themselves are not formalised.

* `middle_layer`: $\binom{32}{16}=601{,}080{,}390=17\cdot35{,}357{,}670$.
* `lambda_integral_iff_prime`: for $3\le p\le31$, $p$ is prime exactly when $p\mid\binom{p+r}{r+1}$ for all $0\le r<p-1$, i.e. exactly when every single-system count $\lambda_r$ is an integer.
* `exchange_count`: $\binom{30}{15}=16\cdot17\cdot570{,}285$.
* `domain_sizes`: the 5,474 and 43,384 block counts of the two partial domains, and the 601,037,006 blocks left uncoloured.
* `orbit_bounds`: the ceilings 28,622,876 and 14,311,438 for groups of order 21 and 42.
* `involution_counts`: $2^{15}+16\binom{15}{7}=17\cdot7984$ and $2^{16}-\binom{16}{8}=17\cdot3098$.
* `sieve_table`: the full list of surviving prime cycle types $(q,a,b)$ in Section 3 of the symmetry note, computed by the same rule as `symmetry_sieve.py`.
* `additive_k16`, `binary_k8`, `window_k16`: the numerical inequalities used at $k=16$ and $k=8$ in the binary-measurement and Latin notes.
* `three_equal_squares`: over any field, three pairwise distinct elements cannot have equal squares.

The file uses Lean 4.36.0 and the Mathlib pinned in [`../../lean-env`](../../lean-env). Run `./run.sh` (or set `LEAN_PATH_OVERRIDE` to the `LEAN_PATH` of an existing build of that Mathlib). It compiles with `-DwarningAsError=true`, contains no `sorry`, `admit` or custom axiom, and its `#print axioms` output (the Lean section of [../logs/replay.txt](../logs/replay.txt); `../replay.sh --lean` also writes it to `build.log`, an untracked scratch file) lists only `propext`, `Classical.choice` and `Quot.sound`, or no axioms at all.
