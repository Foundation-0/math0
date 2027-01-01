# Even-projection sets and a cofactor ceiling escape at weight 8

This directory holds a referee audit of two candidate theorems on finite point sets with even projections, and an exact search for quasi-cyclic CSS codes at row weight 8 whose cofactor distance ceiling exceeds 24. Every proof listed below compiles in Lean 4.37.1 with `Init` only (no Mathlib, no `sorry`, no custom axioms). Every computation uses Python integers and `fractions.Fraction`.

Novelty tags: N0 means known or a direct check of a known argument; N1 means a new exact instance or a new verified computation; N2 would mean a new theorem, and nothing here carries N2.

## Part A: spanning line-all-even sets and all-even sets

Theorem A (candidate) states that the minimum size of a spanning line-all-even set in dimension d is (8+o(1))d. Theorem B (candidate) states that a nonempty all-even set in dimension d has more than d^(7/6)/128 points.

| Item | Status | Tag |
|---|---|---|
| Upper bound 8d+14: 38-point seed certificate (distinct points, box, zero parity loss mask) | Lean, kernel `decide` | N0 |
| Lower bound of Theorem A, small-column step | Gap found, not repaired, no counterexample | N1 |
| Theorem B sampling constants and final exponent | Lean | N0 |
| Theorem B structural lemmas (quotient, exceptional pairs, symmetry transfer) | Read, not re-proved | open |
| Sharper exponent than 7/6 | Not obtained | open |
| Exact obstruction certificate in dimension 3 | Not obtained | open |

The gap sits in the transfer of the small-column classification to actual columns. A monochromatic triangle of good pairs with a common matching gives, inside the middle column j, equalities of right quotients g g'^(-1) indexed by pairs (t,t') and (s,s'). The classification lemma needs the left self-product A_j^*A_j to vanish, which requires these equalities to pair up all ordered pairs of A_j with no fixed points.

The argument as written does not show this, so A_j^*A_j = 0 does not follow from the stated reasoning.

An exhaustive search over the 210 four-element subsets of scalar affine maps with slopes in {1,-1} and translations in {0,...,4} found no good triangle with nonzero middle self-product (`py/a1_ramsey_probe.py`; the `--full` option adds a 1820-set pool). Theorem A therefore stays a candidate whose lower bound has one unrepaired step.

For Theorem B, the following integer facts are checked in Lean: 28672 t^3 < (64t)^3 and 262144 t^4 <= (64t)^6 for t >= 1, and d < (64t)^6 with t d <= 2n implies d^7 < (128n)^6, which is n > d^(7/6)/128.

Theorem B does not use the classification lemma, so the gap above does not affect it. Its remaining inputs are the quotient and exceptional-pair lemmas shared with Theorem A, which were read but not formalized.

## Part B: cofactor ceilings at row weight 8

For a CSS pair of monomial matrices over F2[G] with G abelian, each set J of m+1 columns gives a cofactor (Cramer) vector in the kernel, and its weight is at most the support permanent sum Gamma_J = sum over j in J of perm(S[:, J - j]). This bound is classical for quasi-cyclic LDPC codes (MacKay and Davey 2004; Smarandache and Vontobel 2012), tag N0.

For the all-ones 3 x 8 support of two-block weight-8 lifts every Gamma_J equals (m+1) m! = 24, which caps the distance at 24 whenever some cofactor is a nontrivial logical.

| Result | Value | Evidence | Tag |
|---|---|---|---|
| Cramer identity for 3 x 4 matrices over any commutative ring | holds | Lean `cramer_3x4` | N0 |
| min Gamma_J, all-ones 3 x 8 support | 24 | Lean `wall_3x8` | N0 |
| min Gamma_J, pair-deleted 4 x 10 support (row i zero on columns 2i, 2i+1) | 40 | Lean `ceiling_4x10` | N1 |
| Maximum of min Gamma_J over 1331 enumerated 4 x 10 row-weight-8 supports | 40, attained once | `py/b0_support_ceiling_probe.py` | N1 |
| Isotropic pair-partition instance, P = 61 (n = 610, k = 122) | least cofactor weight 24 | `results/b2_escape_search_P61.txt` | N1 |
| Isotropic pair-partition instance, P = 127 (n = 1270, k = 254) | least cofactor weight 36, nontrivial in both sectors | `results/b2_escape_search_P127.txt` | N1 |

The P = 127 instance is printed in full (exponent matrix A and twists h) and reproduces with `python3 -I -B py/b2_escape_search.py 3 127 400` in about 25 seconds.

Every nonzero cofactor vector in each sector (252 column sets per sector) has weight at least 36, and the lightest ones are nontrivial logicals, so the 24 wall does not apply to this code and its cofactor ceiling is d <= 36, giving kd^2/n <= 259.2. The support bound 40 gives kd^2/n <= 320 for any instance of this support with k = 2P.

Scope: these are ceilings. The true minimum distance of the P = 127 code was not computed, and a low-weight logical outside the cofactor family could make it smaller than 24. A distance certificate is the next check.

## Files

| Path | Content |
|---|---|
| `lean/CofactorEscape/ErdosSeed.lean` | Seed certificate and counting lemmas (4 theorems) |
| `lean/CofactorEscape/Escape.lean` | Theorem B constants, Cramer identity, two permanent ceilings (6 theorems) |
| `py/qc_core.py` | Exact quasi-cyclic CSS tools: expansion, rank, cofactor scan with syndrome check |
| `py/b2_escape_search.py` | Seeded search for isotropic 4 x 10 pair-partition lifts |
| `py/b0_support_ceiling_probe.py` | Support permanent ceilings over all row-weight-8 supports |
| `py/a1_ramsey_probe.py` | Exact search for a counterexample to the small-column transfer |
| `results/` | Outputs of every run, `#print axioms`, checker log, interpreter-mode log |

## Reproduce

```
cd lean && lake build --wfail
lake env leanchecker --fresh -v CofactorEscape
cd .. && python3 -I -B py/b0_support_ceiling_probe.py
python3 -I -B py/b2_escape_search.py 3 127 400
sha256sum -c SHA256SUMS
```

Axioms reported by `#print axioms`: a subset of `propext`, `Classical.choice`, `Quot.sound` for every theorem. The kernel replay with `leanchecker --fresh` exits 0 for `CofactorEscape`, `CofactorEscape.ErdosSeed` and `CofactorEscape.Escape`. All scripts exit 0 with identical output under `-I -B`, `-I -O -B` and `-I -B -W error`, and they contain no `assert` statements.
