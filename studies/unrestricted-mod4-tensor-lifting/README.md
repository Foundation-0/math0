# Unrestricted local mod-4 lifts of binary matrix multiplication schemes

This package studies one question about binary (F2) decompositions of matrix multiplication tensors. Given a rank-R decomposition D that is correct modulo 2, can it be lifted to a decomposition that is correct modulo 4 by perturbing its factors and adding a few extra rank-one terms? The extra terms may be arbitrary integer (or Z/4Z) rank-one tensors.

## Setting

Let T be the matrix multiplication tensor and let D be the sum of u_r (x) v_r (x) w_r for r = 1..R, with binary factors and D = T (mod 2). Define the parity defect b = (D - T)/2 mod 2. Let J_D be the F2-linear tangent map that sends perturbations (du, dv, dw) to the sum over r of du_r (x) v_r (x) w_r + u_r (x) dv_r (x) w_r + u_r (x) v_r (x) dw_r. Put

mu_i(D) = min over X of rank_F2 flatten_i(b + J_D X),  for i = 1, 2, 3.

A local lift with Delta extra terms is an identity modulo 4 of the form

L = sum_r (u_r + 2 du_r) (x) (v_r + 2 dv_r) (x) (w_r + 2 dw_r) + x_1 + ... + x_Delta = T (mod 4),

where each x_s = a_s (x) b_s (x) c_s is an arbitrary integer rank-one tensor.

## Main theorem (machine-checked)

**Theorem (unrestricted lift bound).** If a local lift with Delta extra terms exists, then the extra terms sum to an even tensor 2E, E lies in the coset b + im J_D, and every flattening of E has F2-rank at most Delta. Hence Delta >= max_i mu_i(D).

The key step is a matrix lemma. Suppose a sum of n integer rank-one matrices is 2N. Then N mod 2 is a sum of at most n rank-one matrices over F2. The proof is an induction that either halves an even left factor or shears the remaining terms along a row where the left factor is odd. No evenness assumption on the extra terms is needed.

Consequences, all proved in Lean:

- **Delta = 1.** If x_1 = 0 (mod 2) then some factor of x_1 is even, since a rank-one tensor over F2 vanishes only when a factor does. So mu_i(D) >= 2 in any one mode rules out every unrestricted rank-(R+1) lift.

- **Delta = 2.** If x_1 + x_2 = 0 (mod 2), then either both terms have an even factor, or their factors agree modulo 2. Signs are absorbed because -1 = 1 in F2.

- **Delta = 2, paired case.** Here x_1 + x_2 = 2(a (x) b (x) c + da (x) b (x) c + a (x) db (x) c + a (x) b (x) dc) (mod 4). This tangent tensor has all three flattening ranks at most 2. So max_i mu_i(D) >= 3 rules out every unrestricted rank-(R+2) lift.

- **General Delta.** The bound rank <= Delta is sharp: the terms 2 e_0 (x) e_0 (x) e_0 and 2 e_1 (x) e_1 (x) e_1 give mode-1 rank exactly 2.

- **Delta = 3.** The bound is 3 in every mode. A naive count gives 4 where three paired factors share a direction, but those factors span only two directions.

**Tensor rank is not bounded by Delta.** An exhaustive 2x2x2 check over Z/4Z (`src/small_cases.py`) shows that pairs of rank-one terms can produce the W tensor e_1 e_0 e_0 + e_0 e_1 e_0 + e_0 e_0 e_1, which has F2 tensor rank 3. One example is (1,0)(x)(1,0)(x)(1,0) + (3,2)(x)(1,2)(x)(1,2) = 2W (mod 4).

The halves reachable with Delta = 2 are exactly the rank <= 2 tensors together with the tangent tensors: 244 of the 256 tensors in 2x2x2. Unrestricted pairs reach strictly more than even-factor pairs, but never more in flattening rank.

## Computational results

Seven binary schemes: five of rank 47 for 4x4 (`f444`, `path47`, `optf444`, `atgl`, `c3`) and two of rank 60 for 4x4x5 (`f445`, `optf445`). The lower bound mu_i >= 2 in every cell comes from exhaustive F2 elimination over all nonzero column vectors p.

An entry 2 means an explicit E in b + im J_D with flattening rank 2 was found and replayed by an independent Python checker. The checker solves J_D d = E + b and confirms that the sum of (u+2du)(x)(v+2dv)(x)(w+2dw) plus 2E equals T modulo 4 at every entry.

| scheme | mu_1 | mu_2 | mu_3 | R+1 lift | R+2 lift |
|---|---|---|---|---|---|
| f444 | 2 | 2 | [2,3] | excluded | open |
| path47 | 2 | [2,3] | 2 | excluded | open |
| optf444 | 2 | 2 | 2 | excluded | open, not excluded by flattenings |
| atgl | 2 | 2 | [2,3] | excluded | open |
| c3 | [2,3] | 2 | 2 | excluded | open |
| f445 | [2,4] | [2,4] | [2,3] | excluded | open |
| optf445 | 2 | [2,3] | [2,3] | excluded | open |

Twelve of the 21 cells are now exact. In the four 4x4 cells marked [2,3] (f444 mode 3, path47 mode 2, atgl mode 3, c3 mode 1), the structured scan covered every subspace span(e_i, q) with a coordinate vector e_i and arbitrary q, and found none. The 4x4x5 cells were scanned only partially. Upper bounds 3 and 4 come from coordinate-slice witnesses.

For optf444 all three mu_i equal 2, so no flattening argument can exclude a 47 to 49 lift. A lift with two extra terms needs one tensor E in the coset of multilinear rank at most (2,2,2) that is rank <= 2 or tangent. An exact box test found no such E in any tested pair of a feasible mode-1 subspace with mode-2 subspaces span(q1, q2), where weight(q1) <= 2 and q2 is arbitrary. This is evidence, not a proof.

**Independent dual certificates for f444.** For each mode, 65535 tensors lambda (one per nonzero p) were generated. A separately written verifier (`src/verify_cert.cpp`) checks J_D^T lambda = 0, <lambda, b> = 1 and p^T flatten_i(lambda) = 0, and that every p occurs once.

All 3 x 65535 certificates pass, in about 3 s per mode. A certificate with one flipped bit is rejected.

## Layout

- `lean/`: Lean 4.37.1 package `Mod4Lifting` (Init only, no Mathlib, no `sorry`, no custom axioms).

- `src/lift.cpp`: search tool (exhaustive mu >= 2 test, certificate output, witness builder, structured rank-2 scan, box test).

- `src/verify_cert.cpp`, `src/verify_witness.py`: independent replays.

- `src/small_cases.py`: exhaustive 2x2x2 checks.

- `data/seeds/`: binary factor files, with licences and attribution in `NOTICE`.

- `results/`: witnesses, replay outputs, scan logs, Lean logs.

- `reproduce.sh`: rebuilds and replays everything; each heavy step is capped at 120 s. Set `FULL=1` to rerun the scans.

## Lean headline theorems

`rank1_unique_f2`, `rank1_even_factor`, `even_sum_halves_rank_le`, `extra_terms_flat1_rank_le` (and modes 2, 3), `unrestricted_lift_bound`, `no_lift_of_mu_gt`, `no_unrestricted_lift_R_plus_1`, `no_unrestricted_lift_R_plus_2`, `delta2_paired_odd_form`, `delta2_cases`, `delta_bound_sharp`.

Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The computed values of mu_i enter the Lean corollaries as hypotheses. The link from the C++ elimination to those hypotheses is not formalized.
