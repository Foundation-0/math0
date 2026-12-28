# Finite groups: Sylow, Burnside and the simple group of order 60

This package proves the main counting theorems about finite groups in Lean 4. It includes all three Sylow theorems, for every finite group and every prime. It also proves that no group of composite order below 60 is simple, that every group of order below 60 is solvable, and that the alternating group `A_5` of order 60 is simple.

It uses only the Lean core library, with no other packages. A separate Python program checks the same certificates and recomputes small cases with whole numbers only.

## What is proved

| Statement | Scope | Lean name |
|---|---|---|
| Subgroup order times index is the group order (Lagrange) | all finite groups | `lagrange` |
| Three isomorphism theorems | all groups | `first_isomorphism`, `second_isomorphism`, `third_isomorphism` |
| Subgroups of `G/N` match the subgroups of `G` that contain `N`, with normality and index | all groups; finite for the index | `correspondence`, `correspondence_normal`, `correspondence_index` |
| Every group is a group of permutations of itself (Cayley) | all groups | `cayley` |
| Orbit size times stabilizer order is the group order | all finite actions | `orbit_stabilizer` |
| The number of orbits times the group order is the sum of the fixed point counts (Burnside) | all finite actions | `burnside` |
| The class equation | all finite groups | `class_equation` |
| A prime that divides the order is the order of an element (Cauchy) | all finite groups | `cauchy` |
| If `p^a` divides the order, there is a subgroup of order `p^a` | all finite groups, all primes | `sylow_one` |
| Every subgroup of order `p^k` lies in a Sylow `p`-subgroup, and these are all conjugate | all finite groups, all primes | `sylow_two_containment`, `sylow_two_conjugate` |
| With `p^v m` elements and `p` not dividing `m`, the number of Sylow `p`-subgroups divides `m` and is 1 modulo `p`. It is 1 exactly when a Sylow `p`-subgroup is normal | all finite groups, all primes | `sylow_three_dvd`, `sylow_three_mod`, `sylow_three_unique` |
| No group of composite order below 60 is simple | all 41 orders | `not_simple_below_60` |
| Every group of order below 60 is solvable, and `A_5` is not | all groups | `minimal_nonsolvable` |
| `A_5` is simple, and no smaller simple group is nonabelian | all groups | `simple_A5`, `minimal_simple_nonabelian` |
| `A_4` has 12 elements and no subgroup of order 6. Smaller groups have a subgroup for every divisor of their order | all groups | `minimal_lagrangeConverse_failure` |
| The smallest nonabelian group has 6 elements | all groups | `minimal_nonabelian` |
| `Q_8` and `D_4` are not isomorphic | the two groups | `not_isomorphic_Q8_D4` |
| Formulas for necklaces and bracelets with `n` beads and `k` colours | all `n ≥ 1` and `k` | `necklace_formula`, `bracelet_formula_odd`, `bracelet_formula_even` |

All names live in the namespace `FiniteGroupsSylow`. Two groups of names sit one level deeper: `lagrange` and the names that start with `correspondence` in `Subgroup`, and `orbit_stabilizer` and `burnside` in `GroupAction`. The full names are in `axiom_audit.txt`. `FINDINGS.md` has the proofs in outline, the claims that need a correction in their usual short form, and the limits.

## Certificates

A certificate is a small table of numbers that makes a claim, for example a multiplication table with a subgroup and its cosets. There are 13 kinds. The checker accepts a certificate or names one of 48 faults. The theorem `check_sound` turns every accepted certificate into a true statement about groups.

The checker exists twice, in Lean and in Python. They were compared on 295 stored certificates and 1200 random changes of them. Every verdict and every fault code agrees, and the Lean kernel confirms the Lean side in the theorem `parity`.

## Reproduce

You need the Lean version named in `lean-toolchain` and Python 3.10 or later.

```sh
lake build --wfail
lake env leanchecker --fresh -v FiniteGroupsSylow
lake env lean NegativeControls.lean
lake env lean AxiomAudit.lean | diff - axiom_audit.txt
lake env lean PrintVerdicts.lean | diff - lean_verdicts.txt
python3 -I -B src/verify_independent.py | diff - verifier_receipt.txt
sha256sum -c SHA256SUMS
```

The build takes about 30 seconds on a desktop machine with 16 cores, `leanchecker` between one and two minutes, and the Python program less than a second. A run without output from `NegativeControls.lean` means that Lean refused all ten false claims in it.

## Files

| Path | Content |
|---|---|
| `FiniteGroupsSylow/Finite.lean` | counting subsets, finite sums, fibres of a map, primes |
| `FiniteGroupsSylow/Group.lean`, `Cyclic.lean` | subgroups, quotients, isomorphism theorems, element orders |
| `FiniteGroupsSylow/Action.lean`, `Cauchy.lean`, `Sylow.lean` | actions, Burnside, class equation, Cauchy, Sylow |
| `FiniteGroupsSylow/Perm.lean`, `Alternating.lean` | permutations, sign, `A_4` and `A_5` |
| `FiniteGroupsSylow/Simple.lean`, `Solvable.lean` | orders below 60, derived series |
| `FiniteGroupsSylow/Small.lean` | converse of Lagrange, dihedral groups, `Q_8` and `D_4` |
| `FiniteGroupsSylow/Necklace.lean` | colourings, necklaces, bracelets, Fermat's little theorem |
| `FiniteGroupsSylow/Checker.lean`, `Soundness.lean` | the checker, and the proof that it is sound |
| `FiniteGroupsSylow/ParityData.lean`, `Parity/` | the 1495 compared rows |
| `AxiomAudit.lean`, `axiom_audit.txt` | axioms used by each of the 531 public theorems |
| `NegativeControls.lean` | false claims that Lean must refuse |
| `src/verify_independent.py`, `verifier_receipt.txt` | the Python verifier and its output |
| `certificates.json`, `mutants.json`, `lean_verdicts.txt` | certificates, changed certificates, verdicts printed by Lean |
