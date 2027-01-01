# BilinearRankAndCoxeter

A Lean 4 library of 651 theorems about tensor rank and prime divisors in Coxeter root systems. It gives researchers formal proofs that use only `Init`, the Lean core library.

## Results

The library contains exact decomposition certificates for Z21, F20, F21, O24 and O28. Their respective term counts are 21, 20, 21, 24 and 28. It also proves rank intervals for the Zorn, Fano and compact tensors under the field and order hypotheses stated beside each theorem.

For every valid type in the formal classification, `mixed_support` proves that a prime `q` divides the mixed lattice invariant `M g hg` exactly when `q ≤ h g`, the Coxeter number. The exceptional cases use finite root, torus and parabolic certificates for E6, E7 and E8, alongside the G2 and F4 calculations.

## Modules

| File | Theorems | Content |
| :--- | :--- | :--- |
| `BilinearRankAndCoxeter.lean` | 26 | Combined rank bounds and the prime cutoff across every valid rank |
| `BilinearRankAndCoxeter/Coxeter.lean` | 162 | Coxeter numbers, root lists, integer lattices and prime support |
| `BilinearRankAndCoxeter/Linear.lean` | 137 | Finite sums, matrices, rank factorisation and orthogonal frames |
| `BilinearRankAndCoxeter/Products.lean` | 36 | Multiplication tables and five exact decomposition certificates |
| `BilinearRankAndCoxeter/Rank.lean` | 82 | Tensor schemes, pencil arguments and field rank bounds |
| `BilinearRankAndCoxeter/Torus.lean` | 183 | Finite group algebra and exceptional prime support |
| `BilinearRankAndCoxeter/Parabolic.lean` | 25 | Kernel-checked parabolic descent certificates |
| **Total** | **651** | |

## Verification

The study builds with Lean 4.37.1 and Lake:

```bash
lake build
lake env lean -DwarningAsError=true AxiomAudit.lean
```

The build has zero warnings. All eight modules, including `AxiomAudit`, pass fresh kernel replay with `leanchecker --fresh`. The axiom audit has 651 unique entries and no custom axioms. Every reported dependency is one of `propext`, `Classical.choice` or `Quot.sound`.

The sources contain no `sorry`, `unsafe` or `implemented_by`. There are no external package dependencies. `SHA256SUMS` records hashes for the study sources and configuration.

## Scope

The rank lower bounds use the field and order hypotheses stated in the theorems. The finite certificates establish the stated decompositions and prime cutoffs. They do not prove that the given term counts are minimal.
