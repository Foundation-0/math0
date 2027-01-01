# Three-term lifting modulo p²: exact classification and a Strassen obstruction

This package answers one question about integer 3-tensors. Take three integer rank-one tensors x₁, x₂, x₃ whose sum is divisible by a prime p. Which tensors R = (x₁ + x₂ + x₃)/p mod p can appear? The answer is proved in Lean 4 for every prime p and every tensor size. Python checks it independently over F₂ and F₃.

## Results

Write sigma_3 for tensors of rank at most 3 over F_p, and Tan for tangent vectors to the rank-one variety: a⊗v⊗w + u⊗b⊗w + u⊗v⊗c.

**Exact classification.** R is reachable if and only if R lies in one of five families:

| Family | Shape of R mod p | Comes from |
|---|---|---|
| sigma_3 | u₁⊗v₁⊗w₁ + u₂⊗v₂⊗w₂ + u₃⊗v₃⊗w₃ | all three terms divisible by p |
| Tan + sigma_1 | tangent vector plus one rank-one term | one term divisible by p |
| C₃ | u⊗v⊗z + (a₁⊗v + u⊗b₁)⊗w₁ + (a₂⊗v + u⊗b₂)⊗w₂ | no term divisible by p |
| C₁, C₂ | the same shape with the free mode moved to mode 1 or mode 2 | no term divisible by p |

In a basis with u = e₀ and v = e₀, a tensor in C₃ vanishes on the block i ≥ 1, j ≥ 1. Its mode-3 values span at most 2 directions off the corner.

**Rigidity lemma.** If three rank-one tensors over F_p are each nonzero and sum to zero, then in at least two of the three modes their factor vectors are pairwise proportional. This is what forces the C shape when no term is divisible by p.

**Branch C gives new residues.** The tensor ALG = e₀₀₀ + e₁₀₁ + e₀₁₁ + e₂₀₂ + e₀₂₂ is the multiplication table of the algebra F_p[x, y]/(x, y)². It lies in C₃, so it is reachable for every p. It is not in sigma_3 and not in Tan + sigma_1, for every prime p. Both facts are proved in Lean and checked in Python over F₂ and F₃.

The Lean proof uses the mode-1 slices of ALG, which are I, E₀₁ and E₀₂. A decomposition from sigma_3 or Tan + sigma_1 would write them as combinations of matrices P, Q, R with P and R of rank at most 1 and Q of rank at most 2. 

Multiplying by the adjugate of the 3×3 coefficient matrix shows that all its 2×2 minors vanish mod p. Then the slice minor I₀₀·(E₀₁)₀₁ − I₀₁·(E₀₁)₀₀ = 1 would vanish mod p too, which is impossible.

**Obstruction.** For a 3×3×3 tensor with mode-3 slices T₀, T₁, T₂, put K = T₁·adj(T₀)·T₂ − T₂·adj(T₀)·T₁. This is Strassen's commutator, written with the adjugate so that it is a polynomial. K ≡ 0 mod p for every reachable residue. The Lean proof factors each family as Tₖ = A·Nₖ·B with N₁·adj(N₀)·N₂ = N₂·adj(N₀)·N₁. Then the identity adj(XY) = adj(Y)·adj(X) does the rest.

**Witness.** STR has mode-3 slices I, E₀₁ and E₁₀. Each of its three flattenings has a 3×3 minor equal to 1, so its flattening ranks are (3, 3, 3) over every prime field. Its commutator is K = E₀₀ − E₁₁, which is nonzero mod every p. So STR needs at least 4 terms modulo p² for every prime p, although every flattening has rank 3.

**Smallest sizes (Python census).** Every tensor of size 2×2×2 or 2×2×3 is reachable over F₂ and over F₃. Over F₂ the first size with unreachable tensors is 2×3×3: 57,456 of 262,144 are excluded.

These excluded 2×3×3 tensors have flattening ranks at most (2, 3, 3), and Strassen's commutator cannot see them because it is trivial with only two slices in one mode. They fail for rank reasons specific to the small field. For 3×3×3 over F₂, 5,897,984 of 2²⁷ tensors are reachable. Of the excluded ones, 127,113,168 have flattening ranks exactly (3, 3, 3). The 2×3×3 census over F₃ was not run.

## Lean library

`lean/Delta3Lifting/` builds with `leanprover/lean4:v4.37.1`, `packages = []` and only the core library. It has no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

| Theorem | Statement |
|---|---|
| `rank1_sum3_zero_implies_two_modes_collinear` | rigidity lemma modulo any prime |
| `delta3_mod_p2_iff_branch_classification` | Reach3 ⟺ sigma_3 ∨ Tan+sigma_1 ∨ C₁ ∨ C₂ ∨ C₃, any prime, any index types |
| `branchC`, `cfam3_of_collinear` | the Branch C reduction to the L-shaped families |
| `strassenK_factor`, `strassenK_L3` | factorisation lemma and vanishing of K on all five families |
| `delta3_obstruction_sound` | every reachable 3×3×3 residue has K ≡ 0 mod p |
| `STR_flattening_minors`, `strassenK_STR` | the witness has unit 3×3 minors in all flattenings and K = E₀₀ − E₁₁ |
| `STR_not_reach3`, `STR_not_reach3_mod4`, `STR_not_reach3_mod9` | STR is unreachable modulo p² for every prime p |
| `ALG_reach3`, `ALG_not_sigma3`, `ALG_not_tanP1`, `branchC_genuinely_new` | ALG is reachable for every p but lies outside sigma_3 and Tan + sigma_1 |

The Δ = 2 base (`Arith`, `Defs`, `Main`) is the earlier Δ = 2 theorem, renamed into this namespace. Branches A and B reduce to it.

`PrintAxioms.lean` prints the axioms of every theorem above. Each depends on at most `propext`, `Classical.choice` and `Quot.sound`. The two concrete evaluations `strassenK_STR` and `STR_flattening_minors` use `propext` only.

```
cd lean
lake build --wfail
lake env leanchecker --fresh -v Delta3Lifting
```

Both commands exit 0.

## Python check

`src/verify_delta3.py` uses only the standard library and shares no code with the Lean files. It checks the rigidity lemma exhaustively for small sizes, ALG and STR against direct membership tests for all five families, and random integer lifts from each branch. It also runs the census above.

Its output is in `data/verify_output.txt`. The output is identical under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, and the script exits 0. A full run takes about 30 seconds.

`SHA256SUMS` lists every file. Check it with `sha256sum -c SHA256SUMS`.
