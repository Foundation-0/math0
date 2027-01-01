# Grothendieck motives and Hodge positivity: core razor

This study analyses a globular set challenge from `openai/math` and tests what finite-dimensional positivity can and cannot detect about cycle images. Two independent Python verifiers check every finite claim with exact rational arithmetic.

All results are paper proofs with finite computational witnesses. No kernel verification is claimed (`uncompiled_source`). Nothing here forces a link to geometric algebraicity (`NO_FORCED_LINK`).

## Globular elementary expansion

The challenge theorem `elementary_expansion` in `GrothendieckElementaryExpansion.lean` (lines 465-472) states that a certain pushout map is a weak equivalence. Its hypotheses include cellularity of the input model `X`.

We prove on paper that the map splits (`ri = 1_X`) and induces a bijection on $\pi_j$ for $0 \le j \le n+1$ without assuming cellularity of `X`. Above dimension $n+1$ the map is split injective. Surjectivity for $j \ge n+2$ remains open; the proof constructs no equation $[z] = [ez]$ on based $j$-loops in that range.

The argument builds a comparison groupoid whose objects are $n$-cells and whose arrows are $(n+1)$-cells modulo joining by $(n+2)$-cells. An auxiliary theory lifts the stage inclusions, and a colimit section supplies the required comparisons. The audit file checks each step independently.

## Finite positivity razor

For a graded unital subalgebra $A \subset H$ containing the Lefschetz class, with ambient primitive positivity, four conditions are equivalent: perfect complementary testing, symmetric dimensions $\dim A^s = \dim A^{n-s}$, restricted Hard Lefschetz, and stability under the lowering operator $\Lambda$.

Exact counterexamples show the bounds are sharp:

- Rank four: $A = \mathbb{Q}[h]$ inside a rank-four algebra tests perfectly yet misses a fixed class $e$ under a sign involution. Even a semisimple tensor category with a faithful fibre functor can omit an invariant vector.

- Rank six: $A = \mathbb{Q}[h] + \mathbb{Q}he$ inside $\mathbb{Q}[h,e]/(e^2+h^2, h^2e)$ has a one-dimensional numerical radical spanned by $he$. The missing test direction is $e$, pairing to $-1$.

- Rank five: a primitive Jordan block $3(I+E_{12})$ preserves all power traces and graded covariance but fails multiplicativity and normality. Total rank five is minimal for a nonsimple Jordan block in this connected setting.

For a faithful rational correspondence algebra, the ordinary trace radical equals the Jacobson radical. A positive adjoint internal to the algebra forces semisimplicity.

For an individual operator, semisimplicity is equivalent to a squarefree minimal polynomial, detected by the trace test on $\mathbb{Q}[T]$. On a full matrix space, every self-adjoint operator is semisimple if and only if the form is anisotropic over $\mathbb{Q}$.

## Dual verifiers

Two scripts verify every finite claim with zero shared code:

- `verify_motives_hodge_razor.py` uses row reduction and polynomial division over `Fraction`.
- `verify_motives_hodge_razor_independent.py` uses column relations, congruence for symmetric forms, and the trace-rank criterion for semisimplicity.

Both run under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with exit code 0, zero stderr, no bytecode cache, and byte-identical stdout across all three modes.

The primary runs 3,899 checks standalone. The independent script runs its own separate suite including 7,998 groupoid comparison runs and a census of 625 matrices (85 normal, 56 defective).

When a `refs/` directory containing the upstream source files is present, both scripts additionally verify all 17 quoted excerpts byte-for-byte against their sources. Without `refs/`, those quotation checks skip cleanly and all mathematical checks still run.

## Files

| File | Role |
|---|---|
| `GROTHENDIECK_HODGE_MOTIVES_RAZOR.md` | Primary report: globular proof, positivity criterion, counterexamples, manuscript transfer boundaries |
| `verify_motives_hodge_razor.py` | Primary exact verifier (row reduction, polynomial division) |
| `MOTIVES_RAZOR_ADVERSARIAL_AUDIT.md` | Independent audit of the globular argument and finite checks |
| `verify_motives_hodge_razor_independent.py` | Independent exact verifier (column relations, trace-rank criterion) |
| `RECURSIVE_WHY_PEEL_MOTIVES_RAZOR.md` | Five WHY-peel analyses (T1 prototype, T2 representation, T3 failed inference, T4 stopping criterion) |
| `MOTIVES_RAZOR_RECEIPT.md` | Verification receipt from the original run with upstream sources present |
| `SHA256SUMS.txt` | SHA-256 manifest over all files in this directory |

## Scope

`NO_FORCED_LINK`: no assertion here proves or refutes a geometric Standard, Hodge, Tate or Bloch-Kato conjecture. The globular result concerns weak equivalences of models, not cycle classes. The finite positivity results concern abstract graded algebras, not motivic realisations.

`uncompiled_source`: the globular proof is a paper proof. The Lean source at lines 465-472 ends in `sorry`. No kernel verification is claimed for any universal statement.

Upstream source provenance: `openai/math`.
