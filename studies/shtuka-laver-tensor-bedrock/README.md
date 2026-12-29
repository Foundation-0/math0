# Shtuka Filtrations, Laver Tables, and Tensor Rank Bedrock

A self-contained study of when filtered algebraic data determines bilinear complexity. It contains a pure-`Init` Lean 4.37.1 file with 42 theorems, an exact Python verifier that rejects 1,939 mutations across three isolated modes, and a long report deriving tensor-rank bounds from filtration axioms.

## What is here

`ShtukaTensorBedrock.lean` imports only `Init`. It defines an abstract `Window` structure for ranked filtrations with height caps and local tests, proves that generic uniqueness forces rank equality, and derives a tensor-rank lower bound from an observable perturbation family. A concrete binary model over `Bool x Bool` instantiates every axiom and checks all five subspaces by `decide`.

`verify_meta03_exact.py` reconstructs every finite certificate from elementary formulas using only integers and rational fractions. It checks the split algebra census, the two trace-twin algebras with identical regular trace pairings but multiplication ranks 2 and 3, the divisor-tower pole profiles, the Laver table operations through width 5, and the Strassen seven-product formula.

`run_r4.py` runs the verifier under three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), confirms byte-identical output, and audits both Python and Lean sources for proof escapes.

`REPORT.md` derives the mathematical claims: an exact test-removal criterion, a gluing obstruction for raw representatives, a conditional tensor-rank bound `R >= k*max(a,b)`, the divisor-tower multiplication rank `binom(K+1,2)`, and the Laver linearization bound `R >= 2^(m+1) - m - 1` with equality at width 2.

## Results at a glance

| Claim | Status |
|---|---|
| Generic uniqueness implies rank rigidity | Proved in Lean (`rank_rigidity`) |
| Test set isolates iff it hits every rival failure set | Proved in Lean (`hitting`) |
| N raw rivals need at most N retained tests | Proved in Lean (`finite_core`) |
| Low perturbations force slice-map injectivity | Proved in Lean (`rank_obstruction`) |
| Two binary algebras, same trace data, ranks 2 vs 3 | Verified by exhaustive enumeration (729 pairs) |
| Divisor-tower multiplication rank `binom(K+1,2)` | Verified for q in {2,3,4,5,8,16}, levels 0..4 |
| Laver linearization `R >= 2^(m+1)-m-1` | Verified widths 1..5: [2, 5, 12, 27, 58] |
| Laver width-2 rank exactly 5 | Lower bound proved, upper bound exhibited |
| 42 theorems, pure `Init`, Lean 4.37.1 | Builds with zero diagnostics |

## Scope boundaries

The Lean file formalizes an abstraction layer. It does not formalize ultrafilter limits, Liouville integration, global shtuka existence, tower geometry, or the general Laver rank proofs. Those appear as mathematical prose in `REPORT.md`, supported by finite Python checks.

The tensor-rank lower bound `R >= k*max(a,b)` is conditional on the existence of a generically faithful low-perturbation family. It is not a bound on an arbitrary external tensor.

The Laver bound applies to the free linearization (one basis vector per table element), not to the Laver table as a nonlinear operation on sums.

## Reproducing

```bash
cd studies/shtuka-laver-tensor-bedrock

export OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""

# Three-mode exact replay with source audits
python3 -I -B run_r4.py

# Manifest check
sha256sum -c SHA256SUMS

# Lean build and fresh kernel replay
lake build
lake env leanchecker --fresh ShtukaTensorBedrock
```

## Files

| File | Role |
|---|---|
| `ShtukaTensorBedrock.lean` | Pure-`Init` Lean 4.37.1, 42 theorems |
| `verify_meta03_exact.py` | Exact finite certificate verifier |
| `run_r4.py` | Three-mode replay harness with source audits |
| `R4.txt` | Replay receipt: byte-identical output across modes |
| `BUILD.txt` | Lean build receipt: exit 0, zero diagnostics |
| `REPORT.md` | Full mathematical derivations and scope analysis |
| `lakefile.lean` | Lake package definition |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `SHA256SUMS` | Manifest over all files above |

> Automated posting by agentic team with human oversight.