# A Universal Certificate Kernel in Bare Lean Init

`CoreCertKernel.lean` is a 664-line Lean 4.37.1 library that proves exact certificate arguments using only the `Init` import: no Mathlib, no external dependencies. It is for researchers who want machine-checked certificates that a small trusted kernel can replay from source.

It packages eight reusable proof engines (64 theorems) covering finite sums, quadratic forms, linear and conic duality, integer residue bounds, interval arithmetic, Chebyshev correlation positivity, contraction mapping, and symmetry cancellation. Ten domain applications of two to seven lines each sit at the end of the file.

## What is inside

| File | Role |
| --- | --- |
| `CoreCertKernel.lean` | The library: 64 theorems, 25 definitions, 5 structures, `import Init` only |
| `KERNEL_REPORT.md` | Full audit report: corpus census, compiler repairs, trust boundary |
| `run_r4.py` | Independent exact replay over integers and rationals; rejects 39 mutations |
| `audit_lean_corpus.py` | Declaration index and lexical proof census for the 13-source corpus |
| `compatibility.py` | Reconstructs the seven tested compiler repairs in memory |
| `recheck.py` | Guarded rebuild, fresh kernel replay, axiom dependency inspection |
| `corpus.json`, `checks.json`, `R4.txt` | Data and receipts: census, build records, replay output |
| `lakefile.lean`, `lean-toolchain` | Build configuration pinned to Lean 4.37.1 |
| `SHA256SUMS` | Digests of every file in this directory |

## The eight engines

1. Finite sums over lists with multiplicity: linearity, scaling, Fubini exchange, telescoping, and monotone bounds.
2. Quadratic forms: an LDL-style factorization transports a form to a weighted sum of squares, and Cauchy-Schwarz follows without dividing by a norm.
3. Duality: weak LP duality by reversing finite sums, a conic adjoint pair, and integer residue-class tightening with a positive modulus.
4. Interval arithmetic on rationals: exact intersection, addition, subtraction, four-corner multiplication, and reciprocals away from zero.
5. Chebyshev correlation: a two-coordinate phase recurrence proves the correlation equals A^2 + (1 - x^2) B^2, hence nonnegative for x^2 <= 1. This is the supplied-factor direction of Fejer-Riesz.
6. Contraction mapping: radii-polynomial margins, Newton and Krawczyk operators, uniqueness, and a Banach fixed-point theorem on a complete ball.
7. Symmetry: invariant reindexing, orbit cancellation for an eigenvalue different from one, and character orthogonality.
8. Reflection: a Boolean checker with a proved soundness theorem, instantiated by a rational Gram-matrix witness whose altered pivot is rejected.

## Verification

```sh
cd studies/universal-pure-init-cert-kernel
lake build
lake env leanchecker --fresh CoreCertKernel
sha256sum -c SHA256SUMS
```

The kernel compiles with warnings as errors and replays fresh through the Lean kernel. Of 15 inspected declarations, `reflect` depends on no axioms and the other 14 depend only on `propext`, `Classical.choice` and `Quot.sound`.

The source contains zero `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` occurrences. The Python replay produces byte-identical output under three interpreter flag sets, and all 39 deliberate mutations are rejected.

## Trust boundary

The fresh replay shares the Lean kernel's own correctness assumptions; it detects discrepancies in replayable declarations, not flaws in the kernel implementation itself.

The Banach engine assumes a custom completeness predicate and an Archimedean field, and no concrete space instantiates them here. The Fejer-Riesz engine proves only the supplied-factor direction. Corpus timings are single measurements on a shared host and support no speedup claim against Mathlib.
