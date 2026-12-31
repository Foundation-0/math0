# Divisor sharpness, scaled circuit counting, and a rational abstract-interpretation kernel

This package studies three independent questions with exact rational arithmetic and replayable certificates. First, it constructs function-field towers showing that the best uniform factor in a divisor bound over prime powers is exactly 1, and proves a conditional finite bound with equality at q=16. Second, it tightens a conditional circuit-counting argument, lowering the input-length cutoff from 98 to 42. Third, it ships a Lean 4.37.1 kernel formalizing soundness of rational interval and affine arithmetic, with 53 theorems importing only `Init`.

## Contents

- `RationalAbsIntSoundness.lean`: a Lean 4.37.1 kernel with 53 theorems, importing only `Init`
- `REPORT.md`: the main results across all three studies
- `DIVISOR_PROOFS.md`: proof notes for the function-field tower and the conditional bound
- `SCALED_AUDIT.md`: proof notes for the circuit-counting improvement
- `TOC_BOUNDS.md`: proof notes for the coding-theory bounds and the dimension-one exception
- `ABSINT_PROOFS.md`: proof notes for the rational abstract-interpretation soundness arguments
- `verify_divisor_kannan_exact.py`: exact verifier for the divisor tower, scaled counting, and coding bounds
- `tensor_continuum_absint.py`: exact rational safety checker with executable certificates
- `verify_biorxiv_audit.py`: offline receipt checks and a synthetic delay-projection test
- `receipts/`: JSON provenance records with SHA-256 digests
- `R4.txt`: transcript of the three-mode replay
- `SHA256SUMS`: hashes of every tracked file in this directory except itself
- `lakefile.toml` and `lean-toolchain`: the Lean package definition

## Verification

Lean kernel, from this directory:

```sh
lake build
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh RationalAbsIntSoundness
```

Both commands return RC=0. The kernel states 53 theorems and contains no
`sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

Exact replay, CPU only, Python standard library:

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B run_r4_all.py
sha256sum -c SHA256SUMS
```

`run_r4_all.py` runs each of the three verifiers in three modes (isolated,
optimized, and with warnings treated as errors), requires byte-identical
output across modes, and rejects bare `assert` statements and float literals
in the Python sources. `R4.txt` records the transcript.

## Main results

For the divisor question, an explicit tower over $\mathbb F_q(x)$ with a single rational pole gives $N=(q-1)d+2$ rational points at degree $d$ and dimension $K=i+2$, so $d/g\to0$ while $(q+1)d/N<(q+1)/(q-1)$. Taking $q$ arbitrarily large proves the uniform factor is exactly 1. At $q=16$ a conditional bound under a principal-divisor hypothesis gives $N\le4097$, attained by the tower at $(d,K,g)=(273,4,3960)$, improving the general Griesmer cap of 4369.

For the scaled circuit sketch, counting minimal circuits modulo internal gate labels gives $\log_2 F(m,s)<s(\log_2 s+3/2)$ for $s\ge2049$, lowering the continuous input-length cutoff from 98 to 42. This changes the construction's starting slices under the P = NP hypothesis; it does not establish P = NP.

The Lean kernel proves soundness of rational box arithmetic (addition, multiplication, guarded division), a Newton retention lemma under a divided-difference premise, and affine-form range enclosures with shared noise symbols. The Python companion checks finite rational semantics for interval Newton, affine transfer, and several dynamical systems including spin steps and harmonic BAOAB splitting.
