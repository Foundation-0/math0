# Fast Johnson–Lindenstrauss Walsh-Block Boosting and Exact Submatrix Walls — Pure-`Init` Lean 4.36.0 & Exact $\mathbb{Z}/\mathbb{Q}$ Study

Self-contained pure-`Init` **Lean 4.36.0** package (`0` Mathlib, `0` external dependencies, `0` custom axioms, `0` `native_decide`) together with a zero-float Python (`int` / `fractions.Fraction`) verifier. The package develops exact integer matrix algebra for Sylvester–Walsh–Hadamard blocks, signed-permutation isometries, finite-$N$ submatrix wall witnesses, and the exact rational trajectories of the $`V^T D V`$ exponent-boosting recursion used in the fast Johnson–Lindenstrauss construction.

## Package Layout

- `FastJL.lean` — root module importing the three components.
- `FastJL/WalshOrthogonal.lean` — finite sums over `Fin n`, `Int` matrices, signed-permutation isometries (`diag_mul_diag`, `permMatrix_transpose_mul_self`), the `V^T D V` block (`vtDV_orthogonal`), Parseval energy conservation (`energy_conservation`), exact Sylvester–Walsh–Hadamard orthogonality $`H_k^T H_k = 2^k I`$ entrywise over $`\mathbb{Z}`$ (`H_gram`), the all-ones column wall witness (`wall_witness`), top-left flat-spectrum dyadic blocks (`topLeft_gram`, `topLeft_flat_spectrum`), and exact $`s \times s`$ submatrix Frobenius energy $`s^2`$ (`frobSq_submatrix_H`).
- `FastJL/ExponentBoost.lean` — exact rational boosting trajectories: baseline $`a_{n+1} = \frac{3}{2} a_n`$ from $`a_0 = 1/128`$ crosses $`1/4`$ first at $`n = 9`$ with $`a_9 = 19683/65536`$ (`baseExp_first_crossing`, `baseExp_ninth`, `baseExp_output_barrier`); sharpened $`a_{n+1} = 2 a_n - \delta`$ with $`\delta = 1/4096`$ crosses at $`n = 6`$ with $`a_6 = 1985/4096`$ (`sharpExp_sixth`, `sharpExp_inputs_barrier`, `sharpExp_output_barrier`); strict-doubling-cap optimality showing five steps are impossible from $`1/128`$ (`five_steps_cap`, `five_steps_below_quarter`, `iteration_count_summary`).
- `FastJL/SubmatrixWall.lean` — division-free Cauchy–Schwarz via the Lagrange identity (`lagrange_double_sum`, `cauchy_schwarz`), the Rayleigh/Frobenius upper bound $`\|A x\|^2 \le \mathrm{frob}(A)^2 \|x\|^2`$ (`rayleigh_upper`), tight lower/wall certificates (`wall_tightness`, `wall_lower_exact`), and kernel-checked finite-$N$ `decide` certificates for $`N \in \{4, 8\}`$ (`cert_N4_s2_*`, `cert_N8_s4_*`, `cert_N4_s3_schatten4`, `cert_N4_allones_*`).
- `scripts/verify_fast_jl_walsh.py` — exact $`\mathbb{Z}/\mathbb{Q}`$ verifier (no floating point, no bare assertions) for Walsh–Hadamard orthogonality and signed-permutation invariance at $`N \in \{4, 8, 16, 32, 64\}`$, submatrix Frobenius and Schatten-4 trace moments, extremal all-ones witnesses, both boosting trajectories, five-step optimality, and the top-$`s`$ pigeonhole wall $`R_V(s)^2 \ge s/N`$.

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0`.

```bash
cd studies/fast-jl-walsh-block-boosting

# Lean build with warnings as errors
lake build --wfail

# Kernel replay of every module
lake env leanchecker -v FastJL
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh FastJL
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh FastJL.WalshOrthogonal
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh FastJL.ExponentBoost
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh FastJL.SubmatrixWall

# Exact Z/Q verifier under three flag sets
PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/verify_fast_jl_walsh.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B scripts/verify_fast_jl_walsh.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error scripts/verify_fast_jl_walsh.py
```

## Scope

This study formalizes and independently verifies the exact finite-dimensional algebra, finite-$N$ submatrix certificates, and exact rational iteration-count arithmetic underlying the block-boosting analysis. It does not formalize the analytic concentration or probability estimates of the full embedding theorem.
