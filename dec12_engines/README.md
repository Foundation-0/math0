# Constructive operators for exponential equations, zeta values, tensors and jets

These CPU tools use the December 11, 2026 editions of four OpenAI preprints.
Each directory records the source statements, input conventions and limits.
The C11 and Python implementations share no numerical routines. They exchange
plain text and check results against independent computations.

| Task | Entry point | Output and scope |
| --- | --- | --- |
| [Real exponential field](real/) | `real/solve.py`, `real/theory.py`, `realbox` | Exact argument relations, interval isolation, exclusion, and an unbounded first-order fallback |
| [Hoffman basis](mzv/) | `mzv/mzv.py`, `hoffman` | Rational coefficients for every admissible word through weight 12, increasing index convention |
| [Rank and bit budgets](tensor/) | `tensor/oracle.py`, `tensor/coding.py`, `tensor` | Certified lower bounds and witnesses for shared-index cuts, plus empirical rate and error on synthetic matrices |
| [Primitive sums and jet packets](abc/) | `abc/explicit.py`, `abc/jets.py`, `abc_scan`, `jet_lines` | Exact symbolic bound gaps, radical sweep, dual packet tests and bivariate fault correction |

## Reproduce

On Linux use Python 3.11 or later, a C11 compiler and GMP development headers
(`libgmp-dev` on Debian). From the repository root run

```sh
export CUDA_VISIBLE_DEVICES='' WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1
python3 -I -B dec12_engines/verify.py
```

This builds in a temporary directory and runs every suite under `-I -B`,
`-I -O -B` and `-I -B -W error`, both optimized and with ASan/UBSan.
To keep the binaries for interactive use, run

```sh
export ENGINE_BIN="$(mktemp -d)"
python3 -I -B dec12_engines/verify.py --build "$ENGINE_BIN"
cd dec12_engines
python3 -I -B real/solve.py '{"box":[[0,1]],"eq":["x0*e0-1"]}'
python3 -I -B mzv/mzv.py 1 2 5
python3 -I -B tensor/oracle.py 32 4 1/16 16
python3 -I -B tensor/coding.py --budget 7200
python3 -I -B abc/explicit.py 20000 --eps 1/2
python3 -I -B abc/test.py
```

## Reading the experiments

* The box solver can return `unknown`. Its optional first-order decision path
  has no practical time bound. All 21 benchmark systems close on the fast path.
* The zeta suite checks 2,048 normal forms and 4,079 relations. Largest
  numerical residuals were $1.20\times10^{-47}$ and $6.38\times10^{-46}$.
* For $r=32$, $q=4$, $\epsilon=1/16$, the shared-index lower bound is
  attained at $b=0,4,8,12,16$ with ranks $32,16,11,8,7$. On the separate
  dense synthetic sample, uniform quantization beats the tested wrap codec
  at seven bits. No trained parameters are used.
* The sweep through $c=20{,}000$ has 204 hits among 60,795,198 primitive
  sums. Larger historical examples are factored separately. At two faulty
  points per seven on each line, jets recover 21/21 patterns versus 0/21
  for Reed–Solomon and 1/21 for Lagrange. Each jet costs three scalars.
