# Exact extremal cosine polynomials and explicit zero-free bounds

This study certifies tight enclosures for Landau's constant and the
Vinogradov-Korobov zero-free constant using nonnegative cosine polynomials
with rational sum-of-squares witnesses. Every bound is proved by exact
integer arithmetic and replayed by an independent Python verifier.

## Main results

* Landau's constant: `34.488120 <= W_* < 34.488145977`. The upper witness
  has degree 156 and is a sum of two squared moduli with integer weights.
  The lower bound holds over all degrees.
* Asymptotic Vinogradov-Korobov constant: `48.158308` at degree 60, for
  sufficiently large height. No improvement to the classical all-height
  zeta constant is claimed.
* Beurling-Selberg one-sided majorants for the semicircle, Poisson kernel,
  exponential target, and cyclic large sieve, with exact rational excess
  bounds at every cap from 10 to 60.
* Prime certificates for every integer `1 <= x <= 10^8`: Chebyshev
  functions, Mertens function, gap records, and short-interval brackets.

## Layout

* `REPORT.md`: full results, literature comparisons, and proof index.
* `CERTIFICATES.md`: polynomial proof strategy and reproduction guide.
* `ANALYTIC.md`: analytic derivations and coefficient tables.
* `MAJORANTS.md`: one-sided approximation bounds.
* `PRIMES.md`: prime certificates and sieve audit.
* `R4.txt`: verification transcript.
* `results/`: JSON certificates for every witness.
* `lean/`: pure-Init Lean 4.37.1 module with 31 theorems.
* Python and C++ sources for search, recovery, and verification.

## Lean module

`lean/ExplicitZetaPolynomials.lean` imports only `Init` and compiles under
Lean 4.37.1 with warnings as errors. It proves the certificate direction
of Fejer-Riesz, moment pairing, weak duality, the Stechkin pole identity,
and the first-coefficient pivot bound. The module has 31 theorems with
zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, and zero
`unsafe`. The analytic zero-free deductions and the external JSON replay
are outside that formalization.

## Reproduce

Run from this directory with Lean 4.37.1 and the Python standard library.

```sh
cd lean && lake build && lake env leanchecker --fresh ExplicitZetaPolynomials && cd ..
python3 -I -B run_r4_all.py --triple
sha256sum -c SHA256SUMS
```

The triple replay starts three isolated interpreters (`-I -B`,
`-I -O -B`, `-I -B -W error`), checks the manifest, runs the full audit
and 225 semantic mutations in each mode, and requires byte-identical
output matching `R4.txt`.
