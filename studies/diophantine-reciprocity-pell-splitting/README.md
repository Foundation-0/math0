# Continued fractions, Pell equations and quadratic reciprocity in core Lean

This study proves a chain of classical theorems about whole numbers from first principles. It starts with primes and ends with exact answers to three questions: which fractions approximate a number best, when `x² - d y² = ±1` has solutions, and which numbers are sums of squares.

The proofs are written in Lean 4.37.1 and use only its built-in `Init` library. A separate Python program recomputes the results with integers and checks the same certificates. `FINDINGS.md` lists the results, the corrected statements and the limits.

## What is proved

| Topic | Main statements | Lean module |
| --- | --- | --- |
| Primes | Euclid's lemma, Bezout, inverses, Fermat's little theorem, Wilson's theorem | `Arithmetic` |
| Reciprocity | Euler's criterion, Gauss's lemma, both supplementary laws, the full reciprocity law | `QuadraticReciprocity` |
| Continued fractions | Matrix law, determinant, brackets, best approximation, palindromes of `√d` | `ContinuedFractions` |
| Pell equations | Composition, group laws, structure of all solutions, obstructions, 17 least solutions | `Pell` |
| Gaussian and Eisenstein integers | Division with remainder, units, prime splitting, sums of two and three squares | `GaussianEisenstein` |
| Certificates | A checker for eight kinds of certificate, with a soundness theorem | `Certificates` |
| Agreement with Python | 143 stored certificates and 1200 random mutants | `Suite`, `Mutants1` to `Mutants6` |

## Terms

- A **continued fraction** `[a₀; a₁, ..., aₘ]` is the nested fraction `a₀ + 1/(a₁ + 1/(...))`. Cutting it after `aₙ` gives the **convergent** `pₙ/qₙ`.

- A **Pell equation** is `x² - d y² = 1` in integers. The **negative** equation has `-1` on the right.

- The **Legendre symbol** `(a/p)` is `1` when `a` is a nonzero square modulo the prime `p`, `-1` when it is not a square, and `0` when `p` divides `a`. The Lean definition is a direct search over residues.

- The **Gaussian integers** are the numbers `a + b i` with norm `a² + b²`.

- The **Eisenstein integers** are the numbers `a + b ω` with `ω² + ω + 1 = 0`. This study uses the norm `a² - a b + b²`. The form `a² + a b + b²` is the norm of `a - b ω`.

- A **certificate** is a short list of integers that lets a program confirm a claim without a search.

## Reproduction

Run these commands from this directory.

```sh
cd lean
lake build --wfail
lake env leanchecker --fresh -v DiophantineReciprocity < /dev/null
lake env lean PrintAxioms.lean > ../data/lean_axioms_receipt.txt
cd ..
python3 -I -B src/audit_axioms.py
python3 -I -B src/verify.py | cmp - data/verify_receipt.txt
python3 -I -O -B src/verify.py | cmp - data/verify_receipt.txt
python3 -I -B -W error src/verify.py | cmp - data/verify_receipt.txt
sha256sum -c SHA256SUMS
```

The package has no external dependency. The build creates `lean/.lake/`, which is not part of the study.

`src/make_suite.py` writes the stored certificates. `src/verify.py --write` refreshes the Lean certificate files and the summary, and `src/audit_axioms.py --write` refreshes `PrintAxioms.lean`.

## How the parts connect

Reciprocity feeds the other modules. The first supplementary law shows that `-1` is a square modulo `p` only for `p ≡ 1 (mod 4)`. That single fact rules out negative Pell solutions and also starts the proof that `p` is a sum of two squares.

The symbol of `-3` comes from the full reciprocity law, and it decides which primes have the form `a² + a b + b²`.

Continued fractions meet Pell equations through palindromes. If `√d = [a₀; w, 2a₀, ...]` with `w` a palindrome, the convergent before `2a₀` solves a Pell equation, and each further period multiplies by that solution (`periods_are_powers`).

## Certificates

| Kind | Fields | Accepted certificates prove |
| --- | --- | --- |
| `cf_convergent` | quotients, `p`, `q`, sign | `p/q` is the convergent, in lowest terms, with that determinant |
| `pell_positive` | `d`, base `u, v`, exponent, `x, y` | the power solves the equation and solutions are unbounded |
| `pell_negative` | `d`, base `u, v`, odd exponent, `x, y` | the negative equation holds and the square solves the positive one |
| `neg_pell_obstruction` | `d`, mode, witness, bound | the negative equation has no solution |
| `quadratic_reciprocity_witness` | `p`, bound, `q`, bound, two symbols, two sums | both symbols are correct and reciprocity holds |
| `gaussian_split` | `p`, bound, `a, b` | `p` is prime and factors as `(a + b i)(a - b i)` |
| `eisenstein_split` | `p`, bound, `a, b` | `p` is prime and factors through `a - b ω` |
| `sum_of_squares_obstruction` | `n`, mode, `a, b` | `n` is not a sum of two squares, or not of three |

A bound `s` with `s < p < (s+1)²` is the witness for trial division, and the checker tests every divisor up to it. A refused certificate returns one of 30 fault codes. Both checkers test the conditions in the same order, so the code is part of the comparison.
