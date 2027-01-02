# Erdős-Ulam 1183(i): depth-2 repaired proof and exact verifier

This study packages the repaired depth-2 proof for the Erdős-Ulam 1183(i)
problem (monochromatic sublattices in rank colorings of the integer grid)
together with an independent exact verifier. The proof repairs the
deductions in Jacob Budnitz's *A Linear Bound for Monochromatic
Sublattices*: it keeps the paper's construction and probability estimates
as inputs and re-derives the flow inequalities, the cost cut, the stopping
rule and the passage to a single word with exact rational arithmetic.

## Certified results

- **Repaired proof (sections 2-6 of `PROOF_AND_AUDIT.md`).** The product
  potential is sharp at each fixed height; the pure abstract T0 additive
  constant is 4; the T1/T2 rows are valid under the construction; the T3
  rows are repaired by a support proof for the charges; the T4 rows are
  repaired by rebuilding the reachable graph with a rescaled cost in the
  stopping test.
- **Sharpened all-dimension bound (section 6.3).** For the supplied
  profile and cutoff, `C_* <= 0.000000032 + 1.000000016 K`, with
  `K = 2^L + 1`. This separates the expansion and terminal payments and
  keeps the original cutoff.
- **Exact finite minima.** For dimensions `n = 29, 30, 31, 32` the pairs
  `(prk, f_rank)` are exactly `(34, 18), (36, 18), (37, 19), (39, 20)`.
  Dimension 29 is the first strict gap (`f_rank(29) = 18 > 17`), attained
  by a unique 30-letter palindrome word. Growth ratios: `13/11` from
  dimension 32, `19/16` from shared endpoints, and `9/7` from the earlier
  paired certificate.
- **Exact finite checks.** The verifier exhausts 1,620 small numerical
  DAG cases and 14,794 prefix-cost cases, compares all 65,536 families of
  subsets of a four-element set against both search methods, brute-forces
  all 262,142 binary words of lengths 1 to 17, and runs two independent
  state searches (1,620 DAG cases and the full word frontier through
  dimension 32) whose state digests match the separately logged run.

## Scope boundaries

Use the all-dimension construction statements with the fixed-cutoff
quantifier, the corrected abstract T0 additive term, the restricted
meaning of sharpness (the `3P - 1` common-coefficient bound has infimum 2
as the cap tends to zero) and the rank-only finite conclusions. The
following are withdrawn: the original implication from a generic stop,
the unqualified floor, and any suggestion that an upper witness alone
established a minimum at 31 or 32. The sharpened section 6.3 bound is a
construction-specific improvement in the coefficient of `K`; it says
nothing about an optimal numerical value of the absolute constant.

## Files

- `PROOF_AND_AUDIT.md` - the full repaired proof (sections 2-6), the audit
  of the original height-layer solver, the exact finite minima table with
  witnesses, the adversarial controls T01-T08, and the release scope.
- `verify_erdos_1183_certified.py` - the independent verifier. Python
  standard library only, no file input, integer masks and exact rational
  arithmetic throughout: zero float literals, zero `float()` calls, zero
  bare `assert` statements (all checks raise `ArithmeticError` through a
  `require` helper, so every test stays active under `-O`).

## Reproduction

```sh
python3 -I -B verify_erdos_1183_certified.py
python3 -I -O -B verify_erdos_1183_certified.py
python3 -I -B -W error verify_erdos_1183_certified.py
```

Each run prints the full JSON record on stdout and takes about 41 seconds
on Python 3.14.8. All three modes exit 0 with empty stderr and
byte-identical stdout (20,318 bytes).

## Receipts (SHA-256)

| Artifact | SHA-256 |
|---|---|
| `verify_erdos_1183_certified.py` | `a5687af0ccbf08c1edae341632b5623be4a6f50f9ad254836d4ebc07d1225253` |
| stdout, all three modes, byte-identical | `cc13d0012a67e32e6d5fd50ea74b51e21f1eaedbcb7e00a668205528c3da5470` |
| Certified source verifier (audit input) | `f426af4200b54b929853c37506ace9d446b4c71d4ba53d88eb82e1ec42577ae8` |

Measured runtimes: 41.164 s (`-I -B`), 41.048 s (`-I -O -B`), 41.042 s
(`-I -B -W error`). The packaged verifier differs from the certified
source only in its module docstring; the stdout digest is identical to
the certified run.
