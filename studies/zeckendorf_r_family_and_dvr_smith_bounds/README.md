# Carry-free Fibonacci sums and truncated Smith content

This study proves exact bounds for two problems. The first counts sums of labelled families of Fibonacci words. The second bounds the loss `L(V) = sum_j c_n(M v_j) - sum_i h_i`, the excess of truncated column content over the Smith baseline, for a matrix over a discrete valuation ring. The proofs and finite checks are intended for readers who want to reproduce the calculations.

The two-family size region, corner deficit and prefix maximum are already established in [carry-free-zeckendorf-duality](https://github.com/Foundation-0/math0/blob/b1356b24424d1c9a3067aa07065c48a114ce1ded/studies/carry-free-zeckendorf-duality/FINDINGS.md). Part 1 generalizes that argument to three or more labelled families; Part 2 is a separate application of Smith normal form and valuation bookkeeping. Neither part asserts global priority.

## Results

- **Fibonacci words.** The interval `[0, F_(n+2))` has `n` usable positions and a block budget of `n+1`. A tuple of positive family sizes is realizable with no carries precisely when there are nonnegative budgets `a_i` adding to `n+1` and each size is at most `F_(a_i+1)`.

- **Maximum in a prefix.** For `r >= 2`, `n+1 >= 2r`, and every cutoff `F_(n+1) < N <= F_(n+2)`, the greatest product and sumset size are both `2^(r-1) F_(n+4-2r)` when each family has at least two members. The summands lie below `N` and the sums lie below `F_(n+2)`.

- **Smith content.** For a nonsingular rank-`r` matrix, let `h_i = min(n,e_i)` be its truncated Smith exponents in increasing order, and let `c_n(w) = min(n, min_j v(w_j))` be the depth-`n` content of a vector.

- **Loss.** For an independent frame `V` with primitive columns and determinant valuation `delta`, the loss `L(V) = sum_j c_n(M v_j) - sum_i h_i` is the excess of truncated column content over the Smith baseline. Its greatest value is `min(delta, r h_r - sum(h_i))`, and the bound is attained. A primitive column has a unit entry. Rank one admits only `delta = 0`.

The classical foundations are the uniqueness of non-adjacent Fibonacci representations (Lekkerkerker, 1952, and Zeckendorf, 1972), the count `F_(m+2)` of independent sets of a path on `m` vertices, and Smith normal form. [Fibonacci references](https://encyclopediaofmath.org/wiki/Zeckendorf_representation)

The matrix proof uses standard invariant-factor theory over principal ideal domains, including discrete valuation rings, which originates with Smith (1861). [Smith's paper](https://doi.org/10.1098/rstl.1861.0016)

## Reproduce the checks

Run from this directory with a standard-library-only Python 3.9 or newer on a POSIX system.

```sh
python3 -I -B verify_bundle.py --root . --check
```

The **primary verifier** recomputes the results using block sizes, explicit carry-free witnesses, and a frame constructed in Smith coordinates. The **independent oracle** recomputes them using greedy decoding and a search over labelled path supports, then checks matrix witnesses using integer determinants and column gcds.

Each engine can run its mathematical checks without a certificate comparison using `--math-only`.

The finite checks use `0 <= n <= 7` and `2 <= r <= 5` for Fibonacci words. They cover every cutoff in the stated range for each feasible pair. The matrix checks use ranks 1 through 6, primes 2, 3, 5 and 7, depths 0 through 6, and determinant valuations 0 through 8 subject to the rank-one restriction.

Both engines also check rank-three frames independently of the witness construction. Arbitrary small frames must satisfy the bound, and an exhaustive small-frame enumeration attains it exactly at every valuation up to the capacity. A nonprimitive contrast frame (`M` the identity, depth 1, `V = diag(p,1)`) loses 1 where the formula gives 0, so the primitivity hypothesis is required.

| File | Contents |
|---|---|
| [MANUSCRIPT.md](MANUSCRIPT.md) | Proofs, constructions and boundary examples |
| [verify_zeckendorf_smith.py](verify_zeckendorf_smith.py) | Primary verifier |
| [independent_oracle.py](independent_oracle.py) | Independent oracle |
| [mutate_zeckendorf_smith.py](mutate_zeckendorf_smith.py) | Paired source faults, certificate changes and crash controls |
| [verify_bundle.py](verify_bundle.py) | Inventory, manifest, arithmetic and verification checks |
| [CERTIFICATES.json](CERTIFICATES.json) | Deterministic mathematical evidence from both engines |
| [BUNDLE_RECEIPT.json](BUNDLE_RECEIPT.json) | Live check counts and output digests |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Byte digests for the other eight files |

A successful run prints the checked receipt. Exit codes: `10 MATH-REJECT`, `11 CERT-REJECT`, `12 GUARD-REJECT`, `13 TIMEOUT`, `14 CONTROL-REJECT` (audit failures), `15 CHILD-CRASH` (unexpected child exits), `16 HARNESS-ERROR` (internal harness failures). A traced exception is recorded separately from a rejection. Temporary test copies are created outside the bundle.
