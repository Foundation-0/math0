# Exact tests for fast matrix multiplication

This package lets researchers search for shorter matrix products and check the answers with integer arithmetic. The search found no new rank record. It did show that at least 16 of the 48 terms in a published 4×4 formula must keep fractional coefficients under every rational change of basis.

[Results and proofs](RESULTS.md) explains the sharp bound, two rectangular exclusions and the limits of the search. [The comparison table](results/records.csv) lists 16 formats. Each rank is a published upper bound or the best upper bound located in the cited sources. The true minimum can be smaller.

A Lean 4.37.1 formalization of the integrality rigidity proof is in [lean/](lean/). It uses only the core library and verifies with `lake build`.

## Check the data

Run from this directory on Linux. The recorded run used Python 3.14.8 and GCC 16.2.1 with C++20 and OpenMP. The Python code uses the standard library. Each search runs at most four workers. No GPU or proof assistant is needed.

```sh
sha256sum -c SHA256SUMS
python3 -I -B src/verify.py schemes/*.json
python3 -I -B src/check_dual.py
tests/run.sh
tests/replay.sh
```

The tests include corrupted inputs, exact orbit checks and compiled search examples. The replay builds in a temporary directory. It regenerates both searches, checks every emitted endpoint and compares the logs byte for byte. For the separate scan of 58 large formulas, pass the absolute path of the pinned oblique checkout as the sole argument to the replay script.

To refresh the comparison from the pinned revisions, run `python3 -I -B src/records.py` with GitHub CLI access. It sends read-only requests and writes CSV to standard output.

## Read a formula

Each JSON file has a shape, rank, coefficient domain and three arrays U, V and W. A term occupies one row of each array. For shape (n,m,p), reshape those rows in order as n by m, m by p and p by n. Thus output (i,l) takes W at index l times n plus i. All indices start at zero.

ZT restricts the integer coefficients to −1, 0 and 1. Z allows any integer. Q allows integers and exact rational strings. F2 uses bits. The checker clears denominators, accumulates the full coefficient tensor and checks every entry, including zeros. It also compares products on 100 deterministic integer input pairs per formula.

The t files hold ternary starting points. The b files are binary seeds. The q and z files contain rational and integer inputs. The two shear files hold transformed integer formulas. The other square files give a second starting point, the best projection and a walk endpoint. The binary variants use one integer mask per factor in the lift log, with coordinate zero in the low bit.

## Run another search

```sh
g++ -std=c++20 -O3 -fopenmp src/walk.cpp -o /tmp/product-walk
python3 -I -B src/sweep.py /tmp/product-walk /tmp/product-out 200000 t444
python3 -I -B src/verify.py /tmp/product-out/*.json
python3 -I -B src/export.py schemes/q444.json /tmp/Example.lean
```

The step argument applies per island. The main square seed receives eight times that budget. The walk supports up to 64 coordinates per factor. The basis program also tests sparse row operations, diagonal powers of two and projections. Run it through the replay script so it writes to a scratch copy.

The exporter rechecks its input and emits an Init-only Lean 4.37.1 data file with a finite proposition. The [example](results/Example.lean) uses a known rank-48 formula. It contains no proof and has not been compiled.

## Sources checked on 28 December 2026


- [Perminov's table](https://github.com/dronperminov/fastmatrixmultiplication/blob/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/docs/ranks.md) gives the three characteristic-zero columns. The scheme files name their paths within this revision.

- [Sedoglavic's Lille digest](https://github.com/sedoglavic/fmm_digest/blob/292ac448da19ffbcaa4df8a9a425dc78834e2d5a/fmm_sota.json) gives an independent rank comparison without separate domain labels.

- [The coverage table](https://github.com/solven-eu/matmulcatalog/blob/73860ff57aad086463310d25fcd7cefd36b3f1ff/generated/COVERAGE.md) supplies the binary comparison. We also used [Kauers and Moosbauer's solutions](https://github.com/jakobmoosbauer/flips/tree/e31a0a0f0d2577cee5da047ca7dcae0c61992e40/solutions) and reduced integer bounds modulo two.

- [He's oblique formulas](https://github.com/heht24-cyber/fmm-oblique-records/tree/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd) start at 702 products. None covers a row of the small comparison.

- [Sidebottom's data](https://github.com/gsidebottom/mat_mul/tree/a39a5b6cb900de9a6f461277a1b99b5418b37bcd) supplies the 40, 48 and 63 product rational inputs. [The published square algorithm](https://arxiv.org/abs/2609.12027) gives the second presentation.

- [AlphaEvolve's notebook](https://github.com/google-deepmind/alphaevolve_results/blob/4226acbf237ff9ad10ba7673a2af127a2d8a5971/mathematical_results.ipynb) gives the 32-product rational input. The notebook's 48-product example has complex coefficients.

- [Earlier mod-four work](https://proofxiv.org/papers/e30bb664-4af4-4072-98ca-7b84c02e631a) covers the binary square and a larger neighborhood. The sample here makes no priority claim. See NOTICE for attributions and the adjacent license files.
