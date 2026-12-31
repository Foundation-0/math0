# langlands-shtuka-hodge-grothendieck

This finite-model study asks what a filtered operator can recover and gives written arguments supported by exact arithmetic tests. The subject names are motivational: no theorem here establishes a Langlands correspondence, a theorem about actual shtukas, or a result on motives. Two independent exact-arithmetic implementations agree byte for byte across three interpreter modes, and 108 mutation controls all die. The sealed files sit in `bundle/`; `bundle/SHA256SUMS.txt` pins all eight.

## The four axes

| Axis | Written claim with finite checks |
|---|---|
| A. Connecting map | A unit closing class reads the full Smith profile. The upper triangular lift loses exactly $I_T(r)-I_T(\min(r,v(t)))$ at depth $r$. At three steps the ratios (1/9, 2/9) share one sector yet give coupled types `(0,3,3)` and `(0,2,4)`, so neither the sector nor the trace selects the type. |
| B1. Albert cubic / B2. Integral order probes | Exactly 29 continuous scalar readings recover all 84 entries, or 19 with the normalised pair fixed. The Jacobian has rank 29 over Q, dropping to 28 on any single deletion and to 19 with the pair fixed. Among 35 membership tests, 0 three-subsets and 140 four-subsets separate all eight octonion orders. The integral cone shows facet ranks 26/25 across 196608 facets. |
| C. Period sign | Trace self-duality does not force a positive period. The unique low short quaternion lattice is trace self-dual, yet the minimal counterexample with both turns has real dimension 8 and inertias `(8,0)` and `(4,4)`. Rigidity of the trace order and polarization are separate conditions. |
| D. Two flags | The first ambiguous symmetric square width is $4+\sum_{s\in S}(s+1)$, with threshold rank half the coefficient one-norm of $B_S$. This refines the unrestricted width $3+\sum_{s\in S}(s+1)$ of Hajdu and Tijdeman 2001 (`N0`) by exactly one, the symmetric factor $y-x$. |

## Attribution and scope corrigendum (read before the sealed manuscript)

The original eight-file archive is retained byte-for-byte, including its prose and original integrity receipt. The following corrections supersede its novelty labels and descriptions; the archive itself has not been re-sealed or rerun. N0 means established background or no novelty claimed here; N1_prov means a proposed contribution, not established worldwide priority. For repeated results below, the source's own N1_prov label is retained as provisional at that source, while this study claims no new result for the reuse.

| Axis | Attribution and dependency | Claimed contribution here |
|---|---|---|
| A | [#533, pinned source](https://github.com/Foundation-0/math0/tree/0934b7fec5418280dd023a6a881abab86f10fe57/studies/grothendieck-bridge-exceptional-jordan) (open, unmerged when checked): Theorems 1–3 cover 3-adic leg matrices, closing class F_c, and divided-power/cyclotomic comparisons. | The calibrated scalar loss formula $I_T(r)-I_T(\min(r,v(t)))$ remains a proposed contribution (N1_prov) here; no novelty claimed for the reused constructions or examples. |
| B1 | #533 Theorem 5 gives the two reading lists, determinants -512h^3 and -8192h^3 and the vanishing-order argument. It labels the result N1_prov. | The 29-reading regular-chart minimality (19 with the normalised pair fixed) is proposed here, not the determinant argument. The continuous minimum is a written argument; the finite Jacobian rank computations support it. |
| B2 | #533 Theorem 6 gives the 51/723 rays and 196608 facets. | The framed membership-query order probes and exact subset counts are proposed here; the ray and facet results are reused. |
| C | #533 Theorem 4 / What the law loses gives the same spectrum, averaging numbers, eigenvalues and margin-630 contradiction (priority unresolved in the corrected #533); [#531, pinned source](https://github.com/Foundation-0/math0/tree/4c6f3367ff715a4944c8e450027434923728bea3/studies/hodge-motives-corpus-bridge) (merged at `a56f8f2c37e3de350450836a1ba0194efe8df92e`), Appendix A.4, also contains the subset argument. | The finite lattice/period example is a proposed illustration, not a novelty claim for the averaging test. Its dimension-eight minimality is a direct-sum positive/negative block argument; the operator F does not enter that argument. |
| D | Hajdu–Tijdeman (2001), cited in manuscript, supplies the unrestricted line-sum kernel and width mechanism; the tensor factor cancels, so the calibrated reading is a restatement of line sums in the given split basis. | The additional symmetric width and threshold-rank statement are proposed here (N1_prov); no new tomography mechanism is claimed for the calibration. |

The determinant and averaging proofs should be read with these explicit source attributions in place of their unqualified N0 labels in the sealed manuscript. The two statements labelled Theorem B in the archive are distinguished here as B1 (regular cubic compression) and B2 (integral order probes). #533 remains open and unmerged; #531 has merged. Their pinned trees are source evidence, not a certificate of worldwide priority. This README must accompany any archive or release of the sealed bundle; otherwise the archive requires a coordinated reseal to include this corrigendum.

## What is here

| File | Contents |
|---|---|
| `bundle/MANUSCRIPT.md` | original sealed written arguments; attribution corrected above |
| `bundle/STUDY_REPORT.md` | results, limits, prior art and verification detail |
| `bundle/verify_langlands_hg.py` | primary exact verifier |
| `bundle/independent_checks.py` | second verifier, zero shared code |
| `bundle/mutate_langlands_hg.py` | 108 mutation controls |
| `bundle/run_r4.py` | two-process comparison and fail-closed release runner |
| `bundle/langlands_hg_certificates.json` | 66 certificate fields, 55 computed and 11 specification |
| `bundle/R4_RECEIPT.json` | run receipt, status PASS with 108/108 killed |
| `bundle/SHA256SUMS.txt` | SHA-256 manifest pinning the eight files above |

## How to reproduce

```bash
cd studies/langlands-shtuka-hodge-grothendieck/bundle
sha256sum -c SHA256SUMS.txt
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
```

Check mode needs only a writable system temporary directory and also passes on a read-only bundle directory. A correct run prints `killed=108` and `total=108` with `PYCACHE=0`, then exits 0.

## Caveats

The checks are exact machine verifications; the assembly into theorems is a written proof, not formalised in a proof assistant. The finite period model leaves adelic existence open. Tamper evidence against coordinated re-sealing relies on the digest of `bundle/SHA256SUMS.txt` being anchored outside this bundle, which the pull request body does.
