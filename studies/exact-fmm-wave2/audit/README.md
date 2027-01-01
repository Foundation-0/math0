# Portal comparison for Wave 2

The [snapshot](pins.json) is a census on 29 December 2026 UTC. It records the time, URL and SHA-256 of each response plus the branch, commit, commit date, open PR head and changed files. GitHub's paged branch and open PR endpoints were checked against `git ls-remote`. Each repository had one branch. Old pull refs still advertised by git were filtered by GitHub's open state. The code examines every open head and stops for review if new branches or PR numbers appear on a future run.

| Repository | Branch | Commit | Open PRs |
|---|---|---|---|
| [Perminov](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/docs/ranks.md) | master | `28f5876c6f31eef50c03b5f72991104df2bd1dbb` | None |
| [He](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/results_summary.json) | main | `8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd` | [#1](https://github.com/heht24-cyber/fmm-oblique-records/pull/1) |
| [Sedoglavic](https://github.com/sedoglavic/fmm_digest/blob/292ac448da19ffbcaa4df8a9a425dc78834e2d5a/fmm_sota.json) | master | `292ac448da19ffbcaa4df8a9a425dc78834e2d5a` | [#1](https://github.com/sedoglavic/fmm_digest/pull/1), [#2](https://github.com/sedoglavic/fmm_digest/pull/2), [#3](https://github.com/sedoglavic/fmm_digest/pull/3) |

The [Lille index](https://fmm.univ-lille.fr/) carries the site version `310e308547a55f7a353e3b294162f22e95ea7fa3` and HTTP Last-Modified of 18 December 2026. The site and digest differ on 681 of 5,426 shared rows, so both enter the comparison. Only the mutable [HTML index](lille.html.gz) is archived. All other source files are retrieved by commit.

## Reading the tables

[The 24 table](ranks.csv) covers all 2,300 sorted shapes with dimensions from 2 through 24. [The 32 table](ranks32.csv.gz) extends this to 5,456, including the 30 nonsquare 2×2×k rows missing from the Lille index. Cyclic permutation and reversal with transposition of the trace factors transport the same count to each order. The leading ZT, Z, Q and F2 columns are portal minima before recursive closure, the literature comparison and PR 457's own results. A blank means this source did not supply a comparison. Treating the smallest available count across compatible sources as the hurdle is conservative. This compilation does not verify all upstream tensors.

* ZT means integer coefficients in {−1,0,1}. It contributes to Z. Integer schemes transfer to Q and F2. The `odd_F2` column also accepts Perminov rational rows when every listed coefficient has odd denominator. Untagged Lille and digest counts enter the Q comparison conservatively. They carry no automatic integer or binary implication.
* Perminov's [scheme index](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/schemes/status.json) has 5,294 entries. Every source path is present in the commit tree. The three recalculated minima agree with both summary tables on all 680 shapes. A separate pass over 5,067 `.m` and `.json` files in `schemes/results/` found no lower filename ranks. [Additions](additions.csv) copies 117 reported direct and reduced ZT costs with their source paths. Each reduced cost agrees with its U, V and W sum. None of these costs enters the rank comparison.
* He's 58 records correspond to all 58 scheme archives, with 10 shapes through 16 and 56 through 24. Every listed denominator is even. PR #1 at `cdd2b39a41561503a2c460d25b6c4b3c7d7ac0e0` changes only `verify_all.py` and `test_load_scheme.py`. Its results summary was byte-identical to main.
* Each digest PR changes only `fmm_sota.json`. The columns `pr1`, `pr2`, `pr3` use all rows at each head, including entries already in its base. Counts in the next table are strict improvements. Their union beats master on 1,165 shapes, 360 through 24 and none through 16.

| PR | Head | Below its base | Below current master |
|---|---|---:|---:|
| #1, Perminov | `bfaa3ffbb272e850223ae78b901e1c80fe56a808` | 900 | 835 |
| #2, Tsang | `700fcc3fc41b5f891e92bd49c3c111eb36ee03b1` | 366 | 318 |
| #3, kjhq | `c25d400fc23719d3f32ba81dcce40dbbe4bb7484` | 25 | 25 |

The [Zortex manifest](https://github.com/ZortexHQ/fast-matrix-multiplication-certificates/blob/143c205c9b583a75407a618b272f5ed58002829a/MANIFEST_SHA256.json) linked from #2 adds 438 primary records and 61 ternary variants, included by field. The [kjhq list](https://github.com/kjhq/fmm-flip-records/blob/610bd511a8fc3a25fd211d89ee2ceb70c70fc617/records.tsv) corroborates all 25 new Q counts in #3. Its 6×16×23 file at 1,350 uses integers. We checked its unpacked hash and coefficient types and include it in Z and F2.

## Structural details

[He, sections 2–3](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/paper.tex#L35-L82) uses an embedding E into the hyperplane normal to α and a left inverse Π with kernel spanned by β. Their existence requires a nonzero pairing αᵀβ over the field. On the inner axis, multiply AΠ by EB. Since ΠE = I the contraction stays exact. A form supported on the deleted line vanishes. For example, the paper reports that even LITA squares of side 2s lose zero terms to coordinate deletion but 3s+2 on the first axis for α = β = eᵢ − eᵢ₊ₛ. This pairing is 2, so the example cannot be applied directly in F2. A second step uses a relation among paired factors Uᵣ ⊗ Vᵣ. Solving for a pivot transfers its coefficient to the other W rows. Different pivots may leave different numbers of zero rows. Integral use requires integral transfer coefficients.

[Perminov's packed moves](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/src/schemes/scheme_bit_packed.py#L211-L334) use paired XOR updates when two terms share a factor. Sharing two allows a merge. Splits and three-term expansions permit temporary increases. The [grouped constructor](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/src/entities/serendipitous_product_builder.py#L273-L357) replaces a repeated first form by a local multiplication with width scaled by the group size. It explores signs and scores denominator and numerator sizes. The [ternary solver](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/src/lifting/ternary_solver.py) assigns signs on a fixed support using exact Brent constraints. His linked C++ repository also implements [sandwich and flip searches](https://github.com/dronperminov/ternary_flip_graph/blob/1ab814b34a592ee8fd4a7dac1ac174c1d8baca69/src/sandwich_flip_optimizer.cpp) and [binary lifting](https://github.com/dronperminov/ternary_flip_graph/blob/1ab814b34a592ee8fd4a7dac1ac174c1d8baca69/src/lift/binary_lifter.cpp#L24-L54). Lifting solves a Jacobian system for one residual bit at a time. A rational reconstruction still needs an exact identity check.

## Reproduction

Run from the study root. The first command uses only the standard library and checks the archived tables, their field implications and their hashes. The other commands use `gh` and the live census also uses git. The second repeats the extraction from the pinned GitHub files plus the archived Lille index. The third checks for live changes. The fourth writes a new snapshot into a fresh directory.

```sh
python -I -B -W error audit/portal_tables.py
python -I -B -W error audit/portal_tables.py --refetch
python -I -B -W error audit/portal_tables.py --check-heads
python -I -B -W error audit/portal_tables.py --live /tmp/fmm-wave2-new-audit
```

The extraction follows the [rank comparison](https://github.com/Foundation-0/math0/pull/457), from PR 457, including its interpretation of the Lille markup, while adding independent tree checks, full PR head tables and the larger box. A changed upstream schema or unexpected PR requires fresh inspection. Source coverage has a time limit and cannot exclude simultaneous or unindexed improvements.
