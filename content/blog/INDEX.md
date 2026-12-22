# math0 Blog Writeups (Staged Drafts)

All drafts in this folder are ready to be copied into the `Foundation-0/math0` blog once the site rework lands. None of them touch the `math0` repository directly. Every file uses YAML frontmatter (`title`, `slug`, `date`, `category`, `tags`, `summary`, `status`), follows British English and clean technical prose, contains zero em or en dashes, zero local paths, zero internal tracking codes, and zero private repository references.

## Index

| # | File | Category | Words | SHA-256 (first 12) | Summary |
|---|---|---|---|---|---|
| 1 | `01-odd-girth-bipartite-deletion-k3-k4-k5.md` | `solve` | 2,113 | `7358c0663308` | Exact rational certificates proving $D_2(G) \le N^2/(2k+1)^2$ for odd girth at least 7, 9, and 11 ($k = 3, 4, 5$), including why four colours fail at $k = 5$ and what a blinded cross-family audit caught. |
| 2 | `02-sharp-extremal-bounds-union-closed-and-square-energy.md` | `solve` | 2,516 | `3897c15496f7` | Sharp union-closed frequency bounds ($27/55$ and $23/47$ for pairs of 3-sets) and negative square energy bounds ($s^- \ge n$ for non-dominating joins), with Python verifiers, Lean 4 proofs, and exact scope boundaries. |
| 3 | `03-stripping-aco-and-bees-for-exact-proof-search.md` | `systems-and-methodology` | 2,515 | `080ff8247f81` | What actually survives when Ant Colony Optimisation and the Bees Algorithm are stripped down and benchmarked on `Foundation-0/verge` (PR #34, commit `21971f5`): exact algebra carries the gains, unverified trails hurt on block traps, and Lean 4 checks 128 theorems with empty axiom lists. |
| 4 | `04-multi-family-math-routing-and-blinded-verification.md` | `methodology` | 1,911 | `5224aafff8bf` | Splitting frontier maths across model families, empirical boundary mapping across 98 logged runs, the open `ahrazzle/ant-router` policy router, and five-step blinded adversarial verification. |

## Verification & Pre-Publish Checklist

Every post was checked against its live primary code, certificates, Lean builds, and saved logs rather than copied from secondary summaries:

1. **Post 1 (`01-odd-girth-bipartite-deletion-k3-k4-k5.md`):** Re-ran the `k = 5` certificate verifier (normal and `-O` modes, stdout hash bit-identical), the independent audit verifier (23 graphs, 6,248,249 tuples, 24,504 patterns matched), and the `k = 3, 4` verifier.
   - *Before publishing:* The `k = 5` certificate and verifier are in open PR #311 (https://github.com/Foundation-0/math0/pull/311) on `Foundation-0/math0`, which also carries the Post 2 studies; the post links it and cites the certificate SHA-256. Post 1's `status` is now `draft` like the other three; its earlier verification note (computer-assisted, Lean for `k = 3` only, not peer reviewed) is covered in the post's limitations section.
2. **Post 2 (`02-sharp-extremal-bounds-union-closed-and-square-energy.md`):** Re-ran both Python verifiers (1,490 union-closed checks with 15/15 tampers rejected; 35,576 square-energy checks with 12/12 tampers rejected) and recompiled both Lean files (`4.37.1` and `4.36.0`, exit code 0). Confirmed Zhang's Corollary 1.11 and Wojcik's `4/9` and `2/5` directly from the literature; fixed a prose slip in an earlier note on empty-set fibres.
   - *Before publishing code links:* Strip internal header comments from the four underlying Python and Lean files before pushing them to a public repository.
3. **Post 3 (`03-stripping-aco-and-bees-for-exact-proof-search.md`):** Re-ran all checks at live `Foundation-0/verge` PR #34 head (`21971f5032815b8e3c62d5e86549f393f66d34e9`): benchmark stdout SHA-256 `44d4bec8def9...` exact match, 1,671 search tests with 355/355 tampers rejected, `lake build` and `leanchecker --fresh` exit code 0, 128/128 theorems (87 public + 41 private) with empty axiom lists `[]`. Added clean single-variable credit-rule and decomposition ablations, plus honest comparisons against plain greedy (`80/80`, median `420` on `S4a`) and direct orbit enumeration.
4. **Post 4 (`04-multi-family-math-routing-and-blinded-verification.md`):** Re-verified `n = 98` boundary stats (76 clean passes, 18 fallbacks, 4 hard stops; 29 cryptanalysis triggers across 22 sessions), exact green-fleet session logs (4 launches, 6 sessions, zero refusals/fallbacks), and snapshot blinding hashes.

## Companion Receipts

- `RECEIPT_POST1.md`
- `RECEIPT_POST2.md`
- `RECEIPT_POST3.md`
- `RECEIPT_POST4.md`
