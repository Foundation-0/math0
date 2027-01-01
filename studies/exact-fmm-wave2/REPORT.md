# Exact rectangular matrix multiplication, Wave 2

**29 December 2026 UTC · finite bilinear upper bounds · [scorecard](results/scorecard.csv) · [certificates](results/inventory.csv) · [verification](results/r4.txt)**

For ⟨11,11,16⟩, a single block layout uses **1,199 binary products, 1,221 ternary products or 1,210 rational products**. The previous bounds were 1,222, 1,222 and 1,211. For ⟨11,13,16⟩ two local changes of basis remove two of the 1,415 rational products certified in PR 457. A separate binary construction uses 1,402.

There are **202 distinct certificates across 154 formats**. Of these formats, 132 lie outside the 32 improvements in [PR 457](https://github.com/Foundation-0/math0/pull/457). The other 22 have a strict improvement in at least one domain. One of the 132 is ⟨13,16,16⟩, which appeared as a losing rational control in that PR. Its new result is binary only.

**N1** means a strict improvement on every located, applicable comparison in the stated coefficient class after closure. These are candidates for best known upper bounds at the pinned revisions. The audit cannot prove global priority, optimality or a runtime speedup. **N0** covers controls, recovered bounds, known ingredients and local sparsity comparisons. There is no new exponent or matching lower bound.

| Comparison class | Strict N1 rows | Source of the winning formulas |
|---|---:|---|
| $\mathbb F_2$ | 121 | 114 binary, 7 reductions of ternary formulas |
| $\mathbb Z$ | 27 | 25 ternary, 2 with entries of magnitude two |
| T, all coefficients in $\{-1,0,1\}$ | 33 | 33 ternary |
| $\mathbb Q$ | 63 | 53 rational, 8 ternary and 2 other integral |

The 244 comparisons overlap. **194 files improve unrestricted rank in at least one of the three domains**. Eight other files improve the ternary column only. Six match the earlier integer count, including ⟨8,11,12⟩. At ⟨13,20,22⟩ and ⟨14,22,22⟩ a separate integer file saves one or two more products using coefficients of magnitude two.

A ternary entry is a coefficient restriction, not a fourth field. Of the 154 formats, 125 have a new count numerically below the smallest previous count across all four columns. That numerical comparison does not transfer a binary identity to characteristic zero.

### Selected results

Each arrow starts at the previous closed bound in that column. The [full table](#full-scorecard) distinguishes the portal entries and the earlier certificates.

| Format | Binary | Integer | Ternary | Rational |
|---|---:|---:|---:|---:|
| 8×11×12 | - | - | 685 → **684** | - |
| 9×11×15 | - | - | - | 948 → **936** |
| 11×11×16 | 1222 → **1199** | 1222 → **1221** | 1222 → **1221** | 1211 → **1210** |
| 11×13×16 | 1426 → **1402** | - | - | 1415 → **1413** |
| 11×13×18 | 1598 → **1567** | 1598 → **1567** | 1647 → **1567** | 1589 → **1550** |
| 13×16×20 | 2513 → **2452** | 2513 → **2490** | 2560 → **2490** | 2512 → **2490** |
| 14×15×16 | 2027 → **1969** | - | - | - |
| 14×22×22 | 4021 → **3994** | 4021 → **3998** | 4053 → **4000** | 4004 → **3998** |
| 16×18×23 | 3846 → **3774** | 3878 → **3780** | 3892 → **3780** | 3795 → **3750** |

## Ground truth and priority

We began with the [44-file inventory](data/pr457_baseline.csv) certified in PR 457. All hashes agree with the scheme manifest on PR 457 at `02cb7ac1c05a2155a3b74ffbfda53dfc63aa7923`. Its [32-format ledger](data/pr457_bounds.csv) also matches byte for byte. The 43 winners and the control enter the baseline. No Wave 2 certificate has a matching prior file digest.

We give no credit for reproducing ⟨9,13,16⟩ at 1,143 rational or 1,164 integer products.

### Source census

[Source receipts](audit/pins.json) include request times, commit dates, PR heads, file lengths and SHA-256 digests. The [final check](results/heads.txt) repeated the branch, PR and Lille census. GitHub API pagination and git refs agreed. Each repository had just the branch shown.

| Source | Head or site version | Coverage |
|---|---|---|
| [Perminov](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/docs/ranks.md) | master `28f5876c6f31eef50c03b5f72991104df2bd1dbb` | No open PR. The status index has 5,294 entries. We checked its minima and 5,067 result paths. 44 formats changed since PR 457. |
| [Haotian He](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/results_summary.json) | main `8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd` | 58 rational schemes. [PR 1](https://github.com/heht24-cyber/fmm-oblique-records/pull/1) changed verification only. |
| [Lille](https://fmm.univ-lille.fr/) | `310e308547a55f7a353e3b294162f22e95ea7fa3` | Site identifier, last modified 18 December. We retained the compressed index. |
| [Sedoglavic digest](https://github.com/sedoglavic/fmm_digest/tree/292ac448da19ffbcaa4df8a9a425dc78834e2d5a) | master `292ac448da19ffbcaa4df8a9a425dc78834e2d5a` | [PR 1](https://github.com/sedoglavic/fmm_digest/pull/1), [PR 2](https://github.com/sedoglavic/fmm_digest/pull/2) and [PR 3](https://github.com/sedoglavic/fmm_digest/pull/3) together improve 1,165 digest rows. All heads enter the minimum. |

The [portal audit](audit/README.md) lists the four PR SHAs and checks the linked Tsang and kjhq data. The [additional survey](references/README.md) pins 25 repositories, 88 source files and 10,764 field-labelled observations. It includes Paprzycki's grouped products and open PR, MatMulCatalog, Sidebottom, Stapleton, MetaFlip, LITA, Orly and other collections.

We included five outstanding Paprzycki PR claims without a matching file at that head, conservatively.

The small-format comparison includes [Kauers and Moosbauer](https://arxiv.org/abs/2212.01175), [AlphaTensor](https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms), [AlphaEvolve](https://arxiv.org/abs/2506.13131), the [rational 48](https://arxiv.org/abs/2506.13242), [meta flip graphs](https://arxiv.org/abs/2510.19787), [Perminov's June

paper](https://arxiv.org/abs/2606.02480) and [recent binary work](https://arxiv.org/abs/2609.17533). See the [paper observations](data/previous-literature.csv) and [2025–26 review](references/README.md#literature-scope). A complex formula alone supplies no rational bound. A mixed-input commutative algorithm or a border-rank limit does not compute the tensor required here.

Some low counts in the [Zer0 working archive](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/6c4bb0a15098237cb03c33c539af1177f1c672de) concern masked operators. The [screen](references/mask-screen.csv.gz) found 463 of 485 experimental files missing required coordinates.

For example, the 12³, 16³ and 20³ files with counts 1,014, 1,756 and 2,932 each have zero coefficient on $A_{00}B_{00}$ in $C_{00}$. We retained all 22 survivors as competitors. [Full checks](references/screen-full.txt) covered the six with maximum dimension at most 24. Most other upstream counts enter as published comparisons without a fresh verification of the upstream formula.

### Closure and the test for novelty

For every sorted triple through 32 the starting value is the least compatible observation or the schoolbook count. Include T in Z and Z in both Q and F2. Odd-denominator reductions are allowed when supported by the source. Untyped Lille and digest ranks enter Q conservatively. They alone cannot certify an integer or binary formula.

For shapes beyond 16, every credited result also beats the closed Q count, even in a different domain. The [CSV](results/scorecard.csv) gives that stricter threshold as `hurdle`. The larger differences in the field columns can reflect incomplete field-specific catalogs.

[The closure calculation](comparison.py) alternates downward restriction, every positive single-axis split, and every nontrivial componentwise Kronecker factorization until stable. Multiplication of ternary factors remains ternary. Child orderings can be chosen independently by trace symmetry.

[A separate ordered implementation](verify_bounds.py) recomputed the closure on $32^3$ triples per domain from the raw minima and tested each new claim under all six permutations, including repeats. [All 1,464 comparisons passed](results/ordered.txt). This covers trees of the stated operations within the box. It does not exhaust nonuniform substitution, arbitrary projections or unindexed work.

[Reclosing with the results](score.py) found two additional rational splits on formats with new integral witnesses. We supplied their full factors as well. For ⟨11,13,20⟩ the sum is $1550+210=1760$. For ⟨11,16,20⟩ it is $1875+254=2129$. The narrow inputs come from [Orly](https://github.com/avivorly/matmul-explicit-schemes) via [Perminov's collection](data/inputs.json).

These two N1 numerical improvements are elementary consequences of this wave, separately marked `split`. None of the other credited bounds is matched by a nontrivial split or product in this recalculation.

## Why the reductions work

### What is being preserved?

The operator is contraction along the three shared index spaces. In trace order its coefficient tensor is

$$
M_{nmp}=\sum_{i,k,j} e_{ik}\otimes e_{kj}\otimes e_{ji}.
$$

Use trace notation only as shorthand for the cyclic order of the three spaces. In a formula for $AB$ the last factor is transposed to output order. There is no cyclic exchange of noncommuting matrix entries.

For coefficient matrices $U,V,W^T$, the global action $(P U Q^{-1}, Q V R^{-1}, R W^T P^{-1})$ preserves $M_{nmp}$. On inputs one can equally compute $(P A Q)(Q^{-1} B R)$ and undo the outer changes. The shared maps cancel. An invertible action alone preserves nonzero terms, dependencies and proportional pairs. It can change coordinates, support and coefficient height.

In particular **a global gauge alone cannot decrease rank**.

### Where can a term disappear?

[He's deletion](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/paper.tex) uses a rectangular pair with $\Pi E=I$. Choosing a hyperplane and a complementary line puts a selected direction into a kernel while leaving the target contraction unchanged. Division by $\alpha^T\beta$ requires an invertible pairing.

A pair with dot product two in characteristic zero fails over F2.

We implement this inside an unequal block product. For each dimension $n=qd+r$ use $q$ full layers of width $d$ and one optional layer of width $r$. The two incidences of that last layer have row frames $X,Y$ satisfying $XY^T=I_r$. Select distinct coordinate rows, then optionally add or subtract a missing coordinate on one side. These are integral dual frames even modulo two.

At fixed local indices, summation over the old outer indices inserts exactly the three required deltas. Grouping can therefore occur before the restriction.

The [75-term outer formula](https://github.com/dronperminov/FastMatrixMultiplication/blob/9ba3be6133e66af6b6525135516a3768f25a1938/schemes/results/serendipitous_base/3x4x8_m75_f414ce116a1ae0b95abc65307547c2e3709b7f81_ZT.json) has 15 pairs and 15 triples of equal first factors up to sign.

The usefulness of this seed comes from these equalities, even though the current ungrouped bounds are 73 ternary and 72 rational. For a common first matrix $X_0$, stack the other two factors in opposite directions.

$$
\sum_\ell \operatorname{tr}(X_0 Y_\ell Z_\ell)=
\operatorname{tr}\left(X_0 [Y_1\ \cdots\ Y_s]
\begin{bmatrix}Z_1\\ \vdots\\ Z_s\end{bmatrix}\right).
$$

A basis $H$ on the stack and its inverse transpose preserve the pairing. We take distinct normalized columns of the closing factors, check the inverse by exact elimination, and use signed slot permutations to avoid coefficients of magnitude two where possible. Remove a local row, column or slot if one incident side vanishes. The resulting *individual* input matrices can still have missing coordinates.

At a missing coordinate $(i,j)$ the corresponding local input map annihilates $e_i e_j^T$. A rank-one coefficient matrix $xy^T$ can be moved onto that coordinate by independent row and column operations. Apply inverse operations on adjacent edges. An entire proportional class of products now vanishes under substitution.

[The constructor](compose.py) chooses the largest available class for the first missing coordinate. It restricts the ternary search to coordinate lines and signed permutations. The resulting full expansion determines how many products actually survived.

### What do flips change?

In tensor notation a repeated first factor permits the exact replacement

$$
x\otimes y\otimes z+x\otimes u\otimes v
=x\otimes(y+d u)\otimes z+x\otimes u\otimes(v-d z).
$$

This changes the summands and can create a second shared factor. That enables a merge. A relation $\sum_r c_r(U_r\otimes V_r)=0$ also permits eliminating a pivot and transferring its weight to the other output factors. The scalar pivot must be a unit in the chosen arithmetic. The [binary projection search](frontier_a/project.py) uses this elimination after oblique deletion.

Equality of two factors is the simplest such relation.

The walks are heuristic. We have no shortest-path proof or evidence that the new large counts require geodesics in a flip graph. The direct rank improvements came from grouped substitution and restriction. The flip engine separately demonstrates the moves and recovers known bounds. A favorable basis for a projection need not be a sparse basis for direct evaluation.

### Measured contributions

[The C11 grid](rank.c) evaluates 11,053,581 retained profile combinations in three domains. The build orders range over $6\ldots18$, $8\ldots24$, $8\ldots24$. Profiles record the 30 surviving local dimensions along one axis. The sweep retains one representative of an equal profile and discards componentwise dominated profiles. This pruning can miss different internal zero patterns.

A [second C11 pass](refine.c) scores the first missing edge in each group using precomputed multiplicities of projective rank-one factors. The sweep is exhaustive only over that retained finite grid.

The [controlled comparisons](results/ablation.csv) hold the seed set fixed. `no_holes` ignores internal missing coordinates. `axis_only` permits coordinate frames and permutation alignment. `local_GL` permits inner changes of basis with coordinate outer frames. `both` also allows oblique outer frames. These columns are search scores. `actual` is the expanded count.

For 198 of the 200 grouped files the final estimate is exact. In two files additional terms disappear. Across 69 files the selected plans discard 238 products relative to their own pretrim costs.

| Case | Coordinate frames and permutations | Inner changes allowed | Both allowed | Expanded |
|---|---:|---:|---:|---:|
| 10×11×16 F2 | 1110 | 1110 | 1108 | 1108 |
| 11×13×16 Q | 1415 | 1413 | 1413 | 1413 |
| 11×13×17 F2 | 1509 | 1509 | 1505 | 1505 |
| 13×14×22 F2 | 2441 | 2440 | 2439 | 2439 |
| 9×11×15 Q | 936 | 936 | 936 | 936 |

* **11×13×16 Q.** Groups 21 and 22, numbered from zero, each lack first-input coordinate $(3,3)$ in a local 4×4×4 block. One elementary shear per group aligns a rational rank-one factor with that zero. The actual budget is $11(54)+8(48)+4(38)+4(40)+2(47)+29=1413$. Each 47 here is a restricted local product. * **10×11×16 F2.** The build order is $(11,16,10)$.

  The last two-dimensional layer selects coordinates 0 and 6. On the closing side the second row becomes $e_6-e_4$. This keeps the pairing with the first side intact. The third edge of group 21 now lacks $(2,3)$ in a $(4,4,3)$ block, so two of its 38 products vanish. * **9×11×15 Q.** Six blocks of size $(3,3,4)$ each lack second-input coordinate $(2,3)$. A permutation kills two products per block.

  This saving needs no oblique frame. The count is $15(40)+6(27)+3(20)+3(23)+3(15)=936$. * **11×11×16.** Two restricted $(3,4,4)$ blocks cost 36 each. Eleven full cubes use the 47, 48 or 49 seed in the appropriate arithmetic. Thus $14(38)+2(29)+2(36)+20+11r$ gives the three announced bounds. * **13×16×20.** The same template gives $9(90)+8(61)+7(76)+6(110)=2490$ over the integers.

  Substituting the binary 89, 60 and 73 seeds gives 2,452. This accounts for all 38 products between the two files.

[Plans](results/plans.json.gz) record the build order, the selected indices and optional shear `[incident edge, selected row, missing coordinate, sign]` on each axis, then 30 triples `[block key, surviving products, number of local shears]`. The local block data use trace order. The final files have ordinary row-major factors and need no reconstruction to check.

## Small formats, lifts and additions

[The packed C11 engine](frontier_a/flip.c) uses signed support planes, AVX-512 comparisons when available, incremental collision lists and two temporary extra products. [Twenty-six seeded walks](frontier_a/walks.csv) tried **104 million proposals**. The direct walks did not lower a canonical rank.

In 2,958 binary projection trials, oblique deletion followed by flattening beat the best tested coordinate deletion in 57 of 165 input-axis comparisons. From the 60-product ⟨4,4,5⟩ seed, the last-axis coordinate cut gave 50. An oblique pair gave 48, then a dependent paired factor gave 47. This matches the known binary cube bound, **N0**.

[The fixed-support lift](lift.py) starts from the parity supports. With $F$ the integral tensor residual at the all-positive support and $J$ its Jacobian, solve $Jz=F/2\bmod2$ by bit-packed Gaussian elimination. Substitute coefficients $1-2z$. This solves the mod-four equations because all products of two corrections are divisible by four. We then test the entire residual over the integers.

Six supports gave exact ternary identities. Four binary supports were inconsistent already modulo four with zeros fixed. This rules out only that sign lift, leaving support changes and general integer lifts open. [Lift ledger](results/lifts.csv)

The one new coefficient-class result entirely inside the 12 box is [⟨8,11,12⟩ at 684 ternary products](schemes/8x11x12_T_r684.json.gz). We used freshly recovered signings for $15(26)+14(20)+14=684$.

The [published integer 684](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/schemes/results/Z/8x11x12_m684_Z.json) uses coefficients of magnitude two. The catalog's ternary column is 685. This is N1 only under the ternary restriction. No unrestricted binary, integer or rational record with every dimension at most 12 was found.

**Addition result, N0.** At fixed rank 110 on ⟨5,5,6⟩, 16 elementary shears reduce support from 1,442 to 1,224. Charging an addition per extra operand gives $\operatorname{nnz}(U,V,W)-2R-np$, here **1,192 → 974**. Nine of twelve tested ternary inputs improved. The comparison is between [the original expansion](frontier_a/before.json.gz) and [the transformed expansion](frontier_a/after.json.gz).

The source program already has a 404-addition shared schedule, and a separate [published one](audit/additions.csv) uses 378. The 974 counts direct additions only. No shared-schedule record or product saving is claimed. [Small-search details](frontier_a/README.md)


## Independent exact verification

[The standalone verifier](verify_fmm_wave2.py) imports only Python standard-library modules. It reads the signed factors themselves. It shares no code with the constructor, seeds, search, comparison computation or projection checker. A file stores `shape`, `field`, `rank` and `terms`. Each term contains three lists of increasing, zero-based `[coordinate, coefficient]` pairs.

The output order is $i'p+j'$. Rational values are integers or canonical fraction strings.

The full test is $$ \sum_{r=1}^R U_{r,ik}V_{r,hj}W_{r,i'j'} =[i=i'][k=h][j=j']. $$ All $(nmp)^2$ entries are tested. The binary verifier XORs output bit vectors for each ordered input pair. In characteristic zero it clears each factor by the LCM of its entry denominators. Let $d_r$ be the product of the three clearing factors and $D=\operatorname{lcm}_r d_r$.

Use integer vectors $u_r,v_r,w_r$ after clearing. The verifier bounds every absolute residual coefficient by

$$
B = D+\sum_r(D/d_r)\|u_r\|_\infty\|v_r\|_\infty\|w_r\|_\infty.
$$

For each input pair the output residual is an integer polynomial evaluated at $2^{\operatorname{bitlength}(B)}$. That radix strictly exceeds $B$. If a polynomial has a nonzero coefficient, factor out the lowest occupied power. Its residue modulo the radix must be nonzero. This proves that each packed equality checks **every** signed output coefficient, including all required zeros.

There is no probabilistic checksum, floating-point step or sampling. Clearing denominators proves $D$ times the identity over the integers. Dividing by $D$ is valid in Q. It does not convert a rational algorithm to an integer one.

The ordered word is always $A_{ik}B_{hj}$. Equality of its coefficients yields the formula in every associative algebra over the indicated scalars, even with noncommuting entries. Integral formulas use just signed sums and ordered products. Binary formulas require characteristic two. Rational coefficients must act centrally with their denominators invertible.

There is no claim that a dyadic formula runs in characteristic two.

| Test | Outcome |
|---|---|
| [Rank files](results/verification.csv) | 202 files, **2,324,310,351** exact equations |
| Additive controls | 2 files, 45,000 more exact equations |
| Mutations | **24/24 rejected** in each mode |
| [R4 receipt](results/r4.txt) | **3/3**, identical stdout and stderr under `-I -B`, `-I -O -B`, `-I -B -W error` |
| [Offline reconstruction](results/replay.txt) | All expanded files, plans, comparison tables and small-search ledgers match |
| [Bundle manifest](SHA256SUMS) | Run `sha256sum -c SHA256SUMS` from this directory |

The 24 tests form one suite on representative ternary, binary and rational inputs, including an honest rank decrement after deletion, duplicate product, sign reversal on each edge, transposed input and output, wrong field, erroneous denominator, bit toggle, malformed coordinates and invalid JSON numbers. The mutation tests call the arithmetic and schema checker without relying on file digests.

No bare assertions are used.

### Relation to the Lean library

[PR 458 at the inspected commit](https://github.com/Foundation-0/math0/blob/ed3314a19c6377719837436a7b4b6b807905abd8/studies/bilinear-rank-and-coxeter-cutoff/BilinearRankAndCoxeter/Products.lean#L250-L282) defines `Term`, `Valid`, `Ternary` and `Entrywise`. In its notation, use the cleared integer vectors in `Term.u`, `Term.v` and `Term.w` and the product $d_r$ in `Term.d`.

The multiplier $D/d_r$ is integral, exactly as in `entry`. Zero-pad all three vector spaces to the common length $\max(nm,mp,np)$ and set unused outputs to zero. The coordinate law for the rectangular operator then has the form of `Entrywise`. Its expansion is the double sum of the ordered input basis products.

[`contract_entry` and `derive_identity`](https://github.com/Foundation-0/math0/blob/ed3314a19c6377719837436a7b4b6b807905abd8/studies/bilinear-rank-and-coxeter-cutoff/BilinearRankAndCoxeter/Products.lean#L366-L387) explain the step from basis coefficients and `Expands` to an identity on general inputs. PR 458's displayed instantiations concern different tensors. This is a mapping to the theory.

The new files have Python proofs by exhaustive exact evaluation, with no claimed Lean replay. A formal binary version would additionally need the field-two coefficient law.

## Reproduction and staging

Run from the study directory with Python 3.14.8 and a C11 compiler. The numerical verifier needs no compiler or network. The [offline driver](replay.sh) uses a temporary directory. Both replay scripts use one worker, disable GPU use and set a 1 GiB virtual-memory limit. The measured offline reconstruction peak was 139,832 KiB in the recorded run. The AVX-512 path has a scalar fallback.

Compression bytes can vary by Python or zlib release, so use the delivered archive for hash checks.

```sh
sha256sum -c SHA256SUMS
./run_r4.sh
./replay.sh
python3 -I -B -W error verify_bounds.py
```

The [staging manifest](PR_STAGING.md) gives the exact inclusion list, source notices and upstream submission options. No external submission was made. The [data guide](data/README.md) describes optional input re-extraction. The [portal](audit/README.md) and [literature](references/README.md) checks have their own online replay instructions.

## Full scorecard

Each linked right-hand count is N1 for that column only. Arrows start at the previous domain-specific minimum after closure. A dash in a source column means no entry, and a dash in a result column means no claim. P is Perminov's table through 16, shown as T/Z/Q. H is He's Q entry. S is the minimum of Lille, digest master and its three open heads without field attribution.

PR457 is the earlier certified Z/Q pair, including transfer from integers and the one Q control. Repeated source figures collapse to one number. Larger-format Perminov evidence enters through the PR and supplemental data. The [machine-readable table](results/scorecard.csv) separates these sources, includes the stricter numerical hurdle and identifies the stored coefficient class.

| Format | P | H | S | PR457 | F2 | Z | T | Q |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 6x16x19 | - | - | 1152 | - | - | - | - | 1152→[1149](schemes/6x16x19_Q_r1149.json.gz) |
| 6x17x20 | - | - | 1297 | - | 1294→[1284](schemes/6x17x20_T_r1284.json.gz) | 1294→[1284](schemes/6x17x20_T_r1284.json.gz) | 1341→[1284](schemes/6x17x20_T_r1284.json.gz) | 1294→[1281](schemes/6x17x20_Q_r1281.json.gz) |
| 7x13x20 | - | - | 1199 | - | 1209→[1187](schemes/7x13x20_T_r1187.json.gz) | 1209→[1187](schemes/7x13x20_T_r1187.json.gz) | 1210→[1187](schemes/7x13x20_T_r1187.json.gz) | 1188→[1185](schemes/7x13x20_Q_r1185.json.gz) |
| 7x13x23 | - | - | 1356 | - | - | - | - | 1352→[1351](schemes/7x13x23_Q_r1351.json.gz) |
| 7x16x17 | - | - | 1236 | - | - | - | - | 1232→[1230](schemes/7x16x17_Q_r1230.json.gz) |
| 8x11x12 | 685/684/676 | - | 676 | - | - | - | 685→[684](schemes/8x11x12_T_r684.json.gz) | - |
| 8x13x17 | - | - | 1143 | - | - | - | - | 1122→[1121](schemes/8x13x17_Q_r1121.json.gz) |
| 8x15x19 | - | - | 1434 | - | 1431→[1418](schemes/8x15x19_T_r1418.json.gz) | 1434→[1418](schemes/8x15x19_T_r1418.json.gz) | 1446→[1418](schemes/8x15x19_T_r1418.json.gz) | 1422→[1417](schemes/8x15x19_Q_r1417.json.gz) |
| 9x10x23 | - | - | 1301 | - | - | - | - | 1295→[1280](schemes/9x10x23_Q_r1280.json.gz) |
| 9x10x24 | - | - | 1328 | - | - | - | - | 1322→[1306](schemes/9x10x24_Q_r1306.json.gz) |
| 9x11x15 | 956/956/948 | 949 | 949 | - | - | - | - | 948→[936](schemes/9x11x15_Q_r936.json.gz) |
| 9x11x17 | - | - | 1086 | - | - | - | - | 1065→[1059](schemes/9x11x17_Q_r1059.json.gz) |
| 9x11x21 | - | - | 1314 | - | 1333→[1294](schemes/9x11x21_T_r1294.json.gz) | 1333→[1294](schemes/9x11x21_T_r1294.json.gz) | 1349→[1294](schemes/9x11x21_T_r1294.json.gz) | 1301→[1283](schemes/9x11x21_Q_r1283.json.gz) |
| 9x11x22 | - | - | 1374 | - | 1381→[1347](schemes/9x11x22_T_r1347.json.gz) | 1381→[1347](schemes/9x11x22_T_r1347.json.gz) | 1403→[1347](schemes/9x11x22_T_r1347.json.gz) | 1358→[1335](schemes/9x11x22_Q_r1335.json.gz) |
| 9x12x16 | 1074/1065/1035 | - | 1035 | - | - | - | 1074→[1065](schemes/9x12x16_T_r1065.json.gz) | - |
| 9x12x17 | - | - | 1143 | - | - | - | - | 1120→[1119](schemes/9x12x17_Q_r1119.json.gz) |
| 9x13x17 | - | - | 1269 | - | - | - | - | 1236→[1233](schemes/9x13x17_Q_r1233.json.gz) |
| 9x13x21 | - | - | 1547 | - | 1547→[1518](schemes/9x13x21_T_r1518.json.gz) | 1547→[1518](schemes/9x13x21_T_r1518.json.gz) | 1561→[1518](schemes/9x13x21_T_r1518.json.gz) | 1520→[1500](schemes/9x13x21_Q_r1500.json.gz) |
| 9x13x22 | - | - | 1596 | - | - | - | - | 1585→[1561](schemes/9x13x22_Q_r1561.json.gz) |
| 9x14x22 | - | - | 1722 | - | - | - | - | 1696→[1688](schemes/9x14x22_Q_r1688.json.gz) |
| 9x16x22 | - | - | 1889 | - | - | - | - | 1889→[1876](schemes/9x16x22_Q_r1876.json.gz) |
| 9x16x23 | - | - | 2003 | - | - | - | - | 1964→[1955](schemes/9x16x23_Q_r1955.json.gz) |
| 10x11x16 | 1112 | - | 1112 | - | 1112→[1108](schemes/10x11x16_F2_r1108.json.gz) | - | - | - |
| 10x11x20 | - | - | 1390 | - | 1390→[1386](schemes/10x11x20_F2_r1386.json.gz) | - | - | - |
| 10x11x24 | - | - | 1612 | - | - | - | - | 1612→[1601](schemes/10x11x24_Q_r1601.json.gz) |
| 10x12x16 | 1188/1188/1176 | - | 1176 | - | 1188→[1167](schemes/10x12x16_F2_r1167.json.gz) | - | - | - |
| 10x12x17 | - | - | 1282 | - | 1271→[1263](schemes/10x12x17_F2_r1263.json.gz) | - | - | 1271→[1269](schemes/10x12x17_Q_r1269.json.gz) |
| 10x12x18 | - | - | 1330 | - | - | - | - | 1322→[1306](schemes/10x12x18_Q_r1306.json.gz) |
| 10x12x22 | - | - | 1622 | - | - | - | - | 1622→[1613](schemes/10x12x22_Q_r1613.json.gz) |
| 10x13x16 | 1326/1320/1309 | - | 1318 | 1315/1296 | 1315→[1298](schemes/10x13x16_F2_r1298.json.gz) | - | - | 1296→[1294](schemes/10x13x16_Q_r1294.json.gz) |
| 10x13x18 | - | - | 1454 | - | - | - | - | 1454→[1444](schemes/10x13x18_Q_r1444.json.gz) |
| 10x13x20 | - | - | 1636 | - | 1636→[1612](schemes/10x13x20_F2_r1612.json.gz) | 1636→[1631](schemes/10x13x20_T_r1631.json.gz) | 1670→[1631](schemes/10x13x20_T_r1631.json.gz) | 1635→[1631](schemes/10x13x20_T_r1631.json.gz) |
| 10x13x22 | - | - | 1788 | - | - | - | - | 1779→[1773](schemes/10x13x22_Q_r1773.json.gz) |
| 10x14x16 | 1403/1403/1393 | - | 1398 | - | 1403→[1396](schemes/10x14x16_F2_r1396.json.gz) | - | - | - |
| 10x14x17 | - | - | 1505 | - | 1502→[1497](schemes/10x14x17_F2_r1497.json.gz) | - | - | - |
| 10x14x20 | - | - | 1736 | - | 1736→[1724](schemes/10x14x20_F2_r1724.json.gz) | - | - | - |
| 10x15x19 | - | - | 1752 | - | 1752→[1745](schemes/10x15x19_F2_r1745.json.gz) | - | - | - |
| 10x15x20 | - | - | 1819 | - | 1819→[1803](schemes/10x15x20_F2_r1803.json.gz) | - | - | - |
| 10x16x16 | 1563/1563/1560 | - | 1560 | –/1558 | 1560→[1557](schemes/10x16x16_F2_r1557.json.gz) | - | - | - |
| 10x16x23 | - | - | 2242 | - | - | - | - | 2234→[2218](schemes/10x16x23_Q_r2218.json.gz) |
| 10x16x24 | - | - | 2301 | - | - | - | - | 2288→[2280](schemes/10x16x24_Q_r2280.json.gz) |
| 11x11x13 | 1023/1023/1011 | - | 1011 | - | 1023→[1017](schemes/11x11x13_F2_r1017.json.gz) | - | - | - |
| 11x11x14 | 1093/1093/1084 | - | 1084 | - | 1093→[1089](schemes/11x11x14_F2_r1089.json.gz) | - | - | - |
| 11x11x15 | 1169/1169/1157 | - | 1169 | - | 1168→[1152](schemes/11x11x15_F2_r1152.json.gz) | - | - | - |
| 11x11x16 | 1230/1230/1224 | 1224 | 1224 | 1222/1211 | 1222→[1199](schemes/11x11x16_F2_r1199.json.gz) | 1222→[1221](schemes/11x11x16_T_r1221.json.gz) | 1222→[1221](schemes/11x11x16_T_r1221.json.gz) | 1211→[1210](schemes/11x11x16_Q_r1210.json.gz) |
| 11x11x17 | - | - | 1313 | - | 1314→[1294](schemes/11x11x17_F2_r1294.json.gz) | - | - | - |
| 11x11x20 | - | - | 1529 | - | 1558→[1505](schemes/11x11x20_F2_r1505.json.gz) | - | - | - |
| 11x12x13 | 1102/1102/1058 | - | 1058 | 1089 | 1089→[1077](schemes/11x12x13_F2_r1077.json.gz) | - | - | - |
| 11x12x14 | 1165/1165/1138 | - | 1153 | - | 1165→[1149](schemes/11x12x14_F2_r1149.json.gz) | - | - | - |
| 11x12x15 | 1234/1234/1217 | - | 1234 | - | 1234→[1212](schemes/11x12x15_F2_r1212.json.gz) | - | - | - |
| 11x12x16 | 1306/1293/1278 | - | 1278 | - | 1293→[1263](schemes/11x12x16_F2_r1263.json.gz) | - | 1306→[1293](schemes/11x12x16_T_r1293.json.gz) | - |
| 11x12x17 | - | - | 1369 | - | 1400→[1365](schemes/11x12x17_F2_r1365.json.gz) | - | - | 1369→[1359](schemes/11x12x17_Q_r1359.json.gz) |
| 11x12x20 | - | - | 1605 | - | 1600→[1591](schemes/11x12x20_F2_r1591.json.gz) | - | - | - |
| 11x13x13 | 1200/1200/1195 | - | 1195 | 1198/1194 | 1198→[1188](schemes/11x13x13_F2_r1188.json.gz) | - | - | - |
| 11x13x14 | 1292/1292/1268 | - | 1268 | 1286 | 1286→[1270](schemes/11x13x14_F2_r1270.json.gz) | 1286→[1284](schemes/11x13x14_T_r1284.json.gz) | 1286→[1284](schemes/11x13x14_T_r1284.json.gz) | - |
| 11x13x15 | 1362/1362/1340 | - | 1362 | 1351 | 1351→[1345](schemes/11x13x15_F2_r1345.json.gz) | - | - | - |
| 11x13x16 | 1442/1441/1441 | - | 1444 | 1426/1415 | 1426→[1402](schemes/11x13x16_F2_r1402.json.gz) | - | - | 1415→[1413](schemes/11x13x16_Q_r1413.json.gz) |
| 11x13x17 | - | - | 1553 | - | 1552→[1505](schemes/11x13x17_F2_r1505.json.gz) | 1552→[1516](schemes/11x13x17_T_r1516.json.gz) | 1569→[1516](schemes/11x13x17_T_r1516.json.gz) | 1533→[1498](schemes/11x13x17_Q_r1498.json.gz) |
| 11x13x18 | - | - | 1620 | - | 1598→[1567](schemes/11x13x18_T_r1567.json.gz) | 1598→[1567](schemes/11x13x18_T_r1567.json.gz) | 1647→[1567](schemes/11x13x18_T_r1567.json.gz) | 1589→[1550](schemes/11x13x18_Q_r1550.json.gz) |
| 11x13x20 | - | - | 1795 | - | 1801→[1742](schemes/11x13x20_F2_r1742.json.gz) | 1801→[1769](schemes/11x13x20_T_r1769.json.gz) | 1801→[1769](schemes/11x13x20_T_r1769.json.gz) | 1774→[1760](schemes/11x13x20_Q_r1760.json.gz) |
| 11x13x21 | - | - | 1881 | - | 1881→[1837](schemes/11x13x21_F2_r1837.json.gz) | - | - | - |
| 11x13x22 | - | - | 1956 | - | 1997→[1945](schemes/11x13x22_F2_r1945.json.gz) | - | - | 1949→[1942](schemes/11x13x22_Q_r1942.json.gz) |
| 11x14x16 | 1540/1540/1520 | - | 1520 | 1531 | 1531→[1506](schemes/11x14x16_F2_r1506.json.gz) | 1531→[1529](schemes/11x14x16_T_r1529.json.gz) | 1531→[1529](schemes/11x14x16_T_r1529.json.gz) | - |
| 11x14x17 | - | - | 1648 | - | 1658→[1615](schemes/11x14x17_F2_r1615.json.gz) | - | - | 1644→[1625](schemes/11x14x17_Q_r1625.json.gz) |
| 11x14x18 | - | - | 1700 | - | - | - | - | 1691→[1682](schemes/11x14x18_Q_r1682.json.gz) |
| 11x14x20 | - | - | 1896 | - | 1896→[1862](schemes/11x14x20_F2_r1862.json.gz) | - | - | - |
| 11x14x21 | - | - | 2001 | - | 2000→[1969](schemes/11x14x21_F2_r1969.json.gz) | - | - | - |
| 11x15x15 | 1547/1547/1528 | - | 1540 | 1543 | 1543→[1528](schemes/11x15x15_F2_r1528.json.gz) | - | - | - |
| 11x15x16 | 1629/1606/1605 | - | 1605 | - | 1606→[1591](schemes/11x15x16_F2_r1591.json.gz) | - | 1629→[1606](schemes/11x15x16_T_r1606.json.gz) | - |
| 11x15x17 | - | - | 1753 | - | 1753→[1702](schemes/11x15x17_F2_r1702.json.gz) | - | - | - |
| 11x15x19 | - | - | 1941 | - | 1940→[1885](schemes/11x15x19_F2_r1885.json.gz) | - | - | - |
| 11x15x20 | - | - | 1990 | - | 1990→[1947](schemes/11x15x20_F2_r1947.json.gz) | - | - | - |
| 11x15x21 | - | - | 2112 | - | 2112→[2062](schemes/11x15x21_F2_r2062.json.gz) | - | - | - |
| 11x15x22 | - | - | 2223 | - | 2222→[2183](schemes/11x15x22_F2_r2183.json.gz) | - | - | - |
| 11x16x16 | 1740/1740/1714 | - | 1724 | 1721/1698 | 1704→[1697](schemes/11x16x16_F2_r1697.json.gz) | - | - | - |
| 11x16x17 | - | - | 1868 | - | - | - | - | 1811→[1808](schemes/11x16x17_Q_r1808.json.gz) |
| 11x16x18 | - | - | 1890 | - | - | - | - | 1889→[1875](schemes/11x16x18_Q_r1875.json.gz) |
| 11x16x20 | - | - | 2160 | - | - | 2149→[2135](schemes/11x16x20_T_r2135.json.gz) | 2201→[2135](schemes/11x16x20_T_r2135.json.gz) | 2136→[2129](schemes/11x16x20_Q_r2129.json.gz) |
| 11x17x20 | - | - | 2316 | - | 2315→[2240](schemes/11x17x20_F2_r2240.json.gz) | - | - | - |
| 12x13x13 | 1298/1298/1265 | 1270 | 1265 | 1278 | 1278→[1271](schemes/12x13x13_F2_r1271.json.gz) | - | - | - |
| 12x13x14 | 1373/1373/1352 | - | 1370 | - | 1373→[1361](schemes/12x13x14_F2_r1361.json.gz) | - | - | - |
| 12x13x15 | 1448/1443/1415 | - | 1442 | - | 1443→[1434](schemes/12x13x15_F2_r1434.json.gz) | - | 1448→[1443](schemes/12x13x15_T_r1443.json.gz) | - |
| 12x13x16 | 1517/1516/1509 | - | 1509 | 1512/1500 | 1512→[1488](schemes/12x13x16_F2_r1488.json.gz) | - | - | - |
| 12x13x17 | - | - | 1617 | - | 1662→[1602](schemes/12x13x17_F2_r1602.json.gz) | - | - | 1617→[1607](schemes/12x13x17_Q_r1607.json.gz) |
| 12x13x19 | - | - | 1833 | - | 1818→[1775](schemes/12x13x19_F2_r1775.json.gz) | - | - | - |
| 12x13x20 | - | - | 1871 | - | 1871→[1839](schemes/12x13x20_F2_r1839.json.gz) | - | - | - |
| 12x13x21 | - | - | 1958 | - | 1958→[1941](schemes/12x13x21_F2_r1941.json.gz) | - | - | - |
| 12x13x22 | - | - | 2065 | - | 2085→[2061](schemes/12x13x22_F2_r2061.json.gz) | - | - | - |
| 12x14x14 | 1472/1470/1442 | - | 1449 | - | 1470→[1454](schemes/12x14x14_F2_r1454.json.gz) | - | - | - |
| 12x14x15 | 1546/1543/1528 | - | 1538 | - | 1543→[1533](schemes/12x14x15_F2_r1533.json.gz) | - | - | - |
| 12x14x16 | 1641/1641/1616 | - | 1617 | 1628/1615 | 1628→[1587](schemes/12x14x16_F2_r1587.json.gz) | - | - | - |
| 12x14x17 | - | - | 1761 | - | 1796→[1704](schemes/12x14x17_F2_r1704.json.gz) | - | - | - |
| 12x14x19 | - | - | 1964 | - | 1964→[1899](schemes/12x14x19_F2_r1899.json.gz) | - | - | - |
| 12x14x20 | - | - | 2016 | - | 2041→[1969](schemes/12x14x20_F2_r1969.json.gz) | - | - | - |
| 12x14x21 | - | - | 2121 | - | 2126→[2104](schemes/12x14x21_F2_r2104.json.gz) | - | - | - |
| 12x15x16 | 1725 | - | 1725 | –/1724 | 1725→[1713](schemes/12x15x16_F2_r1713.json.gz) | - | - | - |
| 12x16x17 | - | - | 1971 | - | 1978→[1935](schemes/12x16x17_F2_r1935.json.gz) | - | - | 1957→[1941](schemes/12x16x17_Q_r1941.json.gz) |
| 13x13x13 | 1426/1426/1379 | - | 1379 | 1405 | 1405→[1394](schemes/13x13x13_F2_r1394.json.gz) | - | - | - |
| 13x13x14 | 1511/1511/1477 | - | 1477 | 1507 | 1507→[1492](schemes/13x13x14_F2_r1492.json.gz) | - | - | - |
| 13x13x15 | 1591/1591/1568 | - | 1577 | 1584 | 1584→[1566](schemes/13x13x15_F2_r1566.json.gz) | - | - | - |
| 13x13x16 | 1711/1711/1693 | - | 1704 | 1674/1669 | 1674→[1642](schemes/13x13x16_F2_r1642.json.gz) | - | - | 1669→[1667](schemes/13x13x16_Q_r1667.json.gz) |
| 13x13x17 | - | - | 1812 | - | 1810→[1763](schemes/13x13x17_F2_r1763.json.gz) | 1810→[1784](schemes/13x13x17_T_r1784.json.gz) | 1810→[1784](schemes/13x13x17_T_r1784.json.gz) | 1789→[1770](schemes/13x13x17_Q_r1770.json.gz) |
| 13x13x18 | - | - | 1893 | - | 1889→[1848](schemes/13x13x18_F2_r1848.json.gz) | 1889→[1851](schemes/13x13x18_T_r1851.json.gz) | 1934→[1851](schemes/13x13x18_T_r1851.json.gz) | 1856→[1836](schemes/13x13x18_Q_r1836.json.gz) |
| 13x13x20 | - | - | 2109 | - | 2095→[2038](schemes/13x13x20_F2_r2038.json.gz) | 2095→[2070](schemes/13x13x20_T_r2070.json.gz) | 2095→[2070](schemes/13x13x20_T_r2070.json.gz) | 2074→[2070](schemes/13x13x20_T_r2070.json.gz) |
| 13x13x21 | - | - | 2211 | - | 2231→[2156](schemes/13x13x21_F2_r2156.json.gz) | - | - | - |
| 13x14x14 | 1614/1614/1538 | - | 1538 | - | 1614→[1595](schemes/13x14x14_F2_r1595.json.gz) | - | - | - |
| 13x14x15 | 1681/1681/1644 | 1644 | 1643 | - | 1681→[1674](schemes/13x14x15_F2_r1674.json.gz) | - | - | - |
| 13x14x16 | 1806/1806/1796 | - | 1796 | 1797/1791 | 1797→[1749](schemes/13x14x16_F2_r1749.json.gz) | - | - | 1791→[1790](schemes/13x14x16_Q_r1790.json.gz) |
| 13x14x17 | - | - | 1914 | - | 1923→[1880](schemes/13x14x17_F2_r1880.json.gz) | - | - | - |
| 13x14x19 | - | - | 2141 | - | 2143→[2105](schemes/13x14x19_F2_r2105.json.gz) | - | - | - |
| 13x14x20 | - | - | 2236 | - | 2236→[2177](schemes/13x14x20_F2_r2177.json.gz) | 2236→[2214](schemes/13x14x20_T_r2214.json.gz) | 2287→[2214](schemes/13x14x20_T_r2214.json.gz) | 2227→[2214](schemes/13x14x20_T_r2214.json.gz) |
| 13x14x22 | - | - | 2451 | - | 2484→[2439](schemes/13x14x22_F2_r2439.json.gz) | - | - | - |
| 13x15x15 | 1797/1797/1762 | - | 1762 | - | 1797→[1767](schemes/13x15x15_F2_r1767.json.gz) | - | - | - |
| 13x15x16 | 1885 | - | 1885 | - | 1885→[1839](schemes/13x15x16_F2_r1839.json.gz) | - | - | - |
| 13x15x17 | - | - | 2041 | - | 2040→[1977](schemes/13x15x17_F2_r1977.json.gz) | - | - | - |
| 13x15x20 | - | - | 2319 | - | 2319→[2310](schemes/13x15x20_F2_r2310.json.gz) | - | - | - |
| 13x16x16 | 2000 | - | 2022 | –/1999 | 2000→[1987](schemes/13x16x16_F2_r1987.json.gz) | - | - | - |
| 13x16x17 | - | - | 2148 | - | 2148→[2111](schemes/13x16x17_F2_r2111.json.gz) | 2148→[2135](schemes/13x16x17_T_r2135.json.gz) | 2203→[2135](schemes/13x16x17_T_r2135.json.gz) | 2148→[2133](schemes/13x16x17_Q_r2133.json.gz) |
| 13x16x18 | - | - | 2217 | - | 2217→[2202](schemes/13x16x18_F2_r2202.json.gz) | - | - | 2217→[2214](schemes/13x16x18_Q_r2214.json.gz) |
| 13x16x19 | - | - | 2414 | - | 2414→[2365](schemes/13x16x19_F2_r2365.json.gz) | - | - | - |
| 13x16x20 | - | - | 2521 | - | 2513→[2452](schemes/13x16x20_F2_r2452.json.gz) | 2513→[2490](schemes/13x16x20_T_r2490.json.gz) | 2560→[2490](schemes/13x16x20_T_r2490.json.gz) | 2512→[2490](schemes/13x16x20_T_r2490.json.gz) |
| 13x17x20 | - | - | 2654 | - | 2655→[2629](schemes/13x17x20_F2_r2629.json.gz) | 2655→[2634](schemes/13x17x20_T_r2634.json.gz) | 2776→[2634](schemes/13x17x20_T_r2634.json.gz) | 2646→[2634](schemes/13x17x20_T_r2634.json.gz) |
| 13x20x20 | - | - | 3130 | - | 3085→[3068](schemes/13x20x20_F2_r3068.json.gz) | - | - | - |
| 13x20x22 | - | - | 3428 | - | 3425→[3370](schemes/13x20x22_F2_r3370.json.gz) | 3425→[3382](schemes/13x20x22_Z_r3382.json.gz) | 3555→[3383](schemes/13x20x22_T_r3383.json.gz) | 3391→[3382](schemes/13x20x22_Z_r3382.json.gz) |
| 14x14x14 | 1725/1725/1586 | - | 1586 | - | 1715→[1712](schemes/14x14x14_F2_r1712.json.gz) | - | - | - |
| 14x14x15 | 1798/1798/1709 | 1709 | 1709 | - | 1798→[1796](schemes/14x14x15_F2_r1796.json.gz) | - | - | - |
| 14x14x16 | 1939/1939/1866 | - | 1866 | 1931 | 1925→[1876](schemes/14x14x16_F2_r1876.json.gz) | - | - | - |
| 14x14x20 | - | - | 2361 | - | 2385→[2341](schemes/14x14x20_F2_r2341.json.gz) | - | - | - |
| 14x15x16 | 2032/2030/2010 | - | 2016 | 2027 | 2027→[1969](schemes/14x15x16_F2_r1969.json.gz) | - | - | - |
| 14x15x17 | - | - | 2144 | - | 2158→[2117](schemes/14x15x17_F2_r2117.json.gz) | - | - | - |
| 14x15x20 | - | - | 2502 | - | 2502→[2460](schemes/14x15x20_F2_r2460.json.gz) | 2502→[2499](schemes/14x15x20_T_r2499.json.gz) | 2540→[2499](schemes/14x15x20_T_r2499.json.gz) | 2502→[2499](schemes/14x15x20_T_r2499.json.gz) |
| 14x15x22 | - | - | 2765 | - | 2765→[2743](schemes/14x15x22_F2_r2743.json.gz) | - | - | - |
| 14x16x19 | - | - | 2581 | - | 2593→[2523](schemes/14x16x19_F2_r2523.json.gz) | - | - | - |
| 14x16x20 | - | - | 2645 | - | 2640→[2622](schemes/14x16x20_F2_r2622.json.gz) | - | - | - |
| 14x16x21 | - | - | 2793 | - | 2808→[2779](schemes/14x16x21_F2_r2779.json.gz) | - | - | - |
| 14x16x23 | - | - | 3068 | - | 3069→[3047](schemes/14x16x23_F2_r3047.json.gz) | - | - | - |
| 14x17x20 | - | - | 2879 | - | 2832→[2822](schemes/14x17x20_F2_r2822.json.gz) | - | - | - |
| 14x22x22 | - | - | 4004 | - | 4021→[3994](schemes/14x22x22_F2_r3994.json.gz) | 4021→[3998](schemes/14x22x22_Z_r3998.json.gz) | 4053→[4000](schemes/14x22x22_T_r4000.json.gz) | 4004→[3998](schemes/14x22x22_Z_r3998.json.gz) |
| 15x15x15 | 2058/2058/1977 | - | 1977 | - | 2058→[2050](schemes/15x15x15_F2_r2050.json.gz) | - | - | - |
| 15x16x16 | 2274/2265/2173 | 2173 | 2173 | - | - | - | 2274→[2265](schemes/15x16x16_T_r2265.json.gz) | - |
| 15x16x19 | - | - | 2695 | - | 2734→[2642](schemes/15x16x19_F2_r2642.json.gz) | - | - | - |
| 15x16x20 | - | - | 2790 | - | 2774→[2745](schemes/15x16x20_F2_r2745.json.gz) | - | - | - |
| 15x16x21 | - | - | 2946 | - | 2946→[2913](schemes/15x16x21_F2_r2913.json.gz) | - | - | - |
| 15x16x22 | - | - | 3089 | - | 3089→[3061](schemes/15x16x22_F2_r3061.json.gz) | - | - | - |
| 15x16x23 | - | - | 3238 | - | 3203→[3189](schemes/15x16x23_F2_r3189.json.gz) | - | - | - |
| 15x17x20 | - | - | 3011 | - | 3065→[2958](schemes/15x17x20_F2_r2958.json.gz) | - | - | - |
| 15x17x21 | - | - | 3145 | - | 3235→[3127](schemes/15x17x21_F2_r3127.json.gz) | - | - | - |
| 15x20x20 | - | - | 3471 | - | - | 3471→[3453](schemes/15x20x20_T_r3453.json.gz) | 3534→[3453](schemes/15x20x20_T_r3453.json.gz) | 3471→[3453](schemes/15x20x20_T_r3453.json.gz) |
| 15x20x23 | - | - | 4013 | - | - | 4008→[3946](schemes/15x20x23_T_r3946.json.gz) | 4013→[3946](schemes/15x20x23_T_r3946.json.gz) | 3948→[3946](schemes/15x20x23_T_r3946.json.gz) |
| 16x17x24 | - | - | 3750 | - | - | - | - | 3729→[3711](schemes/16x17x24_Q_r3711.json.gz) |
| 16x18x20 | - | - | 3300 | - | 3286→[3285](schemes/16x18x20_F2_r3285.json.gz) | - | - | - |
| 16x18x22 | - | - | 3643 | - | - | - | - | 3626→[3621](schemes/16x18x22_Q_r3621.json.gz) |
| 16x18x23 | - | - | 3803 | - | 3846→[3774](schemes/16x18x23_F2_r3774.json.gz) | 3878→[3780](schemes/16x18x23_T_r3780.json.gz) | 3892→[3780](schemes/16x18x23_T_r3780.json.gz) | 3795→[3750](schemes/16x18x23_Q_r3750.json.gz) |
| 16x18x24 | - | - | 3870 | - | - | - | - | 3870→[3840](schemes/16x18x24_Q_r3840.json.gz) |
