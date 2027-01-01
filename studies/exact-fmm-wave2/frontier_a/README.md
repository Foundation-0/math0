# Small formats and exact addition counts

**The rank search found no strict record in this subset.** The separate basis search lowered direct addition counts in nine of twelve ternary inputs. These comparisons are N0, relative to identified algorithms. They carry no claim of priority, optimality or elapsed-time speedup.

## A fixed-rank example

The [input](before.json.gz) and [output](after.json.gz) both compute ⟨5,5,6⟩ with 110 ordered products and coefficients in {−1,0,1}. They contain ordinary row-major output weights. The direct count charges one addition or subtraction per extra operand of each input form and each output sum. A leading sign is free. All output sums are nonempty, so the count is the support across all three factors minus twice the rank minus 30.

| Quantity | Input | After 16 elementary shears |
|---|---:|---:|
| Nonzeros of U | 486 | 365 |
| Nonzeros of V | 478 | 450 |
| Nonzeros of W | 478 | 409 |
| All nonzeros | 1,442 | 1,224 |
| Direct additions | 1,192 | 974 |
| Products | 110 | 110 |

The [source program](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/schemes/results/addition_reduced_ZT/5x5x6_m110_cr404_cn1192_ZT_reduced.json) already uses shared subexpressions to reach 404 additions. We expanded these before transforming the factors. The [published table](../audit/additions.csv) lists a **different** 110-product program with 1,169 direct and 378 shared additions. The [scheme index](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/schemes/status.json) has twelve entries with rank 110 under `5x5x6 → schemes → ZT`. Their minimum `complexity` is 1,086. The improvement to 974 concerns direct evaluations only. We obtained no improvement on the 378 shared additions.

In trace convention write the factors as $X_0=U, X_1=V, X_2=W^T$. Each step replaces an outgoing matrix by $(I+dE_{ij})X_f$ and an incoming one by $X_{f-1}(I-dE_{ij})$ with $i\ne j$ and $d=\pm1$. If applied to every term, these contragredient changes preserve the matrix product tensor. Every accepted step keeps all entries ternary. The [saved bases](bases.json) replay each output as $B_f X_f B_{f+1}^{-1}$ with cyclic subscripts. The constructor checks the integer inverses and all output tensors. The [gauge ledger](gauges.csv) counts valid proposals before the cost acceptance test, including rejected proposals. Each 500,000-proposal run restarts at its best basis every 4,096 proposals. For a cost increase $h>0$ and integer temperature $T$, accept with probability $2^{-\lceil h/T\rceil}$ if $h<12T$, and reject larger increases. Equal or lower costs are always accepted.

## Rank search

[Perminov's packed factors](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/src/schemes/scheme_bit_packed.py) and the [Kauers–Moosbauer flip graph](https://arxiv.org/abs/2212.01175) motivate [the C11 engine](flip.c). It stores two disjoint sign planes per factor, or just the support over the binary field. With AVX-512F, eight 64-bit support masks are compared at once, followed by sign comparisons for ternary coefficients. A list of equal factors up to sign supports selection and incremental repair after each flip. The scalar path performs the same comparisons. The compiled walks cover at most 64 entries per factor and 126 starting products.

In a cyclic order let $x_j=c x_i$ with $c=\pm1$. Send $y_i$ to $y_i+d y_j$ and $z_j$ to $z_j-cd z_i$. The two cross terms cancel. Two proportional factors allow direct merging into the third. The split move replaces $x_i y_i z_i+x_j y_j z_j$ by

$$
x_i(y_i+d y_j)z_i+(x_j-cd x_i)y_jz_j+cd\,x_i y_j(z_j-c z_i).
$$

Here juxtaposition denotes an ordered tensor product and $c,d$ are independent signs in the split move. Modulo two the signs coincide. The search allows two temporary extra products and restarts after 1,024 proposals. A restart attempts a global shear, which preserves equality patterns but can affect the ternarity constraints of later moves. The random walk gives no evidence of shortest paths.

The [walk ledger](walks.csv) records 26 runs of four million proposals each, including 78,199,224 accepted flips, 3,384,408 splits, 3,320,336 merge events and 101,352 accepted restart shears. Merges can undo splits. Restarts discard incomplete excursions. Every rank drop updates the stored result. At equal rank, support is a secondary heuristic checked periodically. The ledger hashes the uncompressed sparse output regenerated for each run. The constructor contracts these outputs before recording them.

## Binary projections

[He’s oblique projection and pivot principle](https://github.com/heht24-cyber/fmm-oblique-records/tree/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd) also works directly over the binary field. Take $\alpha^T\beta=1$, $\beta_k=1$, and let $D$ delete coordinate $k$. Put

$$
L=D(I+\beta e_k^T),\qquad R=(I+\beta\alpha^T)D^T.
$$

Then $LR=I$ in the smaller space. The incident trace factors become $L X_f$ and $X_{f-1}R$. Direct cancellation depends on the column or row space lying on one of these two binary lines. The [projection sweep](project.py) tries every coordinate deletion plus the sixteen highest direct scores among pairs of observed rank-one directions and coordinate vectors. Ties favor larger mask pairs. The subsequent reductions use Gaussian elimination on the ordered pair tensors. For each dependent row we XOR its complementary factor into those in the dependency and delete all zero terms. Repeatedly choose the best of the three cyclic flattenings, using the original row order. This does not exhaust pivot choices.

Across 55 inputs, [2,958 trials](projections.csv) covered 165 choices of input and axis. Oblique deletion beat coordinate deletion after the same reductions in 57 cases. For example, starting with the 60-product binary ⟨4,4,5⟩ formula, the best coordinate cut of the last axis gave 50. Masks $\alpha=7,\beta=18$ gave 48 before flattening and 47 afterwards, matching the known binary ⟨4,4,4⟩ bound. Bit zero denotes the first coordinate. Each selected candidate was checked by exact parity on the full tensor. No comparison improved on the earlier [binary baseline](../data/previous.csv).

## Replay and sources

From this directory, use Python 3 with the standard library and GCC or Clang. The runs use one CPU worker. These commands compare against the checked-in results offline.

```sh
python3 -I -B -W error search.py
python3 -I -B -W error search.py --scalar
python3 -I -B -W error project.py
```

For the addition-only replay, pass `--gauge-only` to `search.py`. Optional source checks follow.

```sh
python3 -I -B -W error prep_seeds.py /tmp/fmm-source-cache
python3 -I -B -W error project.py --pr457 /path/to/8x11x11_r645.json.gz
```

* The first optional command downloads the [pinned inputs](sources.json) and reconstructs [the packed seeds](seeds.json.gz). Twelve expanded ternary programs come from [Andrew Perminov](https://github.com/dronperminov/FastMatrixMultiplication/tree/28f5876c6f31eef50c03b5f72991104df2bd1dbb/schemes/results/addition_reduced_ZT), with the [MIT notice](PERMINOV_LICENSE). The extraction uses their addition programs, including the intermediate linear forms.
* The 47-product binary array is from [DeepMind AlphaTensor](https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms), by Fawzi et al., converted to packed trace masks under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The 60-product binary formula is from [Kauers and Moosbauer](https://github.com/jakobmoosbauer/flips/blob/e31a0a0f0d2577cee5da047ca7dcae0c61992e40/solutions/445-60-mod2.exp), also converted to packed trace masks. Retain the upstream [GPLv3 notice](FLIPS_LICENSE) and source link for that formula.
* The projection sweep uses the [common block data](../data/inputs.json) and a [binary reduction](pr457_f2.json.gz) of the [PR 457 ⟨8,11,11⟩ control](https://github.com/Foundation-0/math0/blob/02cb7ac1c05a2155a3b74ffbfda53dfc63aa7923/studies/exact-fmm-records-q/schemes/8x11x11_r645.json.gz). The second optional command authenticates that signed input against [the PR 457 receipt](../data/pr457_baseline.csv) and compares every packed coefficient. The control earns no new rank credit.
