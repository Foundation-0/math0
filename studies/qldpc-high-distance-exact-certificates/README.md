# High-distance CSS qLDPC codes with exact distance certificates

**15 CSS codes** passed exhaustive exact distance verification and the QEC Challenge per-code verifier. Twelve reach distance 9 or higher, nine exceed $kd^2/n=10$, and **six meet both targets**. The highest score in this batch is **24.2** for `[[150,30,11]]` at weight 8. At weight 6 the leading score is **12.5** for `[[144,18,10]]`. The maximum distance is **14** for `[[132,2,14]]` at weight 5. The compact `[[90,2,11]]` also has weight 5.

**Scope.** These are code distances with $d_X = d_Z = d$. All 15 layouts meet the verifier's two-layer locality test with interaction radius 7. No circuit, circuit fault distance, decoder threshold or hardware performance is claimed.

## Frontier at 2026-12-29 20:08:47 UTC

[QEC Challenge, Unitary Foundation](https://github.com/unitaryfoundation/qldpc-challenge/tree/31ccd0826fc99ba045bf4f05dd33433653328d9a), main `31ccd0826fc99ba045bf4f05dd33433653328d9a`, had **12,161 codes**. The snapshot covers **all 36 open PRs**, including drafts and PRs without a code, with 33 added or changed code documents. Each proposed version and each original main entry counts.

**N1** means a strict gain in the challenge's CSS comparison at this snapshot. **N0** covers the known construction families and parent codes. No literature-first or universal optimality claim is made. For each candidate, old k is the maximum reported CSS dimension with $n'\le n$, $d'\ge d$ and $w'\le w$ over **every** layout, using zero for an empty set. Each gain is positive even after dropping the locality requirement. The [challenge rules](https://github.com/unitaryfoundation/qldpc-challenge/blob/31ccd0826fc99ba045bf4f05dd33433653328d9a/TRACKS.md) rank CSS and general stabilizer codes separately. The pooled column shows the k gain if both types are combined. Only seven gains remain positive in that stricter comparison.

## Exact results

Every row has $d_X=d_Z=d$. Each link opens the construction note. The corresponding code JSON gives all check and witness supports. The column q counts incident checks of both kinds combined. X and Z times are measured C CPU seconds for each entire cap ladder, excluding input and initial elimination. CLI times are wall seconds for the official per-code verification.

| Code | Family | w | q | kd²/n | Old k | Δ CSS | Δ pooled | X s | Z s | CLI s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [`[[150,30,11]]`](candidates/150-30-11-b/notes/150-30-11-b.md) | CPM | 8 | 7 | 24.2000 | 24 | +6 | -9 | 0.170436 | 0.182367 | 10.588 |
| [`[[160,32,10]]`](candidates/160-32-10-c/notes/160-32-10-c.md) | CPM | 7 | 6 | 20.0000 | 22 | +10 | +10 | 0.025321 | 0.025414 | 10.691 |
| [`[[128,32,8]]`](candidates/128-32-8/notes/128-32-8.md) | CPM | 7 | 6 | 16.0000 | 30 | +2 | +2 | 0.002292 | 0.001656 | 10.57 |
| [`[[63,13,8]]`](candidates/63-13-8/notes/63-13-8.md) | edit | 8 | 8 | 13.2063 | 12 | +1 | -4 | 0.003461 | 0.003789 | 6.078 |
| [`[[144,18,10]]`](candidates/144-18-10/notes/144-18-10.md) | CPM | 6 | 6 | 12.5000 | 12 | +6 | -2 | 0.008180 | 0.007487 | 10.639 |
| [`[[136,14,11]]`](candidates/136-14-11/notes/136-14-11.md) | edit | 7 | 7 | 12.4559 | 12 | +2 | +2 | 0.044324 | 0.037629 | 10.519 |
| [`[[140,20,9]]`](candidates/140-20-9/notes/140-20-9.md) | CPM | 6 | 6 | 11.5714 | 16 | +4 | +0 | 0.003017 | 0.003246 | 10.521 |
| [`[[79,17,7]]`](candidates/79-17-7/notes/79-17-7.md) | edit | 7 | 7 | 10.5443 | 16 | +1 | +1 | 0.000424 | 0.000505 | 7.77 |
| [`[[118,10,11]]`](candidates/118-10-11/notes/118-10-11.md) | edit | 7 | 7 | 10.2542 | 8 | +2 | +1 | 0.031326 | 0.033086 | 10.508 |
| [`[[113,10,9]]`](candidates/113-10-9/notes/113-10-9.md) | edit | 6 | 6 | 7.1681 | 8 | +2 | -5 | 0.002164 | 0.003016 | 10.706 |
| [`[[122,6,9]]`](candidates/122-6-9/notes/122-6-9.md) | edit | 5 | 5 | 3.9836 | 4 | +2 | +2 | 0.001157 | 0.001468 | 10.503 |
| [`[[132,2,14]]`](candidates/132-2-14/notes/132-2-14.md) | LP | 5 | 5 | 2.9697 | 0 | +2 | +1 | 0.131772 | 0.093081 | 10.542 |
| [`[[120,2,13]]`](candidates/120-2-13/notes/120-2-13.md) | LP | 5 | 5 | 2.8167 | 0 | +2 | +0 | 0.044634 | 0.032240 | 10.566 |
| [`[[90,2,11]]`](candidates/90-2-11/notes/90-2-11.md) | LP | 5 | 5 | 2.6889 | 0 | +2 | +0 | 0.005678 | 0.004500 | 8.726 |
| [`[[78,2,10]]`](candidates/78-2-10/notes/78-2-10.md) | LP | 5 | 5 | 2.5641 | 0 | +2 | +0 | 0.002141 | 0.001539 | 7.224 |

The [comparison table](results/pareto_table.csv) includes the actual challenge cell, best competitors and certified side-by-side placements with the other candidates available. No candidate is held by a placement or another candidate. No four-parameter tuple repeats across either code type. The existing `codes/150-30-11.json` has w = 10 and the two existing `160-32-10` entries have w = 9 and 8. The new weights are 8 and 7 respectively. The 79-qubit point improves the previous batch CSS dimension from 16 to 17 at distance 7 and weight 7.

No official fingerprint matched. The graph signatures for `120-2-13` and `150-30-11-b` also occur on `120-2-12` and `150-30-10-b` respectively. Verified logicals of weights 12 and 10 on those peers exclude equivalence because permutations and local Clifford operations preserve Pauli weight. These comparisons do not classify arbitrary codes under every equivalence relation.

## Constructions and search limits

Parent slugs in this section refer to `codes/<slug>.json` in the [search checkout](https://github.com/unitaryfoundation/qldpc-challenge/tree/dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025/codes). Discovery used the initial inventory and frozen thresholds. Search was selective. Both final certifiers used the expanded matrices without assuming any symmetry.

**Four cyclic lifted products.** Over $\mathbb F_2[C_p]$ let $x$ shift the column of row j to $j+1$ modulo p. Using the pattern of `102-2-12`, take

$$
B=1+x,\qquad A=\begin{pmatrix}1&1&1\\\\1+x^u&0&x^a\\\\0&1+x^v&x^b\end{pmatrix},
\qquad H_X=[A\mid I_3\otimes B^T],\qquad H_Z=[I_3\otimes B\mid A^T].
$$

For n = 78, 90, 120 and 132 the respective $(p,u,v,a,b)$ are $(13,3,5,1,11)$, $(15,4,6,7,4)$, $(20,4,7,2,11)$ and $(22,4,8,2,12)$. The lifted-product scan also tested 2 × 3, 3 × 4 and mixed rectangular factors. The distance-12 sweep of this template screened 9,137 assignments without a gain. A 66-qubit hit repeated a general-stabilizer tuple and was excluded.

**Five pair-partition lifts.** Following the Okada–Kasai family identified by the [150-30-10-b parent note](https://github.com/unitaryfoundation/qldpc-challenge/blob/dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025/notes/150-30-10-b.md), re-solve shifts on the paired columns of existing templates. In order of n = 128, 140, 144, 150, 160 the groups are $C_{16}, C_{10}, C_8, C_{15}, C_2\times C_8$ and the seeds are `136-34-8`, `448-64-14`, `378-44-14`, `150-30-10-b`, `110-22-8`. The [complete block rows](recipes/) give terms `c:a` contributing site $c|G|+\mathrm{encode}(j+a)$ to translated row j. Each group element t in the last lift means $(t\bmod2,\lfloor t/2\rfloor)$. Paired shared columns have equal X minus Z shifts, so every translated intersection is even. An additional distance-12 search tested 1,259 jobs with 859,695 assignments past the cycle filter and found no new point.

**Six edits of existing checks.** Four [contractions](recipes/) start from `115-10-9`, `119-10-11`, `123-6-9`, `140-14-11` and give n = 113, 118, 122, 136 respectively. At step $(S,i,j)$ with $i<j$, XOR column j into i on side S and retain opposite rows agreeing at i,j. For $i=j$, keep opposite rows avoiding j and omit the XOR. Delete j on both sides, renumber and discard zero rows. Keep the first independent rows at the end. Two punctures of `64-18-8` at X site 0 and `80-20-7` at Z site 10 give n = 63 and 79 after adding five Z checks and four X checks respectively. The [63-site recipe](recipes/63-13-8.json) and [79-site recipe](recipes/79-17-7.json) specify the precise row selection and new supports.

**Direct two-block group algebra search.** For supports a,b in G the rows are $X_g=(ag\mid gb)$ and $Z_g=(gb^{-1}\mid a^{-1}g)$. Commutation follows from the commuting left and right actions. The search recorded 412,672 draws from 403 Cayley tables of orders 20–80, eight support-size pairs and 128 draws per pair with seed 570057. The generator includes cyclic products, dihedral, dicyclic and split metacyclic groups including the four Frobenius examples, plus cyclic products with $S_3,A_4,S_4,\mathrm{SL}(2,3)$. Tables may be isomorphic. Of 189,622 positive-dimensional draws, 82,142 reached distance screening and **zero direct draws survived**. This gives no nonexistence bound.

The [Lin–Pryadko parent reconstruction](https://github.com/unitaryfoundation/qldpc-challenge/blob/dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025/notes/64-18-8.md) reports $G=\mathrm{SmallGroup}(32,21)$ and one-based GAP supports $a=\{1,2,3,17\}$, $b=\{1,7,22,31\}$. Reproduction of the 63-qubit derivative starts with that parent's binary JSON. The GAP numbering is attributed to the parent. The derived code no longer has the two-block form.

## Verification

- [Exact proof](PROOF.md) and [formula replay](results/replay.txt) cover all 30 minima. Total C ladder time was 0.907350 CPU seconds across all 30 minima. The independent Python verifier uses a separate syndrome table and descending search. R4 records byte-identical output in three modes (`-I -B`, `-I -O -B`, `-I -B -W error`), zero bare assertions and 240 rejected mutations. Small-case brute-force tests cover [C](results/tiny_c.txt) and [Python](results/tiny_python.txt).
- [Official receipts](results/official/receipts.csv) show **15/15 rc = 0** for each of the CLI verifier, format checker and certificate checker. The raw code files carry witnessed upper bounds. Applying the hash-bound **solver** certificates gives matching lower bounds in both sectors. The certificates are replayable solver records without formal proof logs.
- [R4 outputs](results/r4/) contain the byte-identical JSONL transcripts from all three flag modes plus the standalone run.

## Reproduce

Run from this directory with Python 3 and a C11 compiler:

```bash
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B verify_css_qldpc_exact.py --mutations
python3 -I -B -O verify_css_qldpc_exact.py --mutations
python3 -I -B -W error verify_css_qldpc_exact.py --mutations
```

All three modes must produce byte-identical output and exit 0. The verifier uses only the Python standard library. It checks both upper-bound witnesses and proves lower bounds by exhaustive search, rejecting 16 adversarial mutations per code.
