# Weighing matrices from paired circulants, group development and zero padding

Comparison date 2026-12-29 UTC

**The archive contains 158 verified weighing matrices.** Of these, 66 occupy gaps in Perreault's Table 3. Eleven retain the label **N1** after comparison with later inventories, prior constructions and deductions from published families. Four are at order 180 and seven at order 184. Combining the certificates with the cited results gives every weight at orders **180, 184, 216, 232 and 248**. At order 184 this conclusion uses four previously supplied external witnesses. No new unrestricted Butson or binary Legendre existence result is claimed.

The [generator index](results/summary.csv) records the parameter, status, file and SHA-256 of every certificate. N1 means that a parameter was missing from the identified public comparisons and survived the exclusions below. Worldwide priority remains unverified. The count falls short of the proposed target of 15.

## Eleven surviving gaps

The links give the compact generators. The last column gives the row sums in generator order. Their squared norm is the weight.

| Order | Weight | Row sums |
|---:|---:|---|
| 180 | [167](results/W180_167.json) | 7, 3, 3, 10 |
| 180 | [173](results/W180_173.json) | 12, 2, 5, 0 |
| 180 | [175](results/W180_175.json) | 7, 3, 6, 9 |
| 180 | [177](results/W180_177.json) | 4, 4, 8, 9 |
| 184 | [155](results/W184_155.json) | −2, −1, −6, −1, −8, −3, −2, −6 |
| 184 | [157](results/W184_157.json) | 3, 0, −1, 0, −3, −11, 1, −4 |
| 184 | [165](results/W184_165.json) | 0, 5, −6, 5, −3, 5, 3, −6 |
| 184 | [171](results/W184_171.json) | 1, −1, −3, −1, 5, 9, 7, 2 |
| 184 | [173](results/W184_173.json) | 1, −3, 1, −3, −7, 2, −10, 0 |
| 184 | [175](results/W184_175.json) | 0, 2, −4, 2, −3, −9, −5, −6 |
| 184 | [179](results/W184_179.json) | 0, 6, −6, 6, −3, −7, 3, 2 |

## Comparison by order

[Table 3](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/) and its [source revision](https://github.com/mik-tf/weighing-matrices-160/tree/bf611c29a57fb34a79fbf40717e1a2ff5754daf3) give 1,830 cells including weight zero at orders 164 through 200. The offline reconstruction gives 1,243 classical cases, 307 additional Goethals-Seidel cases and 280 gaps. The [complete weight lists](frontier/comparison.csv) and [sources, revisions and deductions](frontier/SOURCES.md) distinguish the original comparison from subsequent removals. In the CSV, remaining_weights lists candidates before applying the new search results. The last column below counts candidates left after all the constructions considered here. The [46 remaining candidates](frontier/residual.csv) may include unlocated constructions.

| Order | Classical | Additional in Table 3 | Initial gaps | Archived matrices | N1 | Remaining |
|---:|---:|---:|---:|---:|---:|---:|
| 104 through 160 in steps of 4 | all covered | | 0 | 0 | 0 | 0 |
| 164 | 87 | 68 | 10 | 3 | 0 | 6 |
| 168 | 138 | 31 | 0 | 0 | 0 | 0 |
| 172 | 89 | 82 | 2 | 1 | 0 | 1 |
| 176 | 141 | 36 | 0 | 0 | 0 | 0 |
| 180 | 97 | 8 | 76 | 9 | 4 | 0 |
| 184 | 140 | 6 | 39 | 7 | 7 | 0 |
| 188 | 97 | 0 | 92 | 46 | 0 | 39 |
| 192 | 193 | 0 | 0 | 0 | 0 | 0 |
| 196 | 104 | 76 | 17 | 0 | 0 | 0 |
| 200 | 157 | 0 | 44 | 0 | 0 | 0 |
| 216 | 164 by deduction | | 53 | 18 | 0 | 0 |
| 232 | 176 by deduction | | 57 | 34 | 0 | 0 |
| 248 | 188 by deduction | | 61 | 40 | 0 | 0 |

* **180.** [Lyle's inventory](https://github.com/waydelyle/weighing-matrices-order-180/blob/499e173c62e99017129baccd0a43702bf91bc7e0/README.md#summary-of-order-180-classification) lists six open weights and holds three for possible doubling. All nine have direct generators here. Padding supplies 168 and 176 among the six, as well as 148 and 164 among the three. Weight 160 already follows from [Table 6](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=18). We count four N1 cases.
* **184.** The 39 split into the prior weights 95, 127, 143, 159, the tensor product at 111, 27 skew doublings and the seven above. The four prior witnesses were excluded from generation and replay. For skew S of weight k the matrix I + H₂ ⊗ S has weight 2k+1 with the symmetric order-two Hadamard matrix H₂. The cross terms cancel and S has zero diagonal. [Lemma 20](https://documents.uow.edu.au/~jennie/WEBPDF/1997_05.pdf#page=8) supplies the 27 cases. The search also reached 169, 177 and 181, which this deduction removes. A [separate snapshot](https://mind37.com/computational-worlds/results/weighing.json) reports a gap count at 184 without a weight list. Individual overlap with that count is uncertain.
* **196 and 200.** Later inventories at [196](https://github.com/nakanoh/weighing-matrix-196/tree/2dc21fa5594733cb9567514b307171510196a387) and [200](https://github.com/nakanoh/weighing-matrix-200/tree/e67fecd16c13613e62ac5ff55c922ad751d3c6ba) cover all their weights. We omitted searches on closed rows.
* **Beyond 200.** Direct sums and doubling at half order supply the lower half and every even weight. Skew Hadamard matrices give weight n−1. The remaining odd weights define the three derived baselines. Further products and skew doublings leave 92 archived parameters. Five also follow by padding. The other 87 are **unrated** because no complete public comparison by weight was located for these orders.

In total, the weighing archive contains 11 N1, 59 **derived**, 87 unrated and one **N0** known parameter. Full coverage refers to the union with the cited results. The independent replay checks the certificates here and the recorded comparison, without rechecking every external existence theorem.

## Why the eight-block construction works

For the [Kharaghani array in Lemma 2](https://www3.stat.sinica.edu.tw/ss_newpaper/SS-2024-0379_na.pdf#page=18), commutation and complementary periodic autocorrelation alone are insufficient. With the displayed ordering in that lemma define

$$
D=\sum_{r=1}^4\left(A_{2r-1}A_{2r}^{T}-A_{2r}A_{2r-1}^{T}\right).
$$

Each diagonal block of the Gram matrix is the sum of the eight individual Grams. The four off-diagonal blocks at (1,2), (3,4), (5,6), (7,8) equal −D. Their transposes and zeros fill the remaining off-diagonal positions. **Aggregate amicability**, D = 0, is necessary and sufficient for these blocks to vanish.

For a counterexample take the order-three identity, the cyclic permutation P with P(0,1) = 1, and six zero blocks. They commute, satisfy the reversal identities and give the correlation vector (2,0,0). The first off-diagonal block is P − Pᵀ, with a 1 at (0,1). Both the formalization and the independent replay check this failure.

Our eight words are ordered as (U,S,V,S,C,D₀,E,F). The words S,C,D₀,E,F and U+V are even under index negation. The first two terms of D then cancel and the other two vanish. We set U(1) = V(−1) = 0 and U(−1) = V(1) = ±1. Thus U and V are individually nonsymmetric. This gives the four dense weights **171, 173, 175 and 179** beyond the stated symmetric obstruction at order 184.

The [search](weighing/NOTES.md) combines linear sign constraints modulo four, incremental annealing, exact sums of squares and a meet-in-the-middle join of pair correlations. A numerical Fourier bound prunes partial choices. All acceptance tests use integer arithmetic. The exact correlation identity implies the constant aggregate Fourier power at every frequency. Search misses carry no exclusion force.

## Four-block constructions and exclusions

At 180 the [group search](group/NOTES.md) develops four functions on C₃ × C₃ × C₅. Position x+3y+9z denotes (x,y,z). The four-block generators use reversal g ↦ −g. The eight-block generators use i ↦ m−1−i. Both permutations satisfy the reversal identities. Projecting the nine fibers of length five gives integer equations for the trivial character and the two conjugate real transforms. At 177 a congruence modulo four forbids reflection symmetry in every fiber. The exceptional fiber (0,1,1,−1,−1) permits a solution. The [other three direct generators](supplemental/NOTES.md) also give a restricted two-row exclusion at order 90, weight 82.

The separate [cyclic search](weighing/four.csv) sampled 110 parameter cells without a hit. The [padding argument](padding/NOTES.md) gives 50 explicit cyclic arrays at 164, 172 and 188. It embeds four aperiodically complementary words in longer cycles. A T-sequence of length t yields weight 3t or 4t, while binary base sequences of lengths r+1, r+1, r, r give weight 4r+2. The [published inputs](padding/upper/NOTES.md) include the [recent lengths 41 through 43](https://arxiv.org/pdf/2506.20296#page=6). The remaining block orders 41, 43 and 47 are prime. The noncyclic order 45 is odd. None admits a dihedral group of even order or a quaternion group of order eight as its block group.

For m = 41, 43, 47, a cyclic four-block solution at weight 4m−5 cannot have a common nonidentity multiplier, even with independent translations and signs. At 4m−4 the common multiplier order has no odd prime divisor. The [proof and finite checks](weighing/NOTES.md#obstruction-for-common-signed-multipliers) concern that symmetry class only.

## Butson and Legendre results

The [Butson comparison](butson/table.csv) covers orders 1 through 64 and phase orders 3, 4, 5, 6, 7, 8, 9, 10 and 12. It uses the [monomial table updated 2026-11-23](https://wiki.aalto.fi/spaces/Butson/pages/120482304/Matrices%2Bup%2Bto%2Bmonomial%2Bequivalence), the [cocyclic classification](https://arxiv.org/pdf/1502.02717v1#page=9) and [subsequent sources](butson/NOTES.md). There are 227 reported or implied existences, 251 prime-power exclusions, 54 further determinant exclusions, three classified zeros, 13 explicit questions, 27 uncertain cells and one disputed zero at (45,5).

If p is prime to q and some power of p is −1 modulo q, conjugation reduces to a Frobenius power modulo p. The reduced cyclotomic ring has no nonzero nilpotents. Hence a norm divisible by p has even p-adic valuation. Applying this to the determinant norm gives, for example, exclusions at (51,9), (55,6) and (55,12). The [symmetry proofs](butson/NOTES.md) also exclude six cocyclic cases and restrict the projective monomial automorphism groups at (15,12) and (17,12) to orders of the form 2ᵃ3ᵇ. These symmetry conclusions leave unrestricted existence undecided. The three tenth-root controls at [34](results/BH34_10.json), [38](results/BH38_10.json) and [50](results/BH50_10.json) are N0.

The binary pairs at [147](https://arxiv.org/pdf/2101.03116#page=18) and [195](https://doi.org/10.5281/zenodo.24803808) are published. The [147 generator](results/LP147.json) and [195 generator](results/LP195.json) produce Hadamard orders 296 and 392. The nine residual lengths are 115, 145, 159, 161, 169, 175, 177, 185 and 187. For compression from length ℓ to d with multiplicity b = ℓ/d the aggregate correlation target is (2ℓ+2)δ₀ − 2b at each shift. The off-origin value scales with b.

Sixteen lift searches evaluated 232,501,244 proposals without a solution. The [proofs](legendre/NOTES.md) exclude a multiplier of order 11 on **either row** at 115 and of order 7 on either row at 145, allowing translations. They also exclude six constant-correlation quotient classes, six symmetric classes and an order-five action on the length-25 quotient at 175. None excludes an unrestricted pair.

## Proof and verification record

[KharaghaniWeighing.lean](lean/KharaghaniWeighing.lean) compiled cleanly with Lean 4.37.1 and warnings treated as errors. It imports only Init. The module introduces no axioms or placeholders and uses no native evaluation tactic. Inspection of seven principal declarations reported only the standard dependencies propext, Classical.choice and Quot.sound. The formal proofs cover the identities. Certificate instantiation is checked independently in integer arithmetic.

| Declarations in namespace Weighing | Result |
|---|---|
| [legendre_hadamard](lean/KharaghaniWeighing.lean#L220) | Binary alphabet and full bordered row products |
| [circulant_gram](lean/KharaghaniWeighing.lean#L447), [compatible_circulants](lean/KharaghaniWeighing.lean#L507) | Periodic correlation, reversal, ordinary and transpose commutation |
| [goethals_seidel](lean/KharaghaniWeighing.lean#L590), [goethals_seidel_paf](lean/KharaghaniWeighing.lean#L704) | Four-block identity and ternary consequence |
| [kharaghani_gram](lean/KharaghaniWeighing.lean#L653), [kharaghani_iff](lean/KharaghaniWeighing.lean#L662) | Full residual and exact amicability criterion |
| [kharaghani_paf](lean/KharaghaniWeighing.lean#L720), [paired_sum_amicable](lean/KharaghaniWeighing.lean#L738) | Eight-block consequence and the paired family |
| [Counterexample.off_diagonal](lean/KharaghaniWeighing.lean#L783), [Counterexample.fails](lean/KharaghaniWeighing.lean#L787) | Failure of the unrestricted claim |

The [standalone verifier](verify_wave2_weighing_exact.py) imports no discovery code. It expands 163 records, checks every ordered row product, and computes 7,635,952 real Gram entries and 5,100 Hermitian entries. The latter use exact polynomial division by Φ₁₀. For single-entry mutations the verifier computes a changed norm or an affected off-diagonal product using its exact increment. It expands damaged blocks and autocorrelation-preserving rotations for separate full Gram tests.

[All three modes](R4.txt) returned byte-identical receipts with SHA-256 `1204c00e69b9315356ed2cb0437c913575d5d6feea4a81c8173c51e90d220ab1`. Each rejected **22,753,076 of 22,753,076** mutations and negative controls. This includes all 6,212,280 sign flips, 8,818,344 support changes, 7,635,952 invalid real entries, 34,074 wrong weights, 158 noncommuting block changes, 99 rotations and 45,900 nontrivial phase changes. The receipt itemizes the other checks. The runner checks the source syntax for bare assertions.

Run the offline checks from the archive root with the indicated proof toolchain. The [runner](run_r4_all.py) invokes the three isolated interpreter modes itself. The longer discovery searches run separately. A second run reproduced the weighing search logs, all seven [Butson enumerations](butson/NOTES.md#search-scope-and-replay) and both [Legendre search logs](legendre/NOTES.md#search-and-replay) byte for byte.

```sh
sha256sum -c SHA256SUMS
python3 -I -B run_r4_all.py
lean -DwarningAsError=true lean/KharaghaniWeighing.lean
```
