# The minimum overlap constant: exact certificates, and a limit for single convex relaxations on a box of three moments

## 1. Setting and results

A function f: [−1,1] → [0,1] is *admissible* if it is measurable and ∫f = 1. Put g = 1 − f on [−1,1] and f = g = 0 outside. Then

  M_f(x) = ∫ f(t) g(x+t) dt,  μ = inf_f sup_x M_f(x).

Erdős asked for this constant in its discrete form [1]. For A ⊂ {1,…,2n} with |A| = n let M_k(A) be the number of pairs a ∈ A, b ∉ A with b − a = k, and let M(n) = min_A max_k M_k(A). By a theorem of Swinnerton-Dyer, published in [3], M(n)/n → μ.

We write E = ∫ x f, a_m = ∫ f(x) cos(πmx/2) dx, b_m = ∫ f(x) sin(πmx/2) dx. The three *low moments* are E, a₂ and b₂.

| Statement | Tag |
|---|---|
| **Theorem 1.** μ > 0.3806 | N0: weaker than public bounds; independent proof |
| **Theorem 2.** If ∫ f cos πx = 0 then max M_f > 0.41. This covers every f with f(x) + f(−x) = 1 | N1_prov |
| **Theorem 3.** If max M_f ≤ 0.38089 then, up to two symmetries, (E, a₂, b₂) ∈ [0, 0.006] × [0.375, 0.403] × [−0.0075, 0.015] | N0 in kind, the box is ours |
| **Theorem 4.** μ < 0.380882362, by an explicit step function that is not even | N0: weaker than public bounds; independent witness |
| **Theorem 5.** Exact values V_n of the finite problem for random sets, n = 2,…,8. A convex set of pairs (f, M) that contains (f, M_f) for every admissible f contains a pair with sup M ≤ V₈/8 = 2333/7488 < 0.3116 | N1_prov |
| **Theorem 6.** For the objective max_k 𝔼M_k: at n = 5, triple conditions give a strictly stronger lower bound than pair conditions with a semidefinite covariance; at n = 6, the convex hull gives a strictly stronger one than triple conditions. This compares optimal values and not feasible sets | N1_prov for the values; the cuts are N0 |
| **Theorem 7.** Let B be a certain box of half-width 10⁻⁶ in the low moments. A convex set of pairs (f, M) that contains (f, M_f) for every admissible f with low moments in B contains a pair with sup M < 0.38072. So no single convex relaxation that is valid throughout B proves 0.38072 | N1_prov; a related ceiling is known, see Section 7 |

N0 means known, or no more than an independent version of something known. N1_prov means a provisionally identified result: we did not find it in a short, non-systematic search. We give no result a higher tag (N2_prov), and we claim no priority. Nothing here has been refereed.

**Position.** Theorems 1 and 4 are not records. The public table of bounds [6], read on 31 December 2026, lists 0.38076031 < μ and μ ≤ 0.380854836204745776345931, so μ < 0.380854837. Many of its entries, these two included, are marked there as awaiting independent replay. An earlier public lower bound is 0.380627425, due to J. Wetch and recorded in [8]. White's published bound is 0.379005 [5]. We quote these numbers for comparison only. No proof below depends on them.

**Rounding.** A decimal that we quote as an upper bound is rounded up: it is the least decimal with its number of digits above the exact value. Lower bounds are rounded down. A bound that a source prints as a decimal can also be quoted as printed. An expansion written "= 0.123…" gives the first digits of a fraction, by long division.

**Clean-room statement.** The programs, certificates and step functions of this study were made from the definitions above and from the published papers listed at the end. No code, witness or certificate from another project was copied or read. The public pages [6] and [8] were read for numbers and credits only. The step functions come from our own searches with random starting points.

**Computer part.** Theorems 1 to 7 have proofs that end in finite calculations. `verify_erdos36.py` does these with integers and fractions, 106 checks in total. Section 8 says what is checked and what is not.

## 2. Two elementary lemmas

**Lemma 1 (normalisation).** Let F: [0,1] → [0,1] have ∫F = 1/2, and put f(x) = F((x+1)/2). Then f is admissible and M_f(2t) = 2 ∫ F(s)(1−F)(s+t) ds, where the factor 1−F is cut off to 0 outside [0,1]. Without this cut-off, sup_t ∫ F(s)(1 − F(s+t)) ds = 1/2 for every F.

*Proof.* The first part is a substitution. Without the cut-off the integral is 1/2 − ∫F(s)F(s+t) ds. This is at most 1/2, with equality at t = 1. ∎

So a statement of the problem that extends 1 − f by the value 1 is trivial. The value on [0,1] with integral 1/2 is μ/2, and it becomes μ after division by the mass.

**Lemma 2 (knots).** Let f be a step function with break points c₀ < … < c_N. Then M_f is continuous, and affine between consecutive elements of {c_i − c_j}. So sup M_f = max_{i,j} M_f(c_i − c_j). For N equal steps with heights α_i/D this is the maximum over integers k of (2/(N D²)) Σ_i α_i (D − α_{i+k}).

*Proof.* M_f is a linear combination of the functions x ↦ |I ∩ (J − x)| for steps I, J. Each of these is continuous and piecewise affine, and it changes slope only at differences of end points. ∎

For A ⊂ {1,…,2n} and the step function f_A with values 0 and 1, M_{f_A}(k/n) = M_k(A)/n. Hence M(n)/n ≥ μ for every n. (M(1),…,M(6) = 1, 1, 2, 2, 3, 3.)

**Symmetries.** Reversal f(x) → f(−x) and complement f → 1 − f are both admissible, and both change M_f(x) into M_f(−x). Reversal sends (E, a₂, b₂) to (−E, a₂, −b₂). Complement changes all three signs, because cos πx, sin πx and x have integral 0 on [−1,1]. So we may assume E ≥ 0 and a₂ ≥ 0. Neither symmetry forces a minimiser to be even. This is open, see Section 9.

## 3. Lower bounds

**Lemma 3 (identities; White [5]).** Let s_m = ∫_{−1}^{1} cos(πmx/2) dx = (4/(πm)) sin(πm/2). Then

  ∫M_f = 1, ∫xM_f = −2E, ∫x²M_f = 2/3 + 2E²,
  ∫M_f cos(πmx/2) = s_m a_m − a_m² − b_m², ∫M_f sin(πmx/2) = −s_m b_m.

*Proof.* Substitute u = x + t. Then ∫M_f(x)φ(x)dx = ∬ f(t) g(u) φ(u−t) dt du. Expand φ(u−t) by the binomial or the addition formula, and use ∫g = 1, ∫xg = −E, ∫x²f + ∫x²g = 2/3, ∫g cos = s_m − a_m, ∫g sin = −b_m. ∎

**Lemma 4 (certificate).** Let S be a finite set of even m. Let

  ψ(x) = u₀ + u₁x + u₂x² + Σ_m (p_m cos(πmx/2) + q_m sin(πmx/2)), with p_m ≤ 0 for m ∉ S.

Fix real numbers λ, centres c = (c_E; c_m, c'_m for m ∈ S), a vector γ of the same shape, and numbers z_m, z'_m for m ∉ S. Let y = (E; a_m, b_m for m ∈ S). Let w have the entry −2u₂ at E and p_m at both entries of m ∈ S. For m ∉ S write c_m, c'_m for z_m, z'_m and put γ = 0 there. Define

  Φ(x) = (−2u₁ + 4u₂c_E + γ_E)x + Σ_m [(s_m p_m − 2p_m c_m + γ_m) cos(πmx/2) + (−s_m q_m − 2p_m c'_m + γ'_m) sin(πmx/2)],
  K = u₀ + 2u₂/3 − 2u₂c_E² + Σ_m p_m(c_m² + c'_m²) − γ·c,
  V(ω) = K + λ − ∫_{−1}^{1}(λ − Φ)₊ − ω ∫_{−2}^{2} ψ₊.

Then every admissible f satisfies

  (max M_f − ω) ∫ψ₊ ≥ V(ω) − Σ_i γ_i(y_i − c_i) − Σ_i w_i(y_i − c_i)².  (1)

*Proof.* Since M_f ≥ 0, max M_f · ∫ψ₊ ≥ ∫M_f ψ. By Lemma 3,

  ∫M_fψ = u₀ − 2u₁E + u₂(2/3 + 2E²) + Σ_m [p_m(s_m a_m − a_m² − b_m²) − q_m s_m b_m].

For the coordinates in y insert the identity t² = c² + 2c(t−c) + (t−c)². For m ∉ S we have −p_m ≥ 0, so −p_m a_m² ≥ −p_m(2z_m a_m − z_m²), and the same for b_m. Add γ·(y−c). This gives

  ∫M_fψ + γ·(y−c) + Σ w_i(y_i−c_i)² ≥ K + ∫fΦ.

Finally 0 ≤ f ≤ 1 and ∫f = 1 give ∫fΦ = λ − ∫f(λ−Φ) ≥ λ − ∫(λ−Φ)₊. ∎

If the right side of (1) is positive on a box of values y, then max M_f > ω for all f with y in this box. The right side is a separable quadratic, so its minimum on a box is found exactly, coordinate by coordinate. If finitely many closed boxes cover all possible y, the smallest margin divided by the largest ∫ψ₊ gives a positive distance, and μ > ω strictly. In Theorem 1 the smallest margin is above 2.42·10⁻⁷, and every ∫ψ₊ is below 1.000001.

**Range of y.** By symmetry 0 ≤ E ≤ 1/2 and a₂ ≥ 0. For even m, |a_m| and |b_m| are at most 2/π < 0.6367: the largest value of ∫f cos(πmx/2) for 0 ≤ f ≤ 1, ∫f = 1 is attained by the indicator of {cos > 0}, and on this set of measure 1 the integral of the cosine is 2/π.

**Theorem 1.** μ > 0.3806. So M(n) > 0.3806 n for every n.

*Proof.* Take S = {2, 16}, and all frequencies m ≤ 24 in ψ. The file `erdos36_certificates.json` contains 45 certificates and a binary tree. The tree halves one coordinate at a time, starts from the box [0,1/2] × [0,0.6367] × [−0.6367,0.6367]³, and has 203 leaves. Each leaf names a certificate whose right side in (1), for ω = 0.3806, is positive on it. The two halves of a box are closed and have a common face, so the leaves cover the root box. The verifier checks this by joining the leaves again. ∎

**Theorem 2.** If f is admissible and ∫f(x) cos πx dx = 0, then max M_f > 0.41. In particular this holds if f(x) + f(−x) = 1.

*Proof.* Take S = {2} and frequencies m ≤ 20. Reversal keeps a₂ = 0, so we may assume E ≥ 0. A tree with 6 leaves and 5 certificates covers [0,1/2] × {0} × [−0.6367,0.6367] for ω = 0.41. If f(x) + f(−x) = 1, the even part of f is 1/2, and a₂ = ½∫cos πx = 0. ∎

If f(−x) = 1 − f(x), then M_f(x) = (f∗f)(−x). So Theorem 2 is also a bound for the maximum of an autoconvolution. Since 0.41 is above the bound of Theorem 4, no function in this class is close to optimal. The odd-type symmetry f(x) + f(−x) = 1 therefore does not preserve the infimum.

**Theorem 3.** Let max M_f ≤ 0.38089. After reversal and complement we have

  0 ≤ E ≤ 0.006, 0.375 ≤ a₂ ≤ 0.403, −0.0075 ≤ b₂ ≤ 0.015.

*Proof.* Take S = {2}, frequencies m ≤ 24 and ω = 0.38089. A tree with 19 certificates excludes 118 leaves. The other 92 leaves lie in [0, 3/512] × [961417/2560000, 515727/1280000] × [−19101/2560000, 19101/1280000]. ∎

The threshold 0.38089 lies above the bound of Theorem 4. So the set of functions in Theorem 3 is not empty, and it contains every f whose maximum is close enough to μ.

**Rigour of the integrals.** V(ω) needs upper bounds for two integrals of positive parts. On a cell of width h, a function F differs from its chord by at most h² max|F″|/8. We use π²/4 < 2.4675 to bound F″. Cells where F is certainly positive are integrated with the primitive. Cells where F is certainly negative give 0. The others are halved down to width 2⁻¹³, and there the raised chord is integrated. Every error is added in the unfavourable direction.

**Error budget.** Certificate numbers are integers over 2³⁰, and the integers are below 2³² in absolute value. Let σ(F) be the sum of the absolute values of all cosine and sine coefficients of F.

| Quantity | Scale | Error | Where it is charged |
|---|---|---|---|
| π (Machin's formula) | 2¹⁰⁰ | < 2⁸ units | π is replaced by an enclosure of this radius |
| cosine table, 2¹⁵ entries | 2⁸⁰ | < 4 units per entry | below |
| value of F at a point | 2⁸⁰ | ≤ 4·σ(F) units, and 1 unit to spare | added to the chord allowance of the previous paragraph, in both sign tests and in the raised chord; the allowance has 1 more unit for its own floor |
| primitive on an interval | 2⁸⁰ | ≤ 8·σ(F) units | (2/(πm))(p sin − q cos) with 2/(πm) < 1; two end points with 4 units per coefficient |
| s_m p_m and s_m q_m, m odd | 2⁶⁰ | < 2 + 2⁻²⁹ units per m, for both together | 4 units per odd m are added to λ |
| tabulated cell moments (tests only) | 1 | < 2⁻⁸⁶ | charged for each cell in the test sum for ∫(λ−Φ)₊, 64 times in the test for the box B of Theorem 7, and once per step in the tests of inequality (1) (Section 8) |

For the fifth row: the numbers 4p·2³⁰/(πm) with |p| < 2³² are below 2⁶³, the relative error of π is below 2⁻⁹³, so this error is below 2⁻³⁰. Rounding down costs less than 1 for each of the two numbers. Coefficients for even m are exact. These bounds hold for the stated scales and coefficient sizes, and the verifier refuses larger numbers. It also compares the table, the coefficients and the integrals with a second computation. This uses 160 binary digits and π/4 = arctan(1/2) + arctan(1/3). The second computation is checked at its own precision: its integer P for π satisfies P ≤ π·2¹⁶⁰ < P + 2 by rational bounds from Machin's formula, its cosines are exact on the axes, and all 2¹⁵ of them are within 256 units of 2⁻¹⁶⁰ of values from square roots and rotations.

## 4. Upper bound

**Theorem 4.** There is a step function with 1200 equal steps and

  max M_f = 8633597276311755431699483/22667359117774297025740800 = 0.38088236178963782…

So μ < 0.380882362. This is the exact value rounded up. An even step function with 160 equal steps has the maximum

  4604888387070102497298769/12089258196146291747061760 = 0.38090743967549709… < 0.380907440.

*Proof.* The heights are integers over D = 2⁴⁰ and are listed in the certificate file. By Lemma 2 the maximum is the largest of 2399 (or 319) integer sums. All sums are read from one product of two large integers. The largest one is also computed directly. ∎

The larger function has max |f(x) − f(−x)| > 0.35, so it is far from even. This does not show that minimisers are not even: it compares two functions, not two infima. Of its 2399 overlaps at grid shifts, 819 lie within 10⁻⁷ of the maximum. The best public step function is better by more than 2.75·10⁻⁵ (Section 7).

## 5. Random sets, pairs and triples

Consider a lower-bound proof that minimises sup M over one convex set containing all pairs (f, M_f). Such a set also contains all averages of these pairs. This leads to a finite problem. Let V_n be the minimum, over all probability distributions on the n-element sets A ⊂ {1,…,2n}, of max_{k≠0} 𝔼 M_k(A).

**Theorem 5.** (a) The values are

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| V_n | 3/4 | 1 | 47/36 | 27/17 | 411/218 | 991/452 | 2333/936 |
| V_n/n | 3/8 | 1/3 | 47/144 | 27/85 | 137/436 | 991/3164 | 2333/7488 |

(b) Let C be a convex set of pairs (f, M) that contains (f, M_f) for every admissible f. Then C contains a pair with sup M ≤ 2333/7488 < 0.31157.

*Proof.* (a) Averaging a distribution with its image under reversal replaces 𝔼M_k by (𝔼M_k + 𝔼M_{−k})/2 and does not increase the maximum. *Upper bound:* the certificate file lists a distribution for each n, with 2 to 9 sets, for which the largest averaged value is V_n. *Lower bound:* it also lists weights ν_k ≥ 0 with 2Σν_k = 1 and Σ_k ν_k(M_k(A) + M_{−k}(A)) ≥ V_n for every A. The last inequality is checked for all sets, at most 12870 of them. The weights for n ≤ 6 are

| n | ν₁, ν₂, … (remaining weights are 0) |
|---|---|
| 2 | 1/4, 1/4 |
| 3 | 1/4, 0, 1/4 |
| 4 | 1/12, 1/9, 5/36, 1/12, 1/12 |
| 5 | 1/17, 3/34, 2/17, 3/34, 1/17, 3/34 |
| 6 | 5/218, 6/109, 10/109, 27/218, 23/218, 19/218, 3/218 |

(b) Replace each set in the distribution for n = 8 by its step function, and average the pairs (f_A, M_{f_A}). The average lies in C. By Lemma 2 the averaged overlap is affine between multiples of 1/8, and its largest value is V₈/8. ∎

*The case n = 2 by hand.* Take {1,2} with probability 3/4 and {1,3} with probability 1/4. The sums M_k + M_{−k} for k = 1, 2, 3 are (1,2,1) and (3,0,1). Their average is (3/2, 3/2, 1), so V₂ ≤ 3/4. With ν = (1/4, 1/4, 0), the sets {1,2}, {1,3}, {1,4} give 3/4, 3/4, 1. Every other set is a reversal or complement of one of these. So V₂ = 3/4.

Part (b) is about one convex set that contains (f, M_f) for every admissible f. Minimising sup M over such a set gives at most 2333/7488. This includes a single inequality with a fixed ψ, and convex sets that are projections of larger ones, for example with a positive semidefinite condition on a matrix for f(x)f(y) or with correlations of any order. It does not include proofs that distinguish cases, or proofs with a step that is not convex. Moser's bound √(4−√15) > 0.35639 [2] uses the squares of moments. White's proof and the proof of Theorem 1 distinguish cases by the low moments. We do not claim that 2333/7488 is the exact infimum over the convex hull.

**Pairs and triples.** After averaging with complements, each element lies in A with probability 1/2. Let x_ij be the probability that i and j both lie in A. Then 𝔼M_k = Σ_i (1/2 − x_{i,i+k}). The *pair conditions* are 0 ≤ x_ij ≤ 1/2 and Σ_j x_ij = n/2, with x_ii = 1/2. The *covariance condition* says that (x_ij − 1/4) is positive semidefinite. The *triple conditions* are

  x_ij + x_ik + x_jk ≥ 1/2, x_ij + x_ik − x_jk ≤ 1/2 for distinct i, j, k.

They hold for sets because f_i + f_j + f_k − f_if_j − f_if_k − f_jf_k ≤ 1 and f_i(1−f_j)(1−f_k) + (1−f_i)f_jf_k ≥ 0 on {0,1}³.

**Theorem 6.** (a) For n = 4, 5, 6 the pair conditions allow max_k 𝔼M_k = 13/10, 19/12, 15/8. All three are below V_n.
(b) For n = 5 the pair and covariance conditions together allow 111089/70000 < 27/17. The pair and triple conditions force 27/17, and this value is V₅.
(c) For n = 6 the pair and triple conditions allow 111/59 < 411/218 = V₆.

*Proof.* The certificate file contains the matrices x for all "allow" statements. The conditions are checked entry by entry, and semidefiniteness by rational elimination. The lower bound in (b) is a linear combination. Number the elements 0,…,9, assume that x is invariant under i → 9−i (averaging allows this), and let ω bound the overlaps. Multiply

* x₀₁ ≤ 1/2 by 2/51;
* x_ij + x_ik − x_jk ≤ 1/2, for (i;j,k) = (2;0,5), (3;0,7) by 4/51, for (2;0,8), (0;3,4) by 2/17, and for (1;2,4) by 2/51;
* −(x_ij + x_ik + x_jk) ≤ −1/2, for {0,7,8} by 4/51, {1,3,8} by 2/51, {1,6,7} by 2/17, {3,4,5} by 8/51;
* Σ_i(1/2 − x_{i,i+k}) − ω ≤ 0, for k = 1,…,6 by 2/17, 3/17, 4/17, 11/51, 2/17, 7/51;
* Σ_{j≠i} x_ij = 2, for i = 0,…,4 by 2/51, 8/51, 2/17, 4/17, 14/51.

The multipliers of the overlap rows have the sum 1. In the total the coefficient of every x_ij is nonnegative, and x_ij ≥ 0. This gives ω ≥ 27/17. By Theorem 5 the value 27/17 is attained by an actual distribution. ∎

So for the objective max_k 𝔼M_k, the triple conditions give a strictly stronger lower bound than the pair and covariance conditions at n = 5, and the convex hull gives a strictly stronger one than the triple conditions at n = 6. These are statements about optimal values. We do not claim that the triple conditions imply the covariance condition, and we do not prove that the first gap remains as n → ∞.

**Proposition (what triples say about overlaps).** M_f(x+y) ≤ M_f(x) + M_f(y) if x and y have the same sign. For opposite signs this can fail.

*Proof.* For a, b, c ∈ [0,1] we have a(1−c) ≤ a(1−b) + b(1−c). The difference of the two sides is affine in each variable, so it is enough to check the vertices of the cube. Put a = f(t), b = f(t+x), c = f(t+x+y). If t and t+x+y lie in [−1,1], then so does t+x, because x and y have the same sign. Integrate over t. For the second statement let f be the indicator of [−1,0]. Then M_f(1) = 1, M_f(3/2) = 1/2 and M_f(−1/2) = 0. ∎

## 6. A limit for single convex relaxations on a box of three moments

**Theorem 7.** Let B be the set of all (E, a₂, b₂) with |E| < 10⁻⁶, |a₂ − 0.3898434| < 10⁻⁶ and |b₂| < 10⁻⁶. Let C be a convex set of pairs (f, M) that contains (f, M_f) for every admissible f with low moments in B. Then C contains a pair (f̄, M̄) with

  sup M̄ ≤ 214325472665603890063/562949953421312000000 = 0.3807185192272369… < 0.38072.

So a single convex relaxation that is valid throughout B cannot prove max M_f ≥ 0.38072 for the functions with low moments in B by minimising sup M.

*Proof.* The certificate file contains 30 step functions f_i with 64 equal steps, heights over 2²² and low moments in B, and positive integer weights with the sum 10⁷. In fact all low moments are within 10⁻⁷ of the centre of B. B is invariant under (E, a₂, b₂) → (−E, a₂, −b₂), so the reversed functions also have low moments in B. Give f_i and its reversal half of the weight of f_i each, and let (f̄, M̄) be the average of the 60 pairs. It lies in C. By Lemma 2, M̄ is affine between multiples of 1/32. Its largest value at these points is the fraction above, attained at ±1/16. ∎

**Consequences.** In all three, one relaxation has to be valid for all of B.

1. *Certificates.* Suppose that ∫M_fψ ≥ ω∫ψ₊, with ∫ψ₊ > 0, holds for one function ψ and for all f with low moments in B. Averaging gives ω∫ψ₊ ≤ ∫M̄ψ ≤ sup M̄ ∫ψ₊, so ω < 0.38072.
2. *Convex programs.* Suppose that a program has constraints that are jointly convex in (f, M), and that all pairs (f, M_f) with low moments in B satisfy them. Then its optimal value is below 0.38072. The inequality ∫M cos(πmx/2) ≤ s_m a_m − a_m² − b_m² is of this type. White [5] distinguishes cases by E, a₂ and b₂ and solves a convex program in each case. As we read it, all constraints there are of this type.
3. *Correlations.* The average in the proof is an actual probability distribution on functions. So all conditions on pairs, triples and higher correlations that hold for each f and are preserved by averaging hold for it. Adding them to the same relaxation does not help.

**What the theorem does not say.** The hypothesis is that one convex set contains the pairs (f, M_f) for all f with low moments in B; the proof uses only that it contains the 60 pairs above. If this fails, the theorem gives nothing. This happens in several ways, and we do not claim that the list is complete:

* cases by further quantities, which separate the 60 functions;
* cases by the low moments with a boundary through B. The low moments of the 60 functions are close to each other but not equal: the first two values of E are 1/2³² and 67/2³². So a boundary through the centre of B can separate them, and the cells need not be small;
* a separate relaxation for each exact triple (E, a₂, b₂);
* an argument that is not convex.

The public lower bound 0.38076031 is above 0.38072, so the theorem restricts one type of relaxation and not μ. The public proofs use more moments [6].

Each of the 30 functions alone has a maximum above 0.4278. So the average is good because it is an average, and it gives no upper bound for μ. The inequality (1) for each certificate of Theorem 3 holds for all 60 functions, hence also on average. The verifier checks this average, with the quadratic terms averaged over the actual moments. The errors of the computed moments are propagated explicitly through these terms, with the same weights (Section 8), and a margin above 10⁻⁴ remains.

Theorems 5 and 7 have the same reason: a convex relaxation contains the convex hull of the points for which it is valid. The numbers 2333/7488 and 0.38072 are upper bounds for the least sup M on the closed hull, without cases and for B. We did not prove that either of them is the exact infimum.

## 7. Earlier work

* *Lower bounds.* Erdős 1/4, Scherk 1 − 1/√2, Świerczkowski (4−√6)/5, Moser √(4−√15) = 0.35639…, White 0.379005 (2022). J. Wetch 0.380627425 (2026), as recorded in [8]. The public table [6] contains later computer-assisted bounds up to 0.38076031. One entry (0.38059, W. Kirschenman) uses a branch-and-bound over the same three low moments. Our Theorem 1 is an independent version of this idea, with an additional case distinction by the frequency 16.
* *Upper bounds, rounded up.* Haugland 1996: 0.382003 [3, 4]; the prefix 0.382002… is printed in [4], so the value is below 0.382003. Haugland 2016: 0.380927 [4]; the reported upper bound is μ < 0.3809268534330870. Georgiev, Gómez-Serrano, Tao and Wagner: μ ≤ 0.380924, as printed in [7]. Later entries of [6] go down to 0.380854837; the value in the table is 0.380854836204745776345931 (R. Czajkowski). The bound of Theorem 4 lies between 0.380854837 and 0.380924.
* *Triple conditions.* Metric triangle inequalities have been used as cuts in semidefinite lower bounds for μ (J. P. Samar, in [6]), and so has a subadditivity condition. The inequalities in Section 5 are therefore N0. We did not find the exact values in Theorem 6.
* *Ceilings.* An entry by "Sonny" in [6] (doi:10.5281/zenodo.24658044) announces obstruction results for semidefinite programs. One of them is a ceiling below 0.3806434808813632 from a mixture of 91 even functions. We know only the summary in [6]. Theorem 7 has the same principle. It differs in that all functions have low moments in one small box B, so it applies to every convex case that contains all functions with low moments in B.
* *Localisation.* The same author announces |h| < 0.006 for a first moment h of near-minimisers. E. Ercan's preprint in [6] reduces the problem to one box of moments. So Theorem 3 is known in kind.

## 8. Verification

`verify_erdos36.py` uses the standard library of Python 3, integers and fractions, and no floating-point numbers. It runs 106 checks in 14 groups:

| Group | Content |
|---|---|
| input | the shape of the data file; if a check fails here, the other groups are not run |
| norm, knots, moments | Lemmas 1 to 3 on random step functions; M(1),…,M(6) |
| tables | cosine table and cell moments against a second computation, this second computation at its full precision, enclosure of π, integrals over intervals and of positive parts |
| enclosures | Lemma 4: coefficients, both integrals and V(ω) of all 69 certificates against a second computation |
| lower, antisymmetric, localisation | Theorems 1 to 3: all certificates and trees, common faces of the leaves, minima on boxes in two ways, sizes of the smallest margins, error allowances in cases with known values |
| upper | Theorem 4, the remarks after it, and the order of the quoted upper bounds |
| mixtures, pairs, triple | Theorems 5 and 6, the Proposition |
| wall | Theorem 7 |

Random tests of Lemmas 1 to 3 are tests of the program and not proofs. The proofs are in the text. The bounds for ∫ψ₊ over [−2,2] and ∫(λ−Φ)₊ over [−1,1] are compared with lower bounds, namely the integrals over those cells in which the function is positive at the midpoint, with all errors subtracted. They differ by less than 10⁻⁵, in the right direction, for all 69 certificates. Inequality (1) is tested on explicit functions, and one certificate is tight up to 0.0004. The computed moments of a function with n steps have an error ε < n·2⁻⁸⁶. For a computed distance d_i = y_i − c_i this changes the penalty terms in (1) by at most (|γ_i| + 2|w_i||d_i|)ε + |w_i|ε² in each coordinate. The tests of (1) and the average in Section 6, with its weights, propagate this allowance explicitly and hold after it is subtracted.

*Input.* The reader refuses duplicate keys and numbers that are not integers. The first group checks the prescribed lists of frequencies, all lengths, positive denominators and reduced fractions, strictly increasing sets, one entry for each orbit of pairs, and the absence of diagonal entries. It also refuses 30 damaged copies of the data. Lists that belong together are never cut to the shorter one.

`mutate_erdos36.py` changes one place in the verifier or its data at a time. There are 204 mutants, and each check is the target of at least one. Among them are seventeen changes, found in two independent reviews, that earlier versions of the verifier had accepted. A mutant counts as killed only if the named check returns a false result.

`run_r4.py --check` repeats everything. It runs the verifier in three interpreter modes, and the output must be identical. It also reads this paper and the report. Each decimal, each power of ten or two with a negative exponent and each fraction of two integers must belong to a listed statement or table row; any other is an error. A printed bound or value is compared, in its own statement, with a fraction that the verifier checks or, if it is only reported, with the value that we noted from the cited source. Three things are tested separately: the statement is present with its comparison sign, the number lies on the correct side, and it has the stated number of digits and is the closest such decimal. The runner tests itself by changing the last digit, or the numerator, of each of these numbers in one place at a time. Constants in formulas and multipliers in proofs are only compared with a fixed list. For a reported value the test does not read the source again, and it does not confirm the work behind it. The certificates were found with floating-point optimisation. This part is not needed for the proofs and is not included.

## 9. Open questions

1. Is there an even minimiser? Theorem 3 gives only |E| ≤ 0.006 and |b₂| ≤ 0.015 for near-minimisers.
2. Which further moments reduce the gap in Theorem 7 most? In our experiments a single additional frequency gained 1 to 2·10⁻⁵ in the certified bound. This is an observation without proof.
3. What is inf_n V_n/n? It is at most 2333/7488. Replacing each point by m points shows V_{mn}/(mn) ≤ V_n/n.
4. Does the gap between the bounds from pair and covariance conditions and from triple conditions in Theorem 6 remain as n → ∞?
5. How fast does the best maximum for N equal steps converge to μ? We did not measure an exponent.

## References

1. P. Erdős, Some remarks on number theory, Riveon Lematematika 9 (1955), 45-48.
2. L. Moser, On the minimum overlap problem of Erdős, Acta Arith. 5 (1959), 117-119.
3. J. K. Haugland, Advances in the minimum overlap problem, J. Number Theory 58 (1996), 71-78.
4. J. K. Haugland, The minimum overlap problem revisited, arXiv:1609.08000 (2016).
5. E. P. White, Erdős' minimum overlap problem, arXiv:2201.05704 (2022).
6. Optimization constants in mathematics, table for the constant C_1b, teorth.github.io/optimizationproblems, read on 31 December 2026.
7. B. Georgiev, J. Gómez-Serrano, T. Tao, A. Z. Wagner, Mathematical exploration and discovery at scale, arXiv:2511.02864 (2025).
8. E. W. Weisstein, Minimum Overlap Problem, MathWorld, mathworld.wolfram.com/MinimumOverlapProblem.html, read on 31 December 2026. It records J. Wetch, A certified interval for minimum overlap (2026).
