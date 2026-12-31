# Parity obstructions beyond the relative bound for equiangular lines with a prescribed angle

## Abstract

Let N_{1/a}(d) be the maximum number of equiangular lines in R^d with common angle arccos(1/a), a odd. For d < a² the relative bound of Lemmens and Seidel gives N_{1/a}(d) ≤ d(a²−1)/(a²−d). It is known that integrality of Seidel eigenvalues sometimes lowers this bound by one. We study the cases where that first-order refinement gives nothing. We show that a slack ("defect") δ in the refinement leaves at most about δ eigenvalues outside two consecutive admissible values, so that the possible spectra form an explicit finite list, and we give four obstructions that eliminate whole lists. Consequences:

1. For every a ≥ 7 with a ≡ 7 (mod 18), and d = (6a²−a+1)/9, the integer part of the relative bound is (2a+1)(a−1), and it is never attained: N_{1/a}(d) ≤ (2a+1)(a−1) − 1.
2. At angle arccos(1/7) the relative bound is lowered in fifteen dimensions between 14 and 40. Twelve of these bounds follow from published methods. In dimensions 31, 36 and 38 we do not know how to obtain them from earlier results; the bounds there are 81, 131 and 164.
3. N_{1/7}(14) = 18. Both inequalities follow from existing tools; we have not found the value in print.

All finite computations are exact (integers and rationals) and are reproduced by an accompanying program.

These are bounds for a *fixed angle*. They do not change the known values or bounds for the unrestricted maximum N(d).

## 1. Introduction

### 1.1 Results

A system of n equiangular lines of common angle arccos(1/a) gives, after choosing unit vectors, a Gram matrix (1/a)(S + aI), where S is a *Seidel matrix*: symmetric, zero diagonal, off-diagonal entries ±1. The lines span a space of dimension rank(S + aI). Changing the signs of vectors conjugates S by a diagonal ±1 matrix ("switching").

**Theorem 1.1.** Let a ≥ 7, a ≡ 7 (mod 18), d = (6a²−a+1)/9 and n = (2a+1)(a−1). Then d is an integer, ⌊d(a²−1)/(a²−d)⌋ = n, and N_{1/a}(d) ≤ n − 1.

The first members are (a, d, bound) = (7, 32, 89), (25, 414, 1223), (43, 1228, 3653).

**Theorem 1.2.** The following upper bounds hold at angle arccos(1/7).

| d | relative bound | new bound | argument |
|---|---|---|---|
| 14 | 19 | 18 | first-order refinement (Theorem 2.4) |
| 19 | 30 | 29 | odd diagonal (Theorem 4.3) |
| 20 | 33 | 32 | first-order refinement |
| 22 | 39 | 38 | first-order refinement |
| 23 | 42 | 41 | odd diagonal |
| 24 | 46 | 45 | first-order refinement |
| 26 | 54 | 53 | first-order refinement |
| 29 | 69 | 68 | cubic trace (Theorem 5.2) |
| 31 | 82 | 81 | zero-weight vertices (Theorem 4.4) |
| 32 | 90 | 89 | odd diagonal; also Theorem 1.1 |
| 33 | 99 | 98 | first-order refinement |
| 36 | 132 | 131 | unit diagonal (Theorem 4.1) |
| 38 | 165 | 164 | residue three (Theorem 5.3) |
| 39 | 187 | 186 | first-order refinement |
| 40 | 213 | 212 | first-order refinement |

**Theorem 1.3.** N_{1/7}(14) = 18.

### 1.2 Relation to earlier work

*Unrestricted maximum.* Greaves, Syatriadi and Yatsyna proved N(14) = 28, N(16) = 40 [GSY1] and N(17) = 48 [GSY2]. For d = 18 they obtained 57 ≤ N(18) ≤ 60 [GSY2, Table 1], and Greaves and Syatriadi lowered the upper bound to 59 [GS]. Recent preprints state N(18) = 57, N(19) = 72, N(20) = 90 [DLY], the second value being obtained independently in [GPZ]. For large d the fixed-angle problem was solved by Jiang, Tidor, Yao, Zhang and Zhao [JTYZZ], following Jiang and Polyanskii [JP]. We prove nothing about N(d).

*First-order refinement.* The inequality behind Theorem 2.4 is due to Greaves, Koolen, Munemasa and Szöllősi [GKMS, Theorem 5.21] and was restated by Greaves [G, Theorem 6.2]; [GKMS, Example 5.23] excludes 22 lines of angle arccos(1/5) in R^12 in this way. For odd n it appears, with the additional trace argument we also use, in [DLY, Lemma 2.4]. The eight rows of Theorem 1.2 marked "first-order refinement" are direct applications. We include them because we found no published record of the numbers: [LY, Table 3] lists the relative bound as the best upper bound known for angle arccos(1/7) in dimensions 39 to 42.

*Few exceptional eigenvalues.* Lemma 2.3 refines a known method. In [GSY1, Lemmas 2.7, 2.8 and Section 3] the constant term of the characteristic polynomial of S − κI is divisible by a power of 2, and the arithmetic–geometric mean inequality then forces all but a few eigenvalues to equal κ; the remaining factors are enumerated. We use the same two ingredients at two consecutive odd centres simultaneously.

*Cubic parity obstruction.* Greaves [G, Lemma 4.5 and Corollary 4.6] uses a positive semidefinite cubic polynomial in S, together with the parity of the diagonal of S³, to exclude Seidel matrices of odd order with four integral eigenvalues, one of them simple and even. Theorem 5.2 is a generalization and reformulation of this argument. For the type C spectra considered here, where the three odd eigenvalues are precisely −a, c, c+2 and the cubic has positive sign at the simple even eigenvalue, the two inequalities coincide; no general equivalence is claimed for arbitrary four-integral-eigenvalue spectra having a simple even eigenvalue. Both spectra in dimension 29 are of this kind, and so are the spectra in all rows of type C in Remark 6.2. The reduction to these spectra (defect ¾) can also be carried out with the method of [GSY1] quoted above. So N_{1/7}(29) ≤ 68 and the rows C are derivable from earlier results.

*Three eigenvalues.* In rows 19, 23 and 32 the spectrum is forced to have three distinct eigenvalues. By [G, Corollary 2.8] the matrix (S − λI)(S − μI) is then, after switching and up to sign, congruent to |n − 1 + λμ|J modulo 4. If |n − 1 + λμ|/2 is odd, all entries of half this matrix are odd, and comparing row norms gives the inequality of Theorem 4.3, without the hypothesis n ≡ 2 (mod 4). Theorem 4.3 is therefore a consequence of an earlier result, for which we give a self-contained alternative proof; this applies to all rows D in Remark 6.2. For diagonals 1 and 3 the exclusion also follows from [G, Lemma 5.9 and Corollary 5.13].

*Diagonal four.* The bound N_{1/11}(84) ≤ 271 in Remark 6.2 follows from [GKMS, Theorem 5.25]: the only possible spectrum is −11¹⁸⁸, 23¹⁶, 25⁶⁸, and with λ = −11, μ = 25, ν = 23 that theorem requires 23 ≤ 272/16 − 1 = 16.

*Dimension 14.* The upper bound 18 follows from [DLY, Lemma 2.4]. A system of 18 lines is obtained from the tensor construction of [GKMS, Proposition 5.11 and Lemma 5.12]; see Section 7. The exact value is thus derivable from existing tools. We do not know whether it was stated before for the angle arccos(1/7).

*What appears to be new.* Theorem 1.1 for a ≥ 25 (for a = 7 see the paragraph on three eigenvalues); the bounds in dimensions 31, 36 and 38; the rows of type U and the rows (9, 49) and (11, 71) of type Z in Remark 6.2; and the obstructions behind them, Theorems 4.1, 4.2, 4.4 and 5.3. This is provisional: our literature search was not exhaustive. The only exact values at angle arccos(1/7) in small dimensions that we found in the literature, other than the systems meeting the relative bound, are N_{1/7}(10) = 12 and N_{1/7}(11) = 13 [DLY, version 1, Proposition 5.3].

*Two-distance sets.* The maximum size of a spherical two-distance set is known in every dimension 7 ≤ D ≤ 23: it is D(D+1)/2, except that it is 275 for D = 22 [M, BY, GY]. (For D = 23 the value is 276 = D(D+1)/2.) Section 7 contains only a fixed-parameter corollary.

## 2. Spectra with small defect

Throughout a ≥ 3 is odd, S is a Seidel matrix of order n with smallest eigenvalue −a, and d = rank(S + aI) < n. Put

 N = (S + aI)/2.

N is positive semidefinite with nullity n − d. Denote its positive eigenvalues by ν_1, …, ν_d.

**Lemma 2.1.** If n is even, the ν_i are algebraic integers. If n is odd, φ(x) = ∏(x − ν_i) satisfies 2φ ∈ Z[x].

*Proof.* Write S = J − I − 2A with A an adjacency matrix, and C = ((a−1)/2)I − A, so that N = C + J/2. Since J has rank one,

 χ_N(x) = χ_C(x) − ½·1ᵀadj(xI − C)1.  (1)

The matrix adj(xI − C) is symmetric over Z[x], so 2χ_N ∈ Z[x], and χ_N = x^{n−d}φ. This gives the odd case. Modulo 2 the off-diagonal terms cancel in pairs, hence 1ᵀadj(xI − C)1 ≡ tr adj(xI − C) = χ_C′(x) (mod 2). With y = x − (a−1)/2 we have χ_C = det(yI + A) = Σ_k E_k y^{n−k}, where E_k is the sum of the principal k×k minors of A. For odd k each such minor is even, because modulo 2 the matrix is alternating of odd order. For even k and even n the factor n − k in the derivative is even. Hence χ_C′ ≡ 0 (mod 2) and χ_N ∈ Z[x]. ∎

(This is equivalent to [GSY1, Lemma 2.7].)

The ν_i need not be rational. For the graph 2K₄ ⊔ 4K₁ the matrix S = J − I − 2A of order 12 has the eigenvalues −7, 1⁶, (−1)³ and 2 ± √33. So S has smallest eigenvalue −7 and even order, but not all its eigenvalues are odd integers. What is used below is that a monic integral polynomial takes integral values at integers.

From tr S = 0 and tr S² = n(n−1),

 Σν_i = an/2,  Σν_i² = n(n − 1 + a²)/4.  (2)

Fix an integer m, put x_i = ν_i − m and y_i = x_i² − x_i = (x_i − ½)² − ¼ ≥ −¼, and define the **defect**

 δ = Σ y_i = n(n−1+a²)/4 − (2m+1)·an/2 + d·m(m+1).  (3)

Also put T = Σx_i = an/2 − dm. An eigenvalue is *exceptional* if x_i ∉ {0, 1}. In terms of S, the values x = 0, 1 are the eigenvalues c = 2m − a and c + 2.

**Lemma 2.2.** For real y ≥ −¼, y ≠ 0: y ≥ 1 + ln|y|, with equality only at y = 1.

*Proof.* For y > 0 this is the standard inequality. On [−¼, 0) the function y − ln|y| has derivative 1 − 1/y > 0, so it is at least its value at −¼, which is −¼ + ln 4 > 1. ∎

**Lemma 2.3.** Let g be the number of exceptional eigenvalues.
(a) If n is even, then g ≤ δ. (b) If n is odd, then g ≤ δ + ln 4 < δ + 7/5.
The exceptional factor q(x) = ∏(x − x_i), over exceptional x_i, has real roots and no root 0 or 1. It is monic in Z[x] if n is even; if n is odd, 2q ∈ Z[x] and the sum of its roots is a half-odd integer. For given (n, d, a, m) there are finitely many possibilities, and the multiplicities of x = 0 and x = 1 are then determined by d and T.

*Proof.* The numbers 0 and 1 are integers, so dividing them out preserves integrality (Gauss's lemma). The product of the y_i over exceptional i is q(0)q(1) ≠ 0 up to sign. Its absolute value is at least 1 if n is even and at least ¼ if n is odd. Summing Lemma 2.2, δ = Σy_i ≥ g + ln|q(0)q(1)|. For odd n, Σν_i = an/2 is a half-odd integer. Finiteness holds since g and Σy_i are bounded. ∎

The lists are found by a complete search: the coefficients are determined successively, the j-th elementary symmetric function being bounded by C(g, j)(Σx_i²/g)^{j/2}. Every integer in this range is tested, by requiring that the corresponding derivative of q has only real roots (Sturm sequences). A second program determines the lists again with a different range for Σx_i, obtained from Σx_i² > 0 and Σ(x_i − 1)² > 0, and with positive semidefiniteness of the Hermite matrix (the matrix of power sums) as the test for real roots. The two results agree. The numbers of exceptional factors, by degree, are:

| n | δ | degree 0, 1, 2, … | total |
|---|---|---|---|
| even | 0 | 1 | 1 |
| even | 2 | 0, 2, 1 | 3 |
| even | 4 | 0, 0, 7, 4, 1 | 12 |
| even | 6 | 0, 2, 3, 20, 14, 4, 1 | 44 |
| odd | −¼ | 0, 1 | 1 |
| odd | ¾ | 0, 2 | 2 |
| odd | 7/4 | 0, 0, 4, 1 | 5 |
| odd | 11/4 | 0, 0, 6, 6 | 12 |
| odd | 15/4 | 0, 2, 2, 17, 10, 1 | 32 |

For δ = 2 they are x + 1, x − 2, x² − x − 1. For δ = ¾ they are x + ½ and x − 3/2.

**Theorem 2.4** (a formulation of known results). (a) If n is even, δ ≥ 0 for every integer m. (b) If n is odd, δ ≥ −¼ for every m, and δ = −¼ implies n ≤ 2m + 1.

*Proof.* (a) is Lemma 2.3(a). (b) For odd n, δ = Σ_exc (x_i² − x_i) = e_1² − e_1 − 2e_2 with e_1 half-odd and 2e_2 ∈ Z, so δ ≡ −¼ (mod 1). Since the sum of the exceptional roots is not an integer, g ≥ 1, and Lemma 2.3(b) gives δ ≥ 1 − ln 4 > −½. So δ ≥ −¼. If δ = −¼ then g ≤ 1, and the exceptional eigenvalue is x = ½. The matrix Q = (S+aI)(S−cI)(S−(c+2)I) has eigenvalue 8νx(x−1), so −Q is positive semidefinite with trace 2(m+½) = 2m+1. Modulo 2, S + kI ≡ J for odd k, so Q ≡ J³ = n²J ≡ J. The diagonal entries of −Q are therefore positive odd integers, and 2m + 1 ≥ n. ∎

The sources state this differently. [GKMS, Theorem 5.21] and [G, Theorem 6.2] bound the multiplicity of an integer μ as an eigenvalue of S from below; [G] assumes a² ≥ d + 2, and [GKMS] a comparable inequality for the smallest eigenvalue. Part (a), and the inequality δ ≥ −¼ in (b), result from taking μ = c + 1 = 2m − a + 1, which is even, and using that an even integer is not an eigenvalue of S if n is even and is at most a simple eigenvalue if n is odd. The case of equality in (b) is treated in [DLY, Lemma 2.4], for odd integers between 0 and n in place of 2m + 1. The proof above needs none of these hypotheses.

**Smaller spans.** To bound N_{1/a}(d) one must exclude n lines spanning any dimension r ≤ d. In all cases below n(a²−r) > r(a²−1) for r < d, so the relative bound excludes r < d and only r = d needs an argument.

## 3. Two quadratic matrices for even n

For even n put

 F₀ = 2N(N − mI), F₁ = 2N((m+1)I − N), so F₀ + F₁ = 2N = S + aI.  (4)

On the kernel of N both vanish. On an eigenvector with parameter x the eigenvalues are 2νx and 2ν(1−x). In particular F₀ is 0 for x = 0 and 2(m+1) for x = 1, while F₁ is 2m for x = 0 and 0 for x = 1.

**Lemma 3.1.** Let n be even and let d_i be the number of entries −1 in row i of S.
(a) F₀ and F₁ are integral, with constant diagonals α = (n−1−ac)/2 and β = a − α.
(b) For i ≠ j: (F₀)_{ij} ≡ α + d_i + d_j and (F₁)_{ij} ≡ β + d_i + d_j (mod 2).
(c) The classes P = {i : d_i even} and Q = {i : d_i odd} both have even size.
(d) H = 2N(N−mI)(N−(m+1)I) has integral diagonal, and H_ii ≡ h + d_i (mod 2) with h independent of i.

*Proof.* We have 2F₀ = (S+aI)(S−cI) = S² + (a−c)S − acI, and S² = (n−2)J + I − 2(AJ + JA) + 4(A² + A). So for i ≠ j, 2(F₀)_{ij} ≡ n − 2 + 2(d_i+d_j) + (a−c) (mod 4), using that a − c is even. As a − c = 2a − 2m, this gives (F₀)_{ij} ≡ n/2 + m + d_i + d_j (mod 2). The diagonal of 2F₀ is n − 1 − ac, and ac = 2am − a² gives α = (n−1+a²)/2 − am ≡ n/2 + m (mod 2). This proves (a) and (b) for F₀; the statements for F₁ follow from (4), because the off-diagonal entries of S + aI are odd and a is odd. (c) Σd_i is even and n is even. (d) 4H = (S+aI)(S−cI)(S−(c+2)I), so

 4H_ii = (S³)_ii + (a−2c−2)(n−1) + ac(c+2).

Here (S³)_ii = 2(C(n−1,2) − 2t_i), where t_i is the number of pairs {j,k} with j, k ≠ i, j ≠ k and S_ijS_jkS_ik = −1. Modulo 4 the right side is (n−1)(n−2) + (n−1)a + a + 2 ≡ n(n + a − 3) ≡ 0, so H_ii = const − t_i is an integer. A pair {j,k} is counted by t_i iff an odd number of S_ij, S_ik, S_jk are −1. So with E the total number of −1 pairs, t_i ≡ Σ_{j<k; j,k≠i}(A_ij + A_ik + A_jk) = (n−2)d_i + E − d_i ≡ E + d_i (mod 2). ∎

Since α + β = a is odd, exactly one of α, β is odd.

## 4. Obstructions for even n

**Theorem 4.1 (unit diagonal).** Let n be even. If β = 1 then

 n²/2 ≤ tr F₁² = 2mn + 4Σν_i(ν_i − 1)y_i.  (5)

If α = 1 then n²/2 ≤ tr F₀² = 2(m+1)n + 4Σν_i(ν_i + 1)y_i.

*Proof.* Let β = 1. Entries of F₁ inside the classes P and Q are odd by Lemma 3.1, so tr F₁² = Σ(F₁)_{ij}² ≥ |P|² + |Q|² ≥ n²/2. For the trace, let f = 2ν(1−x). Then ν(1−x) − m = −x(ν−1), so f² − 2mf = 4ν(1−x)(ν(1−x) − m) = 4ν(ν−1)y; sum and use tr F₁ = n. The case α = 1 is the same, with f = 2νx and νx − (m+1) = (x−1)(ν+1). ∎

**132 lines in R^36, a = 7.** Take m = 12, c = 17. Then δ = 6 and β = 1. For each of the 44 exceptional factors with δ = 6, the right side of (5) is at most 8208, attained for the factor x − 3, while n²/2 = 8712. Hence N_{1/7}(36) ≤ 131.

**Theorem 4.2.** Let n be even, β = 1, m ≥ 1. Then n²/2 ≤ 2mn + 5δ·((m + √(5δ)/2)² − ¼).

*Proof.* Let u_i = y_i + ¼ = (x_i − ½)². Over exceptional i, Σu_i = δ + g/4 ≤ 5δ/4. So every exceptional ν_i is at most V = m + ½ + √(5δ)/2. We claim ν(ν−1)y ≤ V(V−1)u for every exceptional ν. If y < 0 then x ∈ (0,1) and ν > m ≥ 1, so the left side is negative. If y > 0 and ν < 1 the left side is negative. If y > 0 and ν ≥ 1 then ν(ν−1) ≤ V(V−1) and y < u. Summing, 4Σν(ν−1)y ≤ 5δV(V−1) = 5δ((V−½)² − ¼). Apply (5). ∎

The next theorem is a consequence of [G, Corollary 2.8], as explained in Section 1.2. The proof given here is self-contained.

**Theorem 4.3 (odd diagonal).** Let n ≡ 2 (mod 4) and δ = 0. Let F be the one of F₀, F₁ whose diagonal γ is odd, and let ρ be its rank. If ρ ≥ 1, then ρ(n + γ² − 1) ≤ γ²n.

*Proof.* As δ = 0, F has a single nonzero eigenvalue Θ, so F² = ΘF, and nγ = ρΘ. The i-th diagonal entry of F² gives Σ_j F_ij² = γΘ. Odd squares are 1 mod 8. By Lemma 3.1 the entries of F in row i are odd inside the class of i and even outside, so γΘ ≡ |class of i| (mod 4). If both classes were nonempty, then |P| ≡ |Q| (mod 4), and n = |P| + |Q| ≡ 2|P| ≡ 0 (mod 4) since |P| is even; a contradiction. So all entries of F are odd, γΘ ≥ γ² + n − 1, and Θ = nγ/ρ gives the claim. ∎

| d | n | spectrum of S | γ | ρ | ρ(n+γ²−1) | γ²n |
|---|---|---|---|---|---|---|
| 19 | 30 | −7¹¹, 3⁹, 5¹⁰ | 3 | 9 | 342 | 270 |
| 23 | 42 | −7¹⁹, 5¹⁴, 7⁹ | 3 | 9 | 450 | 378 |
| 32 | 90 | −7⁵⁸, 11⁵, 13²⁷ | 1 | 5 | 450 | 90 |

The spectra are forced by δ = 0. Hence N_{1/7}(19) ≤ 29, N_{1/7}(23) ≤ 41 and N_{1/7}(32) ≤ 89.

**Theorem 4.4 (zero-weight vertices).** Let n be even and suppose α = 2. Put Θ = 2(m+1), and let ρ be the multiplicity of x = 1. Assume no exceptional x_i lies in (0,1), and let τ = tr H = 2Σν_iy_i. If τ < n and n > 2(2Θ − 4), then there are integers q, W ≥ 0 with q even, W ≡ 0 (mod 4), R = 2Θ − 4 − W ≥ q, R ≡ q (mod 8), 2R + W ≥ 4(c+2), and

 2(n − q) − (τ − q) ≤ 2ρ(1 + W/4).  (6)

*Proof.* Since no y_i is negative, H is positive semidefinite, and its kernel contains the vectors with x ∈ {0,1} and ker N. Let Z = {i : H_ii = 0}. By Lemma 3.1(d) the H_ii are non-negative integers, and as τ < n, Z ≠ ∅. For i ∈ Z the coordinate vector e_i is orthogonal to all exceptional eigenvectors. So row i of F₀ equals Θ times row i of the projection E₁ onto the eigenspace x = 1. Consequently

 Σ_{j≠i}(F₀)_{ij}² = Θα − α² = 2Θ − 4, Σ_{j≠i}S_ij(F₀)_{ij} = (c+2)α = 2(c+2).

Let q be the size of the class not containing i. Entries of row i of F₀ are odd towards that class and even inside the class of i, apart from the diagonal. Let R and W be the sums of squares of these two groups. Then R + W = 2Θ − 4, R ≥ q, R ≡ q (mod 8), W ≡ 0 (mod 4). As |z| ≤ z² for odd z and |z| ≤ z²/2 for even z, R + W/2 ≥ 2(c+2).

If Z met both classes, both would have size at most 2Θ − 4, contradicting the assumption on n. So Z lies in one class, say P, and q = |Q| for every i ∈ Z. By Lemma 3.1(d), H_ii is even on P and odd on Q. Hence there are at most (τ − q)/2 vertices of P outside Z, and |Z| ≥ n − q − (τ − q)/2.

For i, j ∈ Z, (F₀)_{ij} = Θ(E₁)_{ij} is even and at most 2 in absolute value, so it is 0 or ±2. If it is ±2, then E₁e_i = ±E₁e_j. So the vectors E₁e_i, i ∈ Z, fall into classes of equal vectors up to sign, distinct classes being orthogonal; there are at most ρ classes. A class of size b contributes at least 4(b−1) to W for each of its members, so b ≤ 1 + W/4. Choosing i ∈ Z with the largest W gives |Z| ≤ ρ(1 + W/4), which together with the lower bound for |Z| is (6). ∎

The analogous statement for β = 2 uses F₁, Θ = 2m, the eigenvalue c, and the multiplicity of x = 0.

**82 lines in R^31, a = 7.** Take m = 9, c = 11. Then δ = 2, α = 2, Θ = 20, 2Θ − 4 = 36, and 2R + W ≥ 52 with R + W = 36 gives W ≤ 20, so R ≥ 16. Since W ≤ 36 − q, the class size bound is 1 + W/4 ≤ min(6, 10 − q/4). There are three spectra.

| exceptional factor | ρ | τ | (6) requires |
|---|---|---|---|
| x + 1 | 9 | 32 | 66 − q/2 ≤ 9·min(6, 10 − q/4) |
| x − 2 | 6 | 44 | 60 − q/2 ≤ 6·min(6, 10 − q/4) |
| x² − x − 1 | 7 | 38 | 63 − q/2 ≤ 7·min(6, 10 − q/4) |

In the first row the bound 54 forces q ≥ 24, while 66 − q/2 ≤ 90 − 9q/4 forces q ≤ 13. In the second row q ≥ 48 and in the third q ≥ 42, but q ≤ 36. Hence N_{1/7}(31) ≤ 81.

## 5. Obstructions for odd n

**Lemma 5.1.** Let n be odd. After switching, every d_i is even. Then, with κ₀ = n − 1 − ac and κ₁ = 2a − κ₀,

 M₀ = (S+aI)(S−cI) ≡ κ₀J, M₁ = (S+aI)((c+2)I − S) ≡ κ₁J (mod 4),

including the diagonals, which are constantly κ₀ and κ₁. Both κ₀ and κ₁ are odd.

*Proof.* Let O be the set of vertices with d_i odd; |O| is even. Switching with respect to O changes d_i by |O| − 2(number of neighbours in O) for i ∉ O, which is even, and for i ∈ O replaces the pairs from i to the complement of O, changing the parity of d_i by n − |O| ≡ 1. So all d_i become even. Then AJ + JA ≡ 0 (mod 2) and S² ≡ (n−2)J + I (mod 4). As a − c is even, (a−c)S ≡ (a−c)(J − I) (mod 4). So M₀ ≡ (n−2+a−c)J + (1−a+c−ac)I, where 1 − a + c − ac = (1−a)(1+c) ≡ 0 (mod 4). The diagonal value κ₀ is therefore congruent to the off-diagonal ones. Finally M₀ + M₁ = 2(S + aI) ≡ 2J (mod 4). ∎

The following theorem generalizes [G, Corollary 4.6]; the idea of combining a positive semidefinite cubic with the parity of its diagonal is taken from there. The two inequalities agree for the type C spectra considered here, where the three odd eigenvalues are precisely −a, c, c+2 and the cubic has positive sign at the simple even eigenvalue; no equivalence is claimed for arbitrary four-integral-eigenvalue spectra with a simple even eigenvalue.

**Theorem 5.2 (cubic trace; after Greaves).** Let n be odd. If no exceptional x_i lies in (0,1), then n ≤ 8Σν_iy_i.

*Proof.* Q = (S+aI)(S−cI)(S−(c+2)I) has eigenvalues 8νy ≥ 0 and, as in Theorem 2.4, odd diagonal entries. So each diagonal entry is at least 1. ∎

**69 lines in R^29, a = 7.** Take m = 8, c = 9; then δ = ¾. The exceptional eigenvalue is x = 3/2 (S-eigenvalue 12) or x = −½ (S-eigenvalue 8), so the spectrum of S is −7⁴⁰, 9²⁰, 11⁸, 12¹ or −7⁴⁰, 9¹⁸, 11¹⁰, 8¹. The traces of Q are 19·3·1 = 57 and 15·(−1)·(−3) = 45, both below 69. Hence N_{1/7}(29) ≤ 68.

**Theorem 5.3 (residue three).** Let n be odd, let κ_j = 3 for j = 0 or j = 1, and let λ be the smallest eigenvalue of M_j. Then

 3n² + 2n·λ ≤ tr M_j².  (7)

*Proof.* Switching does not affect the spectrum, so use Lemma 5.1. All entries z of M_j satisfy z ≡ 3 (mod 4), so z ∉ (−1, 3) and (z−3)(z+1) ≥ 0. Summing over all n² entries, tr M_j² − 2·1ᵀM_j1 − 3n² ≥ 0, and 1ᵀM_j1 ≥ λn. ∎

**165 lines in R^38, a = 7.** Take m = 15, c = 23; then δ = 15/4 and κ₀ = 164 − 161 = 3. The eigenvalues of M₀ are 0, 64 (for x = 1) and 4(15+x)x. For each of the 32 exceptional factors we checked that every root x satisfies 4(15+x)x > −(3n² − tr M₀²)/(2n), which contradicts (7). This was done twice: with Sturm sequences at a rational point, and by showing that all elementary symmetric functions of the (real) numbers 4(15+x)x + (3n² − tr M₀²)/(2n) are positive. For example, for x + 3/2 the smallest eigenvalue is −81 and the threshold is −115.9…; for x − 5/2 there is no negative eigenvalue. Hence N_{1/7}(38) ≤ 164.

This completes the proof of Theorem 1.2. The remaining rows use Theorem 2.4:

| d | n | m | δ |
|---|---|---|---|
| 14 | 19 | 4 | −1/4 |
| 20 | 33 | 5 | −9/4 |
| 22 | 39 | 6 | −9/4 |
| 24 | 46 | 6 | −4 |
| 26 | 54 | 7 | −2 |
| 33 | 99 | 10 | −33/4 |
| 39 | 187 | 16 | −17/4 |
| 40 | 213 | 18 | −21/4 |

(For d = 14, δ = −¼ and n = 19 > 2m + 1 = 9.)

**What is not excluded.** The same methods leave 58 lines in R^27, 75 in R^30 and 108 in R^34 undecided. (For n = 75, d = 30 one has κ₁ = 3, and Theorem 5.3 excludes 18 of the 32 spectra.) In dimensions 37, 41 and 42 the relative bounds 148, 246 and 288 correspond to regular two-graphs, about which we say nothing. In the range 21 ≤ d ≤ 43 the relative bound is attained, so that the exact value is known, for d = 21, 25, 28, 35 and 43 (Section 7). We know of no exact value in the other dimensions of this range.

## 6. An infinite family

*Proof of Theorem 1.1.* Let a = 18t + 7 with t ≥ 0, and n = (2a+1)(a−1), d = (6a²−a+1)/9, m = 3(a−1)/2, so c = 2m − a = 2a − 3. Modulo 9 we have a ≡ 7 and 6a² − a + 1 ≡ 294 − 7 + 1 = 288 ≡ 0, so d is an integer; n is even. Direct expansion gives

- α = (n − 1 − ac)/2 = a − 1, so β = 1;
- δ = (a−1)(a−7)/12;
- d(a²−1) − n(a²−d) = (a²+a−2)/9, which lies in [0, a² − d) because a² − d = (3a²+a−1)/9. So the integer part of the relative bound is n;
- na² − (d−1)(n+a²−1) = (a−1)(26a+16)/9 > 0, equivalently n(a²−(d−1)) > (d−1)(a²−1). So n lines cannot span a space of dimension less than d.

It remains to exclude rank d. By Theorem 4.2 it suffices that

 n²/2 − 2mn > 5δ·((m + √(5δ)/2)² − ¼).  (8)

The left side is n(n − 4m)/2 = (a−1)²(2a+1)(2a−5)/2. On the right, (a−1)(a−7) ≤ (a−4)² gives 5δ/4 ≤ 5(a−4)²/48 ≤ (a−4)²/9, so m + √(5δ)/2 ≤ 3(a−1)/2 + (a−4)/3 = (11a−17)/6. So the right side is at most 5(a−1)(a−7)(11a−17)²/432 (and it is 0 if a = 7). Since a − 7 < a − 1, (8) follows from 216(2a+1)(2a−5) > 5(11a−17)², that is, 259a² + 142a − 2525 > 0, which holds for a ≥ 3. ∎

*Remark 6.1.* Theorem 2.4 excludes nothing here. Let T = an/2 − dm = (4a−1)(a−1)/6, so 0 ≤ T ≤ d. If m is replaced by m + j, the defect becomes δ + d·j(j+1) − 2Tj, which is non-negative for every integer j.

*Remark 6.2.* The method is not special to these angles. For a = 9 and 10 ≤ d ≤ 78, and for a = 11 and 12 ≤ d ≤ 118, Theorems 4.1, 4.3, 4.4, 5.2 and 5.3 lower the bound beyond Theorem 2.4 in the following dimensions; the entries are (d, bound).

| type | argument | a = 9 | a = 11 | relation to earlier work |
|---|---|---|---|---|
| C | Theorem 5.2 | (37, 66), (53, 150), (58, 200) | (51, 86), (89, 332), (94, 416) | derivable from [G, Corollary 4.6] |
| D | Theorem 4.3 | (43, 89), (47, 109) | (52, 89), (58, 109), (73, 181) | derivable from [G, Corollary 2.8] |
| U | Theorem 4.1 | (48, 115), (60, 227) | (47, 75), (82, 251) | no earlier derivation known to us |
| Z | Theorem 4.4 | (49, 121) | (71, 169) | no earlier derivation known to us |
| Z | Theorem 4.4 | – | (84, 271) | follows from [GKMS, Theorem 5.25] |

We did not find the numerical values of any of these rows in print. For a = 5 the method gives the known exclusions of 30 lines in R^14 and 42 lines in R^16 [GKMS], and nothing beyond published results.

## 7. An exact value and a corollary

*Proof of Theorem 1.3.* The upper bound is in Theorem 1.2. For the lower bound let q be the quadratic form x₀x₁ + x₂x₃ + x₄x₅ + x₀ + x₁ on F₂⁶ (note x² = x), and let B be its polar form. It has 36 vectors with q = 1; order them as binary integers x = Σx_i2^i. The matrix S₃₆ with entries −(−1)^{B(x,y)}, x ≠ y, is a Seidel matrix satisfying (S₃₆+7I)(S₃₆−5I) = 0, so S₃₆ + 7I is positive semidefinite of rank 21. The principal submatrix on positions

 0, 3, 4, 8, 9, 12, 15, 16, 17, 20, 21, 24, 28, 29, 30, 31, 33, 34 (counting from 0)

has order 18, all row sums equal to 1, and S + 7I has rank 14 (exact elimination). So it represents 18 lines of angle arccos(1/7) spanning R^14. ∎

*An earlier construction.* The lower bound also follows from [GKMS]. Let C be a symmetric conference matrix of order 10 with one row and the corresponding column deleted, for instance the Paley matrix over F₉. By [GKMS, Lemma 5.12] its spectrum is (−3)⁴, 0, 3⁴. The tensor formula of [GKMS, Proposition 5.11] (stated there for two eigenvalues, but the computation is the same) gives the Seidel matrix I₁₈ + (C − I₉) ⊗ J₂ of order 18 with spectrum (−7)⁴, −1, 1⁹, 5⁴, that is, 18 lines in R^14. So neither half of Theorem 1.3 needs a new method.

The relative bound is attained at this angle by the 36 lines in R^21 above, by 50 lines in R^25 (Paley conference matrix over F₄₉), 64 in R^28 and 120 in R^35 (quadratic forms), and by 344 lines in R^43 [T]. These are classical: they are regular two-graphs, see [S, T] and, for the conference matrix, [GoS]. The program rebuilds the first four systems; for the 344 lines it uses only the parameters.

**Corollary 7.1.** Let X be a set of unit vectors in R^D whose pairwise inner products take only the values s > t, where s + t < 0 and (2 − s − t)/(s − t) = 7. Then |X| ≤ N_{1/7}(D+1). In particular |X| is at most 18, 29, 41, 68, 81, 89, 131, 164 for D = 13, 18, 22, 28, 30, 31, 35, 37.

*Proof.* Let cos²θ = 2/(2−s−t) ∈ (0,1) and lift x to (x cos θ, sin θ) ∈ R^{D+1}. The new inner products s cos²θ + sin²θ and t cos²θ + sin²θ have sum (s+t)cos²θ + 2sin²θ = 0 and difference (s−t)cos²θ = 2/7. So they are ±1/7. ∎

The lift is classical; [GY, proof of Theorem 1] attributes it to Delsarte, Goethals and Seidel [DGS].

**The condition s + t < 0.** The inequality |X| ≤ N_{1/7}(D+1) is false in general without it (Proposition 7.4), but the eight numerical bounds hold for either sign (Remark 7.2).

*Remark 7.2.* Suppose s + t ≥ 0 and (2−s−t)/(s−t) = 7, let G be the Gram matrix of X and n = |X|. The matrix B = (2G − (s+t)J)/(s−t) has diagonal 7 and off-diagonal entries ±1. Since B ≤ 2G/(s−t) as quadratic forms, B has at most D positive eigenvalues, and their sum is at least tr B = 7n. By the Cauchy–Schwarz inequality 49n² ≤ D·tr B² = Dn(n+48), so n ≤ 48D/(49−D) for D < 49. For D = 13, 18, 22, 28, 30, 31, 35, 37 this gives 17, 27, 39, 64, 75, 82, 120, 148, which is less than the respective bound in Corollary 7.1.

**Lemma 7.3.** N_{1/7}(d) ≤ 28d − 26 for every d ≥ 1.

*Proof.* Let n ≥ 2 lines be given in R^d. Fix a unit vector u on one of them and choose unit vectors on the others that have inner product 1/7 with u. Project these N = n − 1 vectors to the orthogonal complement of u and normalise. The inner products become (1/7 − 1/49)/(48/49) = 1/8 and (−1/7 − 1/49)/(48/49) = −1/6. Let A be the graph of the pairs with inner product −1/6. The Gram matrix H and its entrywise square are positive semidefinite:

 H = (1/8)J + (7/8)I − (7/24)A, H∘H = (1/64)J + (63/64)I + (7/576)A.

Let A′ be the compression of A to the orthogonal complement of the all-ones vector. The two conditions say that the eigenvalues of A′ lie between −81 and 3. Since rank H ≤ d − 1, the eigenvalue 3 has multiplicity at least (N−1) − (d−1) = N − d. Finally tr A′ = tr A − 1ᵀA1/N ≤ 0. If N > d, then 3(N−d) − 81(d−1) ≤ tr A′ ≤ 0, so N ≤ d + 27(d−1); this is also true if N ≤ d. Hence n ≤ 1 + d + 27(d−1) = 28d − 26. ∎

Linear bounds of this kind are known [GY, Theorems 3 and 10], and for large d the exact value is ⌊4(d−1)/3⌋ [JTYZZ, Theorem 1.2]. We include the lemma because its proof is short and its constant suffices for the next example.

**Proposition 7.4.** There is a set X of 11011 unit vectors in R^364 with inner products s = 1/4 and t = 0, so that (2−s−t)/(s−t) = 7 and s + t > 0, while N_{1/7}(365) ≤ 10194. So the condition s + t < 0 cannot be dropped in the first statement of Corollary 7.1.

*Proof.* The projective space PG(5,3) has (3⁶−1)/2 = 364 points. Each line has 4 points and any two points lie on exactly one line, so there are 364·363/12 = 11011 lines, and two different lines share at most one point. Let X consist of the characteristic vectors of the lines, divided by 2. These are unit vectors, and their inner products are 1/4 and 0. Lemma 7.3 with d = 365 gives 28·365 − 26 = 10194. ∎

## 8. Computation

The program `verify_equiangular.py` uses integers and rational numbers only.

*Lemmas.* It tests Lemma 2.1 on all switching classes of orders 4 to 6, Lemma 3.1 on those of orders 4 and 6, and Lemma 5.1, for both M₀ and M₁, on all Seidel matrices of order 5 and a sample of order 7.

*Lists.* It generates the lists of Lemma 2.3 by the two enumerations described there, compares them, and compares the monic factors of degree at most 3 with a third enumeration through discriminants. Roots are located by exact sign conditions: Sturm sequences evaluated at 0 and 1 themselves, and signs of elementary symmetric functions. No approximate end point is used.

*Coverage.* In the proofs for dimensions 19, 23, 29, 31, 32, 36 and 38 the program records every spectrum it has treated. It then requires that the recorded spectra are pairwise different and that they are exactly the spectra obtained from the second enumeration. Every other check records its cases in the same way, and their number and a digest are compared with fixed values.

*Other checks.* It verifies the polynomial identities and inequalities of Section 6, the full table for 8 ≤ d ≤ 43, the tables of Remark 6.2, the arithmetic of the derivations from [G] and [GKMS] in Section 1.2, both constructions of 18 lines, and the statements of Section 7.

*What is quoted.* The values N_{1/5}(d) for 14 ≤ d ≤ 23, the parameters of published systems at angles arccos(1/3) and arccos(1/5), the values N_{1/7}(10) and N_{1/7}(11), and the existence of 344 lines in R^43 serve only as consistency controls: no obstruction may apply to them. No bound depends on them. The systems of 36, 50, 64 and 120 lines are rebuilt entry by entry. The maxima of two-distance sets quoted in Section 1.2 are not used.

*Limits of the search.* The general routine behind the tables only treats defects up to 6 for even n and up to 4 for odd n. For larger defects it reports "not excluded", so this can make a table weaker but not wrong.

The proofs in dimensions 36 and 38 rely on the program for the enumeration of 44 and 32 exceptional factors; the other proofs can be checked by hand, apart from the rank computation in the first proof of Theorem 1.3.

## References

- [BY] A. Barg, W.-H. Yu, New bounds for spherical two-distance sets, Exp. Math. 22 (2013).
- [DGS] P. Delsarte, J. M. Goethals, J. J. Seidel, Spherical codes and designs, Geom. Dedicata 6 (1977), 363–388.
- [DLY] V. Djaljapayan, Z.-Q. Liao, W.-H. Yu, Extremal equiangular lines in fixed dimension and at a prescribed angle, arXiv:2611.34855 (2026); version 1: Real equiangular lines in dimensions 18–20 and sharp fixed-angle bounds.
- [G] G. R. W. Greaves, Equiangular line systems and switching classes containing regular graphs, Linear Algebra Appl. 536 (2018), 31–51; numbering as in arXiv:1612.03644.
- [GKMS] G. Greaves, J. H. Koolen, A. Munemasa, F. Szöllősi, Equiangular lines in Euclidean spaces, J. Combin. Theory Ser. A 138 (2016), 208–235; numbering as in arXiv:1403.2155.
- [GoS] J. M. Goethals, J. J. Seidel, Orthogonal matrices with zero diagonal, Canad. J. Math. 19 (1967), 1001–1010.
- [GPZ] G. Greaves, H. A. Phan, H. Zhu, Equiangular lines in dimension 19 and the lattice of a Seidel matrix, arXiv:2612.07140 (2026).
- [GS] G. R. W. Greaves, J. Syatriadi, Real equiangular lines in dimension 18 and the Jacobi identity for complementary subgraphs, J. Combin. Theory Ser. A 201 (2024), 105812; arXiv:2206.04267.
- [GSY1] G. R. W. Greaves, J. Syatriadi, P. Yatsyna, Equiangular lines in low dimensional Euclidean spaces, Combinatorica 41 (2021); numbering as in arXiv:2002.08085.
- [GSY2] G. R. W. Greaves, J. Syatriadi, P. Yatsyna, Equiangular lines in Euclidean spaces: dimensions 17 and 18, Math. Comp. 92 (2023), 1867–1903.
- [GY] A. Glazyrin, W.-H. Yu, Upper bounds for s-distance sets and equiangular lines, Adv. Math. 330 (2018), 810–833; numbering as in arXiv:1611.09479v1.
- [JP] Z. Jiang, A. Polyanskii, Forbidden subgraphs for graphs of bounded spectral radius, with applications to equiangular lines, Israel J. Math. 236 (2020).
- [JTYZZ] Z. Jiang, J. Tidor, Y. Yao, S. Zhang, Y. Zhao, Equiangular lines with a fixed angle, Ann. of Math. 194 (2021), 729–743; arXiv:1907.12466.
- [LS] P. W. H. Lemmens, J. J. Seidel, Equiangular lines, J. Algebra 24 (1973).
- [LY] Y.-C. R. Lin, W.-H. Yu, Saturated configuration and new large construction of equiangular lines, arXiv:1801.04502.
- [M] O. R. Musin, Spherical two-distance sets, J. Combin. Theory Ser. A 116 (2009).
- [S] J. J. Seidel, A survey of two-graphs, in: Colloquio Internazionale sulle Teorie Combinatorie (Rome, 1973), Tomo I, Accad. Naz. Lincei, Rome, 1976, 481–511.
- [T] D. E. Taylor, Regular 2-graphs, Proc. London Math. Soc. (3) 35 (1977), 257–274.
