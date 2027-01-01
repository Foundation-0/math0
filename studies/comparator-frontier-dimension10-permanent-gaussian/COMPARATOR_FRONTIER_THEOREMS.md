# Three exact finite results from ComparatorChallenges

The first two arguments prove the mathematical assertions in the quoted files. The third certifies a fixed operator and the two linear systems in a larger analytic construction. All proofs below are mathematical proofs with reproducible finite computations. The short Lean reductions are `uncompiled_source`. The verbatim upstream sources, including their own proof placeholders, appear in the appendix.

## Selection and scope

I scanned the paired sources from `openai/math` under `refs/ComparatorChallenges/`. The replay reads 504 Lean files (5,362,435 bytes) and 504 descriptors, checks that each of the 686 advertised theorem name suffixes occurs in its file and pins the entire scan by digest. This is a textual census. Ranking favors a direct implication for the actual statement, an exact independently testable certificate, then a sharp boundary or strengthening. No priority claim about earlier literature is intended.

| Rank | Target and precise statement lines | Result |
|---|---|---|
| 1 | `DimensionTenPair.lean:112-120` | Full pair, exact rank 80, sharp 18/19 transition, trace-preserving channel corollary in dimension 16 |
| 2 | `FourRowPermanent.lean:37-43` | Full inequality with explicit exponent, radius, stability gap and equality classification |
| 3 | `AtomicGaussian.lean:239-246` | Both inverse systems, sharp singular perturbations, spectral separation and failure of every diagonal weighted maximum contraction |

In the initial shortlist, a finite sign search for Littlewood leaves the all-large-length quantifier, a cut certificate for a graph leaves the uniform machine and time bound for algorithmic thin trees, and product-state calculations for amplitude damping leave unrestricted ensembles and operational capacity. Atomic Gaussian has two compulsory fixed inverses. The other two selections allow certificates for the complete finite assertions and stronger variants.

Run `python3 -I -B verify_comparator_frontier.py` from this directory. Exact algebra and integer enclosures carry the finite calculations. The arguments converting them to statements over infinite fields, continuous variables and arbitrary amplifications are given below.

## 1. DimensionTenPair

**Theorem.** The two prescribed maps satisfy `main_pair`. The Choi range is exactly the 80-dimensional intersection of 20 explicit hyperplanes described below. Its least nonzero matrix rank under tensor reshaping is two. Keeping any 19 hyperplanes gives a product-free space of largest possible dimension 81. Keeping any 18 gives precisely 48,620 projective product points. There is also a trace-preserving PPT channel on 16 dimensions whose square fails to be entanglement breaking.

### Coordinates, hypotheses and complete positivity

There are no free input hypotheses in the theorem. The two equalities to fixed maps exclude choosing more convenient witnesses. The matrices act on complex columns with the ordered pairs of the source. Transpose is linear, whereas the adjoint conjugates. The Choi index is input first. The range test concerns **all complex** product vectors, including arbitrary unnormalized factors, and one may take the zero preimage for the zero product. Separability allows any finite number of PSD terms. The zero map is excluded by the nonzero condition on the composite Choi matrix. Neither trace preservation nor a basis change is implicit.

Let \(B_i\) be the four real integer blocks in the source and let \(C_a\) be the \(4\times4\) matrix with entry \((u,i)\) equal to \((B_i)_{au}\). For the pencil map \(P\) and matrix units we have
\[
 P(A)=\sum_{a=0}^5 C_a A C_a^*,\qquad P(E_{ij})=B_i^t B_j.
\]
All 16 products are symmetric by exact multiplication. Hence \(P\circ T=P=T\circ P\) for ordinary transpose \(T\). Let \(S,W\) denote the given symmetric and exterior isometries, \(J\) the first-six inclusion and \(H\) the real symmetric orthogonal Hodge matrix. Write
\[
 F(A)=W^*(P\otimes P)(SAS^*)W,\quad
 G(B)=F^*(HBH^*),\qquad \operatorname{Ad}_L(X)=LXL^*,
\]
where the star on a map is the Hilbert–Schmidt adjoint with the source's matrix-unit convention. The tensor formula follows by expanding all four indices on matrix units. Both isometries are real, so \(F\circ T=F=T\circ F\) by the two pencil identities. Since \(T\) is self-adjoint for the Hilbert–Schmidt pairing, the same two transpose identities hold for \(F^*\) and then for \(G\). Consequently the source maps are precisely \(\operatorname{Ad}_J\circ F\) and \(G\circ\operatorname{Ad}_{J^*}\). In particular their composition is \(GF\), since \(J^*J=I_6\).

These are complex linear Kraus sums. Compression, tensoring, composition and taking the Hilbert–Schmidt adjoint respectively compose, tensor, multiply and adjoint the Kraus matrices, as follows by multiplying matrix units. At every allowed ancilla size each summand amplifies to conjugation by \(I_k\otimes L\), hence preserves PSD. Output transposition fixes each of the two maps, since \(J\) is real. This proves both PPT assertions for every positive \(k\).

### Integer Kraus certificate

For \(a<b\) in \(0,\ldots,5\), let \(X_{ab}\) have six rows \(u<v\) and ten columns \(i\le j\). Define
\[
 d_{ab}(i,j;u,v)=(B_i)_{au}(B_j)_{bv}-(B_i)_{av}(B_j)_{bu},
\qquad
 (X_{ab})_{uv,ij}=d_{ab}(i,j;u,v)+\mathbf1_{i\ne j}d_{ab}(j,i;u,v).
\]
Let \(D\) be diagonal with entries 1 for \(i=j\) and \(\sqrt2\) otherwise. In the 36 ordered Kraus terms \(W^*(C_a\otimes C_b)S\), equal indices give zero, interchange changes sign and a term with \(a<b\) equals \(X_{ab}D^{-1}/\sqrt2\). This uses both the exterior normalization and the normalization of the symmetric off-diagonal columns. Combining opposite orders leaves the 15 Kraus matrices \(K_r=X_rD^{-1}\) for \(F\). Thus \(GF\) has 225 Kraus matrices
\[
 L_{rs}=D^{-1}X_r^t H X_sD^{-1}.
\]
With input index first, the Choi matrix is the sum of outer products of vectors with entries \((L_{rs})_{ba}\) at \((a,b)\). Its kernel is their common Hermitian orthogonal complement by the sum of squares formula. Its range is their span. Transposing merely exchanges \(r,s\).

The following ranks use ordinary row reduction modulo 5. A nonzero minor modulo 5 is nonzero over the rationals, and stays so over the complex numbers. Invertible row or column scalings do not affect dimension.

| Matrix built from the source blocks | Size | Rank modulo 5 |
|---|---|---:|
| flattened \(X_r\) | 15 by 60 | 15 |
| stacked \(X_r\) | 90 by 10 | 10 |
| stacked \(X_r^t\) | 150 by 6 | 6 |
| flattened \(X_r^t H X_s\) | 225 by 100 | 80 |
| control with \(I_6\) in place of \(H\) | 225 by 100 | 100 |

Here and below the verifier generates the entries from the actual Lean integer literal. The last row shows the full product obstruction disappears under that substitution. In fact changing the sign of any one of the six nonzero entries of \(H\) preserves orthogonality and also gives rank 100 modulo 5 in each of the six trials. For these nonsymmetric replacements the composite uses the transposed complement when taking the adjoint. Transposing it permutes the six trials. Flipping just the leading 6 in \(B_0\) changes the two cross entries \((0,1),(1,0)\) of \(B_0^t B_2\) to \(-36,36\), breaking the transpose argument. Even the modified pencil fails output-transposed complete positivity. Write \(A\) for the altered \(B_0^tB_2\) and \(v=(1,-1,0,0)^t\). On the Choi blocks 0 and 2 after output transpose, take the column \((-A^t v/36,v)\). The top-left block is \(36I\), the top-right block is \(A^t\), and the quadratic form is \(\|B_2v\|^2-\|A^tv\|^2/36=80-188=-108\).

### A set of 20 points and a small Galois certificate

Put \(t=(1,x,y,z)\), \(B(t)=\sum_{i=0}^3 t_i B_i\). We need points at which the 15 maximal minors vanish. The following construction certifies them without approximate coordinates.

1. Expand each four-row determinant by its 24 permutations. Index the 35 columns by the monomials of degree at most four in \(x,y,z\), in increasing degree and then by lexicographic order of the sorted variable lists. In particular the first 20 have degree at most three. Exact elimination on the last 15 columns gives \([A\mid I_{15}]\). Replace each degree-four monomial by the corresponding row of \(-A\) on the first 20 columns.
2. Let \(M_x,M_y,M_z\) act on row vectors by multiplying each of the 20 basis monomials by that variable and applying the replacement when needed. The verifier checks all three commutators vanish and the 15 input relations reduce to zero. With \(e\) the constant monomial, \(e m(M)\) runs through the unit rows for the 20 basis monomials. For each original minor \(h\), \(e h(M)=0\). Commutation lets us multiply this identity by every basis monomial, so \(h(M)=0\) as an operator.
3. The row matrix \(V=(eM_x^j)_{0\le j<20}\) has a verified rational inverse. Put \(c=eM_x^{20}V^{-1}\) and \(f(X)=X^{20}-\sum_{j<20}c_j X^j\). Cyclicity shows that \(f\) is the minimal polynomial and that every commuting matrix is a polynomial in \(M_x\). Indeed, match its first row by a unique polynomial of degree below 20, then commute through the rows of \(V\). Denote the polynomials for \(M_y,M_z\) by \(Y,Z\).
4. The coefficients of the monic \(f\) reduce at the three indicated primes. Here are the exact residues in ascending degree, including the leading 1.

```text
13   8  5  6  4 12  2  3  9  7  2  6 10  3  3  4  7 11  6  1  4  1
19   5  9  0 10  4 14 11 18 15 13 15 17  5  7  7 17  1  7 12 17  1
41  36 24 12  2 33  4  4  4 32  6 26  9 19 27 37  4 32 32 22  6  1
```

For prime \(p\), iterate \(g\mapsto g^p\bmod f\) starting with \(X\). At step \(j\), the degree of \(\gcd(f,g-X)\) counts exactly the distinct roots fixed by the \(j\)-th Frobenius power. Indeed \(X^{p^j}-X\) has derivative \(-1\), and raising to the \(p\)-th power permutes the finite root set in a splitting field. Subtract the sizes of all earlier cycles whose lengths divide \(j\), and divide by \(j\) to get the number of new cycles. The outputs are respectively \((1,19),(2,3,15),(20)\). Each accounts for all 20 degrees, proving squarefreeness. In particular \(f\) has distinct complex roots.

**Why these permutations act in characteristic zero.** Here is the reduction argument in detail. Let \(r_1,\ldots,r_{20}\) be the roots in their splitting field \(K\) over the rationals and \(\Gamma\) the group of rational automorphisms. Its fixed elements are rational. Indeed any conjugate of an element gives an embedding on its simple subfield, extended to the splitting field by adjoining successive roots and choosing a root of each transported minimal polynomial. The image permutes the roots of \(f\) and is all of \(K\). In characteristic zero irreducible polynomials have distinct roots, proving the fixed-element assertion.

For a prime in the table, let \(U\) be the rationals with denominator prime to \(p\). The ring \(B=U[r_1,\ldots,r_{20}]\) is finite over \(U\) by monicity. Every element satisfies a monic equation over \(U\), by applying the determinant identity for multiplication on a finite generating list containing 1. A rational number satisfying such an equation belongs to \(U\), since a negative \(p\)-valuation would give the leading term strictly smallest valuation. Thus \(1/p\notin B\). Reduce \(B\) modulo a maximal ideal above \(p\) (the nonzero finite ring \(B/pB\) has one). The reduced roots are distinct by the table. The product of squared root differences, up to sign the discriminant, belongs to \(U\) by invariance and integrality and is a unit there by this reduction. Hence every root difference is a unit in \(B\).

Use the cardinal polynomials \(l_j(X)=\prod_{k\ne j}(X-r_k)/(r_j-r_k)\). The polynomial
\[
 T(X_1,\ldots,X_{20})=\sum_{\sigma\in\Gamma}\prod_i l_{\sigma(i)}(X_i)
\]
has coefficients in \(B\) fixed by \(\Gamma\), hence in \(U\). It takes value 1 on the ordered root tuple. After reduction its coefficients are in the prime field, so it also takes value 1 on the componentwise \(p\)-th powers. The reduced cardinal polynomials select precisely one possible permutation, which must therefore occur in \(\Gamma\). This proves the required lifting of cycle types.

A 20-cycle gives transitivity. A 19-cycle makes a point stabilizer transitive on the other points, hence the action is doubly transitive. The 15th power of a permutation of type \((2,3,15)\) is a transposition. Its conjugates give every transposition, so \(\Gamma=S_{20}\).

Now set \(t_j=(1,r_j,Y(r_j),Z(r_j))\). Each maximal minor vanishes there since its substituted polynomial annihilates \(M_x\) and thus is divisible by \(f\). The evaluations of our 20 basis monomials form an invertible matrix. A relation would give a substituted polynomial vanishing at every root, hence divisible by \(f\), contradicting the independent unit rows after application to \(e\). In particular the first ten monomials, of degree at most two, give rank ten. Some ten-point evaluation determinant is nonzero. All \(\binom{20}{10}=184756\) such determinants are nonzero by the full permutation action, since the polynomial coordinates have rational coefficients. This argument certifies complex linear independence, including for coefficients outside the splitting field.

### The sharp product threshold and entanglement

Let \(m(t)=(t_i t_j)_{i\le j}\) in the source order and \(q(t)=Dm(t)\). Then \(K_{ab}q(t)\) is the ordered vector of two-row exterior coordinates of rows \(a,b\) of \(B(t)\). For row pairs \((a,b),(c,d)\) the bilinear pairing through \(H\) is the determinant of the four rows in that order, by expansion with complementary column pairs and signs \((+,-,+,+,-,+)\). Repeated rows give zero. Consequently the range lies in
\[
 \mathcal L=\{M\in\mathbb C^{10\times10}: q(t_j)^t M q(t_j)=0\quad (1\le j\le20)\}.
\]
The testing transpose is **bilinear**, with no conjugation. The 20 evaluations are linearly independent because products of two entries of \(q\) span every dehomogenized monomial of degree at most three, whose evaluations were proved independent. Thus \(\dim\mathcal L=80\). The modular lower bound proves equality with the range and in particular nonzero Choi matrix.

A nonzero product \(u v^t\) requires the zero sets of \(u^t q\) and \(v^t q\) to cover every retained point. Each can contain at most nine by the ten-point determinant property. Any 19 tests therefore exclude it. For 18 tests the two sets must be complementary sets of nine. Each nine gives a unique projective factor by rank nine and has no further zeros. The ordered choices give exactly \(\binom{18}{9}=48620\) distinct projective products, since a rank-one matrix determines its ordered factor lines. In the full intersection every alternating matrix is allowed, for instance \(E_{01}-E_{10}\) of rank two. This proves the minimum rank assertion.

For completeness, no space of codimension \(r<19\) can exclude all products. Form the graded subalgebra of \(\mathbb C[u_1,\ldots,u_{10},v_1,\ldots,v_{10}]\) generated in degree one by \(u_i v_j\). Its degree-\(d\) dimension is \(\binom{d+9}{9}^2\), by independent bidegree \((d,d)\) monomials. Quotient by the \(r\) linear forms defining the space. If no nonzero product solves them, every generator in the quotient is nilpotent. Otherwise inverting that generator gives a nonzero finitely generated complex algebra admitting a homomorphism to \(\mathbb C\). The resulting nonzero matrix satisfies all two-row two-column minor relations and hence is a product.

Take a maximal ideal (unions of chains of proper ideals are proper) and pass to its residue field. Choose a maximal algebraically independent subset of its finite algebra generators. The other generators are algebraic over the corresponding rational function field. Invert one nonzero polynomial clearing all denominators of their monic equations. The field is then finite integral over that localized polynomial ring, by the same finite-module argument as above. A subring over which a field is integral is a field, by applying the monic equation for the inverse of each nonzero element. If there were a variable, some linear polynomial in it would not divide the one inverted polynomial, and could not be a unit. Thus there are no variables, and algebraic closedness gives residue field \(\mathbb C\).

Nilpotence of all finitely many generators forces the quotient to vanish in all high degrees. Thus in the original algebra every sufficiently high degree is the sum of the \(r\) forms times the preceding degree. For \(r=0\) this is already impossible. For \(r\ge1\), iteration bounds the degree-\(d\) dimension by a constant times \(\binom{d+r-1}{r-1}\) by counting products of the forms times a fixed lower degree. Growth of degree 18 forces \(r\ge19\). Our 19-test space attains dimension 81.

Finally take ancilla 10 and the PSD input \(\Omega\Omega^*\), \(\Omega=\sum_i e_i\otimes e_i\). Amplification gives exactly the Choi matrix. A nonzero separable PSD matrix has a nonzero product vector in its range. Indeed diagonalize each PSD factor and expand into positive rank-one product terms, whose vectors span the range by the kernel argument above. This contradicts product exclusion and proves the requested failure of entanglement breaking.

### Trace-preserving strengthening

The two stacked ranks imply \(F^*(I_{6})>0\) and \(F(I_{10})>0\), since their quadratic forms are sums of squared norms with trivial common kernels. Let \(D_0=G^*(I_{10})=HF(I_{10})H^*>0\). Then \(F^*(D_0)>0\) by bounding \(D_0\) below by a positive multiple of the identity. With \(S_0=F^*(D_0)^{-1/2}\), define
\[
 G'=G\circ\operatorname{Ad}_{D_0^{-1/2}},\qquad
 F'=\operatorname{Ad}_{D_0^{1/2}}\circ F\circ\operatorname{Ad}_{S_0}.
\]
Positive square roots here use ordinary spectral decomposition. Both adjoints send the identity to the identity, exactly trace preservation. Conjugating before or after a PPT map preserves PPT, since output transpose changes the output conjugating matrix to its entrywise conjugate. The middle operators cancel and \(G'F'=GF\circ\operatorname{Ad}_{S_0}\). Its Choi range is obtained by the invertible local operator \(S_0^t\otimes I\), by transposing the input action on \(\Omega\). Rank 80 and product exclusion survive.

On \(\mathbb C^{10}\oplus\mathbb C^6\), discard off-diagonal blocks and send diagonal blocks \((A,B)\) to \((G'(B),F'(A))\). This is a sum of real coordinate compressions and inclusions around PPT maps, and is trace preserving. The square restricted to the first block realizes \(G'F'\). If the square were entanglement breaking, restricting the input and compressing the output would preserve separability term by term, a contradiction. One can extend to every higher dimension by measuring each extra coordinate separately and returning its own diagonal mass.

**NO_FORCED_LINK.** This proves the fixed mathematical pair statement and the stated channel construction. No inference to minimal channel dimension, arbitrary pairs, or a checked Lean proof is used. The 81 bound concerns complex linear subspaces of ten-by-ten matrices.

A finite reduction after the definitions (`uncompiled_source`) captures the obstruction as soon as the two zero-set bounds are supplied.

```lean
namespace OAI.DimensionTen

theorem noCoverOfNineteen (A B C : Finset (Fin 20))
    (hA : A.card ≤ 9) (hB : B.card ≤ 9) (hC : 19 ≤ C.card) :
    ¬ C ⊆ A ∪ B := by
  intro h
  have h₁ := Finset.card_le_card h
  have h₂ := Finset.card_union_le A B
  omega

end OAI.DimensionTen
```

## 2. FourRowPermanent

**Theorem.** Take \(p=79/40\) and \(\varepsilon=1/2000\). The inequality holds even for total variation at most \(\varepsilon\). If no row vanishes, divide each row by its uniform root mean square to obtain rows \(u_i\), and set
\[
 D_i=\mathbb E(u_i-1)^2,\qquad D=\sum_i D_i,
\]
where \(\mathbb E\) is the four-site uniform mean. For these normalized rows the right side minus the left side is at least \(3D/2000\). Equality in the original permanent inequality occurs exactly when some row is identically zero or all rows are constant.

**Hypothesis audit.** The law is on all 24 permutations. The site norm uses a divisor of 4. The permutation expectation already includes its probability weights. The displayed exponent lies strictly between \(4/3\) and 2. Summing the four marginals at one site forces total mass one. Also each negative deviation from the uniform mass is bounded by total variation when the total mass is one. In this radius all masses are therefore positive, even if positivity is omitted. Uniform measure \(U\) works. If \(C\) is uniform on the four cyclic shifts, \((1-\varepsilon)U+\varepsilon C\) also has uniform marginals, with total variation \(1/2400\). Thus the neighborhood allows nonuniform laws. There is no independence assumption on site images.

An identically zero row makes both sides zero, since \(p>0\). Otherwise normalization is legitimate by positive homogeneity on nonnegative inputs. Each entry then lies in \([0,2]\), with \(\mathbb E u_i^2=1\) and \(\mathbb E u_i\ge 1/2\) since \(u_i^2\le2u_i\). Thus \(0\le D_i=2-2\mathbb E u_i\le1\).

### Uniform slack

Group the first two rows \(u,v\) and let
\[
 F_{ij}=(u_i v_j+u_j v_i)/2,\quad i<j,\qquad
 a=\mathbb E uv,\quad w=\mathbb E(uv-1)^2 .
\]
Here subscripts on \(u,v\) refer to sites. Put \(\mathbb E_2\) for the six-pair mean. Direct expansion gives
\[
 24\mathbb E_2 F^2=\Big(\sum_i u_i^2\Big)\Big(\sum_i v_i^2\Big)
                   +(u\cdot v)^2-2\sum_i u_i^2 v_i^2,
\quad
 3(1-\mathbb E_2 F^2)=1-a^2+\operatorname{Var}(uv)=2a(1-a)+w .
\]
We have \(0\le a\le1\) by nonnegativity and Cauchy–Schwarz. If \(a\le1/2\), the last expression is at least \(3/4\), hence at least \(3(D_u+D_v)/8\). Otherwise use
\[
 D_u+D_v\le \mathbb E(u-v)^2+2w=2(1-a)+2w.
\]
Indeed \((u-1)(v-1)\le(uv-1)^2\) pointwise. Opposite sides of 1 give a nonpositive left side, and on the same side \(|uv-1|\) dominates both deviations. Thus for \(a>1/2\) the expression is at least \((D_u+D_v)/2\). In both cases \(\mathbb E_2 F^2\le1-(D_u+D_v)/8\).

Given the unordered first two images of a uniform permutation, the two orders on that pair and the two orders on its complement are jointly uniform on four choices. With \(G\) the analogous function for the other rows, the uniform permanent is the pair mean of \(F_I G_{I^c}\). Apply \(2xy\le x^2+y^2\) and the complementary-pair bijection. The result is at most \(1-D/16\).

### Marginal cancellation and the exponent

Write each entry as \(1+h_i\), \(|h_i|\le1\). In the expectation against \(\nu-U\), the constant and all four linear terms vanish by the marginals. For a product on \(k\ge2\) selected rows, its absolute value is at most the mean of their squared deviations. This follows from the geometric mean bound and \(|h_i|\le1\). Each row's total coefficient in the eleven bounds is \(3/2+3/3+1/4=11/4\). Since each pointwise square is at most \(4D_i\), the change is bounded by \(22\operatorname{TV}(\nu,U)D\), including the factor two in the definition of variation.

Put \(\delta=2-p=1/40\). On \([0,2]\) we have
\[
 t^p\ge t^2\big[1-2\delta(\sqrt t-1)\big].
\]
At zero this is immediate. For positive \(t\) take \(x=t^{1/40}\) and use the exact identity
\[
 20-21x+x^{21}=(1-x)^2\sum_{j=0}^{19}(20-j)x^j .
\]
Multiplication by \(x^{79}/20=t^p/20\) gives the difference \(t^p-21t^2/20+t^2\sqrt t/20\), since \(x^{80}=t^2\) and \(x^{100}=t^2\sqrt t\). Moreover
\[
 2t^2(\sqrt t-1)=\frac{t^2-1}{2}
   +(t-1)^2\left(t+\frac12-\frac{t^2}{(1+\sqrt t)^2}\right).
\]
The bracket is at most \(t+1/2-4t^2/25\) since \(\sqrt2<3/2\). This quadratic is increasing through 2, where its value is \(93/50<2\). Averaging now gives \(\mathbb E u_i^p\ge1-D_i/20\). Also \(\mathbb E u_i^p\le1\) by concavity of \(s^{p/2}\) on nonnegative reals (the tangent at 1 majorizes it). Taking the \(1/p\)-power can only increase this mean. Multiplying the four nonnegative lower bounds gives at least \(1-D/20\) by repeated use of \((1-a)(1-b)\ge1-a-b\) for nonnegative deficits.

Combining the bounds gives the gap
\[
 \left(\frac1{16}-22\operatorname{TV}(\nu,U)-\frac1{20}\right)D
 \ \ge\ \frac3{2000}D.
\]
For nonzero rows, equality therefore requires \(D=0\), and such rows are constant. Direct substitution gives the converse.

### Matched failures

* Drop the marginals. Let \(h=1/4000\), \(\nu=(1-h)U+h\delta_{\rm id}\), with total variation \(23/96000\). Let just the first row be \(1+h\mathbf1_{\{0\}}\), the others 1. The expectation is \(1+h(1+3h)/4\). Its square exceeds \(1+h/2+h^2/4\), the squared root mean square and hence an upper bound for the squared \(p\)-norm. The same difference is positive for arbitrarily small positive \(h\).
* Drop the radius. For the four rows \(f_i(j)=\mathbf1_{i=j}\), the cyclic law gives \(1/4>4^{-160/79}\). Its total variation is \(5/6\).
* Merely requiring an exponent between \(4/3\) and 2 does not suffice for every exponent there. The same rows under \(U\) force \(1/24\le 4^{-4/p}\), or \(p\ge 4\log 4/\log 24\). At \(87/50\) this fails by \(4^{200}>24^{87}\). At \(4/3\) the right side is \(1/64\).
* Nonnegativity matters for the displayed power convention. Two constant rows \(-1\) and two constant rows 1 give expectation 1. Under real power defined by the real part of the principal complex power on negative bases, \((-1)^p=\cos(\pi/40)\) lies strictly between zero and one, giving a smaller product of row expressions.

**NO_FORCED_LINK.** The estimates prove the full existential mathematical assertion. They supply a sufficient radius and exponent. Neither optimality nor an extension to other row counts follows.

The final arithmetic reduction after the definitions is `uncompiled_source`.

```lean
namespace OAI.FourRow

theorem stabilityGap (lhs rhs D T : ℝ) (hD : 0 ≤ D) (hT : T ≤ 1 / 2000)
    (hu : lhs ≤ 1 - D / 16 + 22 * T * D)
    (hl : 1 - D / 20 ≤ rhs) :
    lhs + 3 * D / 2000 ≤ rhs := by
  nlinarith [mul_le_mul_of_nonneg_right hT hD]

end OAI.FourRow
```

## 3. AtomicGaussian

### Finite theorem · stability, sharp perturbations and an obstruction to diagonal scaling

Use exactly the real matrix `Construction.R` in the displayed coordinates. Write
\(J(a)=(a/10^{12},(a+1)/10^{12})\). The spectral radius of \(R\) is a simple positive eigenvalue in \(J(905528145901)\). All 19 other eigenvalues, counted with multiplicity, have modulus below \(7/10\). For \(M_s=I-sR\) and the maximum absolute row sum norm, the following entries give the **indices** of the intervals \(J\).

| \(s\) | \(\det M_s\) | \(\|M_s^{-1}\|_\infty\) | unique maximizing row, zero based |
|---|---:|---:|---:|
| \(+1\) | 168940628021 | 16076884478948 | 1 |
| \(-1\) | 582345233154 | 8162709068554 | 3 |

For each sign, the exact distance in this norm to a real singular matrix is \(1/\|M_s^{-1}\|_\infty\), attained by changing just the indicated column of \(M_s\). Let \(D_w=\operatorname{diag}(w)\) for \(w_i>0\). Even optimizing over all such weights gives
\[
 \frac{106058479}{10^8}
 < \inf_{w>0}\|D_w^{-1} R D_w\|_\infty
 < \frac{106058481}{10^8}.
\]
Thus this entire class of contraction arguments fails despite strict spectral stability.

### Audit and proof

The hypothesis \(0<\alpha\) admits e.g. \(1\), where the atomic clause is active. Only that clause requires \(1\le\alpha\). The matrix itself is constant. For \(\alpha\ge1\), \(0<b=\sqrt3/2<1\) and \(h=17/50<1\) give \(\alpha/b-h>0\), so \(z=\texttt{gaussianZ}(\alpha)>0\). The certificate also checks all ten \(Q(n)>0\), in particular the one needed for \(Q(1)z e^{1/z}>0\). These checks avoid relying on totalized division by zero.

**Reconstructing the operator.** All coordinate indices start at zero. Put \(r=(0,1,3,4,7,9,12,13,16,19,21,25,27,28,31)\), \(w_a=e^{i\pi r_a/18}\), \(F_a=-w_a+2X-\overline{w_a}X^2\), \(P_*=\prod_a F_a\) and \(B_a=\prod_{j\ne a}F_j\). The 20 columns before applying the jets are the coefficient vectors, padded to degree 30, of
\[
 4\kappa^2 X B_a,\qquad i\kappa(w_a-\overline{w_a}X^2)B_a,
 \quad a=1,\ldots,10,\qquad \kappa=\pi/36.
\]
The factor \(X\) comes from `cShiftPolynomial`. The restriction to columns 2 through 21 of `fullJetMatrix` excludes the origin pair and column 22. Hence both wave parameters equal \(H=27/50\). No orthogonality, independence or symmetry of this coordinate system is assumed.

For node \(n=r_a\), set \(t_j=(j-15)/18\), \(f_j=i\pi t_j\) and
\[
 W_k=\Re\sum_{j=0}^{30} [X^j]P_*\, f_j^k e^{nf_j},
 \qquad Q=W_2/2,\qquad D=W_3/(6Q).
\]
Write \(d=H^2+t_j^2\), \(L=4/(3d)\), \(u=\pi(H-HL)-i\pi t_j L\), \(V=(H+it_j)e^{nu}/(bd)\). Here \(u=i\pi\,\texttt{zeta}(H,H,t_j)\). The consecutive rows at \(n\) act on a coefficient vector by taking the real part of the sum of its entries times, respectively, \(-V/Q\) and \(V(D-u)/Q\), with no conjugation. These are exactly the loops in `ag_matrix`.

**Integer certificate.** The following finite inequalities can be reproduced by calling `verify_atomic()`. Each range operation encloses the actual value by induction. Endpoints are integers in units \(1/S\) for \(S=2^{512}\). Addition is exact, multiplication uses the four corner products rounded out and inversion on a one-sign interval uses the reciprocals of the reversed endpoints rounded out. Complex rectangles use the real arithmetic componentwise with the complex product rule. For \(\sqrt3\), bracket \(S\sqrt3\) by the integer square root of \(3S^2\) and its successor.

For \(a=\arctan(1/5)\), \(c=\arctan(1/239)\), doubling gives \(\tan(2a)=5/12\), \(\tan(4a)=120/119\), hence \(\tan(4a-c)=1\) with \(0<4a-c<4/5<\pi/2\). Thus \(\pi=16a-4c\). The alternating series through 120 terms for each arctangent, from integrating the geometric series for \((1+x^2)^{-1}\), has a positive remainder at most \(1/(241\cdot5^{241})<1/S\). For each complex exponential the code checks \(|\Re(z/4096)|+|\Im(z/4096)|\le1/8\). Horner evaluation through degree 69 has tail in modulus at most \(2/(8^{70}70!)<1/S\) by geometric comparison. Enlarge both coordinates by one unit, then square 12 times.

**Determinant and inverse.** Let \(p(x)=\det(xI-R)=\sum_{k=0}^{20} c_k x^{20-k}\) and \(\operatorname{adj}(xI-R)=\sum_{k=0}^{19} B_k x^{19-k}\). The adjugate identity gives \(B_0=I\), \(B_k=RB_{k-1}+c_k I\) through \(k=19\), and \(RB_{19}+c_{20}I=0\). Differentiating the determinant by multilinearity gives \(p'=\operatorname{tr}(\operatorname{adj}(xI-R))\). Taking traces in the recurrence therefore gives \(c_k=-\operatorname{tr}(RB_{k-1})/k\) for \(1\le k\le20\). The code evaluates both adjugates by Horner's rule along this recurrence. Even dimension gives \(\det M_s=p(s)\), and \(M_s^{-1}=s\operatorname{adj}(sI-R)/p(s)\). The table uses strict tests on the resulting intervals, comparing the lower bound of the indicated absolute row sum with every other upper bound.

If \((M_s+E)x=0\) for \(x\ne0\), then \(\|x\|_\infty\le\|M_s^{-1}\|_\infty\|E\|_\infty\|x\|_\infty\). For equality, let \(y\) be the column of signs of entries in maximizing row \(i\) of \(M_s^{-1}\), choosing \(+1\) at zeros. Then \(x=M_s^{-1}y\) has \(x_i=\|M_s^{-1}\|_\infty>0\), and \(E=-ye_i^T/x_i\) attains the lower bound.

**Spectral count.** Set \(q_0(X)=10^{20}p(7X/10)\) and \(q_{j+1}(X^2)=q_j(X)q_j(-X)\). Each step squares every root, retaining multiplicity. For \(g=q_2\), the checked strict inequality is
\[
 10|[X^{19}]g| > 11\sum_{j\ne19}|[X^j]g|.
\]
This gives exactly 19 roots inside the unit circle. Indeed, multiply the remaining terms by a real parameter varying from zero to one. No polynomial on this path vanishes on the circle by the triangle inequality. For each such polynomial \(F\), the integral of \(F'/F\) around the circle divided by \(2\pi i\) counts interior roots with multiplicity. This follows by factoring and integrating each \(1/(z-a)\) by its uniformly convergent geometric series on the circle for \(|a|<1\) or \(|a|>1\). The integral is continuous and integer valued throughout the path, starting at 19. Pulling back the two squarings and scaling proves the count for \(p\). At the two endpoints of \(J(905528145901)\) the certified signs of \(p\) are respectively negative and positive. The intervening real root accounts for the entire remaining multiplicity.

**Negative control.** Write \(A_{ij}=|R_{ij}|\) and \(v=A^{25}\mathbf1\). The verifier checks \(v_i>0\) and that each of the 20 ratios \((Av)_i/v_i\) lies strictly between the stated bounds. The weighted norm is \(\max_i(Aw)_i/w_i\), so \(w=v\) proves the upper bound. For any \(w>0\), choose \(i\) minimizing \(w_i/v_i\). Then \(Aw\ge(w_i/v_i)Av\) entrywise, giving a uniform lower bound by the minimum of the 20 ratios. Erasing signs in a majorant loses precisely the cancellations needed here.

**Consequence for the source.** Positivity of both determinants gives both `IsUnit` conjuncts. Multiplication by the actual inverses in `Uplus` and `Uminus` proves both displayed systems, with unique solutions. Even the coefficient constraints preceding the identity for \(f\) are jointly feasible. Take both tails and both corrections zero, the prescribed constants, and the finite coordinates equal to the indicated matrix products with `actualParameter`. The first two rows use only column 1, whose parameter is exactly 1, giving \(11/25\) and 0 as required. The two smallness inequalities are then strict.

**NO_FORCED_LINK.** This settles the fixed matrix conditions. It does not produce coefficients realizing a Schwartz function with the required Fourier, contact and pointwise inequalities. The construction is only required for \(\alpha\ge1\), whereas the minorant claim ranges over all positive \(\alpha\).

Lean 4 reduction after the source definitions (`uncompiled_source`). The two determinant inputs below are weaker than the certified bounds.

```lean
namespace OAI.AtomicTriangular.Construction

theorem finiteSystemsOfDet
    (hm : IsUnit (1 - R).det) (hp : IsUnit (1 + R).det) :
    IsUnit (1 - R) ∧ IsUnit (1 + R) ∧
    (1 - R) * Uplus = Yf + R0 * (gamma 1 + gamma 0) ∧
    (1 + R) * Uminus = Yf + R0 * (gamma 1 - gamma 0) := by
  refine ⟨Matrix.isUnit_iff_isUnit_det.mpr hm,
    Matrix.isUnit_iff_isUnit_det.mpr hp, ?_, ?_⟩
  · rw [Uplus, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hm, Matrix.one_mul]
  · rw [Uminus, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hp, Matrix.one_mul]

end OAI.AtomicTriangular.Construction
```


## Appendix · Verbatim source statements and all definitions

`refs/ComparatorChallenges/DimensionTenPair.lean:1-125`

```lean
import Mathlib

namespace OAI

noncomputable section
open scoped Matrix ComplexOrder
open Matrix Complex
namespace DimensionTen

def blocksZ : Fin 4 → Matrix (Fin 6) (Fin 4) ℤ :=
  ![ ![ ![6,0,0,0], ![0,6,0,0], ![0,0,6,0], ![0,0,0,6], ![0,0,0,0], ![0,0,0,0] ],
     ![ ![-12,0,0,0], ![0,-6,0,0], ![0,0,6,0], ![0,0,0,12], ![-6,0,6,6], ![-6,-6,6,0] ],
     ![ ![0,6,-2,0], ![6,6,0,2], ![-2,0,10,0], ![0,2,0,24], ![0,0,0,6], ![0,-6,6,-6] ],
     ![ ![0,0,-4,-3], ![0,-2,-3,-4], ![-4,-3,11,6], ![-3,-4,6,25], ![6,6,0,0], ![0,-6,6,6] ] ]

def blocks (i : Fin 4) : Matrix (Fin 6) (Fin 4) ℂ :=
  (blocksZ i).map (Int.castRingHom ℂ)

def pencilMap (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, A i j • ((blocks i)ᵀ * blocks j)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsComplexLinear {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  (∀ A B, F (A + B) = F A + F B) ∧
  (∀ (c : ℂ) A, F (c • A) = c • F A)

def amplify {a b : ℕ} (F : Mat a → Mat b) (k : ℕ)
    (X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ) :
    Matrix (Fin k × Fin b) (Fin k × Fin b) ℂ :=
  fun u v => F (fun i j => X (u.1, i) (v.1, j)) u.2 v.2

def CompletelyPositive {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    X.PosSemidef → (amplify F k X).PosSemidef

def PPT {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  IsComplexLinear F ∧ CompletelyPositive F ∧
    CompletelyPositive (fun X => (F X)ᵀ)

def separable {a b : ℕ} (X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ∃ r : ℕ, ∃ A : Fin r → Mat a, ∃ B : Fin r → Mat b,
    (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧
    X = ∑ i, Matrix.kronecker (A i) (B i)

def EntanglementBreaking {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  CompletelyPositive F ∧
  ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    X.PosSemidef → separable (amplify F k X)

def choi {a b : ℕ} (F : Mat a → Mat b) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
  fun u v => F (Matrix.single u.1 v.1 1) u.2 v.2

def tensorMap {a b c d : ℕ} (F : Mat a → Mat b) (G : Mat c → Mat d)
    (X : Matrix (Fin a × Fin c) (Fin a × Fin c) ℂ) :
    Matrix (Fin b × Fin d) (Fin b × Fin d) ℂ :=
  ∑ i : Fin c, ∑ j : Fin c,
    Matrix.kronecker (F (fun a b => X (a, i) (b, j))) (G (Matrix.single i j 1))

def hsAdjoint {a b : ℕ} (F : Mat a → Mat b) (Y : Mat b) : Mat a :=
  fun i j => ∑ u : Fin b, ∑ v : Fin b, star (F (Matrix.single i j 1) u v) * Y u v

def symmetricPairs : Fin 10 → Fin 4 × Fin 4 :=
  ![(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (1,3), (2,2), (2,3), (3,3)]

def exteriorPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def symmetricIsometry : Matrix (Fin 4 × Fin 4) (Fin 10) ℂ :=
  fun ij a =>
    let p := (symmetricPairs a).1
    let q := (symmetricPairs a).2
    if p = q then (if ij = (p,p) then 1 else 0)
    else ((if ij = (p,q) then 1 else 0) + (if ij = (q,p) then 1 else 0)) /
      (Real.sqrt 2 : ℂ)

def exteriorIsometry : Matrix (Fin 4 × Fin 4) (Fin 6) ℂ :=
  fun ij a =>
    let p := (exteriorPairs a).1
    let q := (exteriorPairs a).2
    ((if ij = (p,q) then 1 else 0) - (if ij = (q,p) then 1 else 0)) /
      (Real.sqrt 2 : ℂ)

def hodgeComplement : Mat 6 :=
  ![ ![0,0,0,0,0,1], ![0,0,0,0,-1,0], ![0,0,0,1,0,0],
     ![0,0,1,0,0,0], ![0,-1,0,0,0,0], ![1,0,0,0,0,0] ]

def firstSix : Matrix (Fin 10) (Fin 6) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

def exteriorMap (A : Mat 10) : Mat 6 :=
  exteriorIsometryᴴ *
    tensorMap pencilMap pencilMap (symmetricIsometry * A * symmetricIsometryᴴ) *
      exteriorIsometry

def complementaryMap (A : Mat 10) : Mat 6 :=
  hodgeComplement * (exteriorMap A)ᵀ * hodgeComplementᴴ

def phiOne (A : Mat 10) : Mat 10 :=
  firstSix * exteriorMap Aᵀ * firstSixᴴ

def phiTwo (B : Mat 10) : Mat 10 :=
  hsAdjoint complementaryMap (firstSixᴴ * B * firstSix)

def compositeChoi : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ :=
  choi (phiTwo ∘ phiOne)

def productVector {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun ij => u ij.1 * v ij.2

theorem main_pair :
    ∃ Φ₁ Φ₂ : Mat 10 → Mat 10,
      Φ₁ = phiOne ∧ Φ₂ = phiTwo ∧ PPT Φ₁ ∧ PPT Φ₂ ∧
      (let Z := choi (Φ₂ ∘ Φ₁)
       Z ≠ 0 ∧
       (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
         Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
       ¬ EntanglementBreaking (Φ₂ ∘ Φ₁)) := by
  sorry

end DimensionTen
end

end OAI
```

`refs/ComparatorChallenges/FourRowPermanent.lean:1-48`

```lean
import Mathlib

namespace OAI

/-!
# A robust four-row permanent inequality

`Fin 4` labels four sites. A law is represented by real probability masses;
`IsProbability` asserts nonnegativity and total mass one. All row norms use
the uniform counting normalization.
-/

noncomputable section
namespace FourRow
open scoped BigOperators

abbrev Site := Fin 4
abbrev Perm := Equiv.Perm Site
abbrev Law := Perm → ℝ
abbrev Functions := Site → Site → ℝ

def IsProbability (ν : Law) : Prop :=
  (∀ π, 0 ≤ ν π) ∧ ∑ π, ν π = 1

def UniformMarginals (ν : Law) : Prop :=
  ∀ i j : Site, ∑ π, (if π i = j then ν π else 0) = 1 / 4

def totalVariation (ν : Law) : ℝ :=
  (∑ π, |ν π - 1 / 24|) / 2

def lpNorm (p : ℝ) (f : Site → ℝ) : ℝ :=
  ((∑ j, (f j) ^ p) / 4) ^ (1 / p)

def permanentExpectation (ν : Law) (f : Functions) : ℝ :=
  ∑ π, ν π * ∏ i, f i (π i)

theorem robust_permanent :
  ∃ p₀ : ℝ, 4 / 3 < p₀ ∧ p₀ < 2 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : Law,
      IsProbability ν → totalVariation ν < ε → UniformMarginals ν →
      ∀ f : Functions, (∀ i j, 0 ≤ f i j) →
        permanentExpectation ν f ≤ ∏ i, lpNorm p₀ (f i) := by
  sorry

end FourRow
end

end OAI
```

`refs/ComparatorChallenges/AtomicGaussian.lean:1-252`

```lean
import Mathlib

namespace OAI

noncomputable section
open scoped BigOperators FourierTransform SchwartzMap
open Complex Polynomial

namespace AtomicTriangular

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def b : ℝ := Real.sqrt 3 / 2

def triangularPoint (jk : ℤ × ℤ) : Plane :=
  (Real.sqrt b)⁻¹ •
    (EuclideanSpace.single 0 ((jk.1 : ℝ) + (jk.2 : ℝ) / 2) +
      EuclideanSpace.single 1 ((jk.2 : ℝ) * b))

def A : Set Plane := Set.range triangularPoint

def dualA : Set Plane := {w | ∀ a ∈ A, ∃ n : ℤ, inner ℝ a w = (n : ℝ)}

def gaussian (α : ℝ) (x : Plane) : ℝ := Real.exp (-Real.pi * α * ‖x‖ ^ 2)

def Radial (f : Plane → ℝ) : Prop := ∀ x y, ‖x‖ = ‖y‖ → f x = f y

def realFourier (f : Plane → ℝ) (w : Plane) : ℂ := 𝓕 (fun x => (f x : ℂ)) w

end AtomicTriangular

namespace AtomicTriangular.Construction

def b : ℝ := Real.sqrt 3 / 2

def h : ℝ := 17 / 50

def H : ℝ := 27 / 50

def eta : ℝ := 1 / 5

def kappa : ℝ := Real.pi / 36

def residues : Finset ℤ := {0,1,3,4,7,9,12,13,16,19,21,25,27,28,31}

def residue (a : Fin 15) : ℤ := ![0,1,3,4,7,9,12,13,16,19,21,25,27,28,31] a

def Node : Type := {n : ℤ // 0 < n ∧ n % 36 ∈ residues}

def FiniteNodes : Finset ℤ := {1,3,4,7,9,12,13,16,19,21}

def sineFactor (a : Fin 15) (s : ℂ) : ℂ :=
  2 * Complex.sin ((kappa : ℂ) * (s - (residue a : ℂ)))

def P (s : ℂ) : ℂ := ∏ a : Fin 15, (sineFactor a s)^2

def dBasis (n : Node) : ℂ → ℂ := dslope P (n.val : ℂ)

def cBasis (n : Node) : ℂ → ℂ := dslope (dBasis n) (n.val : ℂ)

def finiteC (a : Fin 15) (s : ℂ) : ℂ :=
  4 * (kappa : ℂ)^2 * ∏ r ∈ Finset.univ.erase a, (sineFactor r s)^2

def finiteD (a : Fin 15) (s : ℂ) : ℂ :=
  2 * (kappa : ℂ) * sineFactor a s *
    Complex.cos ((kappa : ℂ) * (s - (residue a : ℂ))) *
      ∏ r ∈ Finset.univ.erase a, (sineFactor r s)^2

def phase (s : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * s / 18)

def atomFactor (a : Fin 15) : Polynomial ℂ :=
  -C (phase (residue a)) + C 2 * X - C (phase (-residue a)) * X^2

def atomPolynomial : Polynomial ℂ := ∏ a : Fin 15, atomFactor a

def cAtomPolynomial (a : Fin 15) : Polynomial ℂ :=
  C (4 * (kappa : ℂ)^2) * ∏ r ∈ Finset.univ.erase a, atomFactor r

def dAtomPolynomial (a : Fin 15) : Polynomial ℂ :=
  C (Complex.I * (kappa : ℂ)) *
    (C (phase (residue a)) - C (phase (-residue a)) * X^2) *
      ∏ r ∈ Finset.univ.erase a, atomFactor r

def fourierCoeff (j : Fin 31) : ℂ := atomPolynomial.coeff j.val

def frequency (j : Fin 31) : ℝ := ((j.val : ℝ)-15)/18

def waveDerivative (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : Fin 31, fourierCoeff j * (I*Real.pi*frequency j)^k *
    exp (I*Real.pi*frequency j*s)

def Q (n : ℤ) : ℝ := (waveDerivative 2 n).re / 2

def D (n : ℤ) : ℝ := (waveDerivative 3 n).re / (6 * Q n)

end AtomicTriangular.Construction

namespace AtomicTriangular.FiniteCertificate
open Construction

def cShiftPolynomial (a : Fin 15) : Polynomial ℂ := X * cAtomPolynomial a

def cCoefficient (a : Fin 15) (j : Fin 31) : ℂ := (cShiftPolynomial a).coeff j.val

def dCoefficient (a : Fin 15) (j : Fin 31) : ℂ := (dAtomPolynomial a).coeff j.val

end AtomicTriangular.FiniteCertificate

namespace AtomicTriangular.Construction

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def radial (x : Plane) : ℝ := b*‖x‖^2

def waveDen (k t : ℝ) : ℝ := k^2+t^2

def Xwave (k t : ℝ) : ℝ := (4/3)/waveDen k t

def lambda (k t : ℝ) : ℂ := ((k:ℂ)+I*t)/(b*waveDen k t : ℝ)

def zeta (k v t : ℝ) : ℂ := -(t:ℂ)*(Xwave k t:ℂ)+I*(k*Xwave k t-v:ℝ)

def transformedWave (k v t : ℝ) (s : ℂ) : ℂ := lambda k t*exp (I*Real.pi*zeta k v t*s)

def finiteColumn (col : Fin 23) (j : Fin 31) : ℂ :=
  if hc : col.val<22 then
    if col.val%2=0 then FiniteCertificate.cCoefficient ⟨col.val/2,by omega⟩ j
      else FiniteCertificate.dCoefficient ⟨col.val/2,by omega⟩ j
  else fourierCoeff j

def finiteNode (n : Fin 10) : ℤ := residue ⟨n.val+1,by omega⟩

def jetMultiplier (k v : ℝ) (n : ℤ) (d : Fin 2) (t : ℝ) : ℂ :=
  (Q n:ℂ)⁻¹*transformedWave k v t n *
    (if d.val=0 then -1 else (D n:ℂ)-I*Real.pi*zeta k v t)

def jet (k v : ℝ) (n : ℤ) (d : Fin 2) (S : Fin 31 → ℂ) : ℝ :=
  (∑ j : Fin 31, jetMultiplier k v n d (frequency j)*S j).re

def fullJetMatrix : Matrix (Fin 20) (Fin 23) ℝ := fun i col =>
  jet (if col.val=22 then h else H) H
    (finiteNode ⟨i.val/2,by omega⟩) ⟨i.val%2,by omega⟩ (finiteColumn col)

def R : Matrix (Fin 20) (Fin 20) ℝ := fun i j => fullJetMatrix i ⟨j.val+2,by omega⟩

def R0 : Matrix (Fin 20) (Fin 3) ℝ := fun i j =>
  fullJetMatrix i (if j.val<2 then ⟨j.val,by omega⟩ else 22)

abbrev TailNode := {n : Node // n.val ∉ FiniteNodes}

structure InputCoefficients where
  C : ℝ
  finiteC : Fin 11 → ℝ
  finiteD : Fin 11 → ℝ
  tailC : TailNode → ℝ
  tailD : TailNode → ℝ
  summable : Summable (fun n => |tailC n|+|tailD n|)

def tailInput (a : InputCoefficients) (s : ℂ) : ℂ :=
  (a.C:ℂ)*P s + ∑' n : TailNode, ((a.tailC n:ℂ)*cBasis n.val s+(a.tailD n:ℂ)*dBasis n.val s)

def finiteInput (a : InputCoefficients) (s : ℂ) : ℂ :=
  ∑ j : Fin 11, ((a.finiteC j:ℂ)*finiteC ⟨j.val,by omega⟩ s +
    (a.finiteD j:ℂ)*finiteD ⟨j.val,by omega⟩ s)

def inputComplex (a : InputCoefficients) (x : Plane) : ℂ :=
  exp (-(Real.pi:ℂ)*h*(radial x:ℂ))*tailInput a (radial x) +
    exp (-(Real.pi:ℂ)*H*(radial x:ℂ))*finiteInput a (radial x)

def Z : ℝ := 391/1000

def targetCoefficient (n : Fin 10) : ℝ := Q 1 / Q (finiteNode n) * Real.exp (Real.pi*eta*(finiteNode n))

def Yf : Matrix (Fin 20) (Fin 8) ℝ := fun i j =>
  if i.val<8 then
    targetCoefficient ⟨i.val/2,by omega⟩ *
      (if i.val%2=0 then (if j.val=i.val then 1 else 0)
       else (if j.val=i.val then -1 else if j.val=i.val-1 then Real.pi*eta-D (finiteNode ⟨i.val/2,by omega⟩) else 0))
  else 0

def gamma (side : Fin 2) : Matrix (Fin 3) (Fin 8) ℝ := fun i j =>
  if j.val=1 then (if i.val=0 then 11/25 else if i.val=1 then 0 else if side.val=0 then -(3/500) else 3/500) else 0

def Uplus : Matrix (Fin 20) (Fin 8) ℝ :=
  (1-R)⁻¹*(Yf+R0*(gamma 1+gamma 0))

def Uminus : Matrix (Fin 20) (Fin 8) ℝ :=
  (1+R)⁻¹*(Yf+R0*(gamma 1-gamma 0))

def finiteSolution (side : Fin 2) : Matrix (Fin 20) (Fin 8) ℝ :=
  if side.val=0 then (1/2:ℝ) • (Uplus+Uminus) else (1/2:ℝ) • (Uplus-Uminus)

def Acoefficient (side : Fin 2) : Matrix (Fin 23) (Fin 8) ℝ := fun i j =>
  if hi : i.val<2 then gamma side ⟨i.val,by omega⟩ j
  else if h22 : i.val=22 then gamma side 2 j
  else finiteSolution side ⟨i.val-2,by omega⟩ j

def gaussianZ (α : ℝ) : ℝ := 1/(Real.pi*(α/b-h))

def actualParameter (z : ℝ) : Fin 8 → ℝ :=
  ![z,1,z*Real.exp (-2/z),Real.exp (-2/z),z*Real.exp (-3/z),Real.exp (-3/z),
    z*Real.exp (-6/z),Real.exp (-6/z)]

def normalizingDen (z : ℝ) := Q 1*z*Real.exp (1/z)

end AtomicTriangular.Construction

namespace AtomicTriangular.Construction

def finiteCoordinates (a : InputCoefficients) (i : Fin 22) : ℝ :=
  if i.val % 2 = 0 then a.finiteC ⟨i.val / 2, by omega⟩
  else a.finiteD ⟨i.val / 2, by omega⟩

def HasAtomicConstruction (α : ℝ) (f : Plane → ℝ) : Prop :=
  IsUnit (1 - R) ∧ IsUnit (1 + R) ∧
  (1 - R) * Uplus = Yf + R0 * (gamma 1 + gamma 0) ∧
  (1 + R) * Uminus = Yf + R0 * (gamma 1 - gamma 0) ∧
  ∃ (a : Fin 2 → InputCoefficients) (u : Fin 2 → Fin 20 → ℝ),
    (∀ side,
      (a side).C = (if side.val = 0 then -(3/500) else 3/500) ∧
      (a side).finiteC 0 = 11/25 ∧ (a side).finiteD 0 = 0 ∧
      ∀ i : Fin 22,
        finiteCoordinates (a side) i =
          (∑ j : Fin 8, Acoefficient side ⟨i.val, by omega⟩ j *
            actualParameter (gaussianZ α) j) +
          (if hi : i.val < 2 then 0 else u side ⟨i.val - 2, by omega⟩)) ∧
    (∀ side,
      (∑ i : Fin 20, |u side i|) < 1/10^5 ∧
      Summable (fun n : TailNode => |(a side).tailC n| + |(a side).tailD n|) ∧
      (∑' n : TailNode, (|(a side).tailC n| + |(a side).tailD n|)) < 3/10^9) ∧
    (∀ x : Plane, (f x : ℂ) =
      (inputComplex (a 0) x + 𝓕 (inputComplex (a 1)) x) /
        (normalizingDen (gaussianZ α) : ℂ))

end AtomicTriangular.Construction

namespace AtomicTriangular

theorem sharp_gaussian_minorants_atomic (α : ℝ) (hα : 0 < α) :
    ∃ f : SchwartzMap Plane ℝ,
      Radial f ∧ (∀ x, f x ≤ gaussian α x) ∧
      (∀ w, (realFourier f w).im = 0 ∧ 0 ≤ (realFourier f w).re) ∧
      (∀ a ∈ A, a ≠ 0 → f a = gaussian α a) ∧
      (∀ w ∈ dualA, w ≠ 0 → realFourier f w = 0) ∧
      (1 ≤ α → Construction.HasAtomicConstruction α f) := by
  sorry

end AtomicTriangular

end

end OAI
```
