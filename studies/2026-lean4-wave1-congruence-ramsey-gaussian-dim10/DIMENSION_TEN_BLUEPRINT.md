# Dimension ten pair

**Status: `uncompiled_source` for the supporting lemmas.** The mathematical proof below gives the fixed witnesses for `OAI.DimensionTen.main_pair`. The Lean formalization is partial. `DimensionTenPair_Lemmas.lean` copies the upstream prefix through `productVector` and ends with a conditional proof in `OAI.DimensionTen.PairLemmas.pair_from_two_primes`. There is no Lean declaration of `main_pair` in this delivery.

The source is `openai/math`, `ComparatorChallenges/DimensionTenPair.lean`, SHA-256 `0b18f44a8ed5a3f80b005b35c36257f415a3741d8027616a026c1125c3daf269`. The project selects Lean 4.34.1, `autoImplicit false`, and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The supporting file preserves `import Mathlib`, the noncomputable section, `open scoped Matrix ComplexOrder`, and `open Matrix Complex`.

## Coverage of the Lean source

| Obligation | Source declarations | Remaining input |
|---|---|---|
| Prescribed maps and PPT | `first_kraus`, `second_kraus`, `first_output`, `second_output`, `fixed_ppt` | Elaboration and replay |
| Nonzero Choi matrix | `test_entry`, `product_formula`, `product_entry`, `fixed_nonzero` | Elaboration and replay |
| Quadratic tests | `testForm_integer`, `form_vanish`, `form_divisible`, `scaled_quadratic` | Distinct roots and replay of integer reductions |
| Every ten rows independent | `coordinate_degree`, `coordinate_minor`, `minor_cast`, `evaluations_injective`, `one_minor`, `all_minors`, `scaled_det` | Root action and replay |
| Permutation action | `rootGroup`, `all_perms`, `root_transport` | Two field automorphisms with the indicated fixed-point data |
| Product exclusion and failure of entanglement breaking | `pair_from_tests`, `pair_from_polynomials`, `pair_from_two_primes` | Embedded field, roots and two permutations |

`pair_from_two_primes` requires a characteristic-zero field embedded into ℂ and twenty distinct roots of the explicit `eliminant` there. The two permutations must belong to `rootGroup`, which requires field automorphisms inducing them. The first has one fixed point and nineteenth power equal to the identity. The second has no fixed points and its fifteenth power moves exactly two points. Section 4 gives the mathematical construction. Its lift to Lean is outstanding. The specialization supplies the ten coordinate polynomials and proposed proofs of their degree bounds, minor and divisibilities.

The source keeps all 36 ordered pairs in each Kraus family. The mathematical argument also uses 15 representatives. Both conventions give the same maps. There are 44 ordinary `decide` sites, all on finite integer tests. Three cover the pencil and two columns in `test_entry`. Five further sites cover the modular inverse and bounds on the blocks, complement, coordinates and eliminant. Each of 36 declarations `check00` through `check55` takes one left pair and checks every right pair. Their resource requirements have yet to be measured.

## 1. Exact Kraus families

Keep the ordered pairs in `symmetricPairs` and `exteriorPairs`. Denote the integer blocks by \(B_i\), the symmetric and exterior matrices by \(S,W\), the first-six inclusion by \(J\), and the Hodge complement by \(H\). Thus \(J^*J=I_6\), \(H=H^*=H^{-1}\), and \((Hv)_k=\epsilon_kv_{5-k}\) with signs \((1,-1,1,1,-1,1)\). The symbol \(*\) denotes the conjugate transpose of a matrix, or the Hilbert-Schmidt adjoint of a map.

Define \(C_a(u,i)=B_i(a,u)\). Expanding the two finite sums in `pencilMap` gives
\[
 P(A)=\sum_{a=0}^5 C_a A C_a^*.
\]
Indeed the coefficient of \(A_{ij}\) at \((u,v)\) is \(\sum_a B_i(a,u) B_j(a,v)\). The same expansion of `tensorMap` on its second matrix-unit index gives Kraus matrices \(C_a\otimes C_b\). Consequently `exteriorMap`, denoted by \(F\), has Kraus matrices \(W^*(C_a\otimes C_b)S\).

Let \(D\) be diagonal of size 10 with entries 1 on pairs \(i=j\) and \(\sqrt2\) otherwise. For row indices \(a,b\) in \(0,\ldots,5\), set
\[
 d_{ab}(i,j;u,v)= B_i(a,u)B_j(b,v)-B_i(a,v)B_j(b,u),\qquad
 X_{ab}[uv,ij]=d_{ab}(i,j;u,v)+[i\ne j]d_{ab}(j,i;u,v).
\]
The two nonzero entries of a column of \(W\) give the difference divided by \(\sqrt2\). The one or two entries of a column of \(S\) give the numerator above divided by the corresponding entry of \(D\). Thus the ordered Kraus matrix is \(X_{ab}D^{-1}/\sqrt2\). Since \(X_{ab}=-X_{ba}\), the diagonal terms vanish and the two orders contribute equal halves. Index the remaining 15 terms by \(r=(a,b)\) with \(a<b\), and write \(K_r=X_rD^{-1}\).

The verifier checks all entries of the identity
\[
 \sum_r X_r[u,i] X_r[v,j] = \sum_r X_r[v,i] X_r[u,j].
\]
Dividing both sides by \(D_{ii}D_{jj}\) and exchanging scalar factors proves \(F(A)^t=F(A)=F(A^t)\). In the Lean source `phiOne` applies \(F\) to the transposed input. The identity removes that transpose. The transpose in `complementaryMap` applies to the output and disappears by the other equality. For a single term \(L A L^*\), the definition of `hsAdjoint` gives \(Y\mapsto L^*YL\) by expansion at `Matrix.single i j 1`. The two exact families are therefore
\[
 \Phi_1\colon J K_s,\qquad \Phi_2\colon K_r^* H J^* .
\]
Both maps have symmetric output. For the second one, the coefficient of input entry \((u,v)\) in \(F^*(Y)_{ij}\) is \(\sum_r K_r[u,i]K_r[v,j]\), invariant under \(i\leftrightarrow j\) by the displayed identity. Precomposing with \(Y\mapsto HJ^*YJH\) preserves this property. For the first one use the reality of \(J\).

Apply `ppt_of_symmetric_kraus` after each map equality. Its proof handles arbitrary ancillary size by evaluating the amplified block matrix and exhibiting the conjugating matrix \(I_k\otimes L\). The positivity step uses `Matrix.PosSemidef.mul_mul_conjTranspose_same` and `Matrix.posSemidef_sum`. The finitary part of this argument also checks complex linearity.

## 2. The composite and an explicit nonzero entry

Cancel \(J^*J\) to get the 225 composite Kraus matrices
\[
 A_{rs}=X_r^t H X_s,\qquad L_{rs}=D^{-1}A_{rs}D^{-1}.
\]
Here \(A_{rs}\) has integer entries. Form the matrix \(T\) with \(T[(i,j),(r,s)]=L_{rs}[j,i]\). The input index comes first in `choi`. The matrix-unit formula gives \(Z=TT^*\). Exactly six of the \(A_{rs}[0,0]\) have absolute value 1296 and the others vanish, since the first symmetric column uses the first four rows of \(B_0=6[I_4;0]\). Hence
\[
 Z[(0,0),(0,0)]=6\cdot1296^2=10077696.
\]
A proof of this single equality suffices for the nonzero goal.

### Ordered convention in the Lean reduction

Write \(W_0=\sqrt{2}D\) for the diagonal matrix with entries `weight`. The ordered exterior factor is \(X_rW_0^{-1}\). The two individual Kraus factors are \(JX_s W_0^{-1}\) and \((H X_r W_0^{-1})^*J^*\). Thus `product_formula` yields \(W_0^{-1}X_r^tH^t X_s W_0^{-1}\). For \(r=(0,1)\) and \(s=(2,3)\), the first columns of the two integer matrices are 36 times the unit vectors at 0 and 5. The complement pairs them with sign \(+1\). `test_entry` proves the unscaled value 1296. `product_entry` uses nonzero weights to retain nonvanishing. The arithmetic replay computes the scaled entry 648 and finds 24 nonzero leading entries among the 1,296 products. Their squared sum is again 10,077,696.

## 3. Two arithmetic certificates

Run `python3 -I -B verify_dimension_blueprint.py` for the exact replay. The checker uses integers and fractions. When present it reads the pinned reference tables and the supporting module's signed integer complement. Its embedded data also supports replay without the references.

### Data in the Lean source

Run the following commands to export the ascending coefficients of `eliminant` and `coordinates`.

```sh
python3 -I -B verify_dimension_blueprint.py --compact > compact.json
sha256sum compact.json
```

The 6,492-byte file including its final newline has SHA-256 `787edd314b5195b8decd63f700d955b9033e91ea2c886052abb797a53416c6f4`. The checker compares the regenerated data and the integer inverse with all 321 entries in `elimCoeffs`, `rowCoeffs` and `inverse13`. The inverse entries are representatives modulo 13.

Let M be the 20 by 20 multiplication matrix constructed below, with each row giving the image of a monomial. Write f(T) = ∑ cⱼ Tʲ. Starting at u₂₀ = 0, compute the columns uⱼ₋₁ = M uⱼ + cⱼ e₀ for j descending from 20 to 1. The ten components indexed by the degree-at-most-two monomials, in symmetric pair order, give the ten polynomials with these columns as coefficients. This is a divided difference of f evaluated at T and M, applied to e₀. The verifier checks integrality before conversion. The discovery method is unnecessary for checking the resulting witness.

The coefficient matrix has row j and column i equal to the j-th coefficient of the i-th polynomial, for j below ten. Its determinant is **4 modulo 13**. `block_inverse` checks its product with `inverse13` entrywise modulo 13. `coordinate_minor` maps the product to `ZMod 13` and takes determinants. The right inverse rules out a zero determinant over the integers.

### Integer evaluation proof of divisibility

Set B = 10¹⁰⁰ and D = 10⁵⁵. For each ordered pair of Kraus indices, write g for `formPoly coordinates r s`. The source computes g(B) as the signed pairing of two six-entry integer vectors, each obtained by multiplying the corresponding exterior matrix by the ten packed coordinates. The transpose order is recorded in `packedForm_eq`. Let z be the integer quotient of g(B) by f(B). For k from 0 to 18, set t = Bᵏ and use the digit

```text
q[k] = ((z + t // 2) // t + D) % (2*D) - D
```

The digits merely propose a polynomial Q. Each of the 1,296 checks tests g(B) = f(B) Q(B) exactly. The extracted vectors give 241 distinct quotients. The replay also divides every distinct coefficient vector directly in ℤ[T], independently of the digit calculation.

Why does one integer value suffice here? Every block entry has absolute value at most 25, each exterior entry at most 2,500, and each entry of the product with the complement at most 225,000,000. Coordinate and eliminant coefficients have absolute value at most 10³⁵. The inner sum in g is bounded coefficientwise by 10⁴⁵. The outer sum and convolution give a bound of 10⁸³. The digit range gives a bound of 21 · 10³⁵ · 10⁵⁵ ≤ 10⁹² for fQ. Their difference has every coefficient strictly smaller than B in absolute value. For any integer polynomial vanishing at B, the constant coefficient is divisible by B. Under the strict bound this coefficient vanishes. Dividing out T and repeating proves that all coefficients vanish. `zero_from_eval` formalizes the induction with `Polynomial.IsRoot.dvd_coeff_zero` and `Polynomial.divX_mul_X_add`. `form_divisible` applies it to g − fQ.

### Original pseudo-remainder certificate

The alternative witness below uses the same f and a different family of ten polynomials. For the original coefficient data, run

```sh
python3 -I -B verify_dimension_blueprint.py --certificate > certificate.json
sha256sum certificate.json
```

The 91,033-byte JSON output including its final newline has SHA-256 `405a2b7d2f4382abbe9ab9af6d283e88f08a6e8ca2e54b1693220c3e9a47cb8b`. Its `f` array has length 21. Its `R` array has ten rows of length 20 in the order of `symmetricPairs`. To recover the four intermediate polynomials \(t\), use `discover(check_operators())` in the script.

For each symmetric pair \(i=(a,b)\) let \(P_i=t_at_b\). Define \(c\) to be the leading coefficient of \(f\), equal to \(1368744124433736235929751611421\). The following are the only arithmetic facts about these polynomials needed for the target.

* For every \(r,s\), the polynomial \(P^t A_{rs} P\) is divisible by \(f\) over the integers. The 225 coefficient vectors collapse to 31 distinct polynomials, comprising zero and 15 pairs of opposites. The replay groups by equality of the full coefficient vectors, then checks the integer quotient and zero remainder in each case.
* For each \(P_i\), start with \(R=P_i\). For \(d=26,25,\ldots,20\), replace \(R\) by \(cR-[T^d]R\, T^{d-20}f\). Thus the final \(R_i\) has degree below 20 and agrees with \(c^7 P_i\) at every root. The determinant of \(([T^j]R_i)_{0\le i,j<10}\) is **11 modulo 13**. The checker uses a Laplace expansion on subsets of columns for this fixed minor.
* The checker also applies the ordered quadratic forms to the pseudo-remainders directly. It constructs \(X_r^t H^t X_s\) for all 1,296 ordered choices, giving 451 different matrices. The 241 distinct coefficient vectors of \(R^t X_r^t H^t X_s R\) all have zero remainder, with integer quotients. The earlier count of 31 applies to the original \(P\). Pseudo-division preserves scaled values on roots, so the complete polynomials can differ away from the roots. The checker takes the coefficient index as the row of `minorZ`. This transposes the matrix above and keeps its determinant.
* The squarefree reductions and four fixed-point counts below suffice for the full permutation action.

The search procedure can be omitted from a formal certificate. For reproducibility, it starts with the 15 quartics \(m^tA_{(i,j),(k,l)}m\) for \(i<j<k<l\), where \(m\) lists the symmetric products of \((1,x,y,z)\). Elimination expresses the 15 degree-four monomials in the 20 lower-degree ones. Apply multiplication by \(x\) followed by that reduction to the constant row 20 times. The first 20 rows are invertible and expressing the last in this basis gives \(f\) after clearing denominators. The inverse also expresses \(y,z\) as polynomials \(Y,Z_0\) in \(x\). Solve twelve linear equations for a monic degree-12 polynomial \(u\) that kills degrees 14 through 19 in each of \(uY,uZ_0\) modulo \(f\). Clear a single denominator from \((u,Tu,uY\bmod f,uZ_0\bmod f)\) to get \(t\). The final divisibility, minor and Frobenius checks are independent of the validity of these search heuristics.

`form_vanish` transfers divisibility to evaluations with `Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero`. `minor_cast` transfers the nonzero determinant with `RingHom.map_det`. Both arguments work with either certificate.

## 4. Two primes imply all permutations

For a prime \(p\) write \(f_p\) for \(f\) reduced modulo \(p\) and divided by its leading coefficient. The replay checks the following degrees by modular repeated squaring and the Euclidean algorithm.

| \(p\) | \(c\bmod p\) | \(\deg\gcd(f_p,f_p')\) | \(\deg\gcd(f_p,T^p-T)\) | \(e\) | \(\deg\gcd(f_p,T^{p^e}-T)\) |
|---:|---:|---:|---:|---:|---:|
| 13 | 12 | 0 | 1 | 19 | 20 |
| 19 | 5 | 0 | 0 | 15 | 18 |

These degrees count the distinct roots fixed by the indicated Frobenius powers. To justify the lift, use the monic integer polynomial \(g(S)=c^{19} f(S/c)\). Scaling by \(c\) identifies the two root sets compatibly with the action at either prime. Take the splitting field \(K\) of \(g\) over the rationals, embedded in \(\mathbb C\), and its ring of integers \(B\). The roots are integral. At a prime \(Q\) of \(B\) above \(p\), their reductions give the full factorization of \(g\) by reduction of the monic factorization. Squarefreeness ensures all 20 residues are distinct. This also proves distinctness before reduction. An arithmetic Frobenius element of \(\operatorname{Gal}(K/\mathbb Q)\) at \(Q\) acts by the \(p\)-power map on the residues. Injectivity on these roots transfers the fixed-point counts to the original action.

The pinned Mathlib sources supply the following steps. Take an ideal over \((p)\) via `Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain` in `RingTheory/Ideal/GoingUp.lean`. Its residue field is finite because \(B\) is a finite integer module and \(pB\subseteq Q\). In `RingTheory/Invariant/Galois.lean`, use `IsIntegralClosure.MulSemiringAction` on \(B\) and `Algebra.isInvariant_of_isGalois` with parameters \(\mathbb Z,\mathbb Q,K,B\). In `RingTheory/Frobenius.lean`, `IsArithFrobAt.exists_of_isInvariant` gives an element whose exponent is the cardinality of the base residue ring, here \(p\). For the modular calculations one can certify each step by equations \(a=bq+r\) and the final nonzero greatest common divisor with known degree, including the derivative checks.

At 13 there is one fixed point. All other cycles divide 19, hence the remaining 19 points form one cycle. At 19 the permutation is fixed-point free, and its 15th power fixes exactly 18 points, so that power is a transposition. The fixed-point-free permutation moves the exceptional point of the 19-cycle into its long orbit. This gives transitivity. The stabilizer of the exceptional point is transitive on the others, so the action is doubly transitive. Conjugating the transposition now gives every transposition. This avoids a third prime and an explicit 20-cycle.

The proposed source proof starts at the permutation step. `orderOf_eq_prime` and `Equiv.Perm.isCycle_of_prime_order'` give the long cycle. An integer power carries any chosen point in the complement of the fixed point to any other such point. Combining this with the second permutation gives transitivity on ordered pairs of different points. `Equiv.Perm.card_support_eq_two` yields a swap and `Equiv.swap_apply_apply` conjugates it. The proof uses `Equiv.Perm.swap_induction_on` for all permutations, followed by `Equiv.Perm.exists_extending_pair` for the two injections of ten labels. Membership in `rootGroup` returns the required ring equivalence.

## 5. From the minor to the target

Enumerate the roots \(\rho_r\) of \(f\) in \(K\) and set \(q_r=D P(\rho_r)\) in \(\mathbb C^{10}\). First consider the unscaled evaluation matrix \(E_{ri}=P_i(\rho_r)\) over \(K\). A column relation would make the same linear combination of \(R_i\) vanish at all 20 distinct roots. Its degree is below 20, so the polynomial vanishes identically by the root bound `Polynomial.card_roots'`. Its first ten coefficients force every scalar to vanish by the certified minor. Therefore some ten rows have nonzero determinant. By the full permutation action and `AlgEquiv.map_det`, every ordered choice of ten distinct rows has nonzero determinant. Only now embed in \(\mathbb C\) and multiply by \(D\). This order of steps avoids requiring automorphisms to fix \(\sqrt2\) or arbitrary complex coefficients. A nonzero \(u\) thus obeys \(q_r^t u=0\) for at most nine indices.

For the original pseudo-remainder witness the evaluation rows are \(R(\rho_r)\). They are \(c^7P(\rho_r)\), so they have the same independence property. The compact witness used in `pair_from_two_primes` has its own determinant and divisibility checks. It needs no identification with those pseudo-remainders. For either family, `evaluations_injective` applies `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`, and `one_minor` selects independent rows with `exists_linearIndependent'`. `all_minors` uses `RingEquiv.map_det` before `RingHom.map_det`. The final ordered test is \(W_0 R(\rho_r)\), which for the original pseudo-remainders is a common nonzero scalar multiple of the compressed test. Its determinant scaling is `Matrix.det_mul_row`, whose factor is indexed by the column.

For every root and every composite Kraus matrix,
\[
 q_r^t L_{ij} q_r=P(\rho_r)^t A_{ij} P(\rho_r)=0.
\]
These are bilinear tests with ordinary transpose. In Choi order the same sum is the dot product of `productVector (q r) (q r)` with the corresponding column of \(T\). It annihilates \(Z w=T(T^*w)\) for all complex \(w\). Feed this identity and the nine-zero bound to `exclude_products`. A product would require two sets of size at most nine to cover at least 19 indices.

The final reduction uses the PSD input \(dd^*\) with \(d_{ij}=[i=j]\) at ancilla size 10. Its amplification is exactly the Choi matrix. Under a separable decomposition, expand each PSD factor by `Matrix.posSemidef_iff_eq_sum_vecMulVec`. The resulting product vectors are the columns of a matrix \(U\) with \(Z=UU^*\). Range containment becomes equality by `Matrix.rank_self_mul_conjTranspose` and `Submodule.eq_of_le_of_finrank_eq`. Every column belongs to the Choi range by `Matrix.range_mulVecLin`. Product exclusion forces all columns to vanish, contradicting the explicit diagonal entry. This is the argument in `not_eb_of_exclusion`. The final witnesses are exactly `phiOne` and `phiTwo`, with reflexive equalities.

## 6. Separate strengthenings

* The replay gives rank 80 modulo 5 for the 225 flattened \(A_{rs}\), hence complex rank at least 80. The 100 products \(P_iP_j\) modulo \(f\) have rank 20 modulo 13. Here \(c\) is a unit modulo 13, so reduction of the rational remainders is valid and the same rank lower bound holds over the rationals. Evaluation at 20 distinct roots is invertible on the remainders. Thus the 20 tests are independent, bounding the Choi rank by 80. Equality follows from the Gram range identity.
* With 18 tests each factor must vanish at exactly nine complementary indices. Every nine rows are independent and their common kernel is a line. Therefore exactly \(\binom{18}{9}=48620\) ordered projective products occur. Any 19 tests exclude all nonzero products.
* The prescribed pair is used without any normalization. A **separate 16-dimensional channel** follows by writing \(G(B)=F^*(HBH^*)\). The two stack ranks 10 and 6 modulo 5 give \(F^*(I)>0\) and \(F(I)>0\). Set \(D_0=G^*(I)>0\), \(S_0=F^*(D_0)^{-1/2}\), and \(\operatorname{Ad}_L(X)=LXL^*\). Define \(F'=\operatorname{Ad}_{D_0^{1/2}}\circ F\circ\operatorname{Ad}_{S_0}\) and \(G'=G\circ\operatorname{Ad}_{D_0^{-1/2}}\). Both adjoints send the identity to the identity, and output transposition conjugates the outer Kraus matrices entrywise, preserving PPT. The middle factors cancel and \(G'F'=GF\circ\operatorname{Ad}_{S_0}\). The invertible local Choi transformation \(S_0^t\otimes I\) preserves product exclusion. Discard the off-diagonal blocks on \(\mathbb C^{10}\oplus\mathbb C^6\) and send \((A,B)\) to \((G'(B),F'(A))\). The square restricted to the first block realizes \(G'F'\), so separability of every amplified output would contradict the Choi test there.

These strengthened results are mathematical consequences of the replay and the argument above. The formal obligations in the opening table remain for the original pair.
