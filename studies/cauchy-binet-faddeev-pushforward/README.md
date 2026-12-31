# Weighted Cauchy–Binet, Faddeev–LeVerrier and orientation

For $N$ points $u_1,\dots,u_N$ in dimension $d$ with weights $w_i$, set $S=\sum_i w_i\,u_iu_i^\top$. This Lean 4 study expresses the weighted sum of their $p\times p$ Gram determinants as a coefficient of $\det(I+\lambda S)$. It proves the Faddeev–LeVerrier recursion for those coefficients and gives a determinant test that can distinguish a point cloud from its reflection.

## Main theorems

Write $e_p(S)=[\lambda^p]\det(I+\lambda S)$, $B_0=I$ and $B_m=e_m I-S\,B_{m-1}$. Statements and short proofs are in [PROOFS.md](PROOFS.md).

| Theorem | Lean name | Holds over |
| :--- | :--- | :--- |
| $e_p(S)=\sum_{\lvert I\rvert=p}\bigl(\prod_{i\in I}w_i\bigr)\det G_I$ | `weighted_cauchy_binet_charpoly` | any commutative ring |
| $\sum_{(i_1,\dots,i_p)}w_{i_1}\cdots w_{i_p}\det(u_{i_a}^\top u_{i_b})=p!\,e_p(S)$ | `ordered_tuple_pushforward` | any commutative ring |
| That sum is $0$ for $p>d$, term by term, for every $N$ | `pushforward_vanishes_above_dim` | any commutative ring |
| Cauchy–Binet gives $\det G_I=\sum_J(\det u_{I,J})^2$ | `cauchy_binet`, `det_gram_eq_sum_sq` | any commutative ring |
| $w\ge0$ makes every term and every $e_p$ non-negative | `weighted_gram_pushforward_nonneg` | linearly ordered commutative rings |
| $\mathrm{adj}(I+\lambda S)=\sum_{m<d}\lambda^mB_m$ and $B_d=0$ | `adjugate_one_add_X_smul`, `cayley_hamilton_termination` | any commutative ring |
| $m\,e_m=\mathrm{tr}(S\,B_{m-1})$ for $m\ge1$ | `faddeev_leverrier_trace_recurrence` | any commutative ring |
| The determinant-free recursion computes every $e_m$ and $B_m$ | `faddeevLeVerrier_eq` | $\mathbb Q$-algebras |
| $\det(A+xy^\top)=\det A+y^\top\mathrm{adj}(A)\,x$ | `det_add_vecMulVec` | any commutative ring, any square $A$ |
| $\det(I+\lambda S)\,x^\top(I+\lambda S)^{-1}x=\sum_{m<d}\lambda^m\,x^\top B_mx$ | `thomson_schur_quadratic_resolvent` | $I+\lambda S$ invertible |
| $e_{p+1}(S+c\,xx^\top)=e_{p+1}(S)+c\,x^\top B_p(S)\,x$ | `detCoeff_add_rank_one`, `append_point_update` | any commutative ring |
| $x^\top B_p(S)\,x=\sum_{\lvert I\rvert=p}\bigl(\prod_{i\in I}w_i\bigr)\det G_{\{x\}\cup I}$ | `quadratic_eq_bordered_gram_sum` | any commutative ring |
| $\det M(XQ^\top)=\det Q\,\det M(X)$ with $\det Q=\pm1$ | `det_chirality_transform`, `det_covariant` | integral domains |
| Functions of $XX^\top$ cannot see a reflection; $\det M(X)\ne0$ can | `gram_blind_to_chirality`, `det_separates_mirror_image` | domains with $2\ne0$ |

The theorems use arbitrary finite index types. `FinForm.lean` restates the main ones for `Fin N` and `Fin d`.

## Scope

- For $M(X)=c\,\hat U(X)^\top F(X)$, one equivariant factor and one invariant factor give a one-sided transformation of $M$. Its determinant changes sign under reflection (`moment_rightCovariant`, `moment_leftCovariant`). If both factors move with the points, $M(XQ^\top)=Q\,M(X)\,Q^\top$ preserves the determinant (`moment_two_sided_blind`).

- If a reflection fixes the labelled cloud, then $\det M(X)=0$ for every one-sided covariant $M$ when $2\ne0$ in a domain (`det_eq_zero_of_achiral`). Over a field this includes clouds in a hyperplane with normal $n$ satisfying $n^\top n\ne0$ (`det_eq_zero_of_hyperplane`). A nonzero determinant witnesses chirality. A zero can occur for any cloud, since $M=0$ satisfies covariance.

- The claim $\det Q=\pm1$ uses a domain. The $1\times 1$ matrix $(3)$ is orthogonal over $\mathbb Z/8$ and its determinant is $3$ (`det_orthogonal_needs_domain`). In characteristic two, $+1$ and $-1$ coincide.

- The count of $p$-subsets exceeds the $Nd^2$ products used to form $S$ when $2\le p\le N-2$ and $N>2d^2+1$ (`subset_count_dominates`). For $p=2$ the threshold is exact (`mul_lt_choose_two_iff`). For $p=N-1$ there are $N$ subsets (`subset_count_not_dominant`). Including $d\cdot d^3$ for the recursion gives a sufficient threshold of $N>3d^2+1$ (`subset_count_dominates_total`).

- The formula for $x^\top B_p x$ uses the $e_k$ and the vectors $S^kx$ (`quadratic_eq_krylov_sum`). Given the coefficients, updating all $d$ of them takes $d$ matrix–vector products and at most $O(d^2)$ additional scalar operations, giving an $O(d^2)$ cost per coefficient.

- Mathlib supplies the principal-minor expansion, the Weinstein–Aronszajn identity and Cayley–Hamilton. The proofs here derive Cauchy–Binet from the first two identities and extend Mathlib's unit-determinant update formula to arbitrary square matrices.

## Reproduce

Lean `v4.36.0` with Mathlib `v4.36.0`, and Python 3.11+ (standard library only).

```bash
set -euo pipefail
lake exe cache get
lake build                                             # warnings are errors
lake env lean VerifyAxioms.lean | diff axiom_audit.log -

# Kernel replay with one process per module
for m in Basic CauchyBinet Positivity Counting Faddeev Resolvent Chirality FinForm; do
  lake env leanchecker "CauchyBinetFaddeev.$m"
done

python3 -I -B verify_cauchy_binet_faddeev.py --json | diff certificate.json -
python3 -I -O -B verify_cauchy_binet_faddeev.py --json | diff certificate.json -
python3 -I -B -W error verify_cauchy_binet_faddeev.py --json | diff certificate.json -
sha256sum -c SHA256SUMS
```

`VerifyAxioms.lean` prints the axioms of the 47 headline theorems, then checks every declaration in the package and fails if any depends on something other than `propext`, `Classical.choice` and `Quot.sound`.

`verify_cauchy_binet_faddeev.py` tests the same identities in exact rational arithmetic on random points, weights and orthogonal matrices for $d\le4$ (837 checks, under a second). It uses Leibniz determinants, cofactor adjugates and Gauss–Jordan inverses, and shares no code with the Lean proofs.
