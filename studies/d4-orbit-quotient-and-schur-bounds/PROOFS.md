# Proofs

Notation: $G$ is a finite group, $\rho$ a matrix representation, $K$ a field. $T$ *intertwines* $\rho_1,\rho_2$ if $\rho_1(g)T = T\rho_2(g)$ for all $g$; for $\rho_1=\rho_2$ this is equivariance. Lean names are in `code`.

## 1. The grid (`Grid.lean`)

The quarter turn is $(i,j)\mapsto(j,7-i)$ and the mirror is $(i,j)\mapsto(i,7-j)$. With Mathlib's `DihedralGroup 4`, `r k` acts as the $k$-fold quarter turn and `sr k` as that followed by the mirror; `grid_action_formulas` lists all eight maps.

**Fixed cells.** No rotation other than the identity fixes a cell, and neither do the axis mirrors, because $7-i=i$ has no integer solution. Each diagonal mirror fixes its $8$ diagonal cells. Burnside's lemma gives $(64+8+8)/8 = 10$ orbits (`burnside_count`).

**Orbits.** Folding by $a=\min(i,7-i)$, $b=\min(j,7-j)$ and sorting sends a cell to a pair $0\le \mathrm{lo}\le \mathrm{hi}\le 3$. This label is invariant and separates orbits (`orbitIdx_eq_iff`). There are $10$ such pairs: $4$ with $\mathrm{lo}=\mathrm{hi}$ (orbit size $4$) and $6$ with $\mathrm{lo}<\mathrm{hi}$ (orbit size $8$) (`card_orbit`, `orbit_size_census`). The two counts are proved separately and agree.

## 2. Orbit compression (`Reynolds.lean`)

Let $G$ permute a finite set $X$ with orbit map $\pi:X\to O$, and let $Q_{x,o}=[\pi(x)=o]$, $D=\mathrm{diag}(|o|)$.

1. $Q^\top Q = D$ and $\rho(g)Q=Q$.
2. A matrix with invariant columns is constant on orbits, so it equals $QY$ for some $Y$. Hence $E=QD^{-1}Q^\top$ fixes it.
3. The Reynolds matrix $P=\frac1{|G|}\sum_g\rho(g)$ has invariant columns, so $EP=P$. Since $PQ=Q$ and $P^\top=P$, also $EP=E$. Therefore $P=QD^{-1}Q^\top$ (`reynolds_eq_orbit`).
4. If $M$ is equivariant, then $MQ$ has invariant columns, so $MQ=Q\widehat M$ with $\widehat M=D^{-1}Q^\top MQ$ (`mul_orbitMat_eq`). It is unique because $Q$ has a left inverse (`compress_unique`), and $\widehat{MN}=\widehat M\widehat N$ (`compress_mul`).

Over $\mathbb R$, $\widetilde Q=QD^{-1/2}$ satisfies $\widetilde Q^\top\widetilde Q=1$ and $\widetilde Q\widetilde Q^\top=P$, and symmetric $M$ give symmetric compressions (`mul_orbitIso_eq`).

This describes $M$ only on the invariant subspace. The $A_2$ projector is equivariant and nonzero, and it compresses to $0$ (`board_compression_not_faithful`).

## 3. Matrix units and exact blocks (`MatrixUnits.lean`)

A *unit system* consists of irreducible matrix representations $\sigma_i$ of degree $d_i$ and elements $e^i_{ab}\in K[G]$ with

$$e^i_{ab}e^j_{cd}=\delta_{ij}\delta_{bc}\,e^i_{ad},\qquad \sum_{i,a}e^i_{aa}=1,\qquad g\,e^i_{ab}=\sum_c\sigma_i(g)_{ca}e^i_{cb},\qquad \sigma_j(e^i_{ab})=\delta_{ij}E_{ab}.$$

**Existence.** For every finite $G$ over an algebraically closed field in which $|G|$ is invertible, $K[G]\cong\prod_i M_{d_i}(K)$ by Maschke and Wedderburn–Artin; pull back the standard matrix units (`exists_unitSystem`). Alternatively, the Schur orthogonality and completeness relations give $e^i_{ab}=\frac{d_i}{|G|}\sum_g\sigma_i(g^{-1})_{ba}\,g$ (`ofOrthogonality`).

**Schur's lemma.** Since $\sigma_i$ maps onto all of $M_{d_i}(K)$, the $\sigma_i$ are irreducible, have scalar commutant, and admit no nonzero intertwiner for $i\ne j$ (`irreducible`, `schur_scalar`, `schur_zero`).

**Adapted basis.** Let $\rho$ have any dimension $n$. Factor the idempotent $\rho(e^i_{00})=J_iL_i$ with $L_iJ_i=1_{m_i}$, and set

$$U_{(i,k,a)}=\rho(e^i_{a0})J_i\ \text{(column } k),\qquad V_{(i,k,a)}=L_i\,\rho(e^i_{0a})\ \text{(row } k).$$

The unit relations give $UV=\sum_{i,a}\rho(e^i_{aa})=1$ and $VU=1$. Let $T$ be an intertwiner from $\rho_2$ to $\rho_1$. It commutes with every $\rho(e^i_{ab})$, so

$$(V_1TU_2)_{(i,k,a),(j,l,b)}=\delta_{ij}\delta_{ab}\,(T_i)_{kl},\qquad T_i=L_i\,T\,J_i ,$$

which says $V_1TU_2=\bigoplus_i T_i\otimes 1_{d_i}$ (`V_mul_mul_U`). In the same way $V\rho(g)U=\bigoplus_i 1_{m_i}\otimes\sigma_i(g)$ (`V_mul_rho_mul_U`). Two consequences:

- $(ST)_i=S_iT_i$ and $(A^{-1})_i=(A_i)^{-1}$ (`block_mul`, `block_inv`);
- $\det A=\prod_i\det(A_i)^{d_i}$, and applying this to $t\cdot1-A$ gives $\mathrm{charpoly}(A)=\prod_i\mathrm{charpoly}(A_i)^{d_i}$ for infinite $K$ (`det_eq_prod`, `charpoly_eq_prod`).

## 4. $D_4$ and the grid (`Characters.lean`, `Board.lean`)

| | $1$ | $r^2$ | $r,r^3$ | axis mirrors | diagonal mirrors |
| :-- | --: | --: | --: | --: | --: |
| $A_1$ | $1$ | $1$ | $1$ | $1$ | $1$ |
| $A_2$ | $1$ | $1$ | $1$ | $-1$ | $-1$ |
| $B_1$ | $1$ | $1$ | $-1$ | $1$ | $-1$ |
| $B_2$ | $1$ | $1$ | $-1$ | $-1$ | $1$ |
| $E$ | $2$ | $-2$ | $0$ | $0$ | $0$ |

These are the traces of explicit integer matrices (`trace_irrRepZ`). Row, column, matrix-entry orthogonality and completeness are finite integer identities checked by the kernel, so section 3 applies over every field of characteristic zero (`d4Units`). The projectors are $P_\chi=\frac{\deg\chi}{8}\sum_g\chi(g)\rho(g)$ (`d4_proj_eq`).

On the grid $\mathrm{tr}\,\rho(g)$ is the number of fixed cells, so $m_\chi=\frac18\sum_g\chi(g)|\mathrm{Fix}(g)|$, giving

$$\tfrac{64+16}8=10,\quad \tfrac{64-16}8=6,\quad \tfrac{64-16}8=6,\quad \tfrac{64+16}8=10,\quad \tfrac{2\cdot 64}8=16$$

(`board_mult`). The rank of an idempotent is its trace, so the projector ranks are $10,6,6,10,32$ (`board_projectors`).

Over $\mathbb R$, $\rho(g)$ and $\sigma_\chi(g)$ are orthogonal, so $\rho(e^\chi_{00})$ is a symmetric idempotent and factors as $JJ^\top$ with $J^\top J=1$. Then $V=U^\top$, and one orthogonal $W=U$ block-diagonalizes every equivariant $M$; symmetric and positive definite matrices keep those properties in each block (`board_orthogonal_block_diagonalization`).

## 5. Schur complements and Woodbury (`SchurComplement.lean`)

Let $M=\begin{pmatrix}A&B\\C&D\end{pmatrix}$ commute with $\rho_1\oplus\rho_2$ and let $A$ be invertible. Comparing blocks, $A,B,C,D$ are intertwiners, hence so are $A^{-1}$ and $S=D-CA^{-1}B$ (`schur_equivariant`). By functoriality,

$$S_i=D_i-C_iA_i^{-1}B_i$$

(`block_schur`), and with $\det M=\det A\det S$,

$$\det M=\prod_i\det(A_i)^{d_i}\det(S_i)^{d_i}$$

(`det_schur_isotypic`). If $M$ is positive definite, so are $A$ and $S$ (`posDef_pivot_and_schur`), and $A$ is automatically invertible. `schur_factorization_finite_group` states this for every finite group over $\mathbb C$ and all block sizes, with one fixed list of irreducible representations; `schur_factorization_D4` states it over $\mathbb R$ with the five labels above.

For an equivariant update, $(A+UCV)^{-1}$ is equivariant with blocks $(A_i+U_iC_iV_i)^{-1}$, and $\det(A+UCV)=\prod_i\big(\det A_i\,\det C_i\,\det(C^{-1}+VA^{-1}U)_i\big)^{d_i}$ (`woodbury_isotypic`).

## 6. Linear programs (`QuotientLP.lean`, `OrbitLP.lean`)

Let $\mathcal P=\{x: Ax\le b\}$ with $\rho(g)\mathcal P=\mathcal P$ and $c^\top\rho(g)x=c^\top x$, and let $\bar x=\frac1{|G|}\sum_g\rho(g)x$.

If $x\in\mathcal P$, then $\bar x$ is a convex combination of points of $\mathcal P$, so $\bar x\in\mathcal P$. By linearity $c^\top\bar x=c^\top x$, and reindexing the sum shows $\rho(h)\bar x=\bar x$ (`lp_reynolds_preserves`). Hence

$$\{c^\top x:x\in\mathcal P\}=\{c^\top x:x\in\mathcal P\cap V_{\mathrm{inv}}\}$$

(`lp_values_eq`). This also covers infeasible and unbounded programs and optima that are not attained. If $x$ is optimal, so is $\bar x$ (`lp_optimum_on_invariants`).

For a permutation action, invariant points are exactly $x=Qy$, so the program equals $\{(AQ)y\le b\}$ with objective $(Q^\top c)^\top y$, one variable per orbit (`lp_orbit_reduction`; $64\to10$ in `board_lp_reduction`).

**Quotient potentials.** Suppose $G$ preserves the edges, costs $w$, goals and weights $\mu$ of a transition graph, and $h\ge0$ vanishes on goals with $h(u)-h(v)\le w(u,v)$ on edges. Then $q(\pi(u))=\frac1{|G|}\sum_g h(gu)$ is well defined on orbits, is nonnegative, vanishes on goals, satisfies $q(\pi u)-q(\pi v)\le w(u,v)$ on every edge, and has the same $\mu$-weighted sum (`lipschitz_orbit_bridge`).
