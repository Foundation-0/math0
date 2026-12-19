# Symmetric Laurent-jet Hankel obstruction and realization

## Statement

Let $R_{p,n}$ be symmetric rational coefficient matrices, indexed from $n=0$, with $R_{p,n}=0$ for $n\ge L$. The Hankel kernel on pole, order and channel indices is

$$
H_{(p,i,u),(q,j,v)}=\mathbf{1}_{p=q}(R_{p,i+j})_{uv}.
$$

In a symmetric affine Laurent-jet realization, the principal-part states $V_{p,i,u}$ satisfy

$$
H_{ab}=E(V_a,V_b),
$$

where $E$ is the coefficient of the spectral parameter in the affine pencil. The recurrence of the Laurent coefficients therefore forces orthogonality between distinct pole spaces and a rank obstruction on the linear coefficient of the pencil.

The formalisation expresses the obstruction in terms of `Fits K r`, meaning that the rows of $K$ are contained in the span of $r$ functions. For symmetric coefficient data with a uniform order bound, `Budget R r` (existence of an abstract jet model whose linear coefficient satisfies this bound) is equivalent to `Fits (H R) r`. Restricting to a particular pole and shifting the jet order gives the same equivalence with the corresponding shifted Hankel kernel.

## Realization

Given a Hankel row basis $a_i=(p_i,n_i,u_i)$ of size $r$, put $a_i^+=(p_i,n_i+1,u_i)$ and define

$$
\begin{aligned}
G_{ij}&=H_{a_i,a_j},\\
A_{ij}&=-p_iH_{a_i,a_j}-H_{a_i^+,a_j},\\
B_{iu}&=\sum_{p\in P} H_{(p,0,u),a_i}.
\end{aligned}
$$

For a list $P$ of distinct poles, the symmetric pencil $D(x)=A+xG$ has trivial kernel whenever all coefficients at $x$ vanish. Its response is

$$
B^\mathsf{T}D(x)^{-1}B
=\sum_{p\in P}\sum_{n=0}^{L-1}\frac{R_{p,n}}{(x-p)^{n+1}},
$$

with any zero principal part interpreted as zero. The proof constructs the inverse action on Hankel rows by the terminating jet recurrence and uses symmetry to detect a row-space vector from its values on the basis. In the finite coefficient setting, taking $P$ to contain every active pole gives the full prescribed response.

The formal statements cover the abstract jet budget, pole-restricted shifted kernels, and the finite-pencil construction conditional on a supplied row basis. Extraction of a finite basis from arbitrary coefficient data and numerical Jordan-block multiplicities remain open formalisation steps.

## Verification

`SymmetricLaurentJetHankel.lean` uses `Init` alone. Its 27 theorems include `gram`, `obstruction`, `exact_budget`, `profile`, `nonsingular` and `realization`. All compile on Lean 4.36.0 with warnings treated as errors and pass ordinary and fresh kernel replay. The axiom dependencies of every theorem are confined to `propext`, `Classical.choice` and `Quot.sound`.

The exact rational verifier `verify.py` constructs principal submatrices by row reduction, compares shifted Hankel ranks, and checks both the direct response and an extension with affine coupling on 15 families at 60 off-pole evaluations. It also checks 31 negative controls and a rank-two example with a zero simple-pole coefficient and a nonzero double-pole coefficient. All three isolated execution modes produce identical output.
