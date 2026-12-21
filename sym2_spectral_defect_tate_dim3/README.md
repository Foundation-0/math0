# From $L(E,s)$ to $\mathrm{Sym}^2E$ and $\mathrm{NS}(E\times E)$: what a quadratic key transfers and where it stops

A positive-definite quadratic key with three parts is used for the Néron–Tate height on $E(\mathbb Q)$:

1. square completion with a scaling parameter, and $k^2$-scaling, which exclude torsion relations without dividing by primes;
2. the sharp second-moment spectral-defect bound $F\ge 2kc^2(n+2)/(n-k+2)$;
3. a squeeze $g\le q=g+\Delta\le c$ on a Gram cone.

This study asks whether the key moves from degree two ($a_p$, rank-one heights) to the degree-three self-dual setting: the symmetric square, with trace $b_p=a_p^2-p$, and the Néron–Severi lattice of $E\times E$, whose rank is $3$ without complex multiplication and $4$ with it.

**Answer.**

* **It transfers on the lattice side.** The intersection form on $\mathrm{NS}(E\times E)$ has signature $(1,\rho-1)$. Its restriction to the orthogonal complement of an ample class is negative definite, with explicit integral bases, discriminants and minimum norm $2$. On that complement all three parts of the key hold exactly. The new graph direction of an endomorphism $\phi$ of degree $d$ and trace $t$ has primitive norm $2(4d-t^2)$. That norm is positive exactly when $\phi\notin\mathbb Z$.
* **It stops on the trace side.** The normalised trace $x_p=b_p/p$ lives in the asymmetric box $[-1,3)$. Laws with the same first two moments have third moments filling $[0,8/3]$ (no CM) or $[2,14/3]$ (CM), so a bound that sees only second moments cannot see the skew. A local fixed line at every prime does not give a global invariant. Explicit counterexamples to both inferences are proved.
* **The two sides meet in one identity.** For the Frobenius graph, $4p-a_p^2=3p-b_p$. Integrality makes this gap at least $3$, which is exactly the sharp upper bound $b_p\le 3p-3$.

Six Lean 4 modules (122 theorems, `Init` only, no `sorry`, no custom axioms, no `native_decide`) prove the algebra. A Python verifier (313 checks, integers and fractions only) tests every numerical claim, using point counts at all good primes below $10^4$.

**Correction to a common statement.** The moments of $x_p$ for a CM curve over $\mathbb Q$ are $(m_1,m_2,m_3,m_4)=(0,2,3,10)$, not $(0,2,2,7)$ (`CM_claim_refuted`). The non-CM values $(0,1,1,3)$ are correct.

## 1. The lattice

Write a class as $x=f_1F_1+f_2F_2+z\Delta+w\Gamma_\phi$, where $F_1=\{0\}\times E$, $F_2=E\times\{0\}$, $\Delta$ is the diagonal and $\Gamma_\phi$ is the graph. The geometric input is the Gram matrix

$$
G_4=\begin{pmatrix}0&1&1&1\\1&0&1&d\\1&1&0&1+d-t\\1&d&1+d-t&0\end{pmatrix},
\qquad D=4d-t^2 .
$$

Everything else is integer algebra on $G_4$. Setting $w=0$ gives the rank-three lattice.

| Statement | Lean |
|---|---|
| $\det(J_3-I_3)=2$, $\det(G_3-\lambda)=-(\lambda-2)(\lambda+1)^2$, explicit eigenvectors | `gram3_det`, `gram3_charpoly`, `gram3_eigenvectors` |
| $\det G_4=t^2-4d=-D$ | `gram4_det` |
| $2Q(x)=4ab-(2z+tw)^2-Dw^2$ in coordinates $a,b,z,w$ for $F_1,F_2,U=\Delta-F_1-F_2,W=\Gamma_\phi-dF_1-F_2$ | `two_Q_completed`, `coords_reconstruct` |
| on $H_0^\perp$, $H_0=F_1+F_2$: $-2Q=4a^2+(2z+tw)^2+Dw^2$ | `neg_two_Q_on_H0perp` |
| on $H_1^\perp$, $H_1=F_1+F_2+\Delta$: $-2Q=(2a+b)^2+3b^2+Dw^2$ | `neg_two_Q_on_H1perp` |
| Hodge index: $Q<0$ on nonzero classes of $H_0^\perp$, $H_1^\perp$ when $D>0$, and on rank three always | `hodge_index_H0`, `hodge_index_H1`, `hodge_index_rank3_H0` |
| $Q$ is even, so $-Q\ge2$ on nonzero primitive classes | `Q_even`, `min_norm_two` |

**Integral bases and discriminants** (`H0perp_basis`, `H0perp_gram`, `H0perp_disc`, `H1perp_basis_odd`, `H1perp_basis_even`, `H1perp_gram`, `H1perp_disc`). With $A=F_1-F_2$, $B_1=F_1+U$, $B_2=F_2+U$ and $2R=2W-tU$:

| lattice | $H$ | basis of $H^\perp\cap\mathrm{NS}$ | Gram of $-Q$ | discriminant |
|---|---|---|---|---:|
| rank 3 | $H_0$ | $A,U$ | $2I_2$ | $4$ |
| rank 3 | $H_1$ | $B_1,B_2$ | $\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$ | $3$ |
| rank 4 | $H_0$ | $A,U,W$ | $\langle2\rangle\oplus\left(\begin{smallmatrix}2&t\\t&2d\end{smallmatrix}\right)$ | $2D$ |
| rank 4, $t$ odd | $H_1$ | $B_1,B_2,2R$ | $M\oplus\langle 2D\rangle$ | $6D$ |
| rank 4, $t=2s$ | $H_1$ | $B_1,B_2,R$ | $M\oplus\langle D/2\rangle$ | $3D/2$ |

For $\mathbb Z[\zeta_3]$, $\mathbb Z[i]$ and $\mathbb Z[(1+\sqrt{-7})/2]$ the two discriminants are $(6,18)$, $(8,6)$ and $(14,42)$. The formula $\det(H_0^\perp)=\det(\mathrm{NS})\cdot H^2$ holds for $H_0$. For $H_1$ it fails: the right general formula is $|\det G|\,H^2/\delta^2$, where $\delta\mathbb Z$ is the image of $v\mapsto H\cdot v$. The verifier checks this formula over 440 pairs $(t,d)$.

**The new graph direction** (`twoR_orthogonal`, `twoR_norm`, `conjugate_graph`, `graph_split`).

* $2R=\Gamma_\phi-\Gamma_{\bar\phi}$ is orthogonal to $F_1,F_2,\Delta$ and $-Q(2R)=2D$.
* The class $\Gamma_\phi-2R$ has every intersection number of the graph of $\bar\phi=t-\phi$, and $\Gamma_\phi\cdot\Gamma_{\bar\phi}=D=\deg(2\phi-t)$.
* $2\Gamma_\phi=2v_{\rm old}+2R$ with $v_{\rm old}\in\langle F_1,F_2,\Delta\rangle$ and $Q(2v_{\rm old})=2D$.

**Rank-gap criterion** (`disc_zero_iff`, `degree_form`, `disc_is_degree`, `degree_form_definite`, `order_disc`, `matrix_gap`).

* $D=0$ iff $t=2m$ and $d=m^2$.
* $4\deg(m+n\phi)=(2m+nt)^2+n^2D$, and $D$ is itself the degree of $2\phi-t$. Positivity of degrees therefore forces $D\ge0$, with $D=0$ exactly for scalars.
* For $\phi=r+s\omega$ with $\omega^2-T\omega+N=0$: $D=s^2(4N-T^2)$.

**Projection off $H$ alone does not see the gap** (`proj_H0`, `proj_H0_graph`, `one_step_counterexample`). The projection of $\Gamma_\phi$ off $H_0$ has $q=(1+d)^2/2$ for every $\phi$, including the identity, where $D=0$. The norm proportional to $D$ appears only after the whole old lattice $\langle F_1,F_2,\Delta\rangle$ is removed.

## 2. The key on the primitive lattice

`PrimitiveKey` works with $q=-Q$ on $H_0^\perp$.

| Statement | Lean |
|---|---|
| $(1+hu)(q(z)+hu\,q(z+kv))=huk^2q(v)+q((1+hu)z+hukv)$ (cleared of $1/u$) | `square_completion`, `square_completion_scalar` |
| hence $huk^2q(v)\le(1+hu)(q(z)+hu\,q(z+kv))$ for $z,v\in H_0^\perp$ | `key_inequality` |
| $q(kv)=k^2q(v)\ge 2k^2$ for nonzero $v$, and torsion freeness | `Q_smul`, `scaling_lower_bound`, `torsion_free` |
| squeeze $4q(v)=q(2v-w\cdot2R)+2Dw^2$, with the first term in the old lattice and orthogonal to $2R$ | `squeeze` |
| a strict gap $C<q$ excludes a relation; at $C=q$ the bound is attained by $z=-v$, $h=u=1$, $k=2$ | `strict_gap_excludes`, `equality_witness` |

Positivity alone gives torsion freeness of the source lattice. To make a map out of it injective, one needs a strict gap and a genuine witness for each relation.

## 3. The spectral-defect bound

`SpectralDefect` takes retained eigenvalues $\lambda_1,\dots,\lambda_s$, $k$ further zeros, $n=s+k$, and

$$
F=\Big(\sum\lambda-nc\Big)^2+2\sum(\lambda-c)^2 .
$$

This $F$ is the second moment of $g^{\mathsf T}(\Lambda-c)g$ for a Gaussian $g$. With $x=\lambda-c$ and $A=\sum x-kc$, the exact identity is

$$
(s+2)F-2kc^2(n+2)=\sum_j(2x_j+A)^2+2\Big(s\sum x^2-\big(\textstyle\sum x\big)^2\Big)\ \ge 0
$$

(`defect_identity`, `defect_bound`, `cauchy_schwarz`). Equality holds when every $\lambda_j=c(n+2)/(s+2)$ (`defect_equality`). The constants are listed in `defect_table`: $8/3$ and $8$ for $n=2$; $5/2$, $20/3$ and $15$ for $n=3$. A symmetric cap on $[-1,3]$ must take $c=3$. That gives $B(1,3,3)=45/2$, nine times the variance-matched $5/2$, against $32/3$ for the box $[-2,2]$ (`defect_constants`).

## 4. The symmetric square at a good prime

| Statement | Lean |
|---|---|
| $\mathrm{Sym}^2$ is multiplicative; $\operatorname{tr}\mathrm{Sym}^2g=(\operatorname{tr}g)^2-\det g$; $\det\mathrm{Sym}^2g=(\det g)^3$ | `sym2_mul`, `sym2_trace`, `sym2_det` |
| for the Frobenius $\left(\begin{smallmatrix}0&-p\\1&a\end{smallmatrix}\right)$: $\det(I-Y\,\mathrm{Sym}^2)=1-bY+pbY^2-p^3Y^3$ | `sym2_frob_trace`, `sym2_local_factor` |
| $=(1-pY)(1-(a^2-2p)Y+p^2Y^2)$; the eigenvalue $p$ is always present | `local_factor_split`, `sym2_frob_fixed_line` |
| unitary form $1-xZ+xZ^2-Z^3=(1-Z)(1-(x-1)Z+Z^2)$ | `unitary_factor` |
| $b_p=p^2+p+1-\#E(\mathbb F_{p^2})$ | `trace_from_p2_count` |
| $a^2\le4p$ gives $-p\le b\le3p$; $b=-p$ iff $a=0$ | `weil_interval`, `lower_endpoint_iff` |
| $p$ prime gives $b\le 3p-3$ and $3\le4p-a^2\le4p$; $4p-a^2\equiv0,3\pmod 4$ | `weil_sharp`, `prime_not_square`, `sym2_interval`, `gap_mod_four` |
| $b=3p-3$ iff $p=k^2+k+1$ and $a=\pm(2k+1)$ | `upper_endpoint_iff` |

**Local fixed lines are not invariants** (`conj_diagonal`, `each_has_fixed_line`, `no_common_fixed`, `involution_traces`, `supersingular_factor`). On trace-zero $2\times2$ matrices, conjugation by $\mathrm{diag}(1,-1)$ and by the swap are $\mathrm{diag}(1,-1,-1)$ and $\mathrm{diag}(-1,1,-1)$. Every element of the group they generate fixes a line, and each nontrivial element has trace $-1$, the value $x_p=-1$ with local factor $(1-Z)(1+Z)^2$. Yet only $0$ is fixed by both. Extracting $(1-Z)$ prime by prime therefore does not produce a global trivial summand.

## 5. Moments

`MomentTomography` encodes the model laws by their invariant counts. The $r$-th moment of a character is the number of walks of length $r$ on the Clebsch–Gordan graph.

| law | $m_0,\dots,m_6$ | Lean |
|---|---|---|
| $SU(2)$, no CM (Riordan numbers) | $1,0,1,1,3,6,15$ | `nonCM_moments` |
| torus, split half of CM | $1,1,3,7,19,51,141$ | `torus_moments` |
| normaliser of the torus, CM over $\mathbb Q$ | $1,0,2,3,10,25,71$ | `CM_moments` |

Each row is also recovered from $x=Y^2-1$ and the moments of $Y$: Catalan numbers for the semicircle (`semicircle_moments`) and $\binom{2j}{j}$ for the circle (`circle_moments`). The verifier recomputes all three rows a third way, by Weyl integration.

**Second moments are blind to the skew** (`second_moment_blind`, `certificates`, `slice_bounds`). For any finite law on $[-1,3]$ with mean $0$:

* $m_2\le3$;
* $m_2=1$ forces $0\le m_3\le 8/3$;
* $m_2=2$ forces $2\le m_3\le14/3$.

The dual certificates are $(x+1)(x-1)^2$, $(3-x)(3x+1)^2$, $(x+1)(x-2)^2$, $(3-x)(3x+2)^2$ and $(x+1)(3-x)$. Two-point laws attain all four endpoints. The model values $m_3=1$ (no CM) and $m_3=3$ (CM) lie strictly inside the two slices.

## 6. Seven curves

`CurveCounts` checks $a_p$ in the kernel at every good prime below $100$ for the minimal models of $11a$, $14a$, $37a$, $389a$, $27a$, $32a$ and $49a$. It counts by Euler's criterion, plus brute force at $p=2$. The tables yield:

* the sharp Weil bound $a_p^2\le4p-3$ (`tables_weil_sharp`);
* the attained upper endpoint $b_p=3p-3$ for $37a$ at $p=3$ and $389a$ at $p=7$ (`upper_endpoint_attained`);
* $a_p=0$ exactly at the inert primes of the three CM curves (`CM_inert_zero`);
* $a_{19}=0$ for both $37a$ and $32a$, although only $32a$ has CM (`same_frobenius_at_19`).

The verifier counts with a square-root table at every good prime below $10^4$ and brute force below $100$. It counts $\#E(\mathbb F_{p^2})$ by brute force up to $p=13$, and it reads the Lean tables back from `CurveCounts.lean` to compare them. Exact sample moments over about 1228 primes:

| curve | $\lfloor10^6 m_1\rfloor$ | $\lfloor10^6 m_2\rfloor$ | $\lfloor10^6 m_3\rfloor$ | $\lfloor10^6 m_4\rfloor$ |
|---|---:|---:|---:|---:|
| 11a | −8548 | 953884 | 874785 | 2653078 |
| 14a | −18313 | 992606 | 966658 | 2934588 |
| 37a | −12416 | 952401 | 942129 | 2866588 |
| 389a | −16383 | 982126 | 954645 | 2930335 |
| 27a | −4618 | 1970837 | 2901696 | 9667161 |
| 32a | −22015 | 1952202 | 2846814 | 9570305 |
| 49a | −20492 | 1954617 | 2850625 | 9555538 |

For each CM curve, $m_3$ is closer to $3$ than to $2$ and $m_4$ is closer to $10$ than to $7$. The verifier checks both with exact fractions. At $p\le10^3$ the CM third moments are still nearer $2$, so the cutoff matters.

## Scope

Proved here: integer and rational identities and inequalities on the stated Gram matrices, the walk-count moments of the model laws, and point counts of explicit equations.

Taken as input and not formalised:

* the intersection numbers of fibres, diagonal and graphs;
* the identification of $\mathrm{NS}(E\times E)$ with $\mathbb Z^2\oplus\mathrm{Hom}(E,E)$;
* the Hasse bound;
* the Sato–Tate and Hecke equidistribution that link sample moments to model moments.

Nothing is claimed about the Tate conjecture beyond $E\times E$ (where it is classical), about analytic continuation of $L(\mathrm{Sym}^2E,s)$, or about its central values.

## Reproduce

```sh
./check.sh
```

The script requires Lean `v4.36.0` (pinned in `lean-toolchain`) and does the following:

1. builds with warnings as errors;
2. audits the axioms of every theorem; only `propext`, `Classical.choice` and `Quot.sound` occur, and 13 theorems use none;
3. replays all modules with `leanchecker -v` and each module with `leanchecker --fresh`;
4. runs the verifier under `-I -B`, `-I -O -B` and `-I -B -W error`, and compares the outputs byte for byte with `verification/verify_output.txt`.
