# What survives a change of realisation?

## Five operator tests for a finite certificate

A count of corrective squares can certify a lower bound when it guarantees a **positive lift for every prescribed datum**. Which lift it buys matters. We prove that the finite graph in the elimination argument, after removing the radical of the ambient form, has precisely the form of a primitive positivity test. In the reverse direction we construct a connected graded rational algebra for **every** nonsingular rational form with a marked negative block. Adjoining just one positive square in the middle grade suffices. The signed primitive test there is the original Schur complement, including when that test fails.

| Result | Status | Data that must survive |
|---|---|---|
| Minimal observable representation | `EXACT_ISOMORPHISM` between minimal representations of the same observations | Readouts and all specified continuations |
| Dilation and spectral flags | `QUOTIENT_TRANSFER` with an exact isomorphism of labelled finite flags | Invariant kernel, cuts, heights and orientation |
| Elimination and primitive forms | `EXACT_ISOMORPHISM` of reduced paired spaces | Free sign, section, radical and signed form |
| Tensor contraction | `QUOTIENT_TRANSFER` by exact evaluation | Input and output maps, with a separate error rule |
| Finite determination | `QUOTIENT_TRANSFER` on specified fibres | Observable directions and a quantitative bound on what is hidden |
| Stronger identifications without these data | `NO_FORCED_LINK_OBSTRUCTION` | Counterexamples in each section |

All finite forms below are rational unless otherwise stated. Positivity refers to the ordinary ordering, equivalently to the real extension by rational diagonalisation. We use $B[v]=B(v,v)$. An isomorphism of paired spaces is a linear bijection preserving the form. Source locations are relative to the supplied reference collection. The December catalogue is identified by its unique suffix `sparse_repo/CONTENTS.md`.

### Reading the two flow sources

Alpöge and Buckmaster, *Finite-time blow-up for the Navier-Stokes equations*, 31 December, is cited below as **AB**, at `buckmaster_ns/paper/finite-time-blow-up-navier-stokes.pdf`. The repository reports a successful interval computation. Its formal implication starts with data satisfying conditions. The numerical verification lies outside it. The patched package was distributed without a fresh build (`buckmaster_ns/README.md:3-13,38-43,57-69`). In particular `CellSystemCondition` yields a certificate, then a weak periodic profile and the breakdown conclusions. A smooth profile is periodic up to an isometry, $W(s+P,y)=R W(s,R^{-1}y)$. See `buckmaster_ns/lean/README.md:23-41,55-101` for differences between the paper and the formal statements. We use those implications as context. We have neither rerun the data nor proved a new result on singular flow.

The other catalogue identifies **388** as robust blow-up for **unforced** flow, **389** as the arithmetic tensor curve, **390** as vacuum cosmic censorship and **391** as Newtonian explosions. Its forced computation entry is **376** (`sparse_repo/CONTENTS.md:9068,9642,9696,10056,10117`). None of these titles supplies a comparison map. We give a separate forced-flow counterexample in §5.

## 1. What has to factor?

### 1.1 The minimal invariant quotient

Let $V$ be finite dimensional over a field $k$. Choose linear transitions $T_a$ and readouts $r_i:V\to W_i$. A word $w$ acts in time order, with the empty word acting as the identity. Define
$$
 {\cal O}v=(r_iT_wv)_{i,w},\qquad
 K=\bigcap_{i,w}\ker(r_iT_w),\qquad Q=V/K.
$$

**Theorem 1.** $K$ is the largest common invariant subspace inside $\bigcap_i\ker r_i$. Evaluation induces $Q\simeq\operatorname{im}{\cal O}$, intertwining transitions with shifts of the word index. Among surjective linear records $p:V\to Z$ with descending transitions and readouts, $Q$ is terminal. Every such record maps uniquely onto $Q$ over $V$. Its dimension is at least $\dim Q$, with equality exactly for isomorphic records. A new linear test $f$ factors uniquely through $Q$ iff $K\subseteq\ker f$.

**Proof.** Prepending a letter to a continuation proves invariance. Any invariant space killed by all current readouts is killed after every word. The kernel of $p$ is such a space. Hence $pv\mapsto[v]$ is well defined, surjective and forced by surjectivity of $p$. It commutes with every transition and recovers the readouts. The same representative argument gives the test criterion and the evaluation isomorphism. A map between packages intertwining transitions and carrying each readout to its counterpart by a specified linear output map sends the first kernel into the second. The induced maps respect identities and composition by evaluation on representatives.

Compute $K_0=\bigcap_i\ker r_i$, then $K_{j+1}=K_0\cap\bigcap_a T_a^{-1}K_j$. Induction includes exactly the words of length at most $j+1$. Equality at one step gives a fixed point. There are at most $\dim V$ strict drops. Equivalently $\dim Q$ is the rank of the accumulated rows. With $r=e_1^t$ on three coordinates and $T=e_1e_2^t$, $rT=e_2^t$, $T^2=0$. Recording just the first coordinate loses the distinction between $0$ and $e_2$ at the next step. Recording the first two leaves exactly the invariant line $ke_3$ unseen. In infinite dimension a finite quotient exists exactly when the span of the scalar continuation rows is finite dimensional. Independent rows give a surjection to their finite coordinate space, proving necessity in every finite size. A finite basis gives sufficiency. Reading coordinate zero after successive left shifts on finitely supported sequences has unbounded rank.

**Which realisations?** For a family of exact arrows $r_i$, include all of them to obtain the coarsest common record. If only a subset is supplied, even a sound bound on another output need not determine it. Two exact records $p,p'$ have an invertible comparison $C$ of their images with $Cp=p'$ iff their kernels agree. Inclusion in one direction gives just a map. For instance $(x,y)\mapsto x$ and $(x,y)\mapsto y$ both forget one dimension and cannot be compared in this way. For set maps, replace the kernel by equality on fibres. For an invariant with values in a set of possible outputs, equality of the entire sets is the corresponding test.

For Betti, de Rham, $\ell$-adic and crystalline data one must specify where each theory is defined, a common source of correspondences, coefficient extensions or comparison rings, and which maps and tensors are identified. Over a common field, invertible comparisons commuting with the marked maps identify their kernels. At the categorical level the intersection of the kernels of additive functors on every morphism space is a two-sided ideal, since a zero image remains zero after precomposition or postcomposition. Taking morphisms modulo this ideal gives unique descended functors by representatives, jointly faithful by construction. Tensor functors also kill the ideal after tensoring with any arrow. Neither construction supplies the existence of a comparison, a finite-dimensional morphism space, a cycle giving a prescribed projector or a universal category of geometric motives. The finite test framework is in `trophy7_motives_monograph/ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md:17-35,170-181`. For an explicit distinction between observation consistency and recovery with saved information see `keystone_reference/KeystoneMasterTheorem.lean:88-96,152-165`.

### 1.2 Defects and partial computations

For exact linear steps $A_j:X_{j-1}\to X_j$, $B_j:Y_{j-1}\to Y_j$ and comparisons $C_j:X_j\to Y_j$ write $D_j=C_jA_j-B_jC_{j-1}$. Inserting the intermediate terms gives
$$
 C_n A_n\cdots A_1-B_n\cdots B_1 C_0
 =\sum_{j=1}^n B_n\cdots B_{j+1} D_j A_{j-1}\cdots A_1 .
$$
This follows also by separating $D_n$ and inducting. A local defect on reachable input breaks that square. It is visible at the end precisely when the displayed sum on that input survives the final readout. Later projection can kill it, and opposite summands can cancel. Thus even equality of final answers cannot establish all local comparisons.

For a program take relations $P(x)$ instead. Relational composition is union over possible intermediate results. Require a result on each required input and require every possible result to satisfy the stated relation to the exact quantity. These requirements compose by choosing an intermediate witness for existence and applying soundness to every pair for the universal assertion. An empty set would pass soundness alone. If two sound enclosures contain the same exact scalar they intersect. Disjoint enclosures refute at least one premise, whereas overlap does not certify correctness. For example $[1,2]$ and $[2,3]$ both miss zero. A failed attempt to prove inclusion leaves the comparison open.

The source definition `Prog α = Set α` has precisely this bind and a separate existence discipline (`buckmaster_audit/Audit/Common/Prog.lean:5-16,25-34,46-60`). The rounding structure specifies nearest values, ties, upward rounding and arithmetic operations (`buckmaster_audit/Support/NSOrbit/Statements/ArithModel.lean:158-182`). It does not identify an executing library with those functions. A profile, linearisation, selected rows, coercivity and nonlinear bounds can be marked data for a finite record. The passage from enclosures through a weighted inequality to an existence statement is an implication with hypotheses. No linear isomorphism from a set of execution traces to the continuum is given. In particular Theorem 1 is a universal property relative to the selected tests, with no asserted identification with a Grothendieck motive.

### 1.3 Three distinct diagnoses

* **Product contract P4.** Put $u=2^{-53}$, $\eta=2^{-1074}$, $\Sigma=\sum_{k=1}^J x_ky_k$ and $S=\sum|x_ky_k|$. For a finite result the weaker formal contract includes finite factors, $|r-\Sigma|\le(J+1/20)uS+\mathrm{loss}$, and $S=0\Rightarrow r=0$. The loss is zero or $(1+u)^J J\eta/2$. There are separate exceptional value and sign clauses (`buckmaster_audit/Audit/Common/CheckedProduct.lean:7-27,42-67`). The documentation gives no universal error guarantee for the dispatched products. The recorded products passed two checks covering 108 work units each. The extra diagonal sign was tested by the first check. The three consumer stages are `bounds_second_model`, `cell_models` and `holds` (`buckmaster_audit/ASSUMPTIONS.md:22-27`, `buckmaster_audit/Audit/Common/Assumptions.md:90,133`). A different run needs evidence. Section 4 exhibits an exact failure of an implication from tensor equality to the required bound.
* **Hyperbolic sine.** The version 2.44 report gives a **finite** error rounded upwards to $1.94\cdot10^{19}$ units in the last place at `0x1.2b705c15abeb9p+5`. The wrong infinity concerns a power elsewhere. See `headliner_a_buckmaster/BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md:74-83` and its Table 3 source `refs/zimmermann_glibc244/glibc244.txt:835-838,1111-1117,1248,1267-1292`. The argument lies between 32 and 64, so the true result is normal and finite by $2<e<3$. For $2^a\le |z|<2^{a+1}$ the spacing $2^{a-52}$ exceeds $u|z|$. Even the lower figure $1.93\cdot10^{19}$ therefore defeats a hypothetical $5.1u$ relative contract on that call. Returning infinity there would separately violate finiteness. The audited host version is 2.39 and a hyperbolic cosine requirement cannot be substituted for this call (`buckmaster_audit/ASSUMPTIONS.md:12,29-30`).
* **Independent elimination.** The 31 December record has 328 of 866 conditions, with Stage 13 at **0 of 64**. There are 30 structural and base point obligations, 33 elimination and count obligations, and one relation justification. A trial met 29 of the first 30. Elimination ran on constructed data. Some sampled matrices lacked a proved bound, with cause undetermined (`buckmaster_julia/STATUS.md:3-9,41-59,243-259`, `buckmaster_julia/status/stages.toml:159-175`). That leaves a missing proof arrow. A negative vector for the required lower bound on actual admissible data would be a refutation. No such vector is supplied.

Thus only a witnessed violation of a specified contract, with versions and domains matched, breaks that contract. A missing proof prevents certification along that route.

## 2. Scale, flags and the arrow of time

### 2.1 Which operation is reversible?

For smooth fields on space consider
$$
 u_t+(u\cdot\nabla)u+\nabla p=\nu\Delta u+f,\qquad \nabla\cdot u=0 .
$$
At $\lambda>0$ evaluate the fields at $(\lambda x,\lambda^2t)$ and multiply $u,p,f$ by $\lambda,\lambda^2,\lambda^3$ respectively. Every term of the first equation gains $\lambda^3$ and divergence gains $\lambda^2$. These transformations compose by multiplication, with inverse scale $1/\lambda$. On a fixed periodic box arbitrary rescaling need not preserve periods. On space, squared velocity norm at a corresponding time gains $\lambda^{-1}$ by change of variables. Scaling solutions is distinct from advancing a datum in time.

For a scalar component the action on a space-time monomial $x^\alpha t^j$ has weight $1+|\alpha|+2j$. The ideal spanned by monomials of parabolic degree at least $d$ is invariant under substitution, so the linear action descends to that jet quotient. On a spatial line, $J_d=k[x]/(x^d)$ has the Chebyshev basis $T_0=1,T_1=x,T_{j+1}=2xT_j-T_{j-1}$ up to $j=d-1$ in characteristic zero. The triangular coefficient matrix has diagonal $1,1,2,4,\ldots$ with the appropriate truncation. Conjugating the diagonal weights by this matrix gives exactly the same action. Derivation alone does not descend, since $(x^d)'=dx^{d-1}$. One can use a higher jet as input. Polynomial interpolation at Chebyshev nodes as used in AB, Appendix D, and `buckmaster_ns/certificate/nsorbit/bounds/cell_polynomials.py:268-283,360` does not itself identify the remainder ideal with $(x^d)$.

AB Lemma 4.5 and (4.11) give an actual finite-rank commuting Riesz projection $P_u$ for a rescaled return $M$, outside a circle of radius $\Theta\in(e^{-S/4},1)$ avoiding the spectrum. The restriction $M_u$ is invertible. The map $[x]\mapsto P_u x$ is an intertwining isomorphism $X/\ker P_u\simeq\operatorname{ran}P_u$ since the kernel is invariant and $P_u^2=P_u$. This range can include moduli below one. Its rank, the number of profile parameters and the count of free coordinates in §3 answer different questions. There is no supplied map carrying this particular $M_u$ to the monomial weights. Indeed a nontrivial Jordan block cannot be conjugate to such a diagonal action.

### 2.2 The precise finite modification

Here the proposed Frobenius operation on the parameter is pullback by division. The transcription of `ShtukaCondition` is in `shtuka_kdv_motives/refs/DOOR1_SHTUKA_TOY_ENGINE_REPORT.md:113-130`. For a positive real parameter $\mu$, take decreasing finite flags $T(\mu)$ on a fixed space $D$, with level zero $D$ and eventually zero. The trivial flag $O$ has level one zero. Require trivial tails outside a compact positive interval, constancy on some $(\nu,\mu]$ at every $\mu$, strictly increasing positive cuts $a_i$ and nonzero types. For every sufficiently small dilation $t>1$ in a dense multiplicative subgroup, equality $T(\mu/t)=T(\mu)$ holds outside the union of $(a_i,ta_i]$. On each such interval the ordered position of $T(\mu/t),T(\mu)$ must be the prescribed type.

**Theorem 2.** These requirements are exactly a chain of constant flags on the successive intervals open on the left and closed on the right, trivial at both ends and with the specified adjacent types. For flags $P,Q$, set $D_{ij}=P^i\cap Q^j$ and $d_{ij}=\dim D_{ij}$. The type contains $j-i$ with multiplicity
$$
 m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}.
$$
This construction applies on a finite quotient preserved by a family of projectors. If the flags are given upstairs, intersections must be computed after passage to the quotient unless their preservation has been proved.

**Proof.** Choose the upper bound on $t$ below every successive cut ratio. For $u<v$ in one interval choose a left neighbourhood $(\nu,u]$ within it on which the flag is fixed. Density permits such a $t$ with $u/t>\nu$. Repeated division starting at $v$ until first reaching a value $\le u$ stays in this interval. No step crosses a cut. The endpoint lies in the constant neighbourhood. This proves constancy, and the tails force the two exterior values. Conversely only one cut can be crossed in a step, precisely on $(a_i,ta_i]$.

The two successors of $D_{ij}$ intersect in $D_{i+1,j+1}$. Thus $m_{ij}$ is the dimension modulo their sum. Lift a basis of each such quotient. Descending induction spans each intersection by the lifts from weakly higher pairs, and double telescoping gives exactly the right number, so these are simultaneous bases. In particular the sum of the type is $h(Q)-h(P)$ for $h(P)=\sum_{i>0}\dim P^i$. A zero multiset of jumps forces equality, whereas zero sum alone does not. On the lattices $\sum z^{-i}P^i[[z]]$ and $\sum z^{-j}Q^j[[z]]$ in $D((z))$, the same bases give diagonal change factors $z^{j-i}$ from the first to the second. Maps preserving both flags carry both lattices into their counterparts. This proves a functorial transfer, without a choice of joint basis for three flags. See `shtuka_bedrock_spectral/SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md:9-36,67-79` and `trophy4_lean4_wave5/IntegralSpectralGestalten.lean:8-63` for the split-coordinate calculation.

**Explicit quotient.** On $J_3$ let a dilation at scale 2 act with eigenvalues $2,4,8$. Its projector for eigenvalue $b$ is $\prod_{c\ne b}(D_2-cI)/(b-c)$ by evaluation on basis vectors. Label the four intervals cut at $1,2,4$ by the level-one spaces $0,\langle x\rangle,\langle x^2\rangle,0$, with level two zero. In Chebyshev coordinates the lines are $\langle T_1\rangle,\langle(T_2+T_0)/2\rangle$. For every $1<t<2$ the three positions are $(0,0,1),(-1,0,1),(-1,0,0)$. Their degrees are $1,0,-1$. This is an exact isomorphism of the marked flags by change of basis. The scale labels were **chosen**. Constant spectral data do not generate cuts on their own. Even on a finite jet, the line $\langle1+\mu x\rangle$ on $(1,4]$ varies at every interior point and cannot satisfy finite localisation. See `shtuka_kdv_motives/RELATIONAL_SMK_SPEC.md:18-37` for a distinct two-dimensional instance.

### 2.3 Integrability and the obstruction

Here is the extra differential content in the finite Krichever construction (`shtuka_kdv_motives/SWARM_SMK_RELATIONAL_REPORT.md:96-111`). In a finite polynomial algebra use rows $f_i=\ell(w_i\exp(xX+tX^3))$ over characteristic zero and put $\partial=\partial_x$. Multiplication of weights by $X-z$ acts as $\partial-z$. If the weights span an $X^2$-stable subspace and their Wronskian $\tau$ is invertible, the rows satisfy $f_{i,t}=\partial^3 f_i$ and their span is $\partial^2$-stable. The unique monic annihilator $A$ of order $n$ has second coefficient $a=-\tau_x/\tau$ by differentiation of the determinant. An operator of order below $n$ killing every row vanishes by the same invertibility. Right division therefore gives
$$
 (\partial^2+u)A=A\partial^2,\qquad
 A_t+A\partial^3=(\partial^3+\tfrac32u\partial+\tfrac34u_x)A,
 \qquad u=-2a_x .
$$
Indeed comparing coefficients with $A=\partial^n+a\partial^{n-1}+b\partial^{n-2}+\cdots$ first gives $a_{xx}+2b_x+ua=0$ (take $b=0$ for one row), then the coefficients of the cubic quotient below its leading term are $0,-3a_x,-3a_{xx}-3b_x+3a_xa$. Differentiate the first intertwining identity and cancel the monic right factor. The commutator of the cubic with $\partial^2+u$ has constant coefficient $(u_{xxx}+6uu_x)/4$ and all derivative terms cancel. This proves the KdV equation in this normalisation. With the single row $e^{x+t}+2e^{2x+8t}$, $u=2v(1-v)$ for $v=2e^{x+7t}/(1+2e^{x+7t})$. Here $v_x=v(1-v)$ and $u_{xx}=u-3u^2$, so $4u_t-u_{xxx}-6uu_x=27u_x=-4$ at the origin. A determinant alone lacks the stability hypothesis.

**Theorem 3 (obstruction with a specified invariant).** Let $E(Sx)<E(x)$ at some state. Then there is no intertwiner $jS=Uj$ with $E=I\circ j$ and $I U=I$, by substitution. There is no energy non-increasing left inverse since $E(x)=E(RSx)\le E(Sx)$. For finite matrices $\dot L=[B,L]$ preserves all traces of powers by cyclicity, or $L(t)=G(t)L(0)G(t)^{-1}$ with $\dot G=BG$. Thus a conjugacy recovering the decreasing energy from those spectral invariants is impossible. This excludes precisely such a Lax description. An arbitrary hidden encoding or a general assertion of non-integrability is beyond the conclusion.

For smooth unforced solenoidal solutions with periodic pressure or sufficient decay, testing against velocity and integrating by parts kills convection and pressure, giving
$$
 \tfrac12\frac{d}{dt}\|u\|_2^2=-\nu\|\nabla u\|_2^2 .
$$
A nonconstant solution has strict decrease over a regular interval with nonzero gradient. This identity asserts neither contraction between every two solutions nor monotonicity in similarity variables. On the $2\pi$-periodic box the shears $u=(v(x_2),0,0)$ solve the heat equation exactly since the transport term vanishes. At time $(\log 2)/\nu$ the $k$th sine has multiplier $2^{-k^2}$. A bounded inverse on their closed span would have norm at least $2^{k^2}$ for every $k$. Surjectivity fails there as well, since the square-summable target coefficients $2^{-k^2}$ require constant input coefficients.

In finite dimension a map $S$ and dual motion $D$ preserving evaluation satisfy $(D\phi)(Sx)=\phi(x)$. Perfection forces $S$ injective, hence invertible, and $D=(S^{-1})^t$. If a unit $x$ contracts by $c<1$, a unit norming functional must expand by at least $1/c$ when $c>0$. At $c=0$ evaluation is impossible. Thus imposing contraction on both arrows of a rigid pair fails. **Strict contraction alone permits invertibility and rigid linear duals**. Multiplication by $1/2$ has inverse and dual motion 2. Scaling, the invertible outer return, a dilation of flags and the irreversible shear semigroup are four different operations.

## 3. Positive graphs and primitive quotients

### 3.1 The actual elimination problem

AB Lemma B.7 and Proposition B.8, especially (B.44) on pp. 64-65, are the starting point. Write $x=(p,f)$ for prescribed and free coordinates of the assembled real form $B$. After cell, exterior and charge estimates, the right side of (B.44) bounds $4\pi B[x]$ from above for **every** free choice. Completing the auxiliary square gives
$$
 2\zeta\cdot\ell-\|\zeta\|^2/1000
 =1000\|\ell\|^2-\|\zeta-1000\ell\|^2/1000 .
$$
Thus one nonnegative lift suffices for the required difference of bounds. At zero physical input the same inequality gives $B[0,f]\le0$. Columns from the elimination supply strict positivity on their common annihilator. AB Appendix D, p. 83 describes real counting of complex columns twice and the enlarged free space with conjugacy constraints and multipliers. Positive and negative eliminations require opposite Gram corrections (`buckmaster_ns/certificate/nsorbit/cells/elimination.py:137-153,163-198,210-248`).

The final test is `n_neg = b = b_independent` with $b\ge k$ (`buckmaster_ns/certificate/nsorbit/final.py:247-257`). Here $b$ counts free real unknowns, $k$ parameters. The independent status lists 48 generators, a $3/50$ bound and pin weight 1000 (`buckmaster_julia/STATUS.md:65-79,95`). The local conditions include a residual comparison, band slack, row positivity and domination (`buckmaster_ns/lean/CellLayerChallenge.lean:5484-5502,6657-6670`). The steps to the weighted estimate (7.18) require the separate multiplier, cell and exterior arguments (`buckmaster_audit/RESULTS.md:18-34,67-72`). Neither $b$ nor the charged count is identified with the number of unstable eigenvalues of the continuum linearisation.

### 3.2 A sharp row count, including nullity

**Theorem 4 (positive graph).** Let $V=P\oplus F$ be finite dimensional, $b=\dim F$, with symmetric form $B$ nonpositive on $F$. Write $(n_+,n_-,n_0)$ for its inertia. The following conditions are equivalent.

1. There exists a list $Y$ of at most $b$ scalar rows such that $B>0$ on $\ker Y\setminus\{0\}$.
2. $n_-+n_0=b$.
3. There exists a linear lift of $P$ to a positive definite graph.
4. There exist at most $b$ rational linear forms whose sum of squares, added to $B$, makes it positive definite.

Every successful list in the first condition has exactly $b$ independent rows. Its lift, unique **in that kernel**, is
$$
 s(p)=(p,-(Y|_F)^{-1}Y|_P\,p).
$$
The lift gives a positive form $s^t B s$ on $V/F$ via the prescribed coordinates.

**Proof.** Split the form by rational congruence. Pivot on a nonzero square and subtract its orthogonal component. When only an off-diagonal entry is available, the sum of its basis vectors has nonzero square. Iterate until the remaining form vanishes. Projection of a positive subspace into the positive block is injective and projection of $F$ into the other two blocks is injective. Thus $b\le n_-+n_0$. In condition 1 the kernel misses $F$ and has dimension at least $\dim P$. It is therefore a graph of dimension $\dim P$, and restriction of the rows to $F$ is invertible. A positive graph forces $n_+\ge\dim P$, giving equality in condition 2. Under condition 2 add one sufficiently large rational multiple squared of each negative or zero coordinate functional in the diagonal basis. This proves condition 4, which implies condition 1 by restriction. The proof works over the reals as well with real rows.

For a given list the graph test also suffices to make $B+c^2Y^tY$ positive for some rational $c$. In graph and free coordinates its leading graph block is positive. The remaining Schur complement is a fixed symmetric matrix plus $c^2(Y|_F)^t(Y|_F)$, positive for sufficiently large $c$ by completion of squares. This explains why row **weights** cannot simply be discarded in a numerical check.

**The normal form.** Let $L=s(P)$, $N=L^{\perp_B}$ and $R=\operatorname{rad}B$. Because $B|_L$ is nonsingular, $V=L\perp N$. By maximality of the positive dimension, $B|_N\le0$ and its radical is exactly $R$. Consequently
$$
 (V/R,\bar B)=(N/R,\bar B|_{N/R})\ \perp\ (L,B|_L),
 \qquad \bar B|_{N/R}<0 .
$$
The graph identifies $(V/F,s^t B s)$ isometrically with the second summand and hence with the orthogonally represented quotient by the first summand. The original $F$ need not be $N$. In particular the bilinear form itself descends to $V/F$ precisely when $F\subseteq R$, since changing one representative by $f$ changes a pairing by $B(f,v)$. The selected section otherwise matters. For $B[p,f]=p^2-f^2$ the lifts $(p,0)$ and $(p,p/2)$ have different squared lengths. For $B[p,f]=-p^2+f^2$ one can kill the first coordinate and pass the row count but lose all nonzero prescribed inputs. This is exactly the missing free sign.

More generally if initial observations leave kernel $K$ and further rows must force $Ev=0$ as well as strict positivity on remaining nonzero differences, the minimum number of unrestricted extra rows is
$$
 \operatorname{rank}(E|_K)+(n_-+n_0)(B|_{K\cap\ker E}).
$$
Indeed the maximum possible surviving dimension is the positive index on $K\cap\ker E$, attained by its rational positive block. Extend the annihilator rows from $K$ to $V$. For nonnegativity the zero block survives too. This gives the strict counterpart of `trophy7_motives_monograph/ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md:37-74`. For example $\operatorname{diag}(-1,0,2)$ needs two rows for strict positivity and one for nonnegativity.

### 3.3 Which Schur complement?

Let $B=A-\gamma G$ with $G\succ0$. To certify $A[v]\ge\gamma G[v]$ on a **given** constraint space $W$, compute $Z^t B Z$ for a full basis matrix $Z$ of $W$ and require nonnegativity. A strict pass gives a positive margin. For the $G$-orthogonal complement of columns $U$, take $W=\ker U^tG$. For the stationary problem split off a subspace with nonsingular Gram block $D$ for $B$, and write
$$
 B=\begin{pmatrix}D&E\\E^t&C\end{pmatrix},\quad
 S=C-E^tD^{-1}E,\quad
 B[x,y]=D[x+D^{-1}Ey]+S[y].
$$
Expansion proves the identity and the invertible triangular change proves additivity of inertia. The unique $B$-orthogonal lift is $x=-D^{-1}Ey$. If $D<0$ this is the unique **maximum** over the fibre, with $D>0$ the minimum. For any competing lift $x=Hy$ the discrepancy from this value is exactly
$$
 D[(H+D^{-1}E)y] .
$$
For a negative pivot this is a loss. In particular an orthogonal quotient pass need not certify a different prescribed slice. If the physical section is fixed before shifting, the test is $Z^t A Z-\gamma Z^t G Z$. Recomputing a lift after shifting can change the section. A singular pivot needs regrouping or explicit removal of a verified radical. For complex Hermitian data replace transposes by adjoints and count a complex definite line as two real directions.

For a prescribed negative block $D<0$ of size $b$, the least possible number of nonpositive directions is $b$, attained iff $S>0$. No alignment of an arbitrary list of $b$ constraints follows. If $S>0$ and a graph lift has error $J=H+D^{-1}E$, its strict pass is equivalent to $J^t(-D)J\prec S$. This is a sharp matrix budget. A rational lower bound $B_0\preceq B$ transfers a pass on a fixed graph by restriction. Failure of a lower bound alone leaves the true form undecided.

### 3.4 A converse construction in every negative rank

Use a connected commutative graded algebra $H^0,\ldots,H^n$ in codimension grading, with $H^0=\mathbb Q$, top integral, perfect complementary multiplication pairing and $L$ multiplication by $h\in H^1$. Assume the hard Lefschetz isomorphisms $L^{n-2r}:H^r\to H^{n-r}$ for $2r\le n$. With $m=n-2r$, set
$$
 P^r=\ker L^{m+1}|_{H^r},\qquad
 Q_r(x,y)=(-1)^r\int x L^m y .
$$
These are the even diagonal-type sign conventions for the Hodge-Riemann relations. General Hodge types require additional structure. For $r>0$, $L^{m+1}$ maps $LH^{r-1}$ isomorphically onto $H^{n-r+1}$ by the preceding Lefschetz isomorphism. Thus $H^r=LH^{r-1}\oplus P^r$. Moving $L$ to the other factor proves orthogonality. Perfection makes $Q_r$ nonsingular, so the primitive test on $H^r/LH^{r-1}$ is literally the preceding Schur complement in any initial section. The trace block need not be wholly negative. See `trophy7_motives_monograph/ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md:159-181` and `grothendieck_hodge_razor/GROTHENDIECK_HODGE_MOTIVES_RAZOR.md:114-139`.

**Theorem 5 (converse with one added square).** Given any finite-dimensional nonsingular rational symmetric space $(V,B)$ with marked negative definite subspace $N$, put $P=N^{\perp_B}$. There is a connected algebra as above of top codimension four with
$$
 (H^2,\int xy)\simeq \langle 1\rangle\perp (V,B),\qquad
 LH^1=\langle h^2\rangle\perp N,\qquad P^2=P .
$$
All its primitive sign tests hold iff the Schur form of $B$ modulo $N$ is positive definite. The isometry of the primitive space with the orthogonally represented quotient is exact even for indefinite $P$.

**Construction and proof.** Form $W=\mathbb Q e\perp N$ with $B_W[e]=1$. Give $W$ an orthogonal rational basis $v_i$ summing to $e$. To obtain it, start with a diagonal basis containing $e$. If one coefficient of $e$ is zero, take that basis vector $b$ and a vector $a$ with nonzero coefficient. Replace them by $a+tb$ and $tB_W[b]a-B_W[a]b$ for nonzero rational $t$ with $B_W[a]+t^2B_W[b]\ne0$. They are orthogonal with nonzero squares and both pair nontrivially with $e$. Repeat and rescale by the resulting coefficients. Write $d_i=B_W[v_i]\ne0$. Give $W$ coordinatewise multiplication in this basis, unit $e$ and trace $\lambda(w)=\sum d_i w_i$. Then $\lambda(ww')=B_W(w,w')$.

Take grades
$$
 \mathbb Q,\quad W,\quad W\oplus P,\quad W,\quad \mathbb Q\omega .
$$
Use the ordinary unit. Products of positive-degree $W$ copies use the coordinate product below degree four, and its trace times $\omega$ in degree four. Set $pp'=B(p,p')\omega$, kill mixed products of $P$ with positive-degree $W$, and set everything above the top to zero. Integrate $\omega$ to one. Associativity on the $W$ copies follows coordinatewise. With $P$ present a triple of positive degrees either exceeds four or has one $P$ and two degree-one factors, giving zero in both orders. Perfect pairings follow from the nonzero weights and nonsingular $B|_P$. With $h=e$ in degree one, $h^4=\omega$, $L^2$ identifies grades one and three, and $L$ kills exactly $P$ in grade two. The primitive grade-one vectors are $\ker\lambda=N$ with signed form $-B|_N>0$. Grade zero has norm one. The remaining test is exactly $B|_P$. This proves the assertion, including necessity. One extra positive line is unavoidable in this degree-four construction if the whole original $P$ is to remain primitive and the trace keeps $N$, since $h^2$ must have positive square and is orthogonal to $P$.

For example weights $(3,-1,-1)$ and $e=(1,1,1)$ give $N$ with orthogonal basis $(0,1,-1),(2,3,3)$ and squares $-2,-6$. Any nonsingular primitive block may be appended. The auxiliary multiplication depends on choices. Isometries of marked forms preserve the orthogonal section and induce isometries on the quotients by uniqueness of the lift. We claim no canonical multiplication or functor to varieties. With Theorem 4 this gives an exact two-way reduction at the level of finite signed pairings. In particular it accommodates a nonpositive free block with null directions by first using the graph and removing the actual radical.


### 3.5 Exact rational certificates and a failure at the correct dimension

For a symmetric $d$ by $d$ matrix $H$ let $\Delta_i$ be its leading minors, $\Delta_0=1$. Strict positivity is equivalent to all $\Delta_i>0$. Positive restriction gives positive successive pivots by minimising a positive square. Conversely if all minors pass, successive Schur pivots are $\Delta_i/\Delta_{i-1}>0$ by the block determinant identity, so the form is a sum of positive squares with independent coordinates. Nonnegative leading minors alone fail for $\operatorname{diag}(0,-1)$. For the weak inequality one may diagonalise by congruence as in Theorem 4 and exclude negative entries.

For each determinant the engine clears a common positive denominator $d_0$, works on integers, and divides the result by $d_0^{\,i}$ at order $i$. At a pivot $p$ update each trailing entry by
$$
 z'_{ab}=(p z_{ab}-z_{ak}z_{kb})/p_{\rm prev},
 \qquad p_{\rm prev}=1\ \text{initially}.
$$
To see exact divisibility, suppose the eliminated leading block has determinant $h\ne0$. Each working entry is the bordered determinant obtained by adding its row and column, thus $h$ times the corresponding Schur entry. The numerator is $h^2$ times a two by two minor of that complement. Dividing by $h$ gives exactly the doubly bordered determinant by block triangularisation. This proves the invariant by induction starting from the empty block. A row exchange among remaining rows changes the permutation sign and relabels these borders. A zero remaining pivot column means a zero determinant. These exchanges serve determinant computation only, never an inertia argument by one-sided operations. The verifier checks every remainder.

Take the following **constructed** instance with $G=I$ and $\gamma=1$.
$$
 A=\begin{pmatrix}-2&1&0\\1&3&1\\0&1&2\end{pmatrix},\quad
 B=A-I,\quad
 Z_*=\begin{pmatrix}1/3&0\\1&0\\0&1\end{pmatrix},\quad
 Z_*^t B Z_*=\begin{pmatrix}7/3&1\\1&1\end{pmatrix}=S .
$$
The negative pivot is $-3$ and the two leading minors of $S$ are $7/3,4/3$. As a formal surface use grades $\mathbb Q,V,\mathbb Q\omega$, middle product $-B(x,y)\omega$, $\int\omega=1$, $h=e_1$. Positive triples vanish. The square of $h$ integrates to 3, and the signed primitive Gram is the very same $S$. Adding a zero fourth direction to the middle pairing makes every change of lift along it invisible. Remove that radical before asserting perfection.

Now remove the **Euclidean** direction $n_t=(1,t,0)$. The basis $(-t,1,0),e_3$ of its complement gives
$$
 B_t=\begin{pmatrix}2-2t-3t^2&1\\1&1\end{pmatrix},\qquad
 B_t[y,z]=(z+y)^2+(1-3t)(1+t)y^2 .
$$

| $t$ | Determinant | Verdict for the shifted form |
|---|---:|---|
| $0$ | $1$ | Strict |
| $1/4$ | $5/16$ | Strict |
| $1/3$ | $0$ | Weak only |
| $1/2$ | $-3/4$ | Negative at $(1,-1)$ |

At all four tilts $A[n_t]=-2+2t+3t^2<0$. Removing a negative direction can still leave a bad slice. Removing none leaves $e_1$. For a coupled two-pivot test let
$$
 D=\begin{pmatrix}-2&1\\1&-3\end{pmatrix},\
 X=\begin{pmatrix}1/2&0&-1\\2&1/3&0\end{pmatrix},\
 C_0=\begin{pmatrix}2&1&0\\1&2&1\\0&1&3/2\end{pmatrix},
 \quad T=\begin{pmatrix}I&X\\0&I\end{pmatrix}.
$$
Then $B=T^t(D\oplus C_0)T$ has Schur form $C_0$ with minors $2,3,5/2$. Removing one pivot leaves one negative direction by inertia. With $G=T^tT$, $A=B+(2/3)G$, the $G$-orthogonal and stationary lifts coincide. These tests distinguish the number of exclusions from their alignment.

A related exact control is `trophy4_lean4_wave5/WeilLiPolyaObstructions.lean:8-48`. For $W=2x^2+2axy+2qy^2$,
$2W=(2x+ay)^2+(4q-a^2)y^2$.
Thus $W\ge0$ iff $4q\ge a^2$ by testing $(-a,2)$. Even with strict inequality the pullback $W(x-qz,y+az)$ kills $(q,-a,1)$. A small Gram test does not ensure that the coordinates have no kernel.

### 3.6 Numerical testing and semisimplicity need extra arrows

Let $A$ now denote the graded image of a cycle map $c$ in $H$, and $B$ the complementary product pairing. The numerical kernel modulo the homological kernel in grade $r$ maps isomorphically under $c$ onto
$$
 A^r\cap(A^{n-r})^{\perp_B}.
$$
Both injectivity and surjectivity follow from the definitions. Assume throughout this kernel criterion that every ambient signed primitive form is positive definite and $A$ is a graded unital subalgebra containing $h$, hence stable under $L$. If Lefschetz restricts to isomorphisms on $A$, the decomposition in §3.4 applies there. For a nonzero $L^jv$ on a primitive string starting in degree $r$, test with $(-1)^r L^{n-2r-j}v$. The pairing is $Q_r[v]>0$. Distinct primitive starts in complementary grades pair to zero since shifting all powers to the later primitive kills it. Hence summing these tests detects any nonzero homogeneous class. This proves equality of kernels under the stated closure. Conversely perfection on the image gives equal complementary dimensions, making the restricted injections surjections.

In $\mathbb Q[h,e]/(e^2+h^2,h^2e)$ with top $h^3$ integrated to one, the two strings are $1,h,h^2,h^3$ and $e,he$. Reduction by the relations gives this basis since the second relation kills $h^2e$ and $h^4$ in the free two-generator module over $\mathbb Q[h]$ obtained from the first. Both primitive signs are positive. Yet $A=\mathbb Q[h]+\mathbb Q he$ omits $e$, leaving $he$ invisible against $h$. Its pairing with $e$ is $-1$.

Conversely, keeping the Lefschetz isomorphisms while dropping primitive positivity also allows failure. In Theorem 5 append $P$ with Gram $\operatorname{diag}(1,-1,1)$ and take $A=\mathbb Q[h]+\mathbb Q v$ with $v=(1,1,0)$ in $P$. Here $hv=v^2=0$, the Lefschetz maps restrict to isomorphisms and $v$ pairs to zero on the entire middle image.

A finite-dimensional unital realised operator algebra closed under adjoints for a positive rational metric is semisimple. Indeed any invariant subspace has an invariant orthogonal complement by adjunction. Induction splits the faithful representation into simples, so the radical, which annihilates all simple modules, acts as zero and hence vanishes. Equivalently $\operatorname{tr}(XX^\dagger)=\sum_{ij}(g_i/g_j)X_{ij}^2>0$ for $X\ne0$ in an orthogonal basis of weights $g_i>0$, giving a permitted reverse test. Upper triangular matrices have a nonzero strictly upper triangular nilpotent ideal despite acting on a positive space. See `grothendieck_hodge_razor/GROTHENDIECK_HODGE_MOTIVES_RAZOR.md:141-163,169-191`. These conclusions concern the image with its actual permitted arrows. Neither positivity nor splitting creates missing cycles.

## 4. What does one fewer multiplication cost?

### 4.1 The tensor and its observation

Fix rational derivative matrices $D_i$ and a linear output projection $P$. A finite transport rule has the bilinear form
$$
 B(v,w)=P\sum_i\operatorname{diag}(v_i)D_iw,\qquad N(v)=B(v,v)
$$
with velocities sampled compatibly with the derivative rows. More generally fixed sampling maps may replace $v_i$. Every output is a sum of products of linear functionals. The verifier also tests the single-site rule $\sum_i v_i D_iw$ with $D_1=\left(\begin{smallmatrix}-1&2\\3&0\end{smallmatrix}\right)$, $D_2=\left(\begin{smallmatrix}1&-1\\0&1\end{smallmatrix}\right)$. At $v=w=(3/4,-1/2)$ it gives $(-31,31)/16$. For continuum estimates compare AB Lemma 7.6, (7.48)-(7.49). The finite tensor does not imply bounds on neglected derivatives.

In the rational span of labelled triples, evaluation sends a symbol to $\ell_i\otimes m_i\otimes c_i$. Modulo the kernel this is an isomorphism onto its image. Testing every pair of input basis vectors checks every tensor coefficient. A decomposition with $r$ terms bounds bilinear rank from above. A flattening of rank $s$ requires at least $s$ terms since each term has image of dimension at most one. Diagonal evaluation can erase alternating tensors, for example $v_1w_2-v_2w_1$. Thus agreement on the quadratic map alone is weaker. Compare `trophy7_motives_monograph/ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md:236-275,285-292`.

### 4.2 A sharp amplification law

Assume exact linear combinations and replace each product independently by $(1+\delta_i)\ell_i(v)m_i(w)$, $|\delta_i|\le u$. For output $j$ the exact supremum of absolute error at fixed inputs is
$$
 u\sum_i|c_{ji}\ell_i(v)m_i(w)|.
$$
The triangle inequality gives the upper bound and independent signs attain it. On the two unit coordinate cubes the sharp coefficient is the maximum of the sum at sign vertices, because it is convex in each coordinate separately. A cheaper bound is $\sum_i |c_{ji}|\|\ell_i\|_1\|m_i\|_1$. Rational sign vertices realise the real maximum. These per-output maxima need not occur simultaneously. For the quadratic diagonal one may use the two-cube bound, but independent input maximisation need not be sharp there.

For two by two matrix inputs with entries $(a,b,c,d)$ and $(e,f,g,h)$ in row order, take the seven products of Strassen
$$
 ((a+d)(e+h),(c+d)e,a(f-h),d(g-e),(a+b)h,(c-a)(e+f),(b-d)(g+h)).
$$
Denote them by $m_1,\ldots,m_7$. Expansion gives the four entries
$$
 (m_1+m_4-m_5+m_7,\ m_3+m_5,\ m_2+m_4,\ m_1-m_2+m_3+m_6).
$$

| Rule | Products | Coefficient bound in row order | Sharp coefficient |
|---|---:|---|---|
| Direct | 8 | $(2,2,2,2)$ | $(2,2,2,2)$ |
| Seven products | 7 | $(12,4,4,12)$ | $(8,4,4,8)$ |

For the first entry, if both four-unit products are active at signs then $a=d,\ e=h,\ b=-d,\ g=h$. The other two vanish. Otherwise the sum is at most $4+2+2$. Taking $a=d=e=g=h=1,b=-1$ gives $4+0-0-4$ and attains eight. For the last entry simultaneous four-unit terms require $a=d,\ e=h,\ c=-a,\ f=e$, again killing the middle two and attaining eight. For each off-diagonal entry both two-unit terms can align in magnitude by choosing $f=-h,\ a=b$ or $c=d,\ g=-e$. Direct products attain two at signs.

**Theorem 6 (exact cost of the zero clause).** Consider bilinear decompositions over the rationals computing the exact tensor at zero error. Under independent product errors with any $u>0$ and exact linear combinations, require the computed entry to vanish whenever the sum of magnitudes of its direct products vanishes, for every input and every allowed error. For multiplying an $m$ by $n$ matrix by an $n$ by $p$ matrix the least possible number of scalar products of linear forms is then **exactly $mnp$**. In particular two by two multiplication costs eight under this clause alone, even though its unrestricted rational tensor rank is seven.

**Proof.** Discard zero terms. For a term with nonzero output coefficient at $(i,k)$ vary just its relative error, fixing the others at zero. Subtract the two outputs on a zero-budget input. This forces its individual product to vanish there. If $A$ has row $i$ zero then the second input can be arbitrary, so its first form uses only row $i$. Likewise its second form uses only column $k$. A term therefore cannot contribute to two different outputs. If the first form sees position $(i,j)$ and the second sees $(q,k)$ with $j\ne q$, the two corresponding matrix units give another zero-budget input with nonzero individual product. Thus both supports use a single common inner index. Testing the aligned units now requires at least one term for each triple $(i,j,k)$. Direct evaluation attains the bound. The argument is a support test for the tensor of each term. Correlated or exact arithmetic may cancel off-support terms and lies outside this necessity proof.

For completeness, the unrestricted lower bound follows by the rational dimension argument of `keystone_reference/THE_2026_KEYSTONE_MAGNUM_REFERENCE.md:172-180`. In a decomposition of length $r$ change inputs to $LAG,G^{-1}B$ and undo $L$ on the output, with $L,G$ lower and upper unitriangular respectively. The four entries of $LE_{11}G$ are the distinct monomials $1,t,s,st$. The product of the nonzero first forms there is a nonzero polynomial, so some rational $s,t$ avoid all its zeros. Rescale each first form to value one at $E_{11}$ and compensate in its second form. Let $D$ recombine product coordinates. Products span the four output dimensions, hence $H=\ker D$ has dimension $r-4$. For a row $b$ let $x(b),y(b)$ collect second-form evaluations on a matrix supported on its first or second row respectively with that row equal to $b$. Let $S,Z$ be the diagonal matrices of first-form evaluations at $E_{21},E_{12}$. Evaluation gives
$$
 Dy=DSy=0,\quad Dx=DZy=e_1 b,\quad DSx=e_2 b .
$$
Thus $J=\operatorname{im}y$ has dimension two inside $H$. If $r\le6$, then $H=J$, hence $SH\subset H$. As $x-Zy\in H$, commutation gives $DSx=DZSy$. The left side has arbitrary second row, the right side only a first row since $Sy\in J$. This contradiction proves the lower bound. The displayed seven products attain it.

**No bound from the count alone.** Replace the inputs by $XU,U^{-1}Y$ with $U=\left(\begin{smallmatrix}1&n\\0&1\end{smallmatrix}\right)$ for integer $n>0$. The tensor and seven-product count stay fixed. At $X=Y=e_{21}$ the first entry is a sum of $-n^2,n(1+n),0,-n$. Its sharp coefficient is $2n(n+1)$, while the direct sum of magnitudes is zero. Hence the error functional does not factor even through the pair of tensor and length. This last unboundedness therefore holds even at minimal tensor rank.

**Actual rounding witness.** Take $X=\operatorname{diag}(0,1)$, $Y=\operatorname{diag}(1,u)$, $u=2^{-53}$, binary64 nearest rounding with ties to even. In the first product $1+u$ is exactly halfway and rounds to 1. The other three signed contributions are $-1,0,-u$. Summing in displayed order returns $-u$. The exact output and the direct absolute product sum are both zero, violating the zero clause of §1.3. Writing $z$ for this output, the proposed final pivot $u/2+z$ changes sign. This constructed execution includes rounding of a linear combination. It is separate from the independent product experiment and supplies no evidence about which method the recorded library used.

### 4.3 Exact splitting

For signed numerators $|x_j|,|y_j|\le b^d-1$ use signed magnitude digits $x_{ji},y_{jh}$ of radix $b\ge2$. At denominator $b^d$ the exact dot product is
$$
 b^{-2d}\sum_{i,h=0}^{d-1} b^{i+h}\sum_{j=1}^J x_{ji}y_{jh}.
$$
This follows by distributivity and uses $d^2$ digit dots in the direct scheme. The maximum absolute partial digit sum is at most $J(b-1)^2$. The maximum absolute partial reconstruction is at most $J(b^d-1)^2$ by summing the geometric series twice. Both bounds are attained on all maximal positive digits. For signed widths $s,w$ strict bounds below $2^{s-1},2^{w-1}$ therefore suffice for every partial sum with corresponding width, including the scaled terms. With arithmetic modulo $M$, polynomial identities still hold, including the seven-product formulas. A unique signed integer representative is secured by an absolute bound below $M/2$. At equality for even $M$ opposite endpoints collide. This is the arithmetic content of an Ozaki-style replacement (`headliner_a_buckmaster/BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md:185-197`). Correct digit extraction, word operations and reconstruction remain prerequisites.

For $b=4,d=2,J=2$, bounds 18 and 450 fit 6 and 10 signed bits. The inputs $(13,-15)/16$ and $(-9,14)/16$ give $-327/256$. At five bits 18 becomes $-14$, and at nine bits $-327$ becomes 185. If input coordinates differ from the originals by $\alpha,\beta$ in absolute value at most, with original bounds $X,Y$, the remaining dot error is at most $J(X\beta+Y\alpha+\alpha\beta)$ by expansion. Integer exactness alone cannot remove that term.

## 5. From a finite witness to a unique answer

### 5.1 Three thresholds with different conclusions

**Theorem 7 (quantitative determination).** Let a record $\rho_r$ have fibres in an admissible set $\mathcal X$, and let $D$ be the quantity to be determined in a normed space. Define the uncertainty as the supremum of $\|Dx-Dy\|$ over pairs in the same fibre, with zero for the empty set. Exact determination is equivalent to uncertainty zero. Any decoder with uniform error at most $\delta$ forces uncertainty at most $2\delta$ by the triangle inequality. If the fibre contains two values at distance $a$, even the best decoder has worst-case error at least $a/2$. For two possible outputs only, their midpoint attains the lower bound.

There are three distinct ways to prove determination.

**Linear observations.** On a specified finite space $V$, exact determination is $\ker\rho_r\subseteq\ker D$. In coordinates the first level where stacking $D$ beneath $\rho_r$ adds no rank is the exact horizon for that target. For full reconstruction using a rational or real matrix of full column rank, $J=(\rho_r^t\rho_r)^{-1}\rho_r^t$ is a left inverse and reading error $\eta$ gives reconstruction error at most $\|J\|\eta$. If a full object has retained part $v$ and tail $w$ of norm at most $\tau$, and the actual reading is $\rho_r v+Rw+e$ with $\|e\|\le\eta$, the estimate $J$ applied to the reading has full error at most
$$
 \tau+\|J\|(\|R\|\tau+\eta).
$$
This follows by subtracting $v+w$ and using the triangle inequality. If admissible targets have known minimum separation greater than twice this bound, at most one is compatible. Multiplication by $1/n$ has full rank and inverse norm $n$. Rank gives no uniform conditioning.

For columns $(1,2,0)^t,(2,4,1)^t$, the first two readings miss the coefficient vector $(-2,1)^t$, while the third detects it. The target $(1,2,1)^t$ is the second column minus the first, but $(1,3,1)^t$ fails the necessary relation between the first two coordinates. In a cycle calculation such a test determines membership in the **given span**. If the marked candidates lie in a known target and span its dimension, equality follows by rank. An unseen candidate or an unproved target dimension defeats the conclusion. On the surface $h^2=\omega,\ he=0,\ e^2=-\omega$, take $A=\mathbb Q[h]$ and let $F=3^r I$ on grade $r$. All complementary tests on $A$ are perfect but the prescribed eigenspace in grade one also contains $e$. Even a small real period interval of positive width containing zero permits a sufficiently small nonzero rational value. Exact vanishing needs a separating input. For a geometric warning about chosen local comparisons versus descent, see the marked class and orbit sizes in `hg_witt_motives/MOTIVES_DESCENT.md:5-15,25-35`. The elementary underlying obstruction already occurs on four indices. The partition into opposite pairs is fixed by the four-cycle and has three translates under all permutations. Forgetting the group while retaining the labelled pairs loses that distinction.

**Discrete observation.** Put $Y=\mathbb Z/2^m\mathbb Z$. A known word of shears acts by $(x,y)\mapsto(x+Sy,y)$ on $Y^2$, with $S$ the sum of its letters. Observe $(x,y\bmod 2^r)$, $0\le r\le m$. Differences inside a fibre move $x$ by $S2^rh$. Thus the endpoint descends and is reversible exactly for
$$
 r\ge R^*=m-\nu_m(S),\qquad
 \nu_m(S)=\max\{i\le m:2^i\mid S\}.
$$
The inverse uses $-S$. The image of the hidden subgroup has order $2^{\max(0,R^*-r)}$ by cancelling the odd factor, so each fibre has exactly this many visible successors of equal multiplicity. Below threshold $h=1$ witnesses failure. The path horizon is the maximum over prefix sums, equivalently $m$ minus the least truncated valuation of a letter for a nonempty word, since letters are differences of successive sums. At $m=5$ with repeated letter $24$ the endpoint horizons are $2,1,2,0$ and the path still costs two bits. See `keystone_reference/THE_2026_KEYSTONE_MAGNUM_REFERENCE.md:224-228` and `headliner_a_buckmaster/RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md:117-124`. This recovers an earlier cell, leaving the hidden bits of a state unresolved.

**Analytic determination.** Let $F:X\to Y$ be continuously differentiable on a neighbourhood of the relevant closed ball in Banach spaces. At $x_0$ suppose $A=F'(x_0)^{-1}$ is a two-sided bounded inverse, $\|A\|\le K$, $\|F(x_0)\|\le\varepsilon$, and $F'$ has Lipschitz constant at most $L$ throughout the ball, with $K,L>0$. For $T=I-AF$ and radius $r$,
$$
 \|T(x)-x_0\|\le K\varepsilon+\tfrac12 KLr^2,\qquad
 \|T(x)-T(y)\|\le KLr\|x-y\| .
$$
Indeed $T'(x_0)=0$ and $\|T'(x)\|\le KL\|x-x_0\|$. Integrate along the segment from $x_0$ for the first estimate and between $x,y$ for the second. Any rational $r$ with the first bound at most $r$ and $q=KLr<1$ is a certificate once the full-space estimates are supplied. Solving the quadratic gives the sufficient threshold and admissible smaller root
$$
 2K^2L\varepsilon<1,\qquad
 r_-=\frac{1-\sqrt{1-2K^2L\varepsilon}}{KL}.
$$
Assume the domain and bounds cover the radius used. For strict discriminant one can take a rational radius between $r_-$ and $1/(KL)$ if the domain allows it. Starting at the centre, successive differences decrease geometrically. The tail after $j$ steps is bounded by $q^j K\varepsilon/(1-q)$. Completeness gives a fixed point and strict contraction gives uniqueness in the ball. Injectivity of $A$ makes it a zero. If two self-maps of that ball have fixed points and the first has contraction factor $q$, a uniform difference at most $\delta$ between the maps bounds the fixed point displacement by $\delta/(1-q)$ by adding and subtracting the first map at the second point. Equality is possible for $qx$ and $qx+\delta$ on a sufficiently large interval.

At $x_0=0$ take $F(x)=x^2/2-x+\varepsilon$, $K=L=1$. For $\varepsilon=3/8$ the radii $1/2,3/2$ are both roots. The smaller ball has contraction factor $1/2$ and the larger contains both zeros. At $\varepsilon=1/2$ the two roots coalesce at 1. The strict estimate fails there, yet existence persists. At $5/8$ the minimum is $1/8$, so no real zero exists. This proves sharpness against extending the sufficient uniform bound above equality. It does not make strict contraction necessary for a particular equation.

### 5.2 Combining a truncation and an analytic certificate

Suppose verified estimates on the retained part and the tail give $\|F(x_0)\|\le\varepsilon_r+\tau_r$. Suppose also a bounded isomorphism $B:X\to Y$ satisfies $\|B^{-1}\|\le K_0$ and $\|I-B^{-1}F'(x_0)\|\le d<1$ **on the full space**. The geometric series of the latter error converges in operator norm and inverts $B^{-1}F'(x_0)$ by telescoping. Thus $K=K_0/(1-d)$ suffices. An explicit combined test is
$$
 2K_0^2L(\varepsilon_r+\tau_r)<(1-d)^2 .
$$
The ball and derivative conditions remain in force. If a discrete continuation must also be determined, require its kernel test separately. This conjunction quantifies the price of missing evidence. No conversion from bits to a derivative bound is presumed.

For a counterexample, projecting $(x,y)\mapsto(F(x),y)$ and $(x,y)\mapsto(F(x),1)$ onto the first component gives identical equations even at the exact smaller root above. The second full map has no zero. Likewise at $d=1$ a zero derivative with a constant nonzero residual as small as desired passes no inverse test. Conversely $F(x)=x$ has a unique zero independently of the resolution of any auxiliary shear. The two thresholds are logically independent. AB Proposition 7.10 uses a weak fixed point argument, while the formal account describes contraction at fixed parameter followed by a box fixed point (`buckmaster_ns/lean/README.md:103-109`). The actual smallness tests in `buckmaster_ns/certificate/nsorbit/final.py:576-601` have their own constants. Our majorant is a conditional comparison theorem.

### 5.3 An invisible change of equation

Given $d$ linear spatial measurements on velocity on the unit torus, choose a nonzero combination $v$ of the $d+1$ fields $(\sin(2\pi jx_2),0,0)$ in their common kernel by rank-nullity. Compare the unforced zero field with $u(t)=tv$, $p=0$, $f=v-\nu t\Delta v$. Both have zero initial field and identical measurement histories. Transport vanishes. The second force pairs with the mean-zero divergence-free $v$ to give $\|v\|^2+\nu t\|\nabla v\|^2>0$ for $t\ge0$. Neither a periodic pressure gradient nor a constant gradient can absorb it. Thus even exact velocity histories under those tests cannot establish absence of forcing. Compare `headliner_a_buckmaster/RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md:126-130`.

## Conclusion

The strongest identification is the isometry between the image of a positive graph in the quotient by the ambient radical and a signed primitive space, with an explicit converse for every finite negative rank. The other transfers specify which measurements, filtrations, bilinear values or local solutions survive. A proposed stronger conclusion must supply the extra map and its estimates. In particular none of these proofs settles the outstanding independent elimination, constructs a geometric cycle from a period, or establishes an integrable structure for the viscous equation.
