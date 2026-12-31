# Adaptive edge erasure and the near energy gap in Paper 7

**RESOLVED_IN_TEXT.** Paper 7 bounds the rank loss for every outgoing edge set in the same diagram. A cut may depend on all the computed marginals. The error that survives the proof is charged once per source. No probability of failure or count of cuts enters it.

The finite example changes the direction of a hidden line over a field of five elements. The paper squares a score in a separate calculation. Keeping these operations separate gives two different sharp tests, one for the labels and one for a scalar energy function.

This verdict concerns the passage to adaptive choices. It takes the cited arithmetic constructions and the score calculus as inputs. It does not certify those constructions or the Birch and Swinnerton-Dyer conjecture.

## Text and scope

Line numbers refer to OpenAI, *The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*, source dated December 25, 2026. The SHA-256 of the 8,790-line TeX file is `a662cbbd56ad64324d16bd596c1aefd145dbedad208b189cec1fde0b36736ee4`.

[Numbered verbatim text](source_lines.txt) includes every line from 1882 through 5650, with the hypotheses, statements and complete proofs. Each numbered line preserves the TeX after a tab. [Explicit references](references.tsv) lists each reference and target line in the extracts, including forward pointers, proof headings and bibliography keys. The tables below give the mathematical dependencies.

The first supplied audit, *Why Peel Papers 5 to 8*, lines 174, 193, 197 and 409–419, records arbitrary choices, poses a uniformity check and gives the finite example. The second, *Cross Family Audit and Braiding*, lines 65–78, reads the estimate as fixed-set only. The latter reading conflicts with the quantifiers and the proof. Sorting is local to each source, using marginal costs obtained from a common order.

### Decisive passages

Lines 2454–2456 give the convention.

```tex
Thus $\sum_{y\in Y}\mu_y=1$. At the near scale $\epsilon_H=n^{-3}$,
and at the far scale $\epsilon_H=O(\epsilon)$. All estimates
below are uniform in vertices and edge selections.
```

Lines 2488–2505 give part (2) of `rg:diagram`.

```tex
\item At each source $y$ choose any set $\mathcal A_y$
of outgoing edges and put $a_y=\sum_{e\in\mathcal A_y}f_e$.
For the map $r_y:\mathcal V_y\to
\bigoplus_{e\in\mathcal A_y}\mathcal V_e$ we have
\[
                 |\operatorname{im}r_y|_H
                  =\mu_y\big(\min(1,a_y)+O(\epsilon_H)\big).
\]
Summing these main terms over any source side $Y$ gives the
normalized image length of $\mathcal V$ on all the chosen
edges from $Y$, up to $O(\epsilon_H)$. In particular, in the far
graph
\[
 \sum_{y\in Y}\mu_y(1-a_y)_+=O(\epsilon)
    \quad\Longrightarrow\quad
 \sum_{y\in Y}|\ker r_y|_H=O(\epsilon).
\]
The same implication holds with both sums over all source sides.
```

Lines 2865–2868 give the quantifiers for the width limit.

```tex
Finite intersections are continuous in gap. Hence for
any collection of edges their joint kernel on $\mathcal V$
is the limit of their joint kernels at finite width.
This applies to all subsets at once since $X$ is fixed.
```

Lines 2972–2990 supply the estimate that controls the constant as the graphs grow.

```tex
\begin{lemma}[Ranks of edge families]\label{rg:joint}
In either graph, every edge family $\mathcal A$ satisfies
\[
 \left|\operatorname{im}\left(\mathcal V\longrightarrow
               \bigoplus_{e\in\mathcal A}\mathcal V_e\right)\right|
                  =H-\mathcal H_H(L_{\mathcal A})
\]
in original units. For one edge $e=(y,z)$ this gives $|\mathcal V_e|=H\mu_y f_e$.
The edge quotients are independent of the choice of $p_0$.

If all the edges in $\mathcal A$ start at $y$ on side $Y$, put
$P=P_y$ and $b_y=H\sum_{e\in\mathcal A} f_e$. Then
\begin{equation}\label{rg:kernel}
 \left|\ker\left(\mathcal V_y\longrightarrow
                 \bigoplus_{e\in\mathcal A}\mathcal V_e\right)\right|
       \le (H-b_y)_+\,\mu(P)+\mathcal E(P)+C A_Y\mu(P)
\end{equation}
with an absolute constant $C$.
\end{lemma}
```

Lines 3287–3294 finish the estimate.

```tex
\begin{proof}[Completion of the proof of \Cref{rg:joint}]
Apply \Cref{rg:layer-sum} to the bound for $\mathcal H_H(N)$.
Since $\sum_U h_U^2$ is at most the partition mesh,
letting the mesh tend to zero with the graph fixed gives
\eqref{rg:kernel}. In \eqref{rg:cell} the cell still
has its original time length. Thus the logarithm in that
energy estimate is independent of the number of height layers.
\end{proof}
```

Lines 5111–5125 specify what transport needs.

```tex
\begin{lemma}[Distribution over incident edges]\label{rg:distribution}
Uniformly in $t\in[-h,h]$, the observations and the order,
\begin{equation}\label{rg:marginal}
      \sum_{e\in\mathcal E_1\cup\mathcal E_2}
           |m_e-f_e m_{y(e)}|=O_h(\epsilon).
\end{equation}
At each source $y$ we also have a comparison for any set
$\mathcal A$ of its outgoing edges. Writing
$a=\sum_{e\in\mathcal A}f_e$, we have
\begin{equation}\label{rg:keep}
    m_y\le\sum_{e\in\mathcal A}m_e
       +\frac{h\mu_y}{N}\big((1-a)_++O(\epsilon)\big).
\end{equation}
Each edge $e$ from $y$ satisfies $0\le m_e\le h\mu_y f_e/N$.
\end{lemma}
```

Lines 4630–4640 specify what the near comparison proves.

```tex
\begin{proposition}[Energy gap]\label{rg:positive-gap}
With
$\gamma=\liminf_{X\to\infty}\big(\sum_{i=0}^{\nu-1} e_i/n-r\kappa\big)>0$
as in \Cref{rg:unequal}, we have
\[
      \mathsf E_0-\mathsf E_1\ \ge\
        \sigma\left(\frac1{N-\gamma/\sigma}-\frac1N\right)-o_*(1).
\]
In particular the gap stays positive for sufficiently
large fixed clipping height.
\end{proposition}
```

## Dependency graph

Each row gives a conclusion, its proof location and the inputs used there. A later proof of a previously stated result is listed with the statement. The diagram has two branches. The near branch bounds two energies. The far branch controls a derivative. Only the latter makes the cheap-half selection.

| Conclusion and lines | Inputs and use |
|---|---|
| `prop:smooth-trace` 780–805, overview 814–835, `def:trace` 848–894 | A central integral Frobenius coefficient of polynomial growth, finite translation rank $r$, fixed ramification set and exclusion of every nonnegative cyclotomic power. The deduction at 2322–2379 uses `rg:unequal`. |
| `rg:table` and `rg:column` 1951–2001 | Primitive columns and coordinate rows factor $c(g^{-1}h)$. Cyclotomic exclusion gives a full lattice of rank $N=r+k+1$. |
| Words, sides and edges 2003–2202 | The lattice basis and degree bounds fix color classes, digit budgets and two finite graphs. Equations at 2178–2182 assign weights. |
| `rg:unequal` 2204–2248, proved at 4955–4964 and 5544–5590 | Polynomial responses, inverse bound, digit surplus, `rg:positive-gap`, `rg:phase`, `rg:readings` and `rg:score-energy`. Its hypotheses are used throughout, its conclusion only after transport. |
| `rg:diagram` 2436–2513 | One family 2529–2634, masses 2637–2671, spectral estimates 2673–2829, contact and joint ranks below, completion 3298–3360. |
| `rg:contact` 2831–2950 | Profiles, radix embeddings and pins 2536–2600, prime isolation 2135–2148 and 2167–2190, place lengths and annihilation. |
| `rg:joint` 2952–2997 | Degree comparison 2999–3017, width limit 3019–3086, edge length 3088–3096, filtration at one source 3098–3197 and `rg:layer-sum`. |
| `rg:layer-sum` 3209–3285 | A single null profile, semistability, the degree comparison and telescoping. Mesh removal 3287–3294 gives `rg:kernel`. Lines 3362–3388 give an optional plateau construction. |
| `rg:diagram` completion 3298–3360 | `rg:kernel` and `rg:cell` give part (2). Side defects and mixing give the remaining whole-edge estimate in (1). Two disjoint pins and common source profiles give (3). |
| `rg:energy-bound` 3542–3608 | Pair measures and integrals 3444–3497, law and mean 3499–3535, slope measure and squared-distance inequality. |
| `rg:stable` 3627–3723 | Pullback, the strike supremum, `rg:energy-bound` and tensor exactness give changes under small defects, additivity and scaling. |
| `lem:entropy` 3849–3951, `prop:covariance` 3999–4082 | Balanced flags, Gaussian lift and permutations 3727–3847. The comparison uses only the preliminary upper bound at 4032–4036 from the latter proof. |
| `rg:readings` 4093–4246 | Clipping, `lem:entropy`, the preliminary covariance bound, `rg:stable` and `rg:diagram` (1),(3). The defect of copying uses whole opposite sides at 4215–4234. |
| `rg:prefix` 4257–4277 | Common prefix partitions, Gaussian coordinates 3953–3982, superadditive pairings, `rg:energy-bound` and small map defects. Only 4317–4391, the upper bound, enters the gap. The attainment proof and 4470–4492 are optional. |
| `rg:agreement` 4658–4695 | Representatives 4524–4538, observations 4540–4628, `rg:table`, near sizes, `rg:readings`. |
| Initial lower bound 4697–4745 | Common prefixes, disjoint auxiliary tests, `rg:agreement` and the pairing inequality of `rg:energy-bound`. |
| `rg:real-change` 4779–4813 | The carry comparison and change to a common sink domain at 4749–4777, the entropy bound of `rg:readings` and a single permutation per sink. |
| Final upper bound and `rg:positive-gap` 4815–4953 | Invertible response matrix, shear, lattice basis 2071–2079, `rg:readings`, `rg:prefix` and the initial lower bound. |
| `rg:cost` 4983–5046, `rg:exchange` 5048–5092 | Pullback and `rg:stable` convert the strike to a cost. Intersection and image under a fixed map compare the increments. |
| `rg:distribution` 5103–5217 | Exchange and `rg:diagram` (1),(2) give `rg:keep`. The whole-side upper bound, a weighted median, the single-edge cap and mixing give `rg:marginal`. |
| `rg:period` 5332–5391 | Split words, random activation 5226–5296, expected costs 5323–5330, `rg:table`, `rg:readings` and `rg:stable`. |
| `rg:direction` 5393–5461 | Matching parameters, a common threshold, local constancy, the bound at 5291–5295 and `rg:marginal`. |
| `rg:phase` 5482–5540 | Unique prime per source and sink time cell, `rg:period` and `rg:direction`. Integration at 5544–5590 closes `rg:unequal`. |

At 5592–5641 the text returns to 348–419 and 432–507. It uses the trace window at 379–382, the local calculation at 1705–1750, a relative germ and an absolute normalization. The frequency argument starting at 5643 points to 1124–1169 and uses the allocation result at 5899–5962. Neither supplies an assumption to the erasure proof.

The later twist argument at 8044–8162 reuses the diagram with $B_X=n+\log R$ in the error budgets. In particular 8135–8139 changes the rate in all three parts. There is no later probability estimate needed to justify the earlier selection.

### Imported results and their scope

The key `II` at 8321–8325 denotes *Synthetic arithmetic cohomology I. Construction and Riemann-Roch*. The lines below refer to that companion TeX. These are the inputs to the local inference. Checking their scope is distinct from proving the underlying theory.

| Companion lines | Statement used in Paper 7 |
|---|---|
| 1232–1247, 1434–1443 | Proposition 3.9 gives pair laws, superadditivity and the squared-distance inequality. Lemma 3.12 splits finite partitions. |
| 1853–1860, 1959–1968, 2179–2190 | Lemma 5.1 and Corollaries 5.5, 5.10 give the absolute zero count and single-label energy bound, then the off-diagonal formula. |
| 2283–2311, 17852–17869 | Theorem 5.13 allows dependence on the field level. Paper 7 uses it only at the trivial level. The proof of Theorem 27.6 gives semistability for a smooth null profile. |
| 6000–6010, 10846–10868, 10929–11013 | Proposition 11.14 explains the charts. Definition 15.7 and Theorem 15.12 give labeled families and kernel calculus, including maxima and intersections. |
| 12183–12252, 14312–14333 | Theorem 17.6 and Proposition 19.6 supply the common realization and simultaneously compatible labeled tapes. |
| 18565–18587, 18780–18793, 19127–19140 | Theorems 29.3 and 30.2 and Corollary 30.6 give pins, the slope integral and the rank after finite scalar conditions. |
| 19238–19291, 19376–19420 | Proposition 31.4 gives pullback. Equation (31.5) and Theorem 31.5 give degree, large-width convergence and the finite system of equations (31.6). |
| 19724–19740, 21387–21452 | Theorems 32.3 and 32.17 give local length and duration, independent of the prior. For an unramified place the chart multiplicity is $\log p$ times the smaller exponential time. |
| 21784–21809, 21868–21907 | Corollary 32.20 splits the contact by place. Equation (32.14) gives the joint quotient and its exact filtration. The $Q_w$ may overlap. Only the width inequalities for one sink at a time are required. |

The key `H` at 8631–8635 denotes *The Riemann hypothesis for elliptic curves over $\mathbb Q$ and their symmetric powers*. Its December 19 source contains Propositions 4.21 and 4.23 at 26639–26642 and 26673–26679, Theorem 4.41 at 27034–27045, Lemma 5.9 at 31321–31327, Theorem 5.29 at 31606–31613 and Lemma 6.101 at 37525–37530.

Those inputs concern permutations, balanced readings, the Gaussian lift, the slope measure and realization. Paper 7 extends the binary construction to fixed $q$ at 3783–3837. The analytic inputs are named at 826–835. The separate leading coefficient and finiteness inputs at 5621–5635 do not enter the rank calculation.

## Why selection costs no extra factor

### Hypotheses and scales

Put $q=\#(\mathcal O/\lambda)$, $n=\log_q X$, $u=k+1$ and $N=r+u$. The coefficient is nonzero in the graph argument. The fixed exponents satisfy $0<\eta,\kappa,\sigma<1$, $\kappa_j=\alpha_j\eta+\theta$, $\kappa=\sum_j d_j\kappa_j$, $\theta>0$, $X^{-\eta}\ll d\to0$ (2013–2029). In particular $N$ is fixed.

At each $X$ the vertices are cells with colors in a finite group with $\log |G|=O(n)$ (2081–2094). Discarding boundary cells leaves source side volume comparable to $d$. A source and place specify at most one sink. A source and sink time cell specify at most one prime (2122–2148, 2167–2177). A source can meet several colors at the same prime.

$$
\mu_y=\frac{\operatorname{vol}(y)}{\operatorname{vol}(Y)},\quad
A_Y=\frac1{\operatorname{vol}(Y)},\quad
f_e=b_z\frac{\log p}{p}\sum_{w\text{ connecting }e}\beta_w,\quad
\beta_w=\frac{[F_w:\mathbb Q_p]}{[F:\mathbb Q]}.
$$

The sink density has integral one, bounded second moment and maximum $O(d^{-1/2})$ (2152–2165). Rank divided by $H$ is normalized length. The common object has length one. The commuting squares, side injections and defects are stated at 2458–2487. The graph parameters are at 2104–2120 and 2448–2456.

| Graph | Prime scale $L$ | Width $H$ | $\epsilon_H=n/(dH)$ | $n/\sqrt{Ld}$ |
|---|---|---|---|---|
| Near | $n^{10}/d$ | $n^4/d$ | $n^{-3}$ | $n^{-4}$ |
| Far | $X$ | $\sim\sqrt{X/d}$ | $\sim n/\sqrt{Xd}$ | $n/\sqrt{Xd}$ |

The far transport budget is $\epsilon=n^3/\sqrt{Xd}$. It is larger than the far rank error. The weight discarded in the cheap-half argument is at most $O(n/(X\sqrt d))$ per source (2198, 5185–5189).

### The order of limits

Fix $X$ first. The diagrams use a single family for both widths (2529–2532, 2602–2634). At 2618–2620 the authors isolate a field-dependent block cost and exclude it from subsequent estimates. For any one edge, the kernel $N_e(\widetilde H)$ increases to $N_e$. The latter is used to define the quotient once for all choices.

There is a quantitative way to read 2865–2868. The gap between intersections is at most the sum of the individual gaps, by changing one factor at a time and using contraction under meet. For any edge set $A$ this sum is at most the sum over the entire finite graph. The latter tends to zero when $\widetilde H\to\infty$ at this $X$.

For completeness, the degree proof 3019–3078 introduces $x=u_e+v_e$ independently for each $e\in A$. Pin only $x$ at the auxiliary prime. The horizontal solution bundle has kernel $D_0=\bigoplus_{e\in A}K_1(P_y+Q_z)$ over the pinned intersection $L_A[-\mathbf p_0]$. Coprimality at that prime gives the indicated image.

With $\mathcal H_h(B)=\sup_{S\subseteq B}(\deg S+h|S|)$ and $\chi_h(B)=\deg B+h|B|$, the joint kernel length $k_{\widetilde H}$ obeys

$$
0\le\mathcal H_H(L_A)-k_{\widetilde H}\le
\mathcal H_{\widetilde H}(D_0)-\chi_{\widetilde H}(D_0).
$$

The upper bound is a sum of nonnegative excesses over $A$. Each goes to zero by the width theorem since $\mu(P_y+Q_z)<1$. The sum over all edges again suffices. This yields an exact identity at fixed $X$. No rate for this auxiliary limit as $X$ grows occurs in the final estimate.

### The uniform constant

One vertex satisfies $|\mathcal V_y|\ge H\mu_y$ in original units, and $\mathcal E(P_y)\ll n A_Y\mu_y$ (2694–2739). The single-color factor $l/|G|$ is the cell volume. The logarithmic mesh and log root discriminant terms are $O(n)$ by the fixed ramification set and $\log|G|=O(n)$. This bounds the field dependence.

The local contact has length $H\mu_y f_e$ (2883–2917), and the annihilating duration costs less than $H$ in weighted units (2919–2946). Thus the single-edge excess vanishes and the edge rank is exact (3088–3096). For several edges out of $y$, each connecting place occurs in just one retained contact (3098–3110).

For $a=\sum_{e\in A} f_e$, put $b_y=Ha$. The kernel on the source quotient is bounded by $\mathcal H_H(N_y)$ where $N_y=L_A/K_1(P_y)$, denoted $N$ at 3105–3116. The key difficulty is that charging the entire source thickness separately at each place could cost more than $H$ (3119–3129).

Partition the source height into layers of relative heights $h_U$. A layer $U$ has rank $h_U\mu_y$. Its contact at $w$ has length $|U|\beta_w\tau_w$ and sufficient duration $\tau_w+h_U d_w$. The projected places give a joint surjection, also after passing to each layer (3131–3169). The earlier part of the source height is an allowed prior.

Write $D_y(A)=\sum_{w\text{ retained}}\beta_w d_w$. The contact lengths sum to $|U|b_y$. The simultaneous shift costs $|U|(b_y+h_U D_y(A))$. Their difference is $h_U^2\mu_yD_y(A)$. The inclusion at 3177 and subadditivity at 3180–3193 give

$$
\mathcal H_H(N_y)\le (H-b_y)_+\mu_y
 +\sum_U\mathcal H_0(U)+\mu_y D_y(A)\sum_U h_U^2.
$$

The middle sum costs at most $\mathcal E(P_y)+C A_Y\mu_y$ by 3209–3217. The proof constructs a single smooth null profile at the trivial field level, then pulls it back and scales by $A_Y$ (3220–3244). Its two masses are $O(A_Y)$. Widening the tape gives an injection of each layer and a generically surjective comparison from a semistable kernel (3246–3277).

The widened degrees telescope to $(W-\mu_y)\nu(P_y)+\mathcal E(P_y)$ with $W=2+\mu(P^\flat)=O(A_Y)$ (3278–3285). Here $W$ denotes a tape width. Thus the spectral energy is charged once, regardless of how many layers or places occur.

Finally, $\sum h_U^2\le\operatorname{mesh}$. Even the maximum of $D_y(A)$ over all vertices and choices is finite at fixed $X$, bounded by the maximum using every place at each source. Taking mesh to zero eliminates it. The time cell in the spectral estimate never changes. Finiteness alone would give no uniform bound on a term that survived this limit.

Let $K_y(A)$ and $I_y(A)$ denote normalized kernel and image lengths. Rank alone supplies the lower kernel bound (2992–2997). Dividing the upper bound by $H$ gives, with a constant independent of $X,y,A$,

$$
0\le K_y(A)-\mu_y(1-a)_+
 \le \frac{\mathcal E(P_y)+C A_Y\mu_y}{H}
 \le C'\mu_y\epsilon_H .
\tag{1}
$$

Taking the minimum of source and target sizes for the upper image bound yields $|I_y(A)-\mu_y\min(1,a)|\ll\mu_y\epsilon_H$. A side sum costs $O(\epsilon_H)$ because $\sum_{y\in Y}\mu_y=1$ and restriction to the common object costs at most the side cokernel (3298–3317). Across $N$ sides the undivided error is $O(N\epsilon_H)$.

Thus the quantifier order is one constant, then all sufficiently large $X$, one diagram at that $X$, then all $y$ and all $A$. Substitute $A=A_y(\omega)$ for any realized transcript $\omega$. Equation (1) survives pointwise, even before taking expectations. The extra multiplier due to adaptivity is one. Neither $\sigma$ nor $\gamma$ enters this rank bound.

The spectral mixing estimate 2765–2829 controls whole-side outgoing masses by choosing $v_z=b_z$. Its proof uses arbitrary sink test values and a bilinear bound. It does not have to handle unrelated cuts at different sources. The local place and layer calculation does that work. No union bound, covering number, or restriction on the number of strategies is needed.

## From a chosen cut to transport

Fix the observation at each source, a threshold $|t|\le h$ and the activation order. At 4993–5013 the cost is

$$
 C_t(I)=\inf_U\left((h-t)|\mathcal D/U|
 +\frac1N\sum_i\int_{-h}^h |P^I_{i,s}U|\,ds\right)
 =(h-t)|\mathcal D|-Z_I(t).
$$

An output of length $l$ costs between zero and $hl/N$ because the colengths of the centered clipped score integrate to $h$ (5036–5046). Exchange at 5070–5092 uses $U\cap f^{-1}V$ and $V+fU$ for commuting systems. The codimension changes cancel. The old image increment maps onto its comparison and the new image increment loses at most the comparison kernel.

For the source $y$, include **all** edges of preceding sources. Add only $A$ at $y$. A sink sees at most one new edge. Its marginal therefore equals the original $m_e$, independent of the decision to retain other new edges. The comparison kernel at each level is the source kernel tensored with the digit quotient. Integration gives the exact inequality

$$
 m_y\le \sum_{e\in A}m_e+\frac hN K_y(A).
\tag{2}
$$

This is the step at 5127–5147. Substituting (1) gives `rg:keep`. Only now sort the outgoing edges at each source by $m_e/f_e$. Lines 5170–5174 explicitly retain the original marginals. Recomputing in the sorted order could change them.

### A quantitative median argument

Let $s_y=\sum f_e$, $M_y=\sum m_e$ over the two sink sides at $y$. Split the sorted list into halves of equal weight, allowing a fractional edge **only** for this calculation. For a weighted median $c_y$ of the ratios, write $\Delta_y=\sum |m_e-f_ec_y|$. Take $c_y=0$ if the list is empty.

Subtracting $c_y$ times the weight from both halves leaves their difference unchanged. Their centered sums have opposite weak signs, so the cheap cost is $(M_y-\Delta_y)/2$. Drop the fractional share for the application of (2). The cost cannot increase. The remaining weight is at least $s_y/2-\eta_y$, where $\eta_y=\max f_e$ or zero for an empty list.

Let $\delta_y$ bound the excess kernel divided by $\mu_y$ on the resulting integer cut. Define

$$
 R_y=M_y-2m_y,\qquad
 B_y=\frac{h\mu_y}{N}\big(|2-s_y|+2\eta_y+2\delta_y\big).
$$

Equation (2) yields $\Delta_y\le R_y+B_y$, so $(R_y)_-\le B_y$. On each sink side test on the image of a common-domain test. The excess codimension is at most the side cokernel and the outputs factor through the source outputs. Telescoping gives $\sum_y R_y\le U$ with $U=O_h(\epsilon)$ nonnegative (5155–5168).

For $B=\sum B_y$ this implies $\sum\Delta_y\le U+B$ and $\sum|R_y|\le U+2B$. Since $|s_y c_y-M_y|\le\Delta_y$, the triangle inequality gives

$$
 \sum_e |m_e-f_em_{y(e)}|
 \le 3U+4B+\sum_y |2-s_y|m_y.
\tag{3}
$$

The last term is $O_h(\epsilon)$ by the marginal cap and mixing. The same estimates, the single-edge cap and (1) give $B=O_h(\epsilon)$. This proves the needed form of 5192–5216, including empty lists and ties. For this argument a small weighted sum of excesses on the cuts actually used would suffice. The paper gives the stronger vertexwise bound.

### Randomness enters after the bound

The $a_y$ of 5277–5284 is now an activation weight, a different variable from retained edge mass. Rows and translated grids are independent by source. All systems share one uniform threshold. At matching parameters, incident edges of a single sink come from distinct sources. Their induced order and local distribution are therefore the required ones (5395–5405).

Averaging over the threshold gives $\sum_y a_y m_y$ by telescoping (5417–5427). For a fixed parameter, ties and cell boundaries have probability zero. Locally the order and observations stay fixed. Vanishing activation on the boundary and the marginal cap give a Lipschitz bound for dominated convergence (5429–5448). The derivative difference at 5450–5460 is

$$
 \mathbb E\sum_{e\in\mathcal E_1}(f_em_{y(e)}-m_e)
             \partial_{\omega_e}a_{y(e)} .
$$

Apply (3) inside the expectation and use $|\partial_\omega a_y|\ll n\|\omega\|_w$. The result is $O_h(n\epsilon\max_e\|\omega_e\|_w)$. This argument uses a bound for every realized order. It needs no common differentiability event over a continuum of parameters.

The endpoint comparison costs $o(1)$ by the omission probability and bounded carries (5347–5367). The common sink permutation subtracting $\xi R(h_z)v$ from the long word shifts each rounded corner by $\xi c_{p(e)}$ and translates the uniform row without changing its law (5369–5391). This gives exact local periods.

One phase per time cell and integral basis element moves all corresponding parameters consistently. Its displacement is negligible on the endpoint scale (5482–5518). Integrating first in that phase kills each local derivative along its period. Real linearity then covers every velocity in $E_{\mathbb R}\mathbf c_z$ (5520–5539).

For every allocated index $0\le i<\nu\le k$ with $0<e_i\le b_0$, lines 2210–2248 require $|a_{i,z}|\le A_i$ and the response at each source on the first far sink side,

$$
 \frac{1}{S_i}\sum_{e=(y,z)} f_e\,\iota_*(c_{p(e)})a_{i,z}
 =P_i(W_y)_*+O(Q^{-2}),\qquad Q=q^{b_0}.
$$

With the coefficient and surplus hypotheses below, the claim is

$$
 \max_{i:e_i>0}\left(n\epsilon X^{\alpha_*}q^{e_i/d_*}\frac{A_i}{S_i}\right)\gg 1.
$$

If the maximum in `rg:unequal` tended to zero on a subsequence, 5544–5580 would give $o(1)$ cost change at fixed $h$ in each of at most $k+1$ steps. Indeed the chosen velocities have norm $O(q^{e_i/d_*}X^{\alpha_*}A_i/S_i)$, and the response puts the endpoint within the required mesh. The common-domain energy formula and 4236–4245 then contradict the near gap (5582–5589).

## Sharp boundary for a bare diagram

### Deterministic criterion

Consider one source with mass $\mu>0$, normalized vertex length $\mu(1+v)$ and edge lengths $\mu f_e$, $f_e>0$. Write $\rho(A)=I(A)/\mu$, $a(A)=\sum_A f_e$ and $D(A)=\min(1,a(A))-\rho(A)$. For $A\subseteq B$,

$$
0\le \rho(B)-\rho(A)\le a(B)-a(A).
$$

Projection proves monotonicity. The added targets bound the increase. It follows that $D$ increases under inclusion while $a\le1$, and decreases under inclusion while $a\ge1$. Also $D\ge-\max(v,0)$ and $K(A)/\mu-(1-a(A))_+=v+D(A)$.

**Sharp test.** In any finite admissible family, keep its inclusion-maximal sets with $a\le1$ and its inclusion-minimal sets with $a\ge1$. The maximum of $D$ on this boundary equals its maximum on the entire family. Indeed, extend an underweight set or shrink an overweight set to such a member. The reverse inequality holds by inclusion.

With $v=0$ the best uniform error is exactly this maximum for both image and kernel. With $|v|\le c\epsilon_H$ the same criterion up to $O(\epsilon_H)$ is necessary and sufficient. For equal weights $1/d_0$ on a pool of at least $d_0$ edges and all subsets allowed, one need check just the $d_0$-subsets. This is a rank condition on the joint maps.

In vector spaces, each output supplies a row space in the source dual. On this equal-weight boundary the criterion says every such sum of row spaces must have codimension at most the allowed loss when the source length equals $\mu$. For zero tolerance and one-dimensional outputs this means every $d_0$ rows are independent.

This characterizes uniform erasure for all selectors of the admissible cuts. Necessity uses constant selectors. With an observed random diagram and a finite list of allowed cuts, the best expected loss under adaptive selection is $\mathbb E\max_A D(A)$, since the first maximizer is measurable. Fixed expected estimates control only $\max_A\mathbb ED(A)$.

Even for deterministic sequences there is a distinction between one named rule and every sequence of choices. If every sequence $A_X$ obeys $O(\epsilon_H)$ with a sequence-dependent constant, choosing a maximizer at each $X$ already gives uniformity. A diagonal subsequence suffices if $X$ is continuous. A bound for a fixed finite menu would not imply that premise.

Paper 7 satisfies the boundary test by (1) for the whole power set. No additional hypothesis is missing. In particular, a diagram satisfying every stated hypothesis and conclusion of its erasure lemma cannot violate (1) through a selector. A counterexample asserting that implication would contradict substitution into a deterministic inequality.

### A weaker hypothesis that really fails

Replace (1) by a bound on expected loss for each set of edge indices fixed before a random coloring. The following rational linear diagram has exact whole-side maps. Its cheap half loses the largest possible fraction for two bases. This is a test of the weaker inference. The labels are primes used as rational evaluation points. They do not impose Frobenius, logarithmic edge weights or arithmetic contacts.

For an integer $m\ge1$, set

$$
 k=m^2+1,\quad d_0=2k,\quad \varepsilon_m=1/(4m).
$$

Here $k$ is a block dimension unrelated to the polynomial degree in Paper 7. There are two sink sides of $d_0$ vertices each. Label the $2d_0$ positions by the first $2d_0$ primes. In each side color a uniform $k$-subset red, independently, and color its complement blue. The probability of each coloring pair is $\binom{2k}{k}^{-2}$.

Take a source $V=\mathbb Q^k\oplus\mathbb Q^k$. A red position labeled $p$ reads $(1,p,\ldots,p^{k-1})$ on the first block, a blue one on the second. Give each edge weight $1/d_0$. Any $k$ evaluations of either color are independent by the nonzero Vandermonde determinant. Both whole sides are bases.

With $r_0$ red and $b_1$ blue positions retained, the normalized deficit is

$$
 D(A)=\frac{\min(2k,r_0+b_1)-\min(k,r_0)-\min(k,b_1)}{2k}.
\tag{4}
$$

For each fixed cardinality-$2k$ set selecting $a$ positions on the first side, let $X$ count the reds among those $a$ and $X'$ the reds among the $a$ omitted on the second. These are independent with probabilities $p_i=\binom{k}{i}\binom{k}{a-i}/\binom{2k}{a}$. The loss is $|X-X'|/(2k)$.

Each red indicator has mean $1/2$, variance $1/4$ and covariance $-1/[4(2k-1)]$ with a distinct draw on its side. Summing gives $\operatorname{Var}X=a(2k-a)/[4(2k-1)]$. Hence

$$
 (\mathbb E D)^2\le\mathbb E D^2
 =\frac{a(2k-a)}{2(2k-1)(2k)^2}
 \le\frac1{8(2k-1)}\le\varepsilon_m^2.
$$

Any smaller or larger fixed cut can be moved to size $2k$ in advance by the deterministic criterion. The exact worst fixed expectation is $\max_{0\le a\le2k}\sum_{i,j}|i-j|p_i p_j/(2k)$. Every realization has a cut consisting of all red positions with mass one, rank $k$ and loss $1/2$.

For any two bases the rank of a cut using $a,b$ elements is at least $\max(a,b)$. Since $\min(d_0,a+b)-\max(a,b)\le d_0/2$, the loss $1/2$ is sharp. Its ratio to the advertised tolerance is $1/(2\varepsilon_m)=2m$. The ratio to the actual worst fixed expectation is at least this large.

### A repair attaining the threshold

Let $c\ge1$ be an integer. Keep the red and blue block and add $c-1$ independent copies of $\mathbb Q^{d_0}$, each using the full evaluation row $(1,p,\ldots,p^{d_0-1})$ at every position. A sink now sees $c$ coordinates. Normalize by $H_0=cd_0$. The weights for the whole source remain $1/d_0$.

Every added block realizes the maximum possible rank on every cut. Thus (4) is divided by $c$, and $\max D=1/(2c)$. The sharp boundary for tolerance $\varepsilon_m$ is $c\ge2m$. Taking $c=2m-1$ fails. For $c=2m$ every cut passes and the red cut gives equality.

### The failing cut is selected by actual marginal costs

Use $N\ge2$ source sides in this bare diagram. On the first, take separate source quotients for the red block, the blue block and the sum of added blocks if present. Each maps to just its own output coordinates at each relevant sink. On the remaining sides use one whole source per side. Each side sum is isomorphic to the domain. The two sink sums are also isomorphic to it.

The red and blue sources each have mass $k/H_0$ and weights $1/k$ at their respective positions. The added source has mass $(c-1)/c$ and weights $1/d_0$. All these split sources have exact erasure, even across the two sink sides. All whole-source maps are the ones above. The projections commute and all edge lengths are their source mass times weight.

Use the cost at 4999–5003 with $h=1$, $t=1-2/N$ and the same centered two-level digit score at all outputs. Its two levels $+1,-1$ have length $1/2$ each. These are elementary flags in the cost formula. The arithmetic Gaussian realization is outside this example.

For any active set the cost is the rank of its stacked ordinary output map divided by $NH_0$. Indeed almost every level selects the negative half of the digit factor in the quotient. The integrated image term is $2/N$ times the sum of the normalized restricted ranks there. This sum dominates the joint rank on the test subspace.

Adding the codimension term covers any loss of joint rank under restriction. The kernel of the stacked digit quotient attains that lower bound. The joint rank on the whole digit domain equals half the ordinary normalized rank. The same reasoning applies at a sink in the same units.

Activate the red source, then a whole source $y$, then the others. The first step has already supplied exactly the red block. Thus

$$
 m_y=\frac{1-1/(2c)}{N},\qquad
 m_e=\begin{cases}(c-1)/(NH_0)&\text{red},\\c/(NH_0)&\text{blue}.\end{cases}
$$

All red ratios are cheaper. Their total weight is one. The resulting cut has $\sum_A m_e=(1-1/c)/N$, so (2) is exact with $K_y(A)=1/(2c)$. The pooled sum is $2m_y$ and $\sum_e|m_e-f_em_y|=1/(cN)$ for this source. All other sources have proportional marginals, since the first is distributed exactly and the rest cost zero.

### What energy can be lost in the weaker model

The near energy comparison in Paper 7 never discards these cheap edges. An erasure failure alone would break the far estimate, with no implication that the near gap vanishes. To quantify an actual loss of energy **under restriction**, place a changing score only in the blue summand. Keep all other scores fixed. This is a separate pair of laws on the same diagram.

Use $b$ omissions among $T=Nb$ positions of length $1/n$ each. Initially omit a uniform $b$-subset among the first $F$ positions. Finally omit a uniform one of $N$ disjoint blocks of size $b$. The mean visibility scores have squared norm difference $G=(b/n)(b/F-1/N)$, as proved below. Use these laws independently of the coloring.

For rational $\sigma=b/n,\ \gamma=(Nb-F)/n$ with $b\le F<Nb$, the common-domain difference before restriction and the one after restricting to the red cut are

$$
 G_{\rm before}=\frac{1}{2c}\frac{\gamma}{N(N-\gamma/\sigma)},\qquad
 G_{\rm after}=0 .
$$

Indeed the blue share is $k/H_0=1/(2c)$ and every selected output kills it. The comparison is on the detected quotient, or with identical scores on the kernel in both pullbacks. With $c=1$ a fixed positive difference disappears. With $c=2m$ at most $\varepsilon_m G$ disappears in this construction. No such disappearance is claimed for Paper 7.

### Scaling checks

The table uses $N=3,\ n=4,\ b=2,\ F=5$, hence $\sigma=1/2,\ \gamma=1/4,\ G=1/30$. The weak loss is $1/2$ and its lost energy is $1/60$ in every row. The last three columns use the repaired diagram. All comparisons use rational numbers.

| $m$ | $k$ | Fixed upper bound $\varepsilon_m$ | Weak loss divided by bound | $c$ | Worst repaired loss | Repaired marginal error | Lost energy |
|---|---|---|---|---|---|---|---|
| 1 | 2 | $1/4$ | 2 | 2 | $1/4$ | $1/6$ | $1/120$ |
| 2 | 5 | $1/8$ | 4 | 4 | $1/8$ | $1/12$ | $1/240$ |
| 3 | 10 | $1/12$ | 6 | 6 | $1/12$ | $1/18$ | $1/360$ |
| 4 | 17 | $1/16$ | 8 | 8 | $1/16$ | $1/24$ | $1/480$ |
| 6 | 37 | $1/24$ | 12 | 12 | $1/24$ | $1/36$ | $1/720$ |
| 8 | 65 | $1/32$ | 16 | 16 | $1/32$ | $1/48$ | $1/960$ |

The exact largest fixed expectations for $m=1,2,3$ are $5/36,\ 2813/31752,\ 7491455/119352376$. The receipt records every maximum and its maximizing split. The denominator $\varepsilon_m$ is an explicit tolerance for these examples, distinct from the arithmetic parameter $n/(dH)$.

## Where the square enters Paper 7

Three quantities play different roles.

| Quantity | Definition and role |
|---|---|
| $W_y$ | The translation coordinate $(e^{-t_y}-1)/d$ in $[-1,1]$ at 2122–2127 and 2216–2219. |
| $w$ | The column $(P_0(W_y),\ldots,P_{\nu-1}(W_y),W_y^\nu,\ldots,W_y^k)^{\mathsf t}$ at 4553–4558. It determines shifts of observations. |
| $\mathsf E$ | The integrated gain from optimizing the threshold test at 3499–3511. Its value is the squared norm of the mean score at 3542–3549 and 3573–3580. |

The mathematical requirement on the response polynomials is bounded coefficients and a uniformly bounded inverse of $([W^j]P_i)_{0\le i,j<\nu}$ in every component (2225–2231). Adjoining the remaining monomials gives the invertible matrix $C_P$ at 4815–4821. For example $k=\nu=1$, $P_0=1$ gives the column $(1,W_y)$. No square of the translation variable is required.

If a row of the monomial basis is changed from $W^2$ to a repeat of $W$, the inverse step can fail. A permutation of independent rows can preserve it. Evenness and real convexity do not decide invertibility. The fixed-support argument at 2346–2362 uses a largest Taylor coefficient as pivot and leaves other rows unchanged.

For the energy itself, if $\lambda_G$ is the score measure of the mean, then $Z(t)=\int (x-t)_+\,d\lambda_G(x)$. For $|x|\le h$,

$$
2\int_{-h}^h\big((x-t)_+-\mathbf 1_{t<0}(x-t)\big)\,dt=x^2.
$$

For $x\ge0$ the integral is twice the triangle of base and height $x$. For $x<0$ it is twice the triangle of base and height $-x$. This is the scalar identity used at 3575–3580. In common coordinates of lengths $l_j$ the energy is $\sum l_j a_j^2$ for mean scores $a_j$ (3520–3529).

For a common encoding the normalized digit scores are independent centered normals with variance $1/n$ (3953–3964). Averaging readings gives coefficients $p_j$ equal to visibility probabilities. Squaring the norm kills the cross terms and gives $\sum p_j^2/n$. Without common coordinates the paper needs a further comparison.

### How the near bounds follow

Each observation hides a free word $m$ of $b_0$ digits. Prescribing it recovers $v$ and the shifted words from the observed data. There are $q^{b_0+s_0}$ strings per cell including inactive digits, and $T-b_0$ active digits are revealed, where $T=rM+2ub_0$ (4540–4551, 4618–4628). Five is the fiber size in the finite example only.

For common prefix partitions, 4257–4273 gives the upper bound $\mathsf E\le\sum p_j^2/n+o_*(1)$. To see why it applies across encodings, write each observed block score as the difference of consecutive prefix scores. Adding the sum of the prefixes makes every coefficient nonnegative (4317–4338). Subtracting the two graded traces costs at most $O(h|\ker A|)$ on pullback (4340–4366).

Superadditivity then bounds the pairing with the mean by the norm of the average clipped score in one encoding times the norm of the mean, up to $o(1)$ (4368–4386). Removing clipping in $L^2$ gives the upper estimate (4387–4391). This does not assume that every initial reading admits a simultaneous encoding.

**Initial readings.** The high words and spares are known. The $r$ sink tests use $\mathrm{hi}(R(h_z)v)$, with bounded ambiguity since $|c_pm/\Pi'|_j=o(1)$ on near edges (4644–4695). The pairing with each test recovers its number of digits divided by $n$ up to $o_*(1)$. The full active test pairs to $(T-b_0)/n+o_*(1)$.

Interleaving the $v$ digits preserves all prefix partitions because the coordinate change is the identity modulo $\lambda$ (4697–4710). The disjoint tests leave

$$
 F_0=rb'+ub_0-\sum_i e_i,\qquad
 \limsup F_0/b_0=N-\gamma/\sigma,\qquad b_0\le F_0
$$

by 4712–4720 and $b'=b_0+\kappa n+O(1)$. Here $b_0/n\to\sigma$ and $\gamma=\liminf(\sum_i e_i/n-r\kappa)>0$. In particular the denominator in the gap is positive.

Give each of the $r+1$ tests weight $\omega=b_0/F_0$, the full test weight $1-\omega$, and divide by $A_0=1+r\omega$. The resulting visibility weights before normalization are one on tested digits and $1-\omega$ elsewhere. Its energy is bounded above by $D_0/A_0^2+o_*(1)$ with

$$
D_0=\frac{T-F_0+(1-\omega)^2 F_0}{n}
=\frac{T-2b_0+b_0^2/F_0}{n}.
$$

The mean pairing with the initial law is at least $D_0/A_0-o_*(1)$ by summing the preceding pairings. It is at most $\sqrt{\mathsf E_0}\sqrt{D_0/A_0^2+o_*(1)}$ by 3551–3556. Since $D_0$ stays positive and $A_0$ bounded, this yields $\mathsf E_0\ge D_0-o_*(1)$ (4721–4745).

**Final readings.** The final split words and reference words differ by bounded carries (4749–4764). At each all-color sink, a common permutation of spares and a relabeling implement the shear to within polynomially many discrepancies, costing $O(\log n)$ conditional entropy (4779–4813). This is negligible after score normalization.

The inverse of $C_P$ recovers $U(W_y)=(1,W_y,\ldots,W_y^k)^{\mathsf t}$. The affine substitution at 4822–4841 gives $U(p-a_z)$ to negligible rounding error. A second invertible substitution over the residue ring gives $U(\chi(g_y)^{-1})$ (4843–4853). Thus the hidden direction is the full column of 1986–1989.

The fixed lattice index costs $a_0=O(1)$ digits. The source color condition lets the column at an edge replace basis vector $i$ by a change congruent to the identity in the lattice basis. The coset, interleaved coordinates and final block numbering the fibers give common prefixes (4863–4910). Side $i$ misses only its own $b=b_0-a_0$ layer positions.

The prefix upper bound now gives 4936–4946,

$$
 \mathsf E_1\le\frac{T-Nb+Nb(1-1/N)^2}{n}+o_*(1)
 =\frac{T-2b_0+b_0/N}{n}+o_*(1).
$$

Subtracting cancels the constant and linear terms. Lines 4947–4953 give

$$
 \mathsf E_0-\mathsf E_1
 \ge\frac{b_0}{n}\left(\frac{b_0}{F_0}-\frac1N\right)-o_*(1)
 \ge\underbrace{\frac{\gamma}{N(N-\gamma/\sigma)}}_{G}-o_*(1).
$$

The second inequality uses the limsup bound, allowing a vanishing error. This is a lower bound, with no asserted equality for the actual readings. The convention at 4113–4117 takes the large-$n$ limsup first and then lets $h$ grow. One sufficiently large fixed height works for the contradiction.

## Sharp tests for changing a weight

### A scalar function of visibility

In the ordinary coordinate model take $b\le F<Nb\le T$, $b,n>0$, with $b,F,N,T$ integers. For the initial law, omission probabilities $\pi_j\in[0,1]$ sum to $b$ and vanish outside $F$ slots. For the final law they equal $1/N$ on $Nb$ slots and zero elsewhere. Write

$$
 E_W(\pi)=\frac1n\sum_{j=1}^T W(1-\pi_j),\qquad
 \phi(u)=W(1-u),\qquad
 S(u)=\frac{\phi(u)-\phi(0)}u\quad(u>0).
$$

Here $W$ is a scalar function on $[0,1]$, independent of the paper's translation coordinate. Put $x=b/F$, $y=1/N$. For flat initial omissions $x$ on the $F$ slots, the difference for **any** $W$ is

$$
 G_W=\frac bn\big(S(x)-S(y)\big).
\tag{5}
$$

Indeed both laws have the same constant contribution $T\phi(0)/n$. The two remaining contributions are $F(\phi(x)-\phi(0))/n$ and $Nb(\phi(y)-\phi(0))/n$. Strict positivity is equivalent to $y(\phi(x)-\phi(0))>x(\phi(y)-\phi(0))$.

For arbitrary feasible initial probabilities and finite convex $W$, Jensen gives the sharp lower bound (5). Uniform choice of a $b$-subset among the $F$ slots attains it. Equality in Jensen requires affinity on the interval spanned by the $F$ probabilities, allowing a singleton. For general nonconvex $W$, (5) tests the flat pair only.

**Necessary and sufficient condition for a positive guaranteed gap under convexity.** The function $W$ must be nonaffine on $[1-x,1]$. Indeed $0<y<x$ and convexity puts $\phi(y)$ below or on the chord from zero to $x$. Equality at an interior point forces affinity throughout the interval, by the monotonicity of successive secant slopes.

Strict convexity is sufficient. A single corner inside the interval also suffices. For a guarantee at every scale with unbounded $N$, the condition is absence of any nontrivial affine interval ending at one. Necessity follows by taking $b=1$ and $F=N-1$ large enough to fit in such an interval.

For $W(z)=z^2$, $S(u)=-2+u$. The full identity on the $F$ available slots is

$$
 E_W(\pi)-E_W(\pi_{\rm final})
 =\frac bn(x-y)+\frac1n\sum_{j\text{ available}}(\pi_j-x)^2 .
\tag{6}
$$

It follows by expanding the squares and using $\sum (\pi_j-x)=0$ on those slots. With $\sigma=b/n,\ \gamma=(Nb-F)/n$, the first term is $G$. For $W(z)=z$ both energies equal $(T-b)/n$. To guarantee the **same numerical lower bound** as the square for a fixed pair, the sharp convex test is $S(x)-S(y)\ge x-y$. Multiplying the square by a small positive scalar preserves strictness but changes the size.

For $W(z)=a z^2+b' z+c$ the flat gap is $aG$. Among functions giving equality with the quadratic flat gap for every real $0<y<x\le1$, precisely the square plus an affine function works. Subtract the square in (5). The resulting secant slope from zero must be constant.

For any continuous $W$, one can also characterize the minimum over arbitrary initial laws. Set $C_1(u)=\phi(u)$ for $u\in[0,1]$, with infinite cost outside. For $j\ge2$ take

$$
 C_j(u)=\min_{0\le v\le1}\big(\phi(v)+C_{j-1}(u-v)\big).
$$

The sharp test is $C_F(b)>(F-Nb)\phi(0)+Nb\phi(1/N)$. Indeed the recursion separates one probability at a time, with minima attained on compact sets. Every vector in $[0,1]^F$ of sum $b$ is realizable. If two entries are fractional, move mass between them in both directions until one becomes integral in each case.

The original vector is a mixture of these endpoints. Iterating decomposes it into incidence vectors of $b$-subsets since a lone fractional entry is impossible. Thus the test covers all such laws. Convexity simplifies it to (5).

### Integer correction for exactly $N$ equally likely readings

Fractional uniformity need not be attainable with $N$ equally weighted draws. Write $Nb=jF+r'$ with $0\le r'<F$, and $v_i=\phi(i/N)$. The minimum difference for convex $W$ is

$$
 \frac{(F-r')v_j+r'v_{j+1}+(Nb-F)v_0-Nb\,v_1}{n},
\tag{7}
$$

omitting the $v_{j+1}$ term if $r'=0$. A transfer from a larger count to a smaller one whenever they differ by at least two cannot increase the sum of a convex function. Repeating reduces the squared counts until they differ by at most one.

The balanced counts are feasible. Cycle through the $F$ slots for $Nb$ visits and give each successive run of $b$ visits to one reading. No reading repeats a slot. This proves attainment. The criterion for a positive minimum is strict excess above the first chord extended to $i=\lceil Nb/F\rceil$, namely $v_i>v_0+i(v_1-v_0)$. Convex increments make each excess nonnegative and nondecreasing for $i\ge1$.

For squares the correction above (5) is $r'(F-r')/(nFN^2)$ by (6). The checkers also test every discrete convex profile through the hinge basis. On a finite grid a convex sequence equals its initial affine part plus $\sum_{t=1}^{N-1}(v_{t+1}-2v_t+v_{t-1})(i-t)_+$, by summing its first differences.

| Visibility function | Flat gap at $(n,b,N,F)=(4,2,3,5)$ | Minimum with three equal readings |
|---|---|---|
| $z^2$ | $1/30$ | $1/18$ |
| $z$ | $0$ | $0$ |
| $z^3$ | $17/225$ | $1/9$ |
| $(3/4-z)_+$ | $1/16$ | $1/16$ |
| $(1/2-z)_+$ | $0$ | $1/24$ |

### Applying a function to the score itself

For a bounded mean score with measure $\lambda_G$, changing the readout to $\int W\,d\lambda_G$ is yet another operation. Take a convex function finite on a neighborhood of $[-h,h]$. Its increasing derivative defines a nonnegative curvature measure $\nu$. On this interval write $W(x)=a+bx+\int(x-t)_+\,d\nu(t)$, absorbing any endpoint slope into $b$.

This formula follows by integrating the right derivative from $-h$. On equal-length domains the exact test for positive difference is

$$
 b\big(d_0(V)-d_1(V)\big)+\int (Z_0(t)-Z_1(t))\,d\nu(t)>0 .
$$

The square has curvature $2\,dt$. Affine readouts see only mass and first moment, hence give $o(1)$ differences for these readings. A lower bound on the integral for the square alone does not provide a signed comparison at each strike. Equations (5)–(7) describe the coordinate problem. The paper's flag proof uses its particular pairing and norm.

## The five-element example is a rank test

Use the signed labels $(p,t)=(11,1),(31,-1),(19,2),(29,-2)$ with $p\equiv t^2\bmod5$. The energy example uses the first three. For $v=tm$, observe $(x-m,y-W(t)m)$ on $\mathbb F_5^3$. Each output determines $(v,x,y)$ uniquely once $m$ is supplied. There are 25 outputs of size five for every $W$.

Let $u_i=(t_i,1,W(t_i))$. The zero fiber is the line spanned by $u_i$. Its annihilator $P_i$ in the dual has dimension two. Give $P_i$ indicator score one and its quotient score zero. Then $d(U)$ is the average of $\dim(U\cap P_i)$, with ordinary dimension as length. This is a finite flag model of the strike integral at 3506–3509.

### An exact theorem for any label function

Let $M\ge3$ be the number of distinct sample arguments in a field. Take uniform weights. Let $K$ be the maximum number of samples $(t_i,W(t_i))$ on one affine line. Over a finite field all the following maxima are finite searches. The same proof works for arbitrary fields since only finitely many intersection dimensions occur.

For $j=0,1,2,3$, put $d_j=\max_{\dim U=j}d(U)$. Then

$$
 (d_0,d_1,d_2,d_3)=(0,K/M,1+1/M,2).
$$

Indeed, a dual line belongs to $P_i$ exactly if its coefficient vector $(a,b,c)$ satisfies $at_i+b+cW(t_i)=0$. This tests collinearity, and a vertical line meets at most one sample. Each plane meets every distinct $P_i$ in a line and can coincide with at most one, since the $t_i$ are distinct. The other two dimensions are immediate.

To compute energy, take the least concave majorant of $(j,d_j)$ and its three unit slopes. For each $t$, maximizing $d_j-jt$ gives the same value on this polygon, because any chord interpolates two objective values. For slopes $s_j$ the maximum is $\sum_j(s_j-t)_+$. The energy is therefore their sum of squares.

Write $a=K/M$. For $a\le2/3$ both interior points lie below or on the chord of slope $2/3$. For $a>2/3$ the polygon has slopes $a,1-a/2,1-a/2$. The second point lies below the latter chord since $1/M\le a/2$ by $K\ge2$. Thus

$$
 \mathsf E(W)=\frac43+\frac32\left(\frac KM-\frac23\right)_+^2.
\tag{8}
$$

The gap from the zero label is positive exactly when $K<M$, equivalently when $W$ is nonaffine on the sample. It is the full $1/6$ exactly when $K/M\le2/3$. For three samples this is precisely nonvanishing of the determinant with rows $(t_i,1,W(t_i))$.

For $W(t)=t^2$ the determinant is a signed Vandermonde product, equal to $1$ modulo five in the stated order. For $W(t)=t$ the first and last columns coincide. Over the reals $t+5t^2$ is strictly convex, yet its reduction here is $t$. Real convexity cannot characterize this effect.

| $W$ on three labels | $d_1$ | $d_2$ | Mean slopes | Energy | Drop from zero |
|---|---|---|---|---|---|
| $0$ | $1$ | $4/3$ | $1,1/2,1/2$ | $3/2$ | $0$ |
| $t^2$ | $2/3$ | $4/3$ | $2/3,2/3,2/3$ | $4/3$ | $1/6$ |
| $t$ | $1$ | $4/3$ | $1,1/2,1/2$ | $3/2$ | $0$ |

If instead one keeps the quadratic **labels** and replaces the scalar readout of the mean slopes by a convex function $L$, the difference is $L(1)+2L(1/2)-3L(2/3)$. It is positive exactly when $L$ is nonaffine on $[1/2,1]$. This is (5) at $n=b=1,F=2,N=T=3$, an algebraic specialization outside the paper's asymptotic parameter choices.

The four signed integer labels give $\sum t(p\bmod5)=0$ and $\sum t^2=10$. Both are zero modulo five. The ordinary integer comparison uses the fourth label for symmetry. It does not compute the three-reading energy.

### Higher dimensional version

For any finite probability law on nonzero hidden vectors in a $d$-dimensional space, write $p(S)$ for their probability of belonging to a subspace $S$. The corresponding indicator planes in the dual are hyperplanes. For each test $U$,

$$
 d(U)=\dim U-1+p(U^\perp).
$$

The energy is at least $(d-1)^2/d$. Equality holds if and only if $p(S)\le\dim S/d$ for every $S$. Indeed the sum of polygon slopes is $d-1$. Cauchy-Schwarz is an equality exactly for the straight chord, meaning every $d(U)$ is at most $\dim U\,(d-1)/d$. Substitution gives the criterion.

For $d$ equally weighted hidden directions this is equivalent to their independence. A dependent subfamily overloads its span and an independent family cannot overload any subspace. The full lattice and prefix construction in Paper 7 is the relevant comparison with this finite test. Equation (8) is not a replacement for that arithmetic construction.

## Verification boundaries and reproducibility

The files [verify_paper7_seam.py](verify_paper7_seam.py) and [independent_check.py](independent_check.py) share no local imports. The first produces [receipt.json](receipt.json) on standard output. The second derives a complete comparison object before reading the certificate and requires byte equality.

| Check | First implementation | Independent implementation |
|---|---|---|
| Small diagram | Rational row reduction for all 36 coloring pairs and 256 cuts | Masks and two-column minors |
| Fixed means | Pairwise differences with probabilities from sampling positions | Threshold counts over colorings of a fixed list |
| Adaptive and repaired maxima | All red and blue counts, weighted median and marginal costs | Boundary counts, rank increments and direct sorting |
| Visibility | Secants, quadratic residuals and the hinge basis on 310 histograms | Integer dynamic programming over all feasible column counts for the five table inputs |
| Finite flags | All 31 dual lines, 31 planes and both endpoints, exact integration of the envelope | Affine agreements in the primal plane and pooling adjacent slopes |
| Median identity | Split by weight on 256 vectors with weights $1,2,3,4$ | Expand to ten equal units, with 188 fractional splits |

The three-sample enumeration has 25 affine assignments of energy $3/2$ and 100 others of energy $4/3$. For four samples the counts at $3/2,43/32,4/3$ are $25,400,200$. The first program rejects six false claims or damaged inputs. The second rejects four altered certificates. Neither program uses floating point to evaluate the mathematics.

[Paper7Seam.lean](Paper7Seam.lean) proves mesh removal, substitution of arbitrary selectors, equivalence with pointwise bounds, the two-list bound, the sum-of-squares identity, a secant test, affine cancellation, the quadratic formula and positivity of the surplus. [Fresh replay](lean_replay.txt) records nine declarations and the standard axioms used. The imports are from a prebuilt local Mathlib installation.

The formalization treats the rank inequalities as hypotheses. The finite checks test the stated rational families. The passage from arithmetic contacts to those inequalities, and from clipped flags to the near comparison, is a mathematical reading of the cited arguments.
