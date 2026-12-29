# What can a summary tell us?

## A clock seen through a slot

Imagine watching a clock through a slot. You can see how far each hand moves, but you cannot see the numbers on the dial. In one of the recorded puzzles, **four settings give exactly the same movements**. The hidden number could be 1, 2, 3 or 4. Watching those same movements again cannot help.

If you have to name a number, say 2½. You can be wrong by 1½. Any answer closer to 1 is farther from 4, and conversely. That proves both the limit and the best way to live with it. Now open the slot just enough to read one starting time. Its four possible readings are 9, 10, 11 and 12. Subtract 8. The error is gone.

The important question is **what do we need to know?** If we only want to predict the movements, hiding the starting time is fine. If we want the hidden setting, we must measure something that changes with it. And if the new reading is noisy, using it blindly can make the answer worse. In the small example below, one reading hurts and two help.

The required sample size for the compression experiment is open.

## Result and evidence

A *fiber* is the set of inputs that produce one observed value. For each proposed limit, fix the admissible inputs, the observation, the desired answer, the loss and the allowed extra measurements. Then try to break the limit by changing one of those five things. The four tests below apply that question to the examples and their proofs.

| Question | Sharp answer | Where the argument stops |
|---|---|---|
| Why can a perfect decoder still fail? | It must give one answer on each fiber. The best scalar worst error is half the largest within-fiber range. | A pair proves a lower bound. Endpoints and a center prove equality. |
| Why does the loss matter? | Under squared loss the best answer is the conditional mean. Under a one-sided lower-bound constraint the ideal worst shortfall is the full range. | A distribution, a metric and an admissible decision set must be specified. |
| Why keep another coordinate? | It must distinguish every same-summary pair that needs different answers. For linear measurements the minimum is a restricted rank. | A coordinate, a sign bit and a noisy sample have different costs. |
| Why can a repair lose? | Exact information can be ignored. A fitted rule pays for its errors in the evaluation metric. | Raw cross-moment variance alone cannot decide the comparison. |
| Why would we deliberately forget? | Quotienting out a symmetry is lossless for a target invariant under it. Prefix causality actually requires invariance to the suffix. | Changing the output rule is a separate operation from recovering the old rule. |

**Law 4.** The general results are **N0**, meaning they come from established mathematics. The local **N1** comparisons and counterexamples are specific to the examples and evidence below. No result is classified **N2**. The [Lean module](../../lean/Math0/FiberUnidentifiability.lean) proves the central assertions.

The [rational verifier](verify_fiber_unidentifiability.py) checks finite cases and constructs witnesses.

### Sources for the examples

The examples below give their defining inputs, formulas and witness pairs. The clock study gives the underlying clock observations. [Clock study](../eim1-pisano-clocks-and-waiting-duality/README.md)

## T1 · What does the summary leave out?

### 1. One observation, one decision

Let $X$ be any set, $S:X\to Y$, $F:X\to\mathbb R$. Put $X_y=S^{-1}(y)$ for $y\in S(X)$ and $D_y=\sup_{x,x'\in X_y}|F(x)-F(x')|$. A decoder is any total map $g:Y\to\mathbb R$ here. If $Sx=Sx'=y$, the triangle inequality gives

$$
 |F(x)-F(x')|\le |F(x)-g(y)|+|F(x')-g(y)|
 \le 2\max_{u\in\{x,x'\}}|g(Su)-F(u)|.
$$

Taking the infimum gives the requested bound. Choosing their midpoint makes it an equality on the pair. On a bounded nonempty scalar fiber take the midpoint of $\inf F(X_y)$ and $\sup F(X_y)$. Its worst error is exactly $D_y/2$, even for open endpoints. Use these centers independently on the image and zero elsewhere. An unbounded fiber or unbounded sequence of diameters gives infinite worst error.

Thus, for nonempty $X$,

$$
 \inf_g\sup_x|g(Sx)-F(x)|=\tfrac12\sup_y D_y=\tfrac12\omega(0),
 \quad \omega(t)=\sup_{d(Sx,Sx')\le t}|F(x)-F(x')|
$$

for any metric $d$ on $Y$. For a discrete observation one may always take the discrete metric. A pseudometric that equates distinct observations changes the equivalence relation. The midpoint proof uses neither continuity nor a prior. Requiring an integer output already changes the clock answer to worst error 2.

**Why is this sharp only for some outputs?** For a normed target and allowed decisions $A$, replace half-diameter by the Chebyshev radius $\inf_{a\in A}\sup_{v\in F(X_y)}\|v-a\|$. The global value is the supremum of local infima by choosing simultaneous $\epsilon$-minimizers when finite. Centers need not exist for arbitrary $A$.

In a Euclidean plane the three vertices of a unit equilateral triangle have radius $1/\sqrt3>1/2$ by averaging their squared distances about the centroid. For a fixed positive definite metric use $\|z\|_H^2=z^\top H z$. A singular $H$ identifies any two answers differing in its nullspace.

**Unequal costs.** For positive finite weights and scalar values $v_i$ on a finite fiber,

$$
 \min_a\max_i w_i|v_i-a|
 =\max_{i,j}\frac{|v_i-v_j|}{1/w_i+1/w_j}.
$$

At cost $r$ the permissible intervals are $[v_i-r/w_i,v_i+r/w_i]$. Pairwise intersection is necessary and sufficient since the greatest left endpoint must be at most the least right endpoint. Zero weights can be dropped. For losses $d_i(a-v_i)^2$, take $w_i=\sqrt{d_i}$ and square the result. These weights price worst errors. Probabilities enter a different calculation.

### 2. Why does squared prediction error have a different floor?

On a finite fiber of mass $m=\sum_i p_i>0$, $p_i\ge0$, put $\mu=\sum_i p_iv_i/m$. Expanding around $\mu$ kills the cross term because $\sum_i p_i(v_i-\mu)=0$. The exact bill is

$$
 \sum_i p_i(v_i-a)^2
 =\underbrace{\frac1{2m}\sum_{i,j}p_i p_j(v_i-v_j)^2}_{\sum_i p_i(v_i-\mu)^2}
 +m(a-\mu)^2.
$$

Summing fibers proves $\inf_g\mathbb E[(F-g(S))^2]=\mathbb E[\operatorname{Var}(F\mid S)]$. The same identity for $F\in L^2$ follows by orthogonality to every square-integrable $\sigma(S)$-measurable predictor, taking a measurable real version $\mu_S=g_*(S)$. The $L^2$ **norm** floor is its square root. Uniform $z=1,2,3,4$ gives mean $5/2$ and squared floor $5/4$.

Zero probability events can violate pointwise recovery even at zero average loss.

**Nested observations.** For $T=(S,W)$, subtract the two projection identities. The decrease in optimal mean squared error is $\mathbb E[(\mu_T-\mu_S)^2]$. With a noisy reading $Z$ of $W$ and any rule $h(S,Z)$, the residual is

$$
 \mathbb E\operatorname{Var}(F\mid S,Z)
 +\mathbb E[(h(S,Z)-\mu_{S,Z})^2].
$$

The first term may stay positive. If the reading is generated conditionally from $(S,W)$ alone, this term equals the exact-$T$ floor plus $\mathbb E\operatorname{Var}(\mu_T\mid S,Z)$. This separates information lost to noise from the price of the chosen decoder. Enlarging the available observation can never hurt an optimal decoder with the old actions still available.

**Noisy two-point check.** For observation laws $P,Q$ and absolute loss, integrate the same triangle inequality against the common submeasure with density $\min(dP/d\nu,dQ/d\nu)$, $\nu=P+Q$. The worst expected loss is at least $\frac12|F(x)-F(x')|(1-\mathrm{TV}(P,Q))$. Identical laws give the deterministic obstruction. Distinct laws need not be disjoint.

An exact noisy decoder on a finite alphabet requires disjoint supports for every conflicting pair.

### 3. Signed-pole calibration has two different missing coordinates

**Pole sign.** For two independent, centered sign pairs with lag correlations $\mu,\nu$, replay at signed pole $r$. Call the signal $U=rw_0+w_1$ to reserve $S$ for the observation, and write $E=re_0+e_1$ for error. The joint mass is $(1+\mu w_0w_1)(1+\nu e_0e_1)/16$. Then

$$
 A=\mathbb E U^2=1+r^2+2r\mu,\quad B=\mathbb E E^2=1+r^2+2r\nu,\quad C=-\mathbb E[UE]=0.
$$

For $(\mu,\nu)=(1/2,0)$, $r=\pm1/2$ produces $A=7/4,3/4$ with $B=5/4$. Given only $|r|$ and those fixed correlations, the optimal **dampings** are $5/7,5/3$. Their midpoint is $25/21$ and the absolute-error floor is $10/21$. One sign bit is necessary and sufficient on this pair. For $\mu=\nu$ here both dampings are 1. No bit is needed.

If the signed energies have already been retained, the sign may be redundant.

**Codec correlation.** Let $E$ now be decoded minus source. For a fixed positive semidefinite scoring metric use its inner product in all three moments. A replay codec need not produce independent errors. With gain $g=1/(1+a)\in[0,1]$, including the limiting zero gain, and $D=A+B-2C$,

$$
 R=\mathbb E\|g(U+E)-U\|^2
 =\frac{Aa^2+2Ca+B}{(1+a)^2}
 = A-2(A-C)g+Dg^2 .
$$

Here $C=-\mathbb E\langle U,E\rangle$, $C^2\le AB$, $D=\mathbb E\|U+E\|^2$. For $D>0$ the unconstrained gain is $g_C=(A-C)/D$. Clip it to $g_*\in[0,1]$. For $C<\min(A,B)$,

$$
 a_*=\frac{B-C}{A-C},\quad R_*=\frac{AB-C^2}{D},\quad
 R(g)-R_*=D(g-g_C)^2 .
$$

For $B\le C$ use gain 1, for $A\le C$ use gain 0. At $D=0$ the signal plus error vanishes in the metric and every gain ties. For a constrained optimum the exact regret is $D(g-g_*)^2+2(Dg_*-(A-C))(g-g_*)$. Discarding the linear term at a boundary can underprice a bad fit.

**What is structural?** Fix $(A,B)=(6,3)$ and take $C=0,5/2$. Both Gram matrices are positive definite and hence realizable by random variables. The optimal gains are $2/3,7/8$. The scalar absolute radius is $5/48$. The **regret** weights are $\sqrt D=3,2$. Equalizing $3(g-2/3)=2(7/8-g)$ gives $g=3/4$ and minimax excess $1/16$.

This is a lower bound for every rule using just $(A,B)$ and a matching rule on this pair. Appending exact $C$ gives zero excess. One real moment suffices on the whole scalar family with fixed tie convention. One bit suffices on this pair. For $A\ne B$ the interior gain varies strictly with $C$, so finitely many bits cannot recover it over an interval. If $A=B$ the interior gain is always $1/2$.

Variation in a hidden coordinate alone proves nothing.

### 4. Why does estimating the missing moment sometimes lose?

Freeze the evaluation quadratic and a comparator $b$. Average over calibration draws only. For a fitted, possibly clipped gain $\widehat g$,

$$
 \mathbb E R(\widehat g)=R(\mathbb E\widehat g)+D\operatorname{Var}(\widehat g).
$$

Thus **strict improvement** is equivalent to $D\operatorname{Var}(\widehat g)<R(b)-R(\mathbb E\widehat g)$. In the interior this says variance plus squared gain bias is less than $(b-g_C)^2$. Equality is a tie. In the dense case $R(g)=g^\top H g-2p^\top g+A$, $H\succeq0$, the charge is $\operatorname{tr}(H\operatorname{Cov}\widehat g)$ and the same comparison holds.

At a box optimum add $2(Hg_*-p)^\top(g-g_*)$ to the squared displacement. A calibration eigenbasis need not diagonalize held-out curvature. If the score itself changes with the sample, condition on it before using the identity.

**Exact cross-moment threshold.** Suppose only $C$ is estimated, $A\ne B$, $A+B>0$, both curvatures positive and no clipping. Against the two-term gain $b=A/(A+B)$,

$$
 \widehat g-g_C=\frac{(A-B)(\widehat C-C)}{\widehat D D},\qquad
 \boxed{\quad \mathbb E R(\widehat g)<R(b)
 \iff \mathbb E\!\left[\frac{(\widehat C-C)^2}{(A+B-2\widehat C)^2}\right]
       <\frac{C^2}{(A+B)^2}.\quad}
$$

Subtract the optimum from both risks and cancel $(A-B)^2/D$. This is an exact threshold in a **weighted second moment**. A bare comparison of $\operatorname{Var}(\widehat C)$ with a gain gap even mixes different units. The two-term comparator's regret is a particular decision's cost. It need not equal the optimal coarse-summary floor.

#### Local N1 candidate · Same variance, opposite answers

Take $(A,B,C)=(4,1,1/4)$. Then $D=9/2$, $g_C=5/6$, $b=4/5$ and $R(b)-R_*=1/200$. All the following fitted moments are feasible and interior. Each row divides the expected fitted excess by $1/200$.

| Law of $\widehat C$ | Probabilities in order | Mean | Variance | Excess ratio | Decision |
|---|---|---|---|---|---|
| $0,1/2$ | $1/2,1/2$ | $1/4$ | $1/16$ | $41/32$ | Lose |
| $-3/4,5/16$ | $1/17,16/17$ | $1/4$ | $1/16$ | $5248/8281$ | Win |
| First row with probability $32/41$, exact $C$ otherwise | mixture | $1/4$ | $2/41$ | $1$ | Tie |

No universal raw-variance cutoff exists even for unbiased interior estimates. The random denominator changes the cost.

**An exact sample-size crossover with an actual law.** Give $(U,E)=(1,-1/2),(4,0),(0,2),(0,0)$ masses $(16,7,7,2)/32$. These reproduce the stated moments. Keep $A,B$ known and use the mean of $n$ independent draws of $Z=-UE\in\{0,1/2\}$. The first row is $n=1$. At $n=2$ the ratio is $41/64$.

Since $\widehat D\ge4$ and $\mathbb E(\widehat C-C)^2=1/(16n)$, the ratio is at most $25/(16n)<1$ for **all $n\ge2$**. The oracle sums the binomial laws through 32. The inequality proves the rest.

**Does that mean the structural ambiguity vanished at two samples?** No. Add a second possible world with the same $A,B$ and $Z=0$ surely, for example $(U,E)=(4,0),(0,2),(0,0)$ with probabilities $1/4,1/4,1/2$. Give the worlds equal prior mass. A positive draw identifies the first world. The all-zero event occurs in both worlds, with likelihoods $r=2^{-n}$ and 1.

Completing the square on that event yields the exact minimum average excess over the two fully informed optima,

$$
 \frac{5(9/2)r}{2(5+(9/2)r)}(5/6-4/5)^2.
$$

This equals $1/760$ before sampling and remains positive for every finite $n$. Its worst-case absolute gain radius on that observation stays $1/60$. Exact $C$ separates the worlds. A finite $\widehat C$ need not. This is why a better estimator, an informative measurement and a perfect split are three separate claims.

**What the experiments establish.** The archived signed-pole calibration comparison reports scalar and spectral wins in 5/6 anti/mixed cells each against the legacy proxy, but 0/6 and 2/6 against all matched rivals. Seed 101 anti used $38.252\cdot10^{-6}$ excess against a $15.085\cdot10^{-6}$ budget. At seed 202 anti the held-out scalar optimum itself lost to a spectral alternative.

Replacing fitted cross moments with held-out ones is a diagnostic with access to test data. Those observations cannot identify a population variance, sample threshold or downstream accuracy gain.

## T2 · Which extra measurements distinguish inputs?

### 5. What counts as one witness?

Form the set of conflicting pairs $\mathcal E=\{(x,x'):\ Sx=Sx',\ F(x)\ne F(x')\}$. A witness $W$ covers the pairs on which it takes different values. A family works **iff** its union covers $\mathcal E$, since the refined equivalence is the intersection of the old one with all witness equivalences.

- For a finite fixed dictionary the exact minimum is set cover on $\mathcal E$. Give each witness a binary selection variable, minimize their sum and constrain the sum over witnesses separating each pair to be at least one. An uncovered pair makes recovery impossible. Allowing adaptive probes changes the problem.

- With unrestricted fixed-width Boolean messages and $S$ available at both ends, let $m=\sup_y |F(X_y)|$. For finite $m$ the minimum is $\lceil\log_2 m\rceil$ by pigeonhole and indexing the distinct answers separately on each fiber. A singleton needs zero. Unbounded $m$ precludes a finite bound. A free real-valued function could simply report a scalar $F$.

Meaningful minima must specify the allowed operations.
- For a finite group acting on $X$ with $S$ **exactly** the orbit map, zero witnesses suffice precisely for invariant targets. On $Gx$, the number of distinct answers is $|\{F(gx):g\in G\}|$. For an equivariant target this is $[G:\operatorname{Stab}(F(x))]$ by orbit–stabilizer. If $S$ merges several orbits, invariance alone is insufficient.

For affine parity constraints over $\mathbb F_2$ use the linear rank below. For arbitrary Boolean gates the conflict test still works.

### 6. Why does linear rank give a minimum?

Let $S(x)=Lx+s$, $F(x)=Tx+t$ on a full finite-dimensional vector space over a field, or restrict to an affine space and use its direction space. Put $K=\ker L$. For an additional linear observation $W$, a pair can still differ by precisely a vector of $K\cap\ker W$. Thus recovery is equivalent to $K\cap\ker W\subseteq\ker T$, regardless of whether the decoder must be linear.

The least number of scalar rows is

$$
 r=\dim T(K)=\operatorname{rank}\begin{bmatrix}L\\T\end{bmatrix}-\operatorname{rank} L.
$$

**Lower bound.** Rank-nullity on $K$ gives $\operatorname{rank}(W|_K)\ge\operatorname{rank}(T|_K)$. **Attainment.** Take coordinates of $T|_K$ in a basis of its image and extend these $r$ functionals off $K$. Equivalently, select rows of $T$ forming a basis modulo the row space of $L$. Over Euclidean spaces the residual is $T(I-L^\dagger L)$, so the same number is the rank after orthogonal projection.

This proves the claim over $\mathbb Q^n$, $\mathbb R^n$ and binary vector spaces. If feasible inputs form a smaller set $X$, use $(X-X)\cap K$ in the pair test. Full rank need not be necessary on a discrete subset.

### 7. Exactly when is diameter a kernel dual norm?

Take a scalar affine target $c^\top x+t$, affine summary $Lx+s$, and a nonempty domain $X\subset\mathbb R^n$. The universal expression here is a **support function**,

$$
 D=\sup_{Sx=Sx'}|F(x)-F(x')|
   =\sup_{h\in (X-X)\cap K} c^\top h.
$$

Both signs occur by exchanging the inputs. Over the entire space the value is zero or infinite. For the translated norm ball $X=x_0+R B$ the difference body is $2RB$, giving

$$
 D=2R\|c|_K\|_{K^*}
   =2R\min_{\lambda}\|c-L^\top\lambda\|_* .
$$

Every residual agrees with $c$ on $K$, giving the upper bound by duality of norms. Hahn–Banach extends $c|_K$ without increasing its norm, and every extension differs from $c$ by an element of $K^\perp=\operatorname{im}L^\top$. Opposite points in the central slice attain the bound in finite dimensions. A fixed off-center slice can be smaller. For $B$ the unit cube the dual is $\ell_1$ and this is an LP.

For Euclidean $B$ it is a second-order cone problem. The oracle pairs $c=(3,1,-2)$, $L=(1,1,1)$ with $h=(1,0,-1)$ and $\lambda=1$. Both unit values are 5, so diameter 10 and radius 5. At $\sum x_i=3$ the slice is a singleton.

**General polyhedron.** If $X=\{x:Px\le q\}$, maximize $c^\top(x-x')$ subject to two copies of $Px\le q$ and $L(x-x')=0$. Its dual is

$$
 \min_{u,v\ge0,\lambda\ \mathrm{free}} q^\top(u+v),\qquad
 P^\top u+L^\top\lambda=c,\quad P^\top v-L^\top\lambda=-c .
$$

Adding the two certified inequalities proves weak duality. Feasibility and finite value give LP equality. For a prescribed fiber impose $Lx=Lx'=y-s$ separately, with independent multipliers and corresponding objective terms. Replacing both inequalities by $q-Px\in\mathcal K$ and using $u,v\in\mathcal K^*$ gives the conic form.

For a closed convex cone, strict primal feasibility relative to the equality constraints and finite value suffice for equality and dual attainment. A general conic relaxation without a qualification gives only an upper bound. See [Convex optimization, chapter 5](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=279).

**Quotient repair.** The repair LP maximizes $\mu^\top h$ over nonnegative potentials below caps with zero goal values and $h_u-h_v\le w_{uv}$. The dual prices edges with nonnegative flows and caps with nonnegative multipliers satisfying $\operatorname{div}y+z\ge\mu$ off goals.

This feasible polyhedron can itself be used as $X$ above to bound the ambiguity of any linear query on partially observed potentials. The repair objective instead scores candidate potentials. [Quotient repair proof](https://github.com/Foundation-0/quotient-lp-bounds/blob/main/PROOF.md)

There is a second, operational connection. Assume nonnegative costs, goals projecting to goals, each transition projecting to a loop or an edge no more expensive, and finite concrete distances $d^*$ to goal on a finite graph. Summing edge bounds shows $h(\pi x)\le d^*(x)$. On any nonempty quotient cell $q$,

$$
 \max_{\pi x=q}\big[d^*(x)-h(q)\big]
 =\underbrace{\max_q d^*-\min_q d^*}_{\text{information lost}}
 +\underbrace{\min_q d^*-h(q)}_{\text{extra shortfall}} .
$$

Here both extrema range over the cell. An unrestricted sound cellwise lower bound attains the **full diameter** by choosing the minimum. The second term is minimized simultaneously by the greatest feasible potential when it exists, as in the capped shortest-path repair. It may remain positive even on constant cells.

For distances 3 and 7 a quotient edge of cost 2 gives $h^*=2$, worst shortfall $5=4+1$, and a unit dual flow certifies equality. A cap of 1 instead gives $6=4+2$ with a unit cap multiplier. The unconstrained two-sided midpoint would be 5 and is unsound on the first state.

### 8. Where does a quadratic representation change the answer?

For a symmetric form $q(x)=x^\top Hx+\ell^\top x+c$,

$$
 q(m+h)-q(m-h)=4m^\top Hh+2\ell^\top h.
$$

For a vector of quadratic summaries, set each corresponding difference to zero and require $m\pm h\in X$. Maximize the target difference in absolute value on these **feasible secants**. Requiring it to vanish identically is necessary and sufficient. This also handles affine terms, restricted supports and multiple outputs. For a linear summary on all of $\mathbb R^n$, vary $m$ freely with $h\in K$.

A quadratic target factors exactly iff $Hh=0$ and $\ell^\top h=0$ for every $h\in K$. Therefore its exact minimum extra linear rank is the rank of $h\mapsto(Hh,\ell^\top h)$ on $K$, by the preceding theorem. For several targets stack the maps.

A useful extension for arbitrary summaries on $\mathbb R^n$ is $n-\max\{\dim V:V\text{ linear},\ V\cap\{x-x':(x,x')\in\mathcal E\}=\varnothing\}$. A successful linear map has such a kernel. Conversely quotienting by any such $V$ works. This is exact even when finding that subspace is difficult.

**Why stop here?** Lifting to $(x,xx^\top)$ makes quadratic readouts linear, but dropping realizability enlarges the difference set. For $S(u,v)=(u,v+u^2)$, $F(u,v)=v$, the decoder is $y_2-y_1^2$. In lifted coordinates $(u,v,u^2)$, the spurious kernel vector $(0,1,-1)$ would imply ambiguity. Equal $u$ forbids it.

For $S(x)=x^2$, $F(x)=x$, a single sign bit with a convention at zero really is necessary and sufficient. A general LP or semidefinite relaxation for nonlinear summaries needs its own tightness proof.

## T3 · When should a summary discard information?

### 9. The quotient-consistency criterion

Write $\ker_{\sim}(S)=\{(x,x'):Sx=Sx'\}$. For a target with nonempty codomain,

$$
 \boxed{\quad F=g\circ S\ \text{for some }g
 \iff \ker_{\sim}(S)\subseteq\ker_{\sim}(F).\quad}
$$

Forward, apply $g$ to equal observations. Backward, define $g(y)$ on the image to be the common value on $X_y$, then extend arbitrarily away from the image. More precisely, the projection $X\to X/{\ker_{\sim}(S)}\cong S(X)$ coequalizes the two projections of the relation and is universal for maps equalizing them. Factorization through that quotient is **unique**. Extension to all of $Y$ need not be.

This is a set-theoretic statement. A decoder constrained by causality, continuity, computation or a fixed model class must meet those additional requirements.

**Defect when it fails.** For scalar worst loss it is $\sup D_y/2$, for squared prediction loss it is the expected conditional variance. For interior quadratic decision losses $R_i(g)=R_i^*+D_i(g-g_i)^2$ on a finite cell with $D_i>0$, the exact minimax regret is the square of the weighted radius with $w_i=\sqrt{D_i}$.

For expected regret take $\bar g=\sum_i p_iD_i g_i/\sum_i p_iD_i$ and incur $\sum_i p_iD_i(g_i-\bar g)^2$. Both formulas follow by the T1 calculations. For clipped or flat optima minimize the original quadratics on $[0,1]$, retaining the boundary term. Zero regret requires an intersection of the sets of minimizers in each cell, a weaker requirement than recovering an arbitrarily selected minimizer.

### 10. Seven-pillar convergence matrix

Each nonzero radius below concerns the specified scalar target **on the stated pair**, unless a larger class is proved. A sign, metadata flag or one real measurement is minimal for two distinct answers when it separates them. Global counts require a lower bound over the whole class.

| Pillar | What agrees | What can differ | Smallest repair in the stated model | What should stay invariant |
|---|---|---|---|---|
| P1 · Pure math | Ordinary Sturm signs through 4058 | Truth of the proposed all-size lower bound, radius $1/2$ | One bit distinguishes the two certificates. Bind its evidence to the actual boundary and threshold. | The valid finite inertia calculation |
| P2 · Architecture | Squared bracket energy 3 or normalized rows | Signed volume $\pm1$, radius 1. Raw covariance $1/45$ or 0, radius $1/90$ | Determinant bit on frames. One mixed radial moment at known means. | Energy under reflections, prefix output under suffix changes |
| P3 · Quantization | Pole magnitude, clipped moment, transform norm or seven ANF coefficients | Dampings $5/7,5/3$, pooled optima $8/5,2$, a signed entry, or degree class | Respectively one sign, one raw moment, one probe on a fixed pair, one parity bit | Matched-correlation damping and correct norm |
| P4 · Physical networks | Identical terminal response | Interior voltage $1/2$ or $3/4$, radius $1/8$ | One segment resistance on two-segment paths | All terminal current predictions |
| P5 · Foundational examples | Shared beats, relative schedules or Foster sum 9 | $2^f$ orders, four clock settings, or a labeled resistance matrix | $f$ bits, one absolute start, or 45 linear resistance readings for the full open family | Relative motions and the weighted sum |
| P6 · Directed matrices | Identical symmetric part | Oriented edge difference $+1,-1$, radius 1 | One orientation bit on reversed cycles. Reject nonsymmetric inputs to symmetric factorization. | Quadratic forms on real vectors |
| P7 · Verification | Empty axiom list and zero proof holes | Whether the target is a direct premise, radius $1/2$ | One binder flag on the control pair. Retain full statement and provenance in real reviews. | Correct dependency accounting |

### 11. Why these witnesses work, and where each stops

#### Free components and absolute time · Two different counts

At a gate recording maximum $M$ and positive beat $b$, each parent after subtracting a known delay $c$ has two possible times $M-b-c,M-c$. Opposite choices belong to the two sides. Repeated parents impose parity equations when candidate lists coincide, pins on a singleton intersection, and a contradiction on an empty intersection. Ties pin times.

After consistency checks each unpinned connected component can be flipped independently. Hence there are $2^f$ orders and exactly $f$ supplementary bits for the **full order**. A parity cycle with inconsistent sum gives no histories. Fully observed tight-parent policies are a separate count $N=\det L$ with rows summing $e_v-e_u$ over admissible parents, roots omitted.

Multilinearity kills cyclic selections and gives determinant one for every rooted selection in parent order. The two-node example has three policies.

In the bounded Marionettes grid $x,y,z,u,v\in\{1,\dots,4\}$, $w\in\{0,\dots,8\}$, the switch conditions leave $(4,1,z,u,v,5)$ with $u+v\le1+z$. Adding the two contact tests gives $u=1$ then $u+v=1+z$. Counts are $20,10,4$, with affine hull dimensions $3,2,1$. The remaining direction $(0,0,1,0,1,0)$ adds the same amount to both arrivals at the same clock. Slacks and movements stay fixed.

The clock's starting time $8+z$ varies with unit slope. Zero extra observations fail, one absolute scalar succeeds, two arbitrary bits suffice and are necessary. With nonadaptive monotone threshold bits on $z$ alone, three cuts are necessary since $k$ cuts yield at most $k+1$ intervals.

#### Prefix scaling · A prohibited dependency versus a missing measurement

Let $S$ be the fixed prefix and $F_{\rm global}$ a stored prefix coordinate. On the W8 example $p=(3/5,4/5,0)$ with suffix $p$ or $e_1$, put $c=1+2^{-22}$. Nearest-even storage with global step $c\max|x|/127$ yields $4c/5$ or $102c/127$ in coordinate two, radius $c/635$. For Q1.15 the raw dot is $4915/32768$. Suffix peaks $1/4,5/4$ select scales $1/2,2$ and yield $4915/32768,4916/32768$, radius $1/65536$.

Neither example requires clipping.

One step size recovers the original single-store output, and one bit distinguishes each pair. **No prefix-only witness can recover that varying global output.** Any such witness is itself a function of the shared prefix. If the goal is a causal operator, replace the reduction by a row-local or fixed causal scale.

The new $F_{\rm row}$ factors through the prefix with **zero** extra bits whenever the preceding inputs and scale state are causal. This deliberately changes the target.

The archived six-layer initialization test changed **1,536/1,536 W8A8** and **892/1,536 Q1.15** prefix logits under the global rule, then **0** in each row-scale run. Neither top-1 decisions nor a trained-model gain follow from a coordinate count. The present oracle replays the two exact stores.

#### Complex fitting and five-view pooling · Supply the second world

**Complex fitting.** In real coordinates for two complex channels, let $J$ exchange halves with one minus sign. Identity and $C=\operatorname{diag}(1,1,-1,-1)$ are both proper orthogonal, so real fits cost zero. With centered whitened inputs the cost for orthogonal $R$ is $8-2\langle C,R\rangle_F$. Only $C_+=(C-JCJ)/2$ overlaps maps commuting with $J$. Identity attains zero cost for the first world.

Conjugation has $C_+=0$, so every allowed fit costs 8. The common determinant leaves radius 4. One commuting-versus-anticommuting flag suffices here. For general correlations the constrained value depends on $\|C_+\|_*$, the nuclear norm, via the unitary polar fit.

**Five-view pooling.** For five centered whitened scalar columns on uniform scenes let $m$ be the scene mean, $M=\mathbb E m^2$, $W$ the mean within-scene sample variance with divisor 4. Then $M+4W/5=1$. The proxy uses $S=\max(0,M-W/5)$ and returns $2-2\sqrt S$. The best pooled error for a centered unit-variance scene target is $2-2\sqrt M$ by Cauchy–Schwarz, attained by normalizing $m$ when possible.

The observed proxy 2 and optimum $8/5$ on one sign pattern give a **bias**, insufficient to prove a fiber radius. In fact for five fixed signs times one scene label, clipping to zero requires $M\le1/5$ and forces absolute mean $1/5$. On this restricted class every such clipped observation has the same optimum.

For a genuine collision use eight equally likely scenes with $z=(1,1,1,1,-1,-1,-1,-1)$ and $d_{ij}=2(e_i-e_j)$. Both rows below have centered unit-variance columns and zero first-view error against $z$.

| Five columns | $m$ | $M-W/5$ | Proxy | Optimal pooled error |
|---|---|---|---|---|
| $(z,z,z,-z,-z)$ | $z/5$ | $-1/5$ | 2 | $8/5$ |
| $(z,-z,d_{12},d_{23},d_{31})$ | $0$ | $-1/4$ | 2 | $2$ |

Thus $1/5$ is an attained pair radius on the enlarged, fixed-five-view whitened class. Retain $M$ to recover the optimum. One bit is minimal on the pair. The comparison fixes view count, whitening and first-view performance.

#### The direction of a certificate is part of its meaning

**Sturm.** Let $p_j$ be the one-based primes. Row $j$ of $M_N$ is $-p_{j+1}e_j^\top+p_je_{j+1}^\top$. The contact Gram $G_N=M_NM_N^\top$ has diagonal $p_j^2+p_{j+1}^2$ and upper links $-p_jp_{j+2}$. The other Gram has null vector $(p_j)$. For shift $c=A/D$, $D>0$, the scaled leading determinants satisfy

$$
 P_{-1}=0,\quad P_0=1,\qquad
 P_j=(D a_j-A)P_{j-1}-D^2(p_{j-1}p_{j+1})^2P_{j-2}
$$

with the link omitted at $j=1$. Positive determinants give positive pivots. A zero pivot requires separate treatment.

**Why change the terminal diagonal?** Extend $u$ by zeros. The form sums $|b_k|^2$ with $b_k=p_{k+1}u_k-p_{k-1}u_{k-1}$, taking the absent product as zero. The ordinary last square $p_N^2|u_N|^2$ belongs to this sum. For $k>J\ge3$, expand $|b_k-3u_k|^2\ge0$ and use $2\operatorname{Re}(u_k\bar u_{k-1})\le |u_k|^2+|u_{k-1}|^2$. Summation costs $3p_J|u_J|^2$ at the boundary. Each interior coefficient is

$$
 6p_{k+1}-9-3p_{k-1}-3p_k
 =3[(p_{k+1}-p_k)+(p_{k+1}-p_{k-1})]-9\ge9
$$

because these adjacent odd primes have gaps at least two. Thus the form minus $c\|u\|^2$ dominates the shifted head with $a_J=p_{J+1}^2-3p_J$ plus $(9-c)\sum_{k>J}|u_k|^2$. Zero extension covers shorter vectors. The missing terminal information is a scalar boundary adjustment when the recurrence and shift are known.

- At $c_-=67923378519/10^{10}$, all 7,980 corrected-head minors are positive, with $p_{7981}=81611$ and a 499,606-bit final determinant. Since $c_-<9$, the analytic tail proves the all-size lower bound.

- At $c_+=67923378521/10^{10}$, ordinary signs through 4058 are the same as for $c_-$. The ordinary determinant at 4059 is negative, so $\inf_N\lambda_{\min}G_N<c_+$. This is the second world for the **sign-only** summary. Retaining the shift itself would already separate the two inputs. Establishing truth still requires evidence.

- At fixed $27/4$ and $J=3$ identical first two minors admit positive ordinary and negative corrected last minors. A mode bit determines the terminal choice. The corrected head passes at $J=9$ for this very shift. **Failure of a sufficient lower certificate cannot certify an upper bound.** This second pair targets the finite test result. It does not imply two different truths about the same infinite matrix.

The oracle compares dense rational inertia with Sturm on $G_8,G_{10}$ for first-level counts $(0,1)$ and at the second level of $G_{10}$ for $(1,2)$. These are statement-specific certificates, with no transfer to zeta zeros or a continuum field theory.

**Schur.** For two terminal potentials and an invertible interior block $D$, eliminating the interior gives $Y=A-BD^{-1}B^\top$. Consider two series paths of total resistance 1 with first segment $r=1/2$ or $1/4$. Both have $Y=\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$.

At imposed voltages $(1,0)$ the hidden voltage is $1-r$, so one segment measurement is necessary and sufficient in this family. Both interiors are invertible. Invertibility validates elimination and does not distinguish the paths. For total resistance $w>0$ the Cayley response has eigenvalues $1,(w-2)/(w+2)$ and difference-mode dissipation $8w/(w+2)^2>0$. All 24 source recurrences pass both interior orders.

A floating isolated vertex is rejected.

**Foster.** Ground vertex 10 of a connected labeled network, write $L_g=\sum_e w_e b_e b_e^\top$ with grounded incidence columns $b_e$ and $K=L_g^{-1}$. Then $R_e=b_e^\top Kb_e$ and $\sum_e w_eR_e=\operatorname{tr}(KL_g)=9$. The oracle compares direct Schur reduction against this inverse for all 45 pairs in the unit and weighted networks. The first resistance moves from $1/5$ to $7270899823/88341998594$.

A single pair reading splits these two networks.

For the entire labeled positive complete-graph family, **45 independent linear readings of the resistance vector are necessary and sufficient** to recover it. Indeed $K_{ij}=(R_{i,10}+R_{j,10}-R_{ij})/2$ recovers every entry. Inverting $K$ recovers all aggregate conductances by off-diagonals and row sums. The linear weight-to-grounded-Laplacian map is invertible in 45 dimensions.

Positive weights form an open set, matrix inversion is a homeomorphism on the positive definite cone, and the resistance conversion is an invertible linear map. Hence the feasible vectors contain an open set. Fewer linear readings have a nonzero kernel through an interior point. The scalar Foster sum uses the varying conductances and is constant.

This does not distinguish parallel-edge decompositions, internal unlabeled graphs or historical lineage.

#### Transform norms and truth-table conventions

For $n=8,16$, $W_{ij}=(-1)^{\operatorname{popcount}(i\mathbin{\&}j)}$ gives $W^\top W=W^2=nI$ by cancellation of distinct characters. The oracle checks every raw butterfly basis column and squared normalization separately. An output row XOR by mask $m$ preserves every norm. For a single-bit mask, input $e_m$ changes the raw row-zero result from 1 to $-1$. A row sign flip gives another such pair.

One signed probe splits either fixed pair. For unknown XOR among $n=2^d$ masks, row zero on inputs $e_{2^j}$ reads the $d$ bits of $m$, minimal among binary probes. This does not reconstruct arbitrary orthogonal faults.

Index the truth table of a three-input Boolean gate by $4a+2b+c$. Möbius inversion over $\mathbb F_2$ makes the coefficient of $abc$ the XOR of all eight outputs, $\operatorname{popcount}(tt)\bmod2$. Every smaller monomial has even support. Keeping the seven lower coefficients leaves exactly two completions differing only at $111$. One more corner bit or parity separates them.

From scratch a parity operation suffices but a deterministic truth-table reader must inspect all eight entries in the worst case. Any unread bit can reverse the answer. There are **128 of degree at most two** (including affine and constant) and **128 cubic** tables. For the former, summing $(-1)^{uv+uA+vB+D}$ over $u,v$ yields $2(-1)^{D+AB}$. Cubic gates go to direct enumeration.

The checks cover all 2,048 Walsh coefficients, including sign and cancellation controls. The separate $J_4-I_4$ incidence check gives 32 odd states, 24 per anchor and 9 exact covers. These tests establish algebraic conventions only.

#### What does normalization erase?

For orthogonal $Q$, $(Qx)\times(Qy)=\det(Q)\,Q(x\times y)$. Squaring loses the sign. All 48 signed coordinate frames have squared-bracket sum 3 while the scalar triple product is $\pm1$. A determinant bit repairs this orientation query on frames. General vector recovery would require the frame too.

For the three-axis radial limit, squared lengths tend in moments to $F_i=s^2w_i^2$ with independent radial and uniform spherical factors, $\mathbb E s^2=1/2,\ \mathbb E s^4=3/4,\ \mathbb E w_i^2=1/3,\ \mathbb E w_1^2w_2^2=1/15$. Thus covariance tends to $1/20-1/36=1/45$. Unit-row projection of nonzero rows gives $F_i=1$ and covariance zero identically. This changes the observable.

The finite construction below matches two moments of that analytic limit.

**A genuine radial collision.** Hold directions fixed. Draw lengths from $(1/4,1/2,1)$ with probabilities $(352,310,13)/675$. Give two rows either the same draw or independent draws. Normalized rows and marginal laws coincide, yet the raw squared-length mixed moment is $1/20$ or $1/36$ and both means are $1/6$. The covariance pair has radius $1/90$. At known means, one mixed moment suffices.

This finite control matches two moments without purporting to reproduce the continuous ensemble.

**Two-write comparison joint Gram split.** Write twice from zero with unit addresses $u_i$, labels $v_i$, $\rho=\langle u_1,u_2\rangle$, $\eta=\langle v_1,v_2\rangle$, $0\le s\le1$, $h=1-s$, $g=1-s^2$. Start the second update with $M=g v_1u_1^\top$. Balanced gives $(I-hv_2v_2^\top)M(I-hu_2u_2^\top)+g v_2u_2^\top$. Delta gives $M+g(v_2-Mu_2)u_2^\top$. Read $u_1$ and project onto $v_1$.

Subtraction cancels the common new write and yields

$$
 \Delta=g[(1-h\eta^2)(1-h\rho^2)-(1-g\rho^2)]
       =gh[s\rho^2-\eta^2(1-h\rho^2)] .
$$

At $0<s<1$ the sign changes at $\eta^2=s\rho^2/(1-h\rho^2)$. With $s=1/2,\rho=3/5$, $\eta=0,1$ gives $27/400,-6/25$, radius $123/800$. One label-overlap scalar suffices given the gate and address Gram. The two extremes recover $gs(1-s)\rho^2$ for orthogonal labels and $-g(1-s)(1-\rho^2)$ for repeated labels. Orthogonal distinct bindings tie. Identical pairs both give $g(2-g)$.

Hard overwrite $s=0$ still hurts repeated labels for $|\rho|<1$. For $m$ orthogonal addresses sharing a label, later balanced writes multiply the old value by $s$ each time, giving $g s^{m-1}$ versus $g$. Hard-write last-occurrence survival for eight orthogonal keys with uniform independent labels from 16 is $\sum_{j=0}^7(15/16)^j/8=1732076671/2147483648$.

This is a theorem about read amplitudes. The archived 78 versus 80 of 768 recall comparison ($z^2=1536/54431$) does not establish a general training advantage or impossibility. Keep the repeated-label obstruction separate from the inconclusive distinct-address claim.

#### P6 and P7 · Rejection and provenance

**Directed input.** A directed unit three-cycle and its transpose have the same $(A+A^\top)/2$, while $A_{12}-A_{21}$ flips from $1$ to $-1$. One bit fixes this pair. For unrestricted real $n\times n$ inputs the erased subspace is skew-symmetric, of dimension $n(n-1)/2$. That many independent linear readings recover the full matrix. No extra reading is needed for $x^\top A x$.

Rejecting asymmetric input protects an inertia routine but does not recover a directed flow. Separately, for $G_2=\left(\begin{smallmatrix}13&-10\\-10&34\end{smallmatrix}\right)$ the shifts 6 and 10 give determinants $96,-28$ and positive/negative/zero counts $(2,0,0),(1,1,0)$. Shift 13 gives a zero first pivot despite nonzero determinant. The unpivoted routine stops there.

These are synthetic algebra checks only.

**Proof summaries.** Compare `closedExample : True` and `premiseExample (P : Prop) (h : P) : P`. Both have empty axiom lists and no holes. Only the second takes its conclusion as a direct premise. Its truth as an implication gives no unconditional proof of an arbitrary $P$. The binary query here is syntactic. General mathematical independence cannot be read from one flag.

Likewise a declared proof-only scope cannot itself establish what files were changed.

The archived author-supplied dependency log contains 756 distinct names, 51 empty lists and 409 using all three standard dependencies after disregarding list order. Each of the six bridge rows uses all three.

The archived text audit hashes 16 modules and binds one representative header marker per bridge, respectively `hRayPos`, `hRankBridge`, `hTargetAlgebraicCorrespondence`, `hOSReconstruction`, `hGlobalLargeData3DRegularity` and `hUniformLowerBoundTransfer`. The last explicitly takes `PNeqNP` and returns it as a conjunct.

The finite record test rejects deleted markers, promotion of author evidence to local replay and reversal of the P versus NP conclusion. This is a check on pinned text and metadata. Full review requires the elaborated statement, all premises and replay provenance. The compilation reported below covers this study's own module.

## T4 · Certificates and stopping conditions

### 12. Four tests for a proposed obstruction

| Test | Attempt to falsify the proposed limit | Decision |
|---|---|---|
| T1 · Prototype, loss, noise | Change the decoder, weighting, support, comparison law and sample size. | **True obstruction** for a conflicting pair in the declared observation model. **Possible artifact** for a single proxy error, one failed training run or an assumed raw-variance cutoff. |
| T2 · Representation | Add a coordinate, swap basis, enforce realizable quadratic differences, restore sign or boundary, try a matched null. | **Exact** linear minimum and norm dual under their hypotheses. The lifted kernel counterexample rules out extending the formula to all summaries. |
| T3 · Inversion | Change the query while holding the observation fixed. Check whether the invariance is desired. | **Lossless** for movement, boundary response, energy and causal prefix output under their stated rules. Lossy for absolute time, hidden voltage, orientation and a global-scale prefix. |
| T4 · Certificate | Match each lower bound to a feasible decoder, primal to dual, or exact counterexample to the proposed assertion. | **Stop** at the proven domain. A finite test cannot certify an unbounded assertion without its analytic argument. No inference of a universal sample budget, architecture ranking or downstream performance. |

### 13. What was proved and what was run

| Scope | Proof or check |
|---|---|
| Scalar minimax | Lean `twoPoint`, `twoPointMinimax`, `finiteFiberMinimax` prove a lower bound for every decoder, an infimum bound, and finite nonempty extrema, midpoint attainment and equality of the infimum. `weightedRadius` proves the positive-weight formula. |
| Sound lower bounds | Lean `oneSidedQuotientLowerBound` proves the full separation bound on every pair with a shared summary. The supremum gives the full fiber diameter. |
| Quotient | Lean `factorization` uses Mathlib's `Function.factorsThrough_iff` with nonempty output type, needed for a total decoder off the image. |
| Finite $L^2$ | Lean `centered`, `weightedPythagoras`, `weightedFiberMinimum` and `conditionalVariance`. The full finite identity uses nonnegative weights and allows zero-mass cells. Normalize total mass for probability. |
| Fixed evaluating quadratic | Lean `dampingRisk`, `interiorGain`, `riskExcess`, `gainDisplacement`, `expectedRisk`, `riskCrossover`, `twoTermCrossover`, `plugInCrossover`. Algebraic identities require only the stated mass and denominator conditions. A probability interpretation uses nonnegative masses. Use the general gain test when clipped. |
| Minimal rank | Lean `linearKernel`, `linearSplit` and `minimumSplittingRank`. The last proves `IsLeast` over natural row counts with a constructive mathematical witness by basis extension on any finite-dimensional domain over a field. |
| Scope controls | Lean `closedExample` and `premiseExample` are the two distinct binder cases. The axioms of every declaration were checked individually on a temporary copy. |
| Outside Lean | The LP/conic arguments, nonlinear criteria, analytic tail estimate, sampling examples and domain reductions above are written proofs and finite certificates. The Python tests do not quantify over arbitrary spaces. |

**[Verifier transcript](verify_fiber_unidentifiability.out).** The standard-library verifier uses integers and `fractions.Fraction`. Each run completes **14 suites, 43,664 exact rational checks and 159 paired collisions** with zero failures. The pairs include all 128 missing-corner pairs, mask probes and other controls.

The tests cover every binary summary and ternary target assignment on four atoms, 512 linear cases, and the weighted, cube, Euclidean, clipping and dense-scoring examples.

The three isolated runs, optimized run and warnings-as-errors run produce the same bytes with empty stderr.

Run these commands from this study directory. The optional source check verifies the hashes of the files shipped with the study.

```bash
export CUDA_VISIBLE_DEVICES="" HIP_VISIBLE_DEVICES=""
for flags in "-I -B" "-I -B" "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_fiber_unidentifiability.py | cmp - verify_fiber_unidentifiability.out
done
python3 -I -B verify_fiber_unidentifiability.py --sources
```

**Lean.** The package pins Lean 4.33.1 and Mathlib. The module contains 21 main theorems and two controls, with every dependency checked individually. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```bash
cd ../../lean
lake build Math0.FiberUnidentifiability
lake env leanchecker --fresh Math0.FiberUnidentifiability
```

### 14. Law 4 · Priority and scope

The baseline is classical. The following distinctions prevent a change of terminology from masquerading as a theorem.

| Prior work | N0 inheritance | What this application fixes |
|---|---|---|
| [Two-point minimax lower bounds](https://www.ehkennedy.com/uploads/5/8/4/5/58450265/16_minimax.pdf#page=4) | Indistinguishable experiments and separated targets force risk. | Identical deterministic observations and absolute loss make the direct triangle bound sharp. |
| [*Geometrizing Rates of Convergence, II*](https://doi.org/10.1214/aos/1176348114) | Modulus of continuity relates distinguishability and target separation. | $\omega(0)/2$ here is the deterministic scalar zero-distance identity proved above. The statistical rate theorem has its own model, scale and constants. |
| [*Equivalent Comparisons of Experiments*](https://doi.org/10.1214/aoms/1177729032) | Post-processing is a garbling. A decision maker with richer information can simulate the poorer rule. | A deterministic decoder of one target need only preserve that query. Full comparison over all decisions is stronger. |
| [Optimal recovery, pp. 2–3](https://foucart.github.io/publi/OR_Uncertainty_v2.pdf#page=3) | Local optimal recovery uses the Chebyshev center of compatible answers. | The real line admits the half-diameter formula, with a separate weighted interval argument. |
| [Conditional expectation under squared loss](https://web.stanford.edu/~rjohari/teaching/notes/226_lecture5_prediction.pdf#page=5) and classical linear algebra | Orthogonal projection, bias–variance, rank-nullity, norm extension, LP duality, Schur elimination, symmetry and Boolean inversion. | Each is used under explicit metric, domain and witness restrictions. None is a priority claim. |

**Already present in the supplied work.** The clock counts, prefix measurements and counterexamples, signed poles and gain budget, conjugation penalty, initial pooling proxy failure and the extreme cases of the two-write model, the prime-stencil bracket and the seven proposed transfers are prior inputs.

The local math0 study `studies/openresearch-index-polytope-identifiability/` already uses kernel dimensions and anchors. The companion blog posts already discuss swaps and quotient-preserved questions.

**Proposed N1 relative to those inputs.** The equal-variance reversal and sharp $n=2$ sampling example, the positive residual Bayes cost for every finite $n$, the fixed-five-view collision with both first-view scores preserved, the finite radial pair with identical marginals, the intermediate-label Gram threshold, and the separation of quotient diameter from edge/cap shortfall supply testable extra information.

They sharpen the interpretation of these examples. The rank, LP and statistical machinery stays N0. No exhaustive full-text and peer-PR priority search was performed. Under a strict public novelty gate these additions remain N0 pending such a review. No N2 assertion or publication status is implied.

A claimed obstruction needs a fixed question, two admissible inputs, one shared observation and a measured gap. A claimed exact repair needs coverage of every conflicting pair in its stated class. An estimated repair also needs a comparison on the same evaluation law. Stop when the lower bound meets the construction, or state exactly which comparison is still open.
