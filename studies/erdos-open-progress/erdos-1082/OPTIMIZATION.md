# What can weighting alone achieve?

Use the [earlier numbered inequalities](baseline/hull/BOUND.md) with their original scaling. There are three distinct optimizations here. The first prices incidence errors, the second combines tail tests, and the last changes what is counted.

## 1. The local minimax calculation

A class of size \(m\) has projected sum bounded by \(mX\) and by \(B_m=\binom m2\), where \(X=\sum x^\top H_p x\). With just these two bounds and \(X\ge0\), the least error when the coefficient of \(X\) is fixed at three is the value of
\[
 \max_{X,W\ge0}\{W-3X:W\le mX,\ W\le B_m\}
 =\min_{\substack{u,v\ge0\\u+v\ge1,\ mu\le3}} vB_m.
\]
For \(m>3\) take \(X=B_m/m,\ W=B_m\) and \(u=3/m,\ v=1-3/m\). The cost is \((m-3)(m-1)/2\). For \(m\le3\) take zero primal variables and \(u=1\). A single multiplier on (1) must cover unit cost on \(D\) and these costs per \((m-3)_++c(m)\) at \(m>3\). The required maximum is \(3/2\), attained at \(m=4\). More generally the same LP with coefficient \(a\) in place of 3 gives \(B_m(1-a/m)_+\). Any \(a<3\) charges the zero-budget \(m=3\) class, and changing the coefficient in the matrix term changes (4). This explains the original interpolation.

For the scalar elimination let \(w=h+\eta\ge0\). After the relaxations leading to (6), the sharp uniform loss for the term \(w^2/4-Dw\) is \((D_+)^2\), attained at \(w=2D_+\). The other losses, including the removal of positive terms and the bound on the trace using **all** row excess, need not be tight together.

## 2. Exact minimax LP for the uniform threshold problem

The raw equations involve quotients, squares, products and changing sets. An LP treating these products as freely independent variables would change the question. Here is a finite rational formulation for each \(n,k\) with the integer profiles retained. No exchange of a limit with a discrete optimum is required. To find the uniform ceiling one takes the infimum of \(k/n\) over feasible instances. By [rounding](UPSTREAM.md) and the explicit upper witness it suffices to consider \(1\le d=3k-n\le n/107\).

* Columns \(\sigma\) are decreasing in the weak sense, nonnegative integer vectors \(s_1,\ldots,s_n\), with \(s_1\le n-1\) and \(\sum s_i\le d(n+2)+3\). The entries represent individual \(e_p\) only. This is exactly the projection of the **aggregate** (1) with the stated bounds on the excesses, since we may take \(D=C_+=0\). Write \(b=b_0,\ Q=Q_0\).
* Levels are \(a=i/n\), \(0\le i\le\lfloor n/4\rfloor\). The state \(\xi\) at this level records \(i\), the number \(j\) of entries above \(i\), the sum \(s\) of the retained entries and the total sum \(s_*\). These determine \(t=j/n,\ F=1-t,\ T=t/F,\ \eta=s/(nF)^2,\ B=s_* /(nF)^2,\ Z=b/F^2,\ q=(Q+t)/F,\ u=a/F\). A state is used only if \(T<2/9\).
* The rational score \(R_\xi\) is exactly the expression \(R\) in [CEILING.md](CEILING.md), using \(\rho=t,\ H=s/n^2\), and score zero for inapplicable tests or \(L\le0\). In every feasible profile \(R_\xi\le0\). This takes the strongest available inputs for the local test, since the retained sum is known for the column.
* These levels suffice even for arbitrary real cutoffs. Throughout one interval with constant retained set, the right side of (2) increases and the lower bound (3) decreases. For the latter, \(F\eta\le b/F<(1/100)(11/9)<1/80\), so the derivative check in CEILING.md applies. Thus the smallest cutoff on each interval is strongest. The interval version (7) follows from the same local comparison by monotonicity. Integrals and all valid tail lower bounds respect any profile satisfying the local conditions.

Take a row for each state, with
\(M_{\xi\sigma}=\mathbf1_{\{\sigma\text{ visits }\xi\}}R_\xi\).
Add a dummy zero row. In particular the multipliers are allowed to depend on the state, as in the repeated conditional tests of the baseline. The exact minimax LP and its dual are
\[
 \max_{\omega\ge0,\,\sum\omega=1}\{z:\ \sum_\xi \omega_\xi M_{\xi\sigma}\ge z\quad\forall\sigma\}
 =
 \min_{\pi\ge0,\,\sum\pi=1}\{v:\ \sum_\sigma M_{\xi\sigma}\pi_\sigma\le v\quad\forall\xi\}.
\]
All coefficients are rational and the finite LP has rational optimal solutions. If there are no columns, the budget already rules out the instance. Otherwise a strictly positive value is equivalent to rejection of every profile by the level tests. Indeed put equal weight on all positive-score rows if every profile visits one. Conversely a surviving column is a unit-mass dual witness with \(v=0\). Normalization of the weights preserves the sign of the value.

This LP implements (7) exactly. To retain the stronger local (2)–(5) as well, one may adjoin a state row with coefficient 1 on visiting columns and 0 elsewhere whenever the following two-variable feasibility problem has no solution. Take \(h\ge-\eta,\ A=\lambda+h\ge0\), impose (3), and put \(V_0=qh-h^2+(q+u)\eta\ge0\). For \(\lambda>0\) require
\[
 3\max\{0,A((1+T)\lambda-B)/2-(h+\eta+\lambda T)^2/8\}
 \le \lambda((1+3T)A+3Z/2)+V_0/2 .
\]
This follows by eliminating \(r,V\) using the least nonnegative allowed \(r\) and greatest allowed \(V\). When \(\lambda\le0\) the weighted test is inactive. The additional rows are decidable by real closed field elimination. This is a finite lift, potentially very large. The equality of the **uniform ceilings** for both formulations follows directly from the lower certificate for the weaker test and the simultaneous witness for the stronger one, so generating these extra rows is unnecessary.

The answer is \(c_{\max}=36/107\) as a supremum for strict bounds. [CEILING.md](CEILING.md) gives a compact proof by prefix elimination in place of enumerating all columns. Its explicit dual puts probability one on the column \((20,19,17,15,13,11,8,5,3,1,0,\ldots,0)\) at \(n=107,k=36\). That column admits *simultaneous* choices satisfying (2)–(5), so it also obstructs any sound linear combinations before the final scalar relaxation. The result is for a uniform all-order theorem and the stated aggregate variables. It is neither an asymptotic ceiling nor a claim about genuine incidence matrices. The original \(1009/3000\) stopped earlier because the large-order row used relaxed parameters, coarse rectangles and a prescribed target. Even its terminal mass exceeded its budget by \(70/10^6\).

## 3. A single geometric inequality already breaks this ceiling

On any four planar points of diameter at most one,
\[
 \sum_{i<j}(1-|x_i-x_j|^2)\ge1.
\]
Indeed choose an affine dependence \(\sum a_i=\sum a_ix_i=0,\ \sum a_i^2=1\). Then
\[
 1=-2\sum_{i<j}a_i a_j(1-|x_i-x_j|^2)
\]
by expansion. Each coefficient \(-2a_i a_j\le a_i^2+a_j^2\le1\), proving the assertion. Averaging over four-subsets in a class \(m\ge4\) gives total deficit at least \(m(m-1)/12\). The projected sum is no larger than the Euclidean one. Thus replace \(B_m\) in the first LP by \(5m(m-1)/12\), keeping the same weights. The saving is at least \((m-3)(m-1)/12\ge(m-3)/4\). This replaces \(3Z/2\) by \(5Z/4\) in (4), \(6Z\) by \(11Z/2\) in (6), and \(6e\) by \(11e/2\) in (7). All other expressions, including \(D_*\), remain unchanged.

**Result from this change alone.** \(k>106n/315\), which is strictly above \(36n/107\) since \(106\cdot107-36\cdot315=2\). Otherwise \(n\ge105d\). For \(d=1,2\), use [the old ceiling rows](CEILING.md) whenever \(n>107d\). The remaining admissible orders by congruence are exactly \(107,211,214\). At those orders \(b_0<1/100\) and we apply the discrete test with exact parameters, bias 0 and bonus 1, just as at \(n=110\) in CEILING.md. At \(d\ge3\) we have \(Q_0\le4/315,\ b_0\le106/11025<1/100\) by \(n\ge105d\). Use the uniform quantile test with these parameters, grid 800, bias 1 and bonus 0. All the earlier positivity conditions hold with \(b<1/100\). The tables are [affine.tsv](affine.tsv), with the same cutoff convention as before.

| Row | Tests | Floor of \(10^9\) times least strict gap | Floor of \(10^9\) times final budget overrun |
|---:|---:|---:|---:|
|107|10|96328|87343|
|211|15|928|134767|
|214|14|22394|131015|
|800|68|59|9612|

Both oracles and [Ceiling.lean](Ceiling.lean) check these 107 comparisons. The stronger [successive deletion proof](PEEL.md) starts afresh from (8) and uses its own radius normalization.

## 4. Why the new prices have these slopes

For the new removal, relax the row to nonnegative masses \(x_m\) of squared distances at multiplicity \(m\), for \(1\le m<n\), each mass divided by \(n\). With \(U_0,\Omega\) from §5 of PEEL.md, consider
\[
 \min\sum_{m=1}^{n-1}\binom{(m-3)_++1}2 x_m,\quad
 \sum m x_m=\Omega,\quad \sum(m-3)x_m\ge U_0 .
\]
The omitted zero classes can only increase the second sum upon omission. The actual row cost divided by \(n\) dominates this minimum since distances are clipped. The dual maximizes \(\alpha U_0-\beta\Omega\) with \(\alpha\ge0\), \(\beta\) free and \(\alpha(m-3)-\beta m\le\binom{(m-3)_++1}2\). Consecutive tight constraints at \(m=a,a+1\) give the four prices in §5 for \(a=3,4,5,6\). After the radial shift the coefficient of \(x=y-j\) is \((\alpha-3\beta)/2\), still nonnegative through \(a=6\). For \(a=7\) it becomes negative. This explains the stopping point of that particular estimate. No sharpness is claimed for the new deletion proof.
