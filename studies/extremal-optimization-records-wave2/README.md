# A lower bound for the Ramsey multiplicity of $K_7$

**Ahraz Arifuddin · 19 December 2026**

The mixed common neighbourhood of two vertices gives a way to use the six-clique bound twice. A red clique in it extends through the first vertex, and a blue clique extends through the second. Keeping one restriction on the opposite colour after extending gives a degree weight on the seven-clique. That weight tells us how to change the sampling measure.

The resulting candidate lower bound is

$$
C_{89d}\ \ge\ T=\frac{323}{31\,250\,000\,000}=1.0336\times10^{-8}.
$$

The [catalogue at the comparison commit](https://github.com/teorth/optimizationproblems/blob/4d32733ba08a705586ffdb36f1e308fc08c9a052/constants/89d.md) lists $7.7755207\times10^{-9}$ from M. Gupta. The increase over that row is $25\,604\,793/10^{16}$, just over **32.93%**. The same row mentions a stronger variant. In [Gupta's 42 intervals](https://github.com/mnn31/ramsey-89d/blob/79f84d893f19ebfec903f0aed656887a71e682e2/cert.json), the left endpoint $179/400$ of interval 24 puts both certificate minima below $7.7760569514\times10^{-9}$. The oracle recomputes these endpoint values. This comparison concerns the pinned catalogue and makes no claim of priority beyond it.

## What is certified

[Mixed.lean](Mixed.lean) proves the reduction for arbitrary finite symmetric rational probability kernels, including the change of measure and the finite collision error. The two previously reported flag inequalities below are **explicit hypotheses** of `Mixed.seven` and `Mixed.finite`. The unconditional `Mixed.obstruction` proves that any counterexample to the new bound gives, on the same kernel, a rational probability weighting that violates one of the two inputs in one orientation. The kernel checks the new argument. [flags.py](flags.py) checks both external sets of integer factors independently, and the conditional-square argument below explains their use. The flag enumeration and the passage to the limit are outside Lean.

The result is unrefereed. The proof, code and exposition were prepared with AI assistance.

## Proof

Fix a finite vertex set with nonnegative weights $w$ of sum one and symmetric red probabilities $c(x,y)$, with blue probabilities $b=1-c$. For a weight vector $v$, write $|v|=\sum_x v(x)$. Write $R_j(v)$ for the sum over all ordered $j$-tuples of the product of their weights and their red edge probabilities, and $B_j(v)$ for blue. Labels may repeat. Put $v_x^R(z)=v(z)c(x,z)$ and define $v_x^B$ similarly. In particular,

$$
R_{j+1}(v)=\sum_x v(x)R_j(v_x^R).
$$

Expectations without a subscript on the measure use $w$. Denote $M(w)=R_7(w)+B_7(w)$, $t_x=|w_x^R|$ and $D=\mathbb E_x(t_x-1/2)^2$. The centre is fixed even when the colouring is unbalanced.

### Inputs

For every probability weighting, use the following bounds, also after exchanging the colours.

| Inequality | Exact lower bound | Source |
|---|---|---|
| $R_5+B_7\ge A$ | $14554831/10^{12}$ | [L. Eriksson, order seven](https://github.com/lluiseriksson/ramsey-k7-flag-cascade/tree/dc9778a20f79ed56660affa17f30a622a7f49683) |
| $R_6+B_6\ge B$ | $8280981029/250000000000000$ | [R. Pinho, order eight](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3) |

Homogeneity gives $|v|^2 R_5(v)+B_7(v)\ge A|v|^7$ and $R_6(v)+B_6(v)\ge B|v|^6$, also at zero mass. The normalisations are proved in `fiveHomogeneous` and `sixHomogeneous`.

### Large squared bias

The neighbourhood argument uses the same inputs as Gupta. Given a red clique and an auxiliary vertex, a red edge to the first clique vertex rules out blue edges to the entire clique. For any $v$ this gives

$$
\sum_x v(x)\big[|v_x^R| R_{j-1}(v_x^R)+R_j(v_x^B)\big]\le |v|R_j(v).
$$

For the second term, keep only the blue restriction on the first clique vertex and sum out the auxiliary vertex. The factor on that vertex becomes $|v_x^B|$, proving the inequality by addition. This is `opp` and `disjoint`.

Let $m=|v|$, $r=|v_x^R|$, $s=|v_x^B|$. Apply the preceding inequality to a red six-clique with multiplier $m$ and a blue seven-clique with multiplier one. The contribution inside the sum over $x$ is bounded below by

$$
mrR_5(v_x^R)+B_7(v_x^R)+mR_6(v_x^B)+sB_6(v_x^B)
\ \ge\ Ar^7+Bs^7\ \ge\ Fm^7.
$$

Here $F=33828353/10^{14}$. For the last step take the tangent to $Az^7+B(1-z)^7$ at $p=534210334/10^9$. Both endpoints of the tangent lie above $F$. Summing and dividing by $m$ gives $mR_6(v)+B_7(v)\ge Fm^7$ when $m>0$. At zero mass this is immediate. Apply `disjoint` again in both colours at order seven to obtain

$$
M(w)\ge F\,\mathbb E_x[t_x^7+(1-t_x)^7].
$$

With $z=(t_x-1/2)^2$ the bracket is $P(z)=1/64+21z/16+35z^2/4+7z^3$. This polynomial is increasing and convex for $z\ge0$. Set $d=10304/100000$. If $D\ge d^2$, its tangent at $d^2$ gives $M(w)\ge FP(d^2)>T$. See `scalar67`, `F67` and `high`.

### Small squared bias

Let $v_{xy}(z)=w(z)c(x,z)b(y,z)$, and $u_{xy}=|v_{xy}|$. Independence of $x,y$ and symmetry give

$$
\mathbb E_{x,y}u_{xy}=\mathbb E_z[t_z(1-t_z)]=1/4-D.
$$

If $D\le d^2$, the six-clique input and convexity give

$$
\mathbb E_{x,y}[R_6(v_{xy})+B_6(v_{xy})]
\ \ge\ B(1/4-d^2)^6=L.
$$

For the red term keep all six red edges from $x$ but just one of the six blue edges from $y$. Summing out $y$ gives $1-t_z$ on the retained vertex $z$. The remaining seven vertices form a red clique, so by symmetry the marked vertex can be its first vertex. Interchanging $x,y$ and the colours handles blue. Thus

$$
L\le \mathbb E_z\big[(1-t_z)R_6(w_z^R)+t_z B_6(w_z^B)\big].
$$

The function $g(t)=1/2+d/2+(t-1/2)^2/(2d)$ dominates both degrees because the two differences are squares divided by $2d$. It is at most two on $[0,1]$. Put $f(z)=g(t_z)$ and $H(z)=R_6(w_z^R)+B_6(w_z^B)$. We have proved

$$
\mathbb E f\le 1/2+d,\qquad \mathbb E[fH]\ge L .
$$

These two expectations are the key to `low`. No regularity of the vertex degrees or rooted clique counts is assumed.

### Uniform improvement of a lower bound

Suppose $0\le z\le T$ is already a lower bound on $M$ for every probability weighting of this kernel. Set $\varepsilon=10^{-9}$, $q=1-2\varepsilon$ and $v(x)=w(x)(1-\varepsilon f(x))$. The mass of $v$ is positive. Replacing the weights one position at a time in an ordered seven-clique gives

$$
M(w)-M(v)\ \ge\ 7\varepsilon q^6\mathbb E[fH].
$$

Indeed the current position loses $\varepsilon f$ times its weight and each of the other six positions retains at least the fraction $q$. This telescoping inequality is `loss`. Normalise $v$ and apply the assumed bound to get $M(v)\ge z|v|^7\ge z(1-7\varepsilon(1/2+d))$. Hence in the small-bias case

$$
M(w)\ \ge\ z+7\varepsilon\big(q^6 L-(1/2+d)T\big)\ \ge\ z+10^{-23}.
$$

The last comparison is `margin`. The large-bias case gives $T$ outright. Thus every bound $z$ with $z+10^{-23}\le T$ implies the next one. Starting at zero, ordinary induction gives $T$ in $1\,033\,600\,000\,000\,000$ steps. Lean proves the induction symbolically.

For a colouring of $K_N$, take uniform weights and put red on the diagonal. `Mixed.finite` removes the red diagonal at cost at most $21/N$ by bounding the loss one pair of sample positions at a time. The blue diagonal is already zero. The resulting sum of the two counts is the number of ordered injective monochromatic seven-tuples divided by $N^7$, at most the fraction of monochromatic seven-sets for $N\ge7$. Consequently every such fraction is at least $T-21/N$. Taking the limit proves the stated comparison.

## Checking the flag inputs

For each ambient order $n$, sample $n$ independent vertex labels and colour each pair of positions independently given the labels. The result is a random simple graph on the **positions**, even if some labels coincide. In order seven the objective on this graph is its red five-subset density plus its all-blue indicator. In order eight it is the fraction of monochromatic six-subsets.

Each block fixes an ordered root type on $t$ positions. Split the remaining positions into two groups of $m=(n-t)/2$. Each group together with the roots determines a flag, indexed by $i,j$. The block value is zero on the wrong root type and otherwise equals $\sum_r L_{ri}L_{rj}/D_0^2$ for the supplied integer matrix $L$. Average over all orders of the positions. Conditional on the root labels and root colours, the two flags have independent identical distributions. The conditional mean of the block is therefore a sum of squares. Edges between the groups are ignored. Averaging the pointwise lower bound for the objective minus the blocks proves the two input inequalities exactly for the weighted kernels used here.

The recount generates graphs by adding a vertex of minimum degree to each smaller representative. Deleting such a vertex proves coverage by induction. It identifies isomorphic graphs by sorting the degree and neighbour-degree signatures and minimising over all orders within ties. The order-eight factors come in identical colour pairs, checked before using complement symmetry. For a fixed root order and unordered split the multiplier is $2(m!)^2$ since the Gram matrix is symmetric and extension orders do not affect the flag. The denominator is $n!D_0^2$.

| Ambient order | Classes | Blocks | $D_0$ | Exact minimum after subtraction |
|---|---:|---:|---:|---|
| 7 | 1,044 | 39 | $10^8$ | $95516079721/6562500000000000$ |
| 8 | 12,346 | 340 | $10^{12}$ | $1854939862512854832021/56000000000000000000000000$ |

## Reproduction

Run from this directory with Lean 4.36.0 and Python 3. The default run is offline and leaves compiled objects in a temporary directory that is removed on exit.

```sh
bash verify.sh
bash verify.sh --full
```

The default checks the five axiom reports, compilation with warnings as errors, both kernel replays and [oracle.py](oracle.py). The oracle checks the rational inequalities, 11 explicit kernels by multiset enumeration and 15 mutations. Set `REFERENCE` to the absolute path of the pinned catalogue checkout for a byte-level page check.

The full run also downloads the two pinned data files, verifies their digests and runs the independent flag recount, including two deliberately corrupted Gram matrices. For offline use, set `FACTORS` to a directory containing [pairs.json](https://raw.githubusercontent.com/lluiseriksson/ramsey-k7-flag-cascade/dc9778a20f79ed56660affa17f30a622a7f49683/certificates/cert_F57_g1.json) and [sextic.xz](https://raw.githubusercontent.com/rpinho/math-certificates/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3/certificates/c6_ordered_type8.cert.xz) under those local names. Both programs use integer and rational arithmetic, and each runs in isolated, optimised and warnings-as-errors modes. Their outputs must agree across all three.
