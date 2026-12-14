# Sharp graph response from three observations

This package addresses [math0 #75, B2](https://github.com/Foundation-0/math0/issues/75).
It extends the scope of the [tree library](../series-parallel-resistance-lean/)
and the [three-edge star calculation](../unified-schur-cayley-lean/) to finite
undirected multigraphs. All statements use exact integers after clearing rational
denominators. A second result solves an inverse problem for these networks.

**Four vertices suffice, and three sometimes fail (at one rational contrast).**
Given a base graph, a bundle of added conductances and fixed boundary voltages,
take three scalar observations at bundle scales 0 and 1. For **one chosen
positive rational contrast** $t = n/m$, the possible gains fill an explicit
closed rational interval. Every value has a realization on a two-terminal
network with at most four vertices (allowing floating/disconnected components),
up to a common positive scale on the observations and gain; simultaneous
realizability across multiple contrasts or sharpness restricted to connected
base graphs is outside this result.

## Measurements and criterion

For an edge list $G$ let $E_G(p)=\sum_{e=uv}g_e(p_u-p_v)^2$.
The bilinear form $B_G(p,q)$ replaces the square by the product of drops.
Every edge is counted once. Zero weights, loops, parallel edges, disconnected
components and any finite list of free vertices are allowed. All other labels
are pinned. The boundary values may be arbitrary.

Choose $p,q,r$ harmonic with the same pins on $G$, $G+H$, $mG+nH$ respectively,
with positive integers $m,n$. Addition concatenates lists and multiplication
scales conductances. Define

$$
A=E_H(p),\quad B=E_{G+H}(q)-E_G(p),\quad D=E_H(q),\quad
F=E_{mG+nH}(r)-mE_G(p).
$$

At $t=n/m$ the actual gain is $F/m$. With unit voltage between two terminals
this is the increase in effective conductance. **A depends on the chosen
old voltage** if there are floating components. For example a spur from a
terminal to an isolated vertex can have $A>0$ while $B=D=F=0$.

[Classification.lean](GraphRayleigh/Classification.lean) defines the following
test in `Feasible`. Put

$$
X=mD+n(B-D),\qquad Y=m(B-D)+n(A-2B+D),\qquad
L=mnB^2,\qquad U=nAY-n^2(A-B)^2.
$$

The complete conditions are

$$
0\le D\le B\le A,\qquad B^2\le AD,\qquad
B=D\implies F=nD,\qquad L\le FX,\qquad FY\le U.
$$

* `feasible_of_network` proves necessity on arbitrary graphs.
* `classification` proves `Feasible m n A B D F ↔ Realized m n A B D F`.
  The right side gives actual nonnegative edge weights and harmonic voltages
  on four labels with observations $(SA,SB,SD,SF)$ for some $S>0$ and terminal
  span $P>0$. Dividing voltages by $P$ and scaling conductances by $P^2/S$
  recovers the specified data over the rationals.
* `four_vertex_reduction` combines them. The witness preserves these four
  scalars at one test scale. Its old energy is zero. No preservation of the
  old energy, other contrasts, the full boundary operator or topology is claimed.

For $B>D$ both denominators are positive. The interval $[L/X,U/Y]$ has width

$$
\frac{n(n-m)^2(B-D)(AD-B^2)}{XY}.
$$

This is `width_identity`. For a single added edge `single_edge` proves
$FX=L$ even at a singularity. The flat case $B=D$ uses `flat_response` and
`flat_cell`, including the case $X=0$.

## Why the bounds are sharp

The weak Kirchhoff condition is $B_G(p,v)=0$ for all variations $v$ supported
on the free labels. In [Extension.lean](GraphRayleigh/Extension.lean),
`harmonic_extension` constructs a solution by eliminating one free vertex
at a time. A zero-energy residual lies in the kernel of the form, so that
pivot can be skipped. `common_extension` clears all three voltage denominators.

The [Dirichlet identity](GraphRayleigh/Dirichlet.lean) gives
$E_G(q)-E_G(p)=E_G(q-p)$ for any competitor with the same pins. Consequently

$$
B=E_G(q-p)+D=B_H(q,p).
$$

The change is strict exactly when **the new solution** has a nonzero drop on
a positive edge of $H$. For a span $a$, effective resistance is $a^2/E_G(p)$
with zero energy interpreted as an open circuit. `resistance_order` and
`resistance_strict_iff` compare cross products even for differing voltage
denominators. Cutting or weakening edges reverses the comparison.
[Connectivity.lean](GraphRayleigh/Connectivity.lean) proves positivity for
distinct terminal voltages exactly when a walk of positive edges joins them.

For the [lower bound](GraphRayleigh/Bounds.lean) apply Cauchy–Schwarz in
the sum of the forms of $mG$ and $nH$ to $(r-p,r)$ and $(n(q-p),mq)$.
Their inner product is $mnB$ and the squared norms are $F$ and $mnX$.
This works for every trial $r$ with the correct pins. For the upper bound
`defect_identity` identifies $U-FY$ with the Gram determinant of $p-r,q-p$
on $mG+nH$. With only one active interior vertex this determinant vanishes.

[Extremal.lean](GraphRayleigh/Extremal.lean) realizes both endpoints at common
scale and every rational mixture. In the positive-width regime the base has
edge $2$–$1$ and the bundle has edges $0$–$2$, $0$–$1$, $0$–$3$. Pins are
$1$ at vertex 0 and $0$ at vertex 1. For a direct conductance $k$ on $0$–$1$,
the other conductances in the order $2$–$1$, $0$–$2$, $0$–$3$ are

$$
\frac{(B-k)^2}{B-D},\qquad \frac{(B-k)^2}{D-k},\qquad
A-k-\frac{(B-k)^2}{D-k}.
$$

The isolated old vertex 3 starts at voltage zero. The endpoint values of $k$
are $0$ and $(AD-B^2)/(A-2B+D)$. The proof constructs the precise value of
$k$ for each mixture and clears all denominators.

**A minimal obstruction.** At $m=1,n=2$, take base edge $2$–$1$ of weight
18 and bundle edges $0$–$2$, $0$–$3$ of weights 9 and 1. The midpoint voltages
are $0,1/3,1/2$ in the three solves. This gives $(A,B,D,F)=(10,6,4,9)$ and
$U-FY=2$. [Threshold.lean](GraphRayleigh/Threshold.lean) proves realizability
and excludes *every* one-interior realization at *any* positive scale. Thus
four is the sharp worst-case vertex count for two distinct fixed terminals.
The extremizers allow floating components. Sharpness within the subclass of
connected base graphs is outside this result.

## Reproduction

Run from this directory in a repository checkout (also automated in
[`.github/workflows/graph-rayleigh-ci.yml`](../../.github/workflows/graph-rayleigh-ci.yml)).
The only Lean dependency
is the sibling pure-`Init` [integer arithmetic module](../continuum-wave-algebra-lean/ContinuumWaveAlgebra/ZeroAxiomArith.lean).
[Ring.lean](GraphRayleigh/Ring.lean) reifies polynomial identities into that
module's proved normalizer. The pinned toolchain is Lean 4.36.0.

```sh
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=2 LAKE_JOBS=2
lock="$(python3 -I -B -c 'import tempfile; print(tempfile.gettempdir())')/astra_lean_pool.lock"
flock -w 900 "$lock" lake build
flock -w 900 "$lock" lake env lean VerifyAxioms.lean
flock -w 900 "$lock" lake env leanchecker --fresh GraphRayleigh
python3 -I -B test_rayleigh.py
python3 -I -O -B test_rayleigh.py
python3 -I -B -W error test_rayleigh.py
sha256sum -c SHA256SUMS
```

The [audit inventory](VerifyAxioms.lean) prints dependencies for all 55
public theorems, including the reification helper. Each line should end in
`does not depend on any axioms` (the empty list). The checker replays the
entire import closure from the root module.

The standalone standard-library oracle uses rational Gaussian elimination,
terminal currents, support exploration and an independent inversion for $k$.
It covers all $3^6$ disjoint base/bundle assignments on four labels at three
contrasts, three-label networks with overlapping supports, seeded rational
graphs, multi-pin data, mixtures and explicit witnesses. Negative controls
must fail at their specified checks. A zero residual is tested by exact equality.
The three invocations should give byte-identical output.

```text
R4 PASS K3=512 K4=2187 seeded=64 witnesses=5 matched_pairs=12 mixtures=24 compressed=2275
R5 PASS killed=16/16
```

## Scope and credit

Dirichlet and Rayleigh are classical (N0). See [Doyle and Snell, *Random Walks
and Electric Networks*, §§1.3–1.4](https://arxiv.org/abs/math/0001057).
The response problem is related to [Milton and Golden on two-component
conductivity bounds](https://www.math.utah.edu/~golden/docs/publications/Golden_Milton_ITCC_1983.pdf)
and [Prasolov and Skopenkov on rational network synthesis, §2.5](https://arxiv.org/abs/1002.1356).
The contribution here is the constructive formalization, sharp finite
synthesis and independent tests in this repository (N0; no
prior-art record is kept, so no N1 claim is made). No literature
priority or external peer review is claimed. Developed with OpenAI Codex.
Covered by the repository's [Apache 2.0 license](../../LICENSE).
