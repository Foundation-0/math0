# Harmonic edge charges need not dominate a distribution of cuts

The [harmonic inequality](Harmonic.md) gives a fractional odd-cycle cover.
One possible rounding statement would ask for a random cut with
$$
  \Pr[u,v\text{ have the same color}]
  \le y_{uv}=\min\left\{1,\frac{1/d_u+1/d_v}{g^2}\right\}
$$
simultaneously on all edges, for vertex weights of total one.
This fails already at $g=5$, even with strictly positive weights.

## Construction

The core is the Kneser graph $KG(17,6)$. Its vertices are the six-element
subsets of $[17]$, with disjointness as adjacency. Add 17 independent
vertices indexed by $[17]$, joining each $i$ to the sets containing $i$.
Three pairwise disjoint sets would require 18 points. The neighbors
of each added vertex form an independent set. Thus the graph is
triangle-free. In fact it has odd girth five. Partition 15 points into
five triples $T_j$ indexed modulo five. The sets $T_j\cup T_{j+1}$,
taken in steps of two, give a 5-cycle.

Put weight $(1-\varepsilon)/17$ on each added vertex and distribute
$\varepsilon$ uniformly on the core, with $0<\varepsilon<1/375$.
Each core degree is at least $6(1-\varepsilon)/17$, so every core edge has
$$
 y_{uv}\le \frac{17}{75(1-\varepsilon)}<\frac{5}{22}.
$$

## A cut lower bound by counting subsets

Let $A$ be normalized adjacency on the core alone. Thus $Af(U)$ averages
$f$ on all six-subsets of the 11 points outside $U$. This operator is
symmetric because the core is regular. For $S\subseteq[17]$, $|S|\le6$,
put $f_S(U)=\mathbf 1_{S\subseteq U}$. Let $F_i$ be the span of $f_S$
with $|S|=i$, and put $F_{-1}=0$. These spaces are nested, since
$$
  \sum_{a\notin S} f_{S\cup\{a\}}=(6-|S|)f_S
  \qquad(|S|<6).
$$
The space $F_6$ is the full space of real functions on the core.
For $|S|=i$, direct counting and inclusion-exclusion give
$$
  Af_S(U)=
  \frac{\binom{6}{i}}{\binom{11}{i}}\,\mathbf 1_{S\cap U=\varnothing}
  =\frac{\binom{6}{i}}{\binom{11}{i}}
    \sum_{T\subseteq S}(-1)^{|T|} f_T(U).
$$
Consequently $A$ preserves each $F_i$ and acts by the scalar
$\lambda_i=(-1)^i\binom{6}{i}/\binom{11}{i}$ modulo $F_{i-1}$.
By symmetry it preserves $F_i\cap F_{i-1}^{\perp}$, so it acts there
by exactly that scalar. These orthogonal spaces span $F_6$.
The positive ratios decrease with $i$, so every eigenvalue is at
least $-6/11$.

For any coloring with signs $b_U\in\{-1,1\}$ on the core, the fraction
of core edges whose endpoints have the same sign is therefore
$$
  \frac12\left(1+\frac{\langle b,Ab\rangle}{\langle b,b\rangle}\right)
  \ge \frac12(1-6/11)=\frac5{22}.
$$
The same bound holds in expectation under any distribution of colorings.
This contradicts the strict upper bound on every core edge above.

Equivalently, assign cost one to each core edge and zero to the others.
Every cut pays more than the sum of the harmonic charges times these costs.
These costs are independent of the vertex weights used to define the
charges. The example leaves the product-cost conjecture and the
corresponding distribution question for $g\ge7$ open.
