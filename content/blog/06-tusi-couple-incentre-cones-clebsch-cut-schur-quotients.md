---
title: "From Al-Ṭūsī's Scroll to Woodbury–Schur, Incentre Cones, and the Clebsch 1/32 Cut"
slug: tusi-couple-incentre-cones-clebsch-cut-schur-quotients
date: 2026-12-25
category: exposition

tags:
  - history-of-mathematics
  - linear-algebra
  - schur-complement
  - spectral-graph-theory
  - linear-programming
  - lean-4

summary: >-
  A circle rolling inside another gives three numbers that add to one. The same three numbers
  describe an electrical network and a graph with too much weight in three eigenvalues. We follow
  them to the Clebsch graph, to Schur complements and to shortest routes, and say at each step
  what is kept, what is lost, and what has been proved.
status: draft
---

In the thirteenth century Naṣīr al-Dīn al-Ṭūsī showed how to make a straight line out of two circles. Roll a circle inside another of twice its size, and a point on its rim runs back and forth along a diameter.

This post starts there and ends with shortest routes in a graph. On the way it passes an electrical network drawn on a square, a family of weighted graphs built from a heptagon, a cut of a graph with 16 vertices, and a way to choose which sensor to read.

Each step replaces a large object by a smaller one that still answers some question exactly. The work is in saying which question. The table is the plan of the post.

| Section | What is thrown away | What survives exactly |
|---|---|---|
| Three couples | Which share is which | How uneven they are, and their product |
| The incentre square | Every point inside | The currents at four corners |
| The cone of seven rows | The directions of the rows | Three shares, and that isn't enough |
| The Clebsch graph | All but three parts of a cut | The number of edges left uncut |
| Taking points out | Any set of unknowns | A minimum, a determinant and a count of signs |
| Gluing points | Differences inside a block | A lower bound |

No single theorem covers all six rows, and we don't claim that al-Ṭūsī knew the later ones. The first link is an identity between formulas. The last three share a stronger reason, which the end of the post spells out.

## The couple

Al-Ṭūsī (1201–1274) described the device in his *Tadhkira*, a treatise on astronomy. Planets were modelled with uniform circular motions, and he needed a motion in a straight line made only of those. The historian E. S. Kennedy named it [the Ṭūsī couple](https://en.wikipedia.org/wiki/Tusi_couple) in 1966.

Follow the rim point with two arms of length $b$. The first turns by $\theta$. The second turns by $-\theta$, because the inner circle rolls backwards as its centre goes forwards. Add the arms:

$$b(\cos\theta,\ \sin\theta)+b(\cos\theta,\ -\sin\theta)=(2b\cos\theta,\ 0).$$

The heights cancel at every moment, so the point never leaves the diameter. Pull a strip of paper past it at a steady speed and it writes a cosine wave. That strip is the scroll of the title. Move *Phase* in [Figure 1](#figure-1) to follow the same point on the diameter and on the scroll.

:::figure 1 tusi-coupler phase=40
alt: >-
  A circle rolls inside a circle twice its size. A point on its rim slides along a horizontal
  diameter while a graph beside it traces a cosine wave and a flat line at zero. Other settings
  show three such circles together, a smaller circle with a three-cornered path, and a sphere.

caption: >-
  Al-Ṭūsī's couple. Press *Three at once* for the picture the next section needs. Tap the dial,
  move the slider or use the arrow keys to set the phase.
:::

The ratio matters. With a circle of one third the size, the path has three corners. On a sphere, the same two turns about axes tilted by $\alpha$ miss the great circle by

$$2\sin\alpha\,(1-\cos\alpha)\,\sin^2\theta\,\cos\theta,$$

and the path is a thin figure eight. At $\cos\alpha=4/5$ and $\cos\theta=3/5$ the miss is exactly $288/3125$ of the radius.

The planar identity, the sign of the spherical miss and the fact that the point stays on the sphere are [checked in Lean 4](https://github.com/Foundation-0/bayt-al-hikma/tree/main/heritage-exact-operators), a proof language that accepts a statement only if every step follows. The theorems are `tusi_planar_curl_annihilation`, `tusi_spherical_hippopede_obstruction` and `tusi_spherical_rotation_norm_preserved`.

## Three couples are three shares

Take three positive numbers that add to one, and call them shares: $s_1+s_2+s_3=1$. Measure how far each is from equal by $u_k=3s_k-1$. The three $u_k$ add to zero.

**Claim.** The $u_k$ are the positions of three Ṭūsī couples of one size, a third of a turn apart. For some $r\ge0$ and some phase $\theta$,

$$3s_k-1=2r\cos\!\Bigl(\theta+\frac{2\pi k}{3}\Bigr),\qquad k=0,1,2.$$

*Proof.* The three $u_k$ are the roots of $u^3-3r^2u-D_3=0$, where $6r^2=u_1^2+u_2^2+u_3^2$ and $D_3=u_1u_2u_3$. Put $u=2r\cos\theta$ and use $4\cos^3\theta-3\cos\theta=\cos3\theta$. The equation becomes

$$2r^3\cos3\theta=D_3.$$

The roots are real, so $|D_3|\le2r^3$ and such a $\theta$ exists. Adding a third of a turn to $\theta$ leaves $\cos3\theta$ alone and gives the other two roots. $\square$

This is the trigonometric solution of a cubic, usually credited to Viète. The Lean files check its algebra: $D_3=27F-9E+2$, with $E$ the sum of the products of two shares and $F$ the product of all three, $r^2=1-3E$, and

$$4r^6-D_3^2=27\,(s_1-s_2)^2(s_2-s_3)^2(s_3-s_1)^2.$$

The right side is a square, so $-2r^3\le D_3\le2r^3$, and an end is reached exactly when two shares are equal. The names there are [`envelope_trace_one` and `envelope_tight_iff`](https://github.com/Foundation-0/continuum/pull/96).

Three shares are a point in a triangle. In that triangle $r$ is the distance from the centre, scaled so that a corner has $r=1$. The sign of $D_3$ has a plain meaning too: it is positive when one share is above a third and negative when two are.

A second al-Ṭūsī belongs here. [Sharaf al-Dīn al-Ṭūsī](https://mathshistory.st-andrews.ac.uk/Biographies/Al-Tusi_Sharaf/), who died in 1213, wrote on cubic equations and when they have a solution. A modern form of his method finds the largest value of $x^2(a-x)$, which is $4a^3/27$ at $x=2a/3$. One factorisation shows it:

$$4a^3-27x^2(a-x)=(3x-2a)^2(3x+a).$$

A square touches zero where two roots meet, as above. The two men are often confused, and the [Lean file on this cubic](https://github.com/Foundation-0/bayt-al-hikma/pull/35) checks the algebra, not the history.

## A square of incentres

Where do three shares come from? One source is an electrical network. Take a square with its centre, joined to the corners. The incentre of a triangle is the centre of its inscribed circle. In every triangle of the picture, add the incentre and join it to the three corners. Repeat as often as you like. Every bar is a wire of conductance 1.

After $k$ rounds, how do the four corners behave? Only the connections matter, so work on one triangle. Three equal wires $g$ meeting at a point do the same as three wires $g/3$ round the outside. Let $c_k$ be the conductance between two corners of a triangle after $k$ rounds, with $c_0=1$.

The new point cuts a triangle into three. Each outer side lies in one of them and each spoke in two, so a spoke gets $2c_k$, less the wire counted twice. Taking the point out gives

$$c_{k+1}=c_k+\frac{2c_k-1}{3},$$

and by induction

$$c_k=\frac{1+S_k}{2},\qquad S_k=\Bigl(\frac53\Bigr)^{k}.$$

In the square, the four spokes now have conductance $2c_k-1=S_k$. Four equal wires $S_k$ meeting at a point do the same as wires $S_k/4$ between every two corners. Take the centre out, and what is left is

$$\text{each side}=\frac{3S_k+2}{4},\qquad\text{each diagonal}=\frac{S_k}{4}.$$

Four corners can be split into two pairs in three ways. Hold one pair at one voltage and the other pair at another, and measure the resistance each time. The three resistances are proportional to $1/(2S_k+1)$ twice and $1/(3S_k+2)$ once. Divide by their sum and there are three shares.

Two of them are equal, by the symmetry of the square, so $D_3$ is at an end of its range at every round. The third is the small one, so it is the lower end:

$$r_k=\frac{S_k+1}{8S_k+5}=\frac{2}{13},\ \frac{8}{55},\ \frac{34}{245},\ \dots\to\frac18.$$

So $D_3=-2r_k^3$ tends to $-1/256$, and the shares tend to $3/8,\,3/8,\,1/4$. In [Figure 2](#figure-2) the short row of dots near the centre is this family.

:::figure 2 incentre-cone-defect at=cone
alt: >-
  A triangle whose points are three shares adding to one, gold where one share is over a third
  and red where two are. A marked point can be moved. Beside it, three rolling circles show the
  same three shares, and a bar shows where the product D₃ lies between its two ends.

caption: >-
  One point of the triangle, drawn a second time as three couples. On a dashed line two shares
  are equal and the marker on the bar is at an end. Tap anywhere in the triangle, or use the
  arrow keys, and try *Incentre square* with more rounds. Small couples are drawn enlarged.
:::

The [study of this family](https://github.com/Foundation-0/incentre-lattices/pull/138) took the two conductances as given and checked everything after them, 1,315 exact checks in all. The lines above derive them, and the tests of this page rebuild the first six networks bar by bar and get the same fractions.

## What three shares cannot see

The other end of the range, $D_3=2r^3$, also has a natural owner. Take seven rows on a cone, evenly spaced round its axis:

$$v_j=\Bigl(\cos\frac{2\pi j}{7},\ \sin\frac{2\pi j}{7},\ 1\Bigr),\qquad j=0,\dots,6.$$

Add up the $3\times3$ matrices $v_jv_j^{\top}$ and divide by the trace. The result is diagonal, with shares $1/4,\,1/4,\,1/2$. That gives $r=1/4$ and $D_3=1/32=2r^3$ exactly.

Now let $G$ be the $7\times7$ table of inner products $G_{ij}=v_i\cdot v_j$. All of its entries are positive. That suggests a question with a long history: is $G$ a sum of matrices $yy^{\top}$ in which every $y$ has only nonnegative entries? Such a $G$ is called completely positive.

The question matters because of a theorem of Motzkin and Straus. Let $\omega$ be the size of the largest set of vertices of a graph that are all joined to each other, its clique number. For any nonnegative $y$, the products $y_iy_j$ over joined pairs add up to at most $1-1/\omega$ of the sum over all pairs. The same then holds for every completely positive matrix.

Squaring every entry of a matrix is a second step. It replaces each row $v$ by the longer row of all products $v_av_b$. If $G$ is completely positive then so is its entrywise square $G\circ G$, and the bound still holds after the lift.

That gives a test with two halves. Look for a table $G$ that passes the Motzkin–Straus bound while $G\circ G$ fails it. Such a $G$ can't be completely positive, though nothing looks wrong before the lift. One of our studies calls the pattern a [`LiftedConeDefect`](https://github.com/Foundation-0/definition/pull/13).

Its example has nine integer rows and a graph with no four vertices all joined, so $\omega=3$. Put $W=2J-3A$, where $J$ is all ones and $A$ marks the joined pairs. The bound says that $\langle W,\cdot\rangle$, the sum of entrywise products, isn't negative. Instead,

$$\langle W,G\rangle=669\,790,$$

$$\langle W,G\circ G\rangle=-261\,387\,886.$$

Lifting can also hide a defect. The same study has a $5\times5$ table that fails a test of this kind with value $-1$, while its entrywise square is completely positive and scores $9$.

## Every clique number from three

Why look for such tables? Give each edge of a graph a positive weight and put the weights in a symmetric matrix. The question is whether the squares of its three largest positive eigenvalues can add up to more than $1-1/\omega$ of the sum of the squares of all its entries.

**Theorem.** For every $\omega\ge3$ there is a weighted graph with clique number $\omega$ for which they do.

The graph is made of layers of the seven rows. In a *cycle layer*, join each row to its two neighbours round the heptagon. That raises the clique number by two. If $\omega$ is odd, add one *loose layer* with no edges inside and its rows divided by $\sqrt2$, which raises it by one. Join everything in different layers. The weight of an edge is the inner product of its ends.

*Why it works.* Let $\kappa$ be the share of the squares $G_{ij}^2$ that the heptagon's own edges hold. Count one cycle layer's squares as one unit, and let there be $m$ cycle layers. If $\omega=2m$, the total is $m^2$ and the squares not on an edge come to $m(1-\kappa)$. The kept share beats $1-1/\omega$ exactly when

$$2m\cdot m(1-\kappa)<m^2,\qquad\text{that is, when }\kappa>\tfrac12.$$

If $\omega=2m+1$, the total is $(m+\frac12)^2$ and the loss is $m(1-\kappa)+\frac14$. Multiply the loss by $\omega$ and compare. The condition is again $\kappa>\frac12$, for every $m$.

So one number decides every case. With $x=2\cos(2\pi/7)$, a root of $x^3+x^2-2x-1=0$,

$$\kappa=\frac{(2+x)^2}{21}>\frac12+\frac{107}{85050}.$$

The three eigenvalues hold at least the kept share, by the Cauchy–Schwarz inequality, because the full table of inner products has rank three. $\square$

[Figure 3](#figure-3) shows the table and the margin. The margin shrinks like $1/\omega$ but never reaches zero. Weigh the entries as they are and every point is below the bound. Square them and every point is above it.

:::figure 3 heptagon-join w=3 weigh=squared
alt: >-
  A square table of inner products in blocks of seven, blue where the pair is an edge and red
  where it is dropped. Beside it a chart runs over ω from 2 to 20. The kept squares and the
  three eigenvalues stay above the line at zero, closer to it as ω grows.

caption: >-
  Layers of the heptagon. The chart shows how far the kept share lies from $1-1/\omega$. Press
  *The entries* to see the same graphs before squaring. Tap the chart or use the arrow keys to
  change $\omega$.
:::

Every layer has the same three shares, so adding layers never moves the point: it stays at $1/4,\,1/4,\,1/2$ for all $\omega$. The shares still can't decide the question. The [same study](https://github.com/Foundation-0/math0/pull/314) has two sets of seven rows with equal shares and opposite answers. What decides it is the full table of inner products.

Lean checks the inequality in whole numbers for every number of layers, in 14 theorems that use no axioms, such as `joinStrict` and `everyWidth`. The graph, its eigenvalues and the heptagon's sums are proved on paper. For graphs without weights on the edges, nothing is claimed at any $\omega\ge3$.

## The Clebsch graph and 1/32

The next object needs no geometry. Its 16 vertices are the binary words of length four, written as the numbers 0 to 15. Join two when they differ by 1, 2, 4, 8 or 15 in binary, without carrying. This is the [Clebsch graph](https://en.wikipedia.org/wiki/Clebsch_graph). It has 40 edges and no triangle.

Split the vertices into two sides so that as few edges as possible have both ends on one side. Write the split as a vector $z$ of signs $\pm1$, and let $A$ be the matrix that marks the edges. The number of edges inside a side is

$$20+\tfrac14z^{\top}Az=8+\tfrac14\,z^{\top}(A+3I)z.$$

The eigenvalues of $A$ are $5$, $1$ and $-3$, so $A+3I$ has none below zero and the last term is never negative. No split leaves fewer than 8 edges. Splitting by whether the three lowest binary digits add to an even or an odd number leaves exactly 8.

Replace each vertex by a large group of equal size, and each edge by all pairs between two groups. With $n$ vertices in total, each edge becomes $(n/16)^2$ edges, and the fewest left inside a side is

$$8\Bigl(\frac{n}{16}\Bigr)^2=\frac{n^2}{32}.$$

That is the cut in the title. It matters for a question of Erdős: can every graph without triangles be made two-sided by deleting at most $n^2/25$ edges? The five-cycle needs that many. [Post 1](01-odd-girth-bipartite-deletion-k3-k4-k5.md) proves the matching bounds for graphs with no short odd cycles. The case of triangles is open.

[Figure 4](#figure-4) starts at a split that leaves 12 edges. No single vertex can improve it. The bars show why it isn't best: part of $z$ lies on eigenvalue 1. At 8 edges all of $z$ lies on $-3$. We tried all 32,768 splits, and five of them reach 8.

:::figure 4 clebsch-cut start=stuck
alt: >-
  The Clebsch graph drawn with five-fold symmetry, its 16 vertices in two colours. Edges with
  both ends in one colour are thick and red. Bars show how the split divides between the
  eigenvalues 5, 1 and -3, and a line shows the count of red edges against a floor of 8.

caption: >-
  Tap a vertex to change its side, or choose one with the arrow keys and press Enter. *Matching
  rule* picks four ringed vertices whose only edges are two separate ones, and puts a vertex on
  the first side when it sees exactly two of them.
:::

The matching rule in the figure always lands on 8, for all 480 ordered choices of the four vertices. An [earlier search](https://github.com/Foundation-0/math0/blob/cb552937d910743cadfef218e9b02415925641ad/studies/odd-girth-uniform-bound-and-cut-redundancy/clebsch_2k2_cut_and_cone/REPORT.md) lacked it.

Write the price of a graph for its fewest edges inside a side, divided by $n^2$. Three older tests could not push the price of this graph below $135/2816$, $27/512$ and $215/4096$, all above $3/64$.

With the rule added, one can bound the price of every graph without triangles at once. The bound allows at most $U n^2$ deletions, for an exact fraction $U$ with

$$\frac{11671}{250000}=0.046684\le R_6\le U<0.046684212<\frac3{64}.$$

Here $R_6$ is the best value this method can give with six sampled vertices. The left end comes from a list of probabilities that no graph has. So the method stops above $0.0466$, and the goal is $1/25=0.04$. The gap is open, and the $1/32$ is a fact about one graph.

## Taking points out

The incentre square was solved by taking points out one at a time. The Clebsch bound rests on a matrix with no negative eigenvalue. Both are the same operation, due to Schur. Take unknowns $x$ and $y$ and the quadratic form

$$f(x,y)=x^{\top}Ax+2x^{\top}By+y^{\top}Dy,$$

with $A$ positive definite. For fixed $y$, choose the best $x$, which is $x=-A^{-1}By$. What remains is a form in $y$ alone, the *Schur complement*:

$$\min_xf(x,y)=y^{\top}\bigl(D-B^{\top}A^{-1}B\bigr)y.$$

In the network, $f$ is the power used at voltages $x$ and $y$. Inside points settle where the power is least, so taking them out is exactly this minimum. That is why the corners can't tell.

Two more things survive. Write $M$ for the whole matrix. Its determinant splits into a product, and so do the numbers of positive, negative and zero eigenvalues, written $\operatorname{In}$ and called the inertia:

$$\det M=\det A\cdot\det\bigl(D-B^{\top}A^{-1}B\bigr),$$

$$\operatorname{In}(M)=\operatorname{In}(A)+\operatorname{In}\bigl(D-B^{\top}A^{-1}B\bigr).$$

The second is Haynsworth's theorem of 1968, and it needs only that $A$ is symmetric and invertible. Take the unknowns out one at a time and each step divides by one number, the pivot. The product of the pivots is the determinant, and their signs count the eigenvalues.

[Figure 5](#figure-5) does this in exact fractions. For the square with five inside points the pivots depend on the order, but they always multiply to 540, and the sides and diagonals always end at $7/4$ and $5/12$. For the Clebsch matrix $A+3I$, eleven pivots are positive and then everything left is zero. So it has no negative eigenvalue, which is the floor of 8 again.

:::figure 5 woodbury-schur net=r1
alt: >-
  A square network with its centre and an incentre in each of four triangles. Tapping an inside
  point removes it and thickens the wires between its neighbours. A list shows each pivot as an
  exact fraction. Another setting removes the 16 points of the Clebsch matrix.

caption: >-
  Take points out in any order you like, by tapping, with the arrow keys and Enter, or with the
  button. Thicker lines conduct better. In the Clebsch setting purple entries are positive and
  red ones negative, and grey points have a zero on the diagonal.
:::

The product rule and the congruence behind the sign count are [proved in Lean](https://github.com/Foundation-0/continuum/pull/95) for blocks of every size, as `schur_det` and `haynsworth_congruence`. The last step, from the congruence to a count of signs, is Sylvester's law of inertia. It is classical and isn't in the Lean file.

Taking blocks out in the other order gives a famous pair of formulas. For the matrix with blocks $I$, $-V$, $U$, $I$, one order gives $\det(I+UV)$ and the other gives $\det(I+VU)$. The two must agree, although one matrix may be $1000\times1000$ and the other $2\times2$. Do the same with the inverse and the result is Woodbury's formula.

There is a companion for a matrix $I+\lambda S$ with a dial $\lambda$. Start with $B_0=I$ and repeat $B_m=e_mI-SB_{m-1}$, where $m\,e_m=\operatorname{tr}(SB_{m-1})$. This is the method of Faddeev and LeVerrier, and for a $d\times d$ matrix it gives the whole curve at once:

$$u^{\top}(I+\lambda S)^{-1}u=\frac{\sum_{m=0}^{d-1}\lambda^m\,u^{\top}B_m(S)\,u}{\det(I+\lambda S)}.$$

The identity holds in every dimension. Our [Lean proof](https://github.com/Foundation-0/continuum/tree/main/studies/caelis-sleep-resolvent) covers $d=3$ and $d=4$.

## Choosing what to read

The determinant also says which measurement to make. Several sensors report noisy mixtures, and you care about one hidden quantity $Y$. You may read one weighted sum of the sensors. Score a reading by the variance that $Y$ causes in it, divided by the variance that everything else causes.

Reading a sum takes one unknown out, so it is one Schur step. The uncertainty about $Y$, measured by the determinant of its covariance matrix, falls by the factor $1+\text{score}$. After any number of readings, each scored in the light of the earlier ones,

$$\prod_t(1+\text{score}_t)=\frac{\det(\text{covariance of }Y\text{ before})}{\det(\text{covariance of }Y\text{ after})}.$$

This holds for any number of sensors, targets and readings. It is `gains_eq_det_ratio` in the [`SchurEig` module](https://github.com/Foundation-0/exact-obstructions/pull/1), where Lean accepts 124 theorems, all over the rationals. One worked case with three sensors, two targets and three readings gives $2648306/8281$ by each of three routes.

Two sensors already hold a surprise. Let $Y$ and $U$ be independent with variance 1, and let the sensors be $X_1=Y+\rho LU$ and $X_2=LU$, each with noise of variance $\nu$. So $U$ is a disturbance of loudness $L$, and $\rho$ is how much of it leaks into the first sensor. The second sensor alone knows nothing about $Y$, and its score is 0.

Reading $X_1$ alone scores $1/(\rho^2L^2+\nu)$. The best weighting is $(\nu+L^2,\,-\rho L^2)$, and it scores

$$\frac{\nu+L^2}{\nu\,\bigl(\nu+L^2(1+\rho^2)\bigr)}.$$

At $\rho=1$, $L=10$ and $\nu=1/10$ that is better by a factor of $1002001/2001$, about 500. The useless sensor is the one that cancels the disturbance. Lean proves both the formula (`best_score`) and that nothing beats it (`best_is_max`).

## Gluing instead of taking out

The last smaller object is a map of states. Suppose moves between states have costs, and you want the cheapest route from $S$ to $T$. There are two ways to shrink the map.

**Take a state out.** For every way in and way out of a state $x$, keep the cheapest trip through it:

$$w'(u,v)=\min\bigl(w(u,v),\ w(u,x)+w(x,v)\bigr).$$

This is the Schur step with other arithmetic. There the new entry was $D-B^{\top}A^{-1}B$, a sum along paths through $x$. Here it is a minimum along paths through $x$. The cheapest cost between the states that stay doesn't change.

**Glue states together.** Treat a block of states as one, and between blocks keep the cheapest arrow. A glued route can enter a block at one state and leave from another for free, so the answer can only fall. It is a lower bound, and this is what makes it useful when the full map is too large to write down.

The bound comes with a proof that is easy to check. Give each block $q$ a height $h(q)$ so that no arrow climbs by more than its cost. Let $\pi(s)$ be the block of the state $s$. Then the heights $h(\pi(s))$ obey the same rule on the original map, so every real route from $S$ to $T$ costs at least the difference in height.

Finding the best heights is a linear program. Its dual problem sends one unit of flow from $S$ to $T$ as cheaply as possible, and the two have the same value. In [Figure 6](#figure-6) the number at each state is its height, and the gold route is a flow that proves no heights do better.

:::figure 6 quotient-lp-bridge how=glue b=true
alt: >-
  Three layers of three states between S and T, with a cost on every arrow. A layer can be
  glued into one state or taken out. Two bars compare the true cheapest cost, 11, with that of
  the smaller map, which is 8 when the second layer is glued.

caption: >-
  Choose layers by tapping them, or with the arrow keys and Enter, and compare *Glue* with *Take
  out*. Gluing the first layer loses nothing, the second loses 3 and all three
  lose 5. Taking states out loses nothing.
:::

Flows show what gluing does to the other side. A probability vector on the states becomes one on the blocks by adding within each block. Its entries are still nonnegative and still add to one, so the triangle, or the simplex in higher dimensions, maps onto a smaller simplex. Every flow on the large map gives a flow on the small one that costs no more.

The [quotient bounds repository](https://github.com/Foundation-0/quotient-lp-bounds) stores three such certificates with matching heights and flows. Their values are $155$ on 40 blocks, $717/2$ on 48 and $80$ on 32. A second checker that shares no code with the first confirms them. They prove the best bound for the small map. That the small map covers every real move has to be checked separately.

Keeping only the cheapest arrow isn't always safe. If the rule also has a counter that a move of cost 0 resets, a block with loops of cost $-1$ and $0$ breaks it. The minimum keeps the $-1$, forgets the reset, and certifies something false. The [counterexample is proved in Lean](https://github.com/Foundation-0/quotient-lp-bounds/pull/22) as `two_loops_defeat_minimum`.

## Why the same step keeps coming back

Take any function $f(x,y)$ and let $g(y)=\inf_xf(x,y)$. Three facts follow from the meaning of a greatest lower bound, with no assumption about $f$:

- The infimum of $g$ is the infimum of $f$.
- Removing $x_1$ and then $x_2$ gives the same $g$ as removing them in the other order, or together.
- A number is a lower bound for $g$ exactly when it is one for $f$.

If $f$ is quadratic and positive definite in $x$, then $g$ is the Schur complement. The first fact is why the corners of the square can't tell what was removed, the second is why the order in Figure 5 doesn't matter, and the third turns nonnegative pivots into a lower bound for the Clebsch graph.

If $f$ is the cost of a route, $g$ is what taking states out leaves. Gluing is the same operation after a change to $f$: every move inside a block becomes free. Lowering a function can only lower its infimum, so the exact answer turns into a bound on one side.

One study has both halves at once. With electric charges at fixed sites, describe a point by weights that average the sites to it. If there are more sites than the space needs, many weights give the same point.

The [study in this repository](https://github.com/Foundation-0/math0/tree/main/studies/reduced-quotient-inertia-equivalence) keeps the best weights for each point, and the inertia of what is left follows from Haynsworth's theorem.

The first half of the post is a different kind of link. The couples and the shares agree because both solve one cubic. The square meets the shares only after a Schur step. The heptagon meets them by adding up $v_jv_j^{\top}$, and that sum throws away too much. A smaller object is only as good as the question it was made for.

## What is proved and what is open

*Lean* means that the Lean kernel accepted the statement. *Paper* means a written proof, with its numbers recomputed exactly. Most of the studies linked above are open pull requests, and none has been refereed.

| Statement | Status |
|---|---|
| The couple stays on its line, and on a sphere it misses | Lean, for the algebra |
| $\lvert D_3\rvert\le2r^3$, with equality exactly when two shares are equal | Lean |
| The conductances of the incentre square, for every $k$ | Paper, in this post |
| Weighted graphs above $1-1/\omega$ for every $\omega\ge3$ | Lean for the inequality, paper for the graph |
| The Clebsch graph has price exactly $1/32$ | Paper, and all splits tried |
| At most $Un^2$ deletions for every graph with no triangle | Exact certificate |
| At most $n^2/25$ deletions | Open |
| The determinant rule, for blocks of every size | Lean |
| The inertia rule | Classical, its congruence in Lean |
| Products of scores, and the best two-sensor reading | Lean |
| Faddeev–LeVerrier for $d=3$ and $d=4$ | Lean |
| The three quotient bounds 155, 717/2 and 80 | Exact certificates |

Two questions stay with us. We know of no graph without edge weights that beats $1-1/\omega$ with three eigenvalues for any $\omega\ge3$, and of no proof that there is none. And seven sampled vertices might bring the bound for graphs without triangles closer to $1/25$, or might meet a new obstacle.

For this post we ran the checkers of the studies again and compiled the Lean files. The figures are tested as well. The tests rebuild each network, table and graph by a second method and compare it with what the figure says.
