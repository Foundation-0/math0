---
title: "Pushforward Moments, Chirality Blindness, and Block Reflections"
slug: pushforward-moments-chirality-blindness-and-block-reflections
date: 2026-12-25
category: exposition

tags:
  - linear-algebra
  - determinants
  - chirality
  - householder-reflections
  - resonance
  - lean-4

summary: >-
  A sum over half a million pairs can be read off a small table. What does the table forget?
  We follow that question through determinants, mirror images, chains of reflections and a
  pushed swing. Each time a small summary is exact, and each time it's blind to something.
status: draft
---

Take a thousand points and look at every pair of them. That's 499,500 pairs. If each pair has a number and you want the total, do you have to visit them all?

For one large family of sums you don't. The points can be packed into a small table first, and the total is read off the table. Nothing is estimated. The two numbers are equal.

A summary that small must forget something. It's easy to use one for years and never ask what. This post asks it for five summaries, one of which knows more than the thing it stands for.

| The large thing | The small summary | What to watch |
|---|---|---|
| A sum over all groups of $p$ points | A $d\times d$ table $S$ | How many points there are |
| One question to an inverse matrix, for every $\lambda$ | $d$ numbers | They work where there is no inverse |
| A cloud of points | One determinant | Whether it can tell left from right |
| A chain of reflections | Two matrices $U$ and $T$ | A vector that is zero |
| A rhythm | One number $\lambda$ | Whether that number is real |

## Every pair, without visiting the pairs

Put $N$ points in a space of $d$ dimensions. Write each as an arrow $u_i$ from the origin, and give it a weight $w_i$.

Two arrows $u$ and $v$ span a parallelogram. The square of its area needs only dot products:

$$|u|^2|v|^2-(u\cdot v)^2=\det\begin{pmatrix}u\cdot u&u\cdot v\\v\cdot u&v\cdot v\end{pmatrix}.$$

This is a *Gram determinant*. For $p$ arrows, the determinant of the $p\times p$ table of their dot products is the squared volume of the box they span. Write it $\det G_I$ for a group $I$ of $p$ points.

Now multiply each by the weights of its points, and add over all groups of $p$ different points:

$$e_p=\sum_{|I|=p}\Bigl(\prod_{i\in I}w_i\Bigr)\det G_I.$$

The sum has $\binom Np$ terms. The small table is

$$S=\sum_{i=1}^N w_i\,u_iu_i^\top,$$

a $d\times d$ matrix. Its entry in row $a$ and column $b$ adds up the weight times coordinate $a$ times coordinate $b$. The claim is that $S$ holds every one of these sums at once:

$$\det(I+\lambda S)=1+e_1\lambda+e_2\lambda^2+\dots+e_d\lambda^d.$$

This is a weighted form of the [Cauchy–Binet formula](https://en.wikipedia.org/wiki/Cauchy%E2%80%93Binet_formula). Lean 4, a proof language that accepts a statement only if every step follows, checks it as `weighted_cauchy_binet_charpoly`. It needs no condition on the weights, which may be negative. We call it a *pushforward*, because the sum is carried over from the points to the table.

In the plane it can be seen by hand. There $S$ has only two numbers to give, its trace $e_1$ and its determinant $e_2$. Multiply out the determinant and you get one term for each ordered pair, $w_iw_j(x_i^2y_j^2-x_iy_ix_jy_j)$. Add the term for $(i,j)$ to the one for $(j,i)$, and what is left is $w_iw_j(x_iy_j-x_jy_i)^2$, the weights times the squared area.

In [Figure 1](#figure-1) six points make 15 pairs, and their terms add up to 2,155. The table has the entries 52, 17 and 47, and $52\cdot47-17^2=2155$.

:::figure 1 cauchy-binet-pushforward p=2 n=6 w=2
alt: >-
  Six weighted points of the plane drawn as arrows, with the parallelogram of two of them shaded.
  Beside it a grid holds one number for every ordered pair, the same above and below the empty
  diagonal. Next to the grid stand the 2 by 2 table S, its trace and its determinant.

caption: >-
  Tap a point to choose it, tap an empty place to move it there, and give it any weight, also a
  negative one. The arrow keys move it too. Tap a cell to see the pair behind it. *Triples* gives
  only zeros.
:::

The grid shows a detail that is easy to get wrong. It runs over ordered pairs, so every pair stands there twice, and half of the grid is the answer. For lists of $p$ points in every order the factor is $1/p!$ (`ordered_tuple_pushforward`). The factor belongs to the lists. A sum over groups doesn't have it.

*Triples* shows another. Three arrows in a plane span no volume, so every term is zero. In general nothing is left once $p>d$ (`pushforward_vanishes_above_dim`).

Does the table save work? Forming $S$ takes $Nd^2$ products of a weight and two coordinates. For pairs there are more terms than that only when $N>2d^2+1$ (`mul_lt_choose_two_iff`). In the plane the two counts are level at nine points, 36 against 36, and the table wins from ten points on.

A thousand points in space make 499,500 pairs and 166,167,000 triples, against 9,000 products for $S$. The same $S$ serves both. These are counts of terms, and nobody has timed anything.

## A chain that ends in zero

To use the table for $d>2$ we need all the numbers $e_1,\dots,e_d$. There is a chain of matrices that finds them, the [Faddeev–LeVerrier algorithm](https://en.wikipedia.org/wiki/Faddeev%E2%80%93LeVerrier_algorithm). Start with $B_0=I$ and repeat

$$e_m=\frac1m\operatorname{tr}(S\,B_{m-1}),\qquad B_m=e_m I-S\,B_{m-1}.$$

Here $\operatorname{tr}$ is the trace, the sum of the diagonal. The only divisions are by the whole numbers $1,2,\dots,d$. After $d$ steps the chain always ends in $B_d=0$. That is the Cayley–Hamilton theorem, which says that a matrix satisfies its own polynomial (`faddeevLeVerrier_eq`, `cayley_hamilton_termination`).

The matrices on the way are worth keeping. Take one more point $u$ and ask for

$$u^\top(I+\lambda S)^{-1}u.$$

A number like this comes up when one asks how unusual $u$ is, compared with the cloud. It seems to need a new inverse for every $\lambda$. But the chain gives

$$\det(I+\lambda S)\;u^\top(I+\lambda S)^{-1}u=\sum_{m=0}^{d-1}\lambda^m\,u^\top B_m u.$$

So $d$ numbers, found once, answer the question for all $\lambda$ (`thomson_schur_quadratic_resolvent`). In [Figure 2](#figure-2) with $d=3$ the determinant is $1+2\lambda-\lambda^2-2\lambda^3$, and the sum on the right is $1+\lambda-\lambda^2$. At $\lambda=\tfrac12$ the slow way gives $\tfrac32\cdot\tfrac56$, and both sides are $\tfrac54$.

:::figure 2 faddeev-leverrier-resolvent d=3 k=6
alt: >-
  A row of small coloured matrices B₀ to B₃, the last one all zeros, with two numbers under each.
  Below, two curves are drawn against λ. Dots found by inverting a matrix lie on one of them, except
  at three dashed lines where there is no inverse and the curve goes straight on.

caption: >-
  Tap the chart, or use the slider or the arrow keys, to choose $\lambda$. The dots come from inverting
  a matrix and the blue curve from the chain. Try $\lambda=1$, where only the curve has an answer, and
  then add $u$ to the cloud.
:::

The right-hand side also has a value where the left-hand side has none. At $\lambda=-1$, $-\tfrac12$ and $1$ the determinant in the figure is zero, so the inverse doesn't exist. The polynomial passes through these places as if nothing were there. What does it say?

The answer is a rule for changing a matrix a little. Every square matrix $A$ has an *adjugate*, written $\operatorname{adj}(A)$, made of smaller determinants, with $A\operatorname{adj}(A)=\det(A)\,I$. It exists even when the inverse doesn't. For any two arrows $u$ and $v$,

$$\det(A+uv^\top)=\det A+v^\top\operatorname{adj}(A)\,u.$$

Textbooks often state this only for a matrix that has an inverse. The Lean proof `det_add_vecMulVec` covers every square matrix, with entries from any system where one can add, subtract and multiply in any order.

Use it with $A=I+\lambda S$. Adding $u$ to the cloud, with weight 1, changes the determinant by $\lambda$ times our polynomial. At $\lambda=1$ in the figure it goes from 0 to 1.

Compare the powers of $\lambda$ and you get the change of each sum. A new point $u$ of weight $w$ raises $e_p$ by $w\,u^\top B_{p-1}u$, with no $\lambda$ in it (`detCoeff_add_rank_one`).

The numbers $u^\top B_pu$ are themselves sums of the first kind. Each one runs over all groups of $p$ points, takes the squared volume of the box spanned by the group together with $u$, and multiplies by the weights of the group (`quadratic_eq_bordered_gram_sum`).

All of this is exact arithmetic, and the figure works in fractions. In rounded arithmetic the chain is known to lose accuracy when $d$ is large, so we don't recommend it there.

## What the table can't see

Your left hand and your right hand have the same lengths and the same angles. No turn brings one onto the other. A cloud of points with this property is called *chiral*, or handed.

Everything so far is made of dot products, and dot products don't notice a mirror. Put the origin at the centre of the cloud, so that shifting the cloud changes nothing. Write the points as the rows of a table $X$. Turning or reflecting the cloud replaces $X$ by $XQ^\top$, where $Q$ keeps all lengths, and the dot products stay the same:

$$(XQ^\top)(XQ^\top)^\top=XQ^\top Q X^\top=XX^\top.$$

So no function of the dot products can tell a cloud from its mirror image (`gram_blind_to_chirality`). That includes every $e_p$ (`scatter_blind_to_chirality`).

A determinant can. It is $1$ for a turn and $-1$ for a reflection. We want a square matrix $M(X)$, computed from the cloud, with

$$\det M(XQ^\top)=\det(Q)\,\det M(X).$$

The usual recipe gives every point two lists of $d$ numbers. Put them into tables $\hat U$ and $F$ and take

$$M=\frac1N\hat U(X)^\top F(X).$$

It is tempting to use arrows for both, such as the position of a point and some force on it. Both then move with the cloud, so $\hat U$ becomes $\hat UQ^\top$ and $F$ becomes $FQ^\top$. That turns $M$ into $Q\,M\,Q^\top$, and

$$\det(Q\,M\,Q^\top)=\det(Q)^2\det M=\det M.$$

The sign comes in twice and cancels (`moment_two_sided_blind`). Nothing looks wrong, since the determinant stays the same under every turn, as it should. It also stays the same in the mirror.

The cure is to let the sign in once. Use one table of arrows, which move with the cloud, and one table of plain numbers, which don't. Distances will do. Then $M$ becomes $M\,Q^\top$, and the determinant changes its sign under every reflection (`moment_rightCovariant`, `det_reflection_neg`).

In [Figure 3](#figure-3) each point has three plain numbers, $r^2$, $r^4$ and $r^6$, where $r$ is its distance from the origin. With the arrows they give the determinant 24, and $-24$ in the mirror. The arrows paired with a second set of arrows give 1,368 both times. The figure leaves out the factor $1/N$, which changes no sign.

:::figure 3 chirality-reflection-blindness d=3 cloud=hand mirror=false turn=0
alt: >-
  Four coloured points joined to an origin, beside a transparent mirror plane. Two bars show two
  determinants with their value at the start marked. When the cloud is reflected the upper bar
  swings to the other side of zero, and the lower one returns to where it was.

caption: >-
  Press *Mirror* and watch both bars pass through zero, where the cloud is squashed flat. Only one
  comes back on the same side. Drag to look around, and use *Turn* to check that turning changes
  neither.
:::

How far can we trust the sign? If the determinant isn't zero, the cloud is handed (`det_separates_mirror_image`). If it is zero, nothing follows.

- **Flat clouds** always give zero, and rightly. A flat shape can be turned over in space (`det_eq_zero_of_hyperplane`).

- **Handed clouds** can give zero too. Take every other corner of a box with sides 2, 4 and 6. No turn brings these four corners onto the other four, which are their mirror image. But the box looks the same from each of the four. Numbers made from distances can't tell them apart, so the arrows cancel. The figure has this as *Handed, corners alike*.

A plain number isn't the only partner that works. In space, the cross product of two arrows turns with the cloud and picks up an extra sign in a mirror. Pair arrows with cross products, and the sign comes in $1+1+3$ times, which is odd. The theorem about blindness is for two tables that both move as plain arrows do.

One more fact puts the loss into proportion. When the plain numbers are made from dot products, the dot products also fix $(\det M)^2$ (`det_sq_function_of_gram`). They know the 24. All that is missing is the sign.

## Many mirrors in one block

A mirror is a matrix too. For an arrow $u$ of length 1, the matrix $I-2uu^\top$ flips the direction $u$ and keeps everything at right angles to it. With complex numbers there is more room:

$$H=I-\tau\,uu^*,$$

where the star means transposed, with $i$ replaced by $-i$. When does $H$ keep all lengths? If $u$ has length 1, exactly when $|1-\tau|=1$ (`householder_unitary_iff_norm`). Matrices that keep all lengths are called *unitary*.

So $1-\tau$ is a point on the unit circle. Then $H$ multiplies the direction $u$ by that phase and leaves the rest alone (`householder_phase_action`). With real numbers the circle has only two points, $1$ and $-1$. The first does nothing and the second is the ordinary mirror, with $\tau=2$ (`householder_real_obstruction`).

Programs that solve large systems of equations build long chains of these *Householder reflections*. A chain can be stored as one block:

$$H_1H_2\cdots H_r=I-U\,T\,U^*.$$

The columns of $U$ are the arrows $u_1,\dots,u_r$, and $T$ is a small $r\times r$ matrix with zeros below its diagonal. This holds for any arrows and any numbers $\tau_k$, with no condition at all (`householder_product_wy`). It's called the compact WY form.

$T$ grows by one column for each new reflection. The corner is $\tau_{k+1}$, and above it stands

$$-\tau_{k+1}\,T_k\,U_k^*u_{k+1}.$$

The order matters. With $H_1$ on the left, the zeros are below the diagonal. For $H_r\cdots H_2H_1$ they are above it, and $T$ grows by rows. Both forms are in use, and mixing them gives a wrong product without any warning.

To get the second from the first, replace every $\tau_k$ by its conjugate, build $T$, and take the star of the result. The Lean file proves the first form, and the second follows by taking the star of both sides.

There is a handy check that never forms the large product. If every reflection is unitary and no arrow is zero, then

$$T+T^*=T^*(U^*U)\,T.$$

This is `householder_wy_orthogonality`. The words "no arrow is zero" are easy to leave out. Suppose $u_1=0$. Then $H_1=I$ whatever $\tau_1$ is, and the whole chain is still unitary. But the top left entry is $2\operatorname{Re}\tau_1$ on the left side of the check and $0$ on the right (`wy_orthogonality_fails_at_zero`).

[Figure 4](#figure-4) starts with $H_1$ as an ordinary mirror, so $\tau_1=2$. Set $u_1$ to zero, and the product and its unitarity are still exact while the check is off by 4. The check rejects a correct result.

:::figure 4 householder-wy-block order=right r=4 k=2 s=6
alt: >-
  A circle with four numbered phases, a 4 by 4 grid with small arrows on and above its diagonal
  and zeros below, and three checks with their errors, all zero. When the first vector is set to
  zero the last check turns red and the other two stay at zero.

caption: >-
  Tap the circle to change the phase of the chosen reflection, and a column of the grid to choose
  another. Change the order and watch the zeros switch sides. Then press *Set u₁ = 0*. The phases
  are points with fractions as coordinates, so an error of 0 means zero.
:::

Why doesn't the product notice? Being unitary only says that $U\,(T+T^*-T^*U^*U\,T)\,U^*=0$. A zero column of $U$ hides whatever stands in the middle. The remedy is to leave out zero arrows, or to store $\tau=0$ for them. LAPACK, a widely used library for matrix computations, does the second when there is nothing to reflect.

*Halve every τ* shows the other side of the statement. The phases leave the circle, the reflections are no longer unitary, and the block form still gives their product with no error.

## One real number can't count to three

In [post 7](07-spherical-contraction-dihedral-blocks-resonant-selectivity.md) a number $z$ was multiplied by $\lambda$ at every step and got a push of size 1 every $P$ steps. If $|\lambda|<1$ it settles into a rhythm. Its size just after a push is then

$$A(P)=\frac{1}{|1-\lambda^P|}.$$

We compared two waits there and worked out the ratios by hand. They are now proved in Lean, as `resonant_period_selectivity`. Here we ask which wait a given $\lambda$ likes best.

The formula has a picture. The powers $\lambda,\lambda^2,\lambda^3,\dots$ are points inside the unit circle, and $|1-\lambda^P|$ is the distance from one of them to the point 1. The best wait is the power that lands closest to 1.

Let $\lambda$ be real and not zero. Then all its powers lie on one line.

- **If $\lambda$ is positive**, the powers only shrink. The first is the closest to 1, so the best wait is 1.
- **If $\lambda$ is negative**, the first power is on the wrong side of zero. The second is positive, and it's the closest.

Nothing later can win. For $P\ge3$ we have $\lambda^P\le|\lambda|^P<\lambda^2<1$, so $\lambda^P$ is further from 1 than $\lambda^2$ is. That is the whole proof of `real_multiplier_obstruction`: with a real multiplier other than zero, a wait of 3 or more is always worse than a wait of 2.

The same holds with no fading and no pushes. If $z$ comes back after exactly $P$ steps of $z\mapsto\lambda z$, then $\lambda^P=1$. The only real solutions are $1$ and $-1$, which come back after one step and after two.

With complex numbers the powers can go round. Let $\lambda$ have the size $0.9$ and the angle $120^\circ$. Its third power is positive again, and in [Figure 5](#figure-5) the settled sizes for waits of 1, 2 and 3 are $0.61$, $0.64$ and $3.69$. At the real number $-0.9$ they are $0.53$, $5.26$ and $0.58$.

:::figure 5 real-multiplier-obstruction line=any a=120 r=90
alt: >-
  A disc coloured by the best wait, with the real line across it, coloured for 2 on the left and
  1 on the right. The powers of a chosen number are joined by lines inside the disc. Bars show the
  settled size for waits of 1 to 12, and the third is by far the tallest.

caption: >-
  Tap the disc to choose $\lambda$. The gold line runs from 1 to one power after another, and the
  shortest one marks the best wait. *Real numbers only* keeps you on the line, where only 1 and 2
  can win. The colours compare waits up to 12.
:::

The statement has edges, and it's easy to claim more than it says.

- **A complex number isn't enough by itself.** If the angle is a full turn divided by 2, 3 or 4, the matching wait beats every other, however fast the fading is (`resonant_global_max_small`). From 5 on, the fading matters.

  At $60^\circ$ with $|\lambda|=\tfrac12$, a push at every step gives $1.155$ and one on every full turn only $1.016$ (`resonance_not_global_max`). In our computation, the wait of 6 wins once $|\lambda|$ is above about $0.695$.

- **Two real numbers will do.** Multiplying by $\lambda$ turns and shrinks the plane, and a real $2\times2$ matrix can do that. What fails is one real number.

- **The rule has to be a multiplication.** The rule $x\mapsto x^2-\tfrac{29}{16}$ uses one real number and takes $-\tfrac14$ to $-\tfrac74$, then to $\tfrac54$, and back to $-\tfrac14$. That's a beat of three.

## What ties them together

The same small thing goes missing again and again, and it is a sign.

Dot products keep the size of a determinant and lose its sign. Two tables of arrows bring the sign in twice, which is as good as never. Among the real numbers of size 1 there are only two, $1$ and $-1$. That's why a real reflection undoes itself, and why a real multiplier can keep a beat of two and no more. Complex numbers replace that single sign by a whole circle of phases.

The other cases are about a condition that nobody mentions because it seems too obvious. An arrow is taken to be different from zero, or a matrix to have an inverse. In the rule for $T$ the condition is needed. In the rule for adding a point it isn't. You can't tell which by looking at the formula, only by looking at the proof.

## What is proved and what is open

*Lean* means that the Lean kernel accepted the statement. *Paper* means a proof written out in this post. Neither has been refereed, and both studies are open pull requests: [the sums, the chain and the mirror images](https://github.com/Foundation-0/math0/pull/330), and [the reflections and the pushes](https://github.com/Foundation-0/math0/pull/332).

| Statement | Status |
|---|---|
| All sums $e_p$ are coefficients of $\det(I+\lambda S)$, with $1/p!$ for ordered lists, and vanish for $p>d$ | Lean |
| More pairs than products exactly when $N>2d^2+1$ | Lean, as a count of terms |
| The chain finds every $e_m$, ends in $B_d=0$ and gives the polynomial | Lean |
| The rule for $\det(A+uv^\top)$, with no condition on $A$ | Lean |
| Two tables of arrows are blind to reflections, one table of arrows and one of numbers isn't | Lean |
| A determinant that isn't zero proves handedness | Lean |
| Every other corner of a box is handed and gives zero | Paper, and checked exactly |
| Pairing arrows with cross products also works | Paper |
| The block form for $H_1\cdots H_r$, and the rule for $T$ if no arrow is zero | Lean |
| The block form for $H_r\cdots H_1$ | Paper, from the first |
| No real multiplier prefers a wait of 3 or more | Lean |
| A return after exactly $P\ge3$ steps needs a $\lambda$ that isn't real | Paper |
| The wait of 6 wins above $\lvert\lambda\rvert\approx0.695$ | Numerical |

The Lean files of the first study hold 115 declarations, 79 of them named theorems, and its Python checker makes 837 exact checks. The second study has 253 declarations with 104 named theorems, and 2,871 exact checks that pass for each of three random seeds.

The mathematics is classical, and we don't claim that any of it is new. Three questions stay with us:

- Which simple features catch a handed cloud whose corners all look alike?
- If an arrow is tiny but not zero, how far off is the rule for $T$ in rounded arithmetic?
- For an angle of a full turn divided by $P\ge5$, what is the exact size of $\lambda$ from which the wait $P$ wins?

For this post we ran both studies again, proofs and checkers alike. The tests of this page rebuild what each figure shows by a second method, in fractions wherever the figure uses them.
