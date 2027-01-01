---
title: "Contraction on the Sphere, Rounding Without Drift, Dihedral Blocks, and Resonant Impulse Selectivity"
slug: spherical-contraction-dihedral-blocks-resonant-selectivity
date: 2026-12-25
category: exposition

tags:
  - dynamical-systems
  - fixed-point-arithmetic
  - representation-theory
  - linear-algebra
  - resonance
  - lean-4

summary: >-
  Repeat one step thousands of times and ask what becomes of a small mistake. Some directions
  shrink it, some keep it and some make it grow. We follow that question from an arrow on a
  sphere to long memories, a folded chessboard and a pushed swing, and say what is proved.
status: draft
---

Repeat one simple step four thousand times on a machine that rounds every result. Is the answer still any good?

It depends on the direction of the mistake. A step can shrink an error, make it grow, or leave it alone. The third case looks harmless, and it is the one that spoils the longest runs, because nothing ever repairs what each step adds.

This post looks at that question in four places: an arrow that settles on a sphere, a memory that fades slowly, a rule on a chessboard, and a swing that gets a push now and then.

| Object | What one step does | What to watch |
|---|---|---|
| An arrow on a sphere | Turns it and leans it towards an axis | Its length, which nothing corrects |
| A gap between two runs | Multiplies it by $q$ and adds an error | Whether $q$ is below or above 1 |
| A sum of fading terms | Multiplies each by its own factor | How slowly the slowest one fades |
| A rule on a chessboard | Mixes 64 numbers | Which mixtures never meet |
| A swing | Fades and turns | When the next push arrives |

No single theorem covers all five rows. The links between them are spelled out where they are real.

## A needle that settles

Think of a compass needle that also spins. In a magnetic field it doesn't swing straight to north. It circles the field direction and leans in a little on every turn, until it points along the field.

Write the needle as an arrow $s$ of length 1 and the field as an arrow $H$. The tip of $s$ then moves on a sphere. Its velocity has a circling part, of strength $\gamma$, and a leaning part, of strength $\alpha$:

$$\dot s=-\gamma\,s\times H-\alpha\,s\times(s\times H).$$

This is the [Landau–Lifshitz–Gilbert equation](https://en.wikipedia.org/wiki/Landau%E2%80%93Lifshitz%E2%80%93Gilbert_equation), used for the tiny magnets inside a solid. Both parts are at right angles to $s$, so the length of the arrow never changes.

A computer takes finite steps of length $h$. Adding $h\dot s$ to $s$ would make the arrow too long. Instead, freeze the axis $\Omega=\tfrac h2(\gamma H+\alpha\,s\times H)$ and turn $s$ about it:

$$s'=s+\frac{2}{1+|\Omega|^2}\bigl(\Omega\times s+\Omega\times(\Omega\times s)\bigr).$$

This is an exact rotation made only of additions, products and one division. It keeps the length exactly, whatever the step. Lean 4, a proof language that accepts a statement only if every step follows, checks this as `rodrigues_normSq`.

Does every step bring any two arrows closer together? That property is called *contraction*, and it is what makes errors die out. The answer is no, for a simple reason.

Let $n$ be the direction of the field. The arrow $n$ stays where it is, and so does the arrow $-n$ that points the wrong way. Two points that both stand still never get closer. So the step isn't a contraction of the sphere (`llgMap_not_contraction_sphere`).

Something weaker is true and very precise. Put $a=\tfrac12h\gamma|H|$ and $b=\tfrac12h\alpha|H|$, and let $z=s\cdot n$ be the height of the arrow. Then one step changes the distance to $n$ by a known factor:

$$|s'-n|^2=\rho(z)\,|s-n|^2,$$

$$\rho(z)=1-\frac{2b\,(1+z)(1-bz)}{1+a^2+b^2(1-z^2)}.$$

This is an identity, not an estimate (`poleStep_dist_sq`). At the far pole $z=-1$, so $\rho=1$ and there is no pull at all. Everywhere else $\rho<1$, as long as $0<h\alpha|H|<2$. In that range every start except $-n$ ends at $n$.

With $a=b=\tfrac14$, the setting used in the figure, $\rho$ falls to $5/17$ next to $n$. Near the far pole the field points the other way, so the same formula with $a$ and $b$ negated says that squared gaps grow by $37/17$ per step.

## The direction nothing corrects

Now store each result on a grid of step $2^{-15}$, as 16-bit arithmetic does. The simplest way is to cut off the extra digits. Each number then moves towards zero, so the arrow gets a little shorter.

Along the axis there is nothing to undo that. If $n$ stands still then so does $cn$ for every length $c$. The step keeps lengths exactly, and that includes wrong ones. An error of size $\delta$ that always points outwards along $n$ adds up to exactly $K\delta$ after $K$ steps (`llgMap_radial_drift`).

That is a worst case, made for the proof. [Figure 1](#figure-1) shows a natural one. The field moves between three directions, so the arrow never settles. Cutting off the digits costs $0.27\%$ of the squared length after 64 steps, $2.3\%$ after 512 and $17.3\%$ after 4,096. The loss grows about in proportion to the number of steps.

:::figure 1 llg-sphere-cap field=switch keep=cut
alt: >-
  A sphere with an axis through its two poles, n and −n, and an arrow whose tip leaves a trail
  as it chases a changing field. A chart shows the squared length lost over 4,096 steps, a
  rising line when digits are cut off and a flat one when they are rounded to nearest.

caption: >-
  Drag the sphere to turn it. Choose *Steady field* to see the distance to $n$ and the gold
  bound on it, or start *At the far pole* and compare *Cut off* with *To nearest*. Tap the chart or move the
  slider to choose a step.
:::

Rounding to the nearest grid point behaves differently. Its errors point up as often as down, and they mostly cancel. In the same run the squared length is never off by more than $0.011\%$, at any of the 4,096 steps. This is an observation from an exact computation, not a theorem.

There is a remedy that can be proved. Round to nearest, then divide by the length, so that the arrow is back on the sphere. Rounding moves the arrow by at most $\sqrt3\cdot2^{-15}$, and resetting the length at most doubles that. Call the total $\delta=2\sqrt3\cdot2^{-15}$.

Now stay away from the far pole. On a cap around $n$, a round patch of the sphere that leaves out $-n$, one factor $q<1$ works for every arrow. For every number of steps $K$,

$$|s_K-n|\le q^K|s_0-n|+\frac{\delta}{1-q}.$$

This is `q115_llg_uniform`. It needs $\delta\le(1-q)r$, where $r$ is the radius of the cap. For the start in the figure $q<0.675$, and the last term is $3.25\cdot10^{-4}$. The real run ends closer, at $2.3\cdot10^{-5}$. With a steady field, that floor is the gold line in the chart.

The far pole has one more thing to show. In exact arithmetic an arrow at $-n$ stays there for ever. Cut off the digits, and small errors that agree push it away. The gap grows, and within 40 steps the arrow is close to $n$. Round to nearest, and it stays within a hair of $-n$ for all 4,096 steps, although gaps grow there. The next section says how both can happen.

## One gate, seen from both sides

The bound above comes from an argument that has nothing to do with spheres. Take any rule that multiplies the gap between two runs by at most $q$, and let each step add an error of at most $\delta$. If the gap is $d$ now, one step later it is at most $qd+\delta$.

For $q<1$, there is one gap that this leaves alone:

$$d=qd+\delta\quad\Longrightarrow\quad d=\frac{\delta}{1-q}.$$

Above it the shrinking wins and below it the errors can win. Start two runs together, round one of them, and they never get further apart than $\delta/(1-q)$, however long they run (`rounding_error_uniform`). The constant can't be improved: the rule $x\mapsto qx$ with an error of $+\delta$ every time comes as close to it as you like.

So the error is bounded, and it isn't zero. The bound also gets worse as $q$ gets near 1. At $q=1$ it is gone, and errors that agree add up to $K\delta$. That is the length of the arrow again.

For $q>1$ the picture turns over. Suppose the rule multiplies every gap by at least $q$. The errors can fight back, but one step later the gap is still at least $qd-\delta$. The point where this stands still is $\delta/(q-1)$. Past it no errors of that size can stop the growth (`expanding_escape`):

$$d_K\ge q^K\Bigl(d_0-\frac{\delta}{q-1}\Bigr)+\frac{\delta}{q-1}.$$

Below that point nothing is forced. Lucky errors can keep two runs together even when the rule pulls them apart, and unlucky ones push them over the edge. That is what the two kinds of rounding did at the far pole. So $q>1$ alone doesn't mean that every small error blows up.

In [Figure 2](#figure-2) the band is the set of gaps that one step allows. For $q<1$ its upper edge crosses the diagonal at the gate. For $q>1$ its lower edge does. It is one formula, $\delta/|1-q|$, used once as a trap and once as a point of no return.

:::figure 2 banach-escape-gate q=80 d=6 g=18
alt: >-
  Two charts. In the first, a band around a sloping line shows the possible gaps one step later,
  and crosses the diagonal at a marked gate. In the second, the gap is drawn over 40 steps. It
  falls below the gate for q under 1 and leaves it for q over 1.

caption: >-
  Move $q$ through 1, with the slider or the left and right arrow keys, and watch the gate
  leave on one side and return from the other. Tap a chart, or use up and down, to set the first
  gap. *Together* lets the errors fight the growth.
:::

## A long memory in a few numbers

A step that shrinks also forgets. Take a stored number $S$, multiply it by $\lambda$ at every step and add the new input $u_t$:

$$S_{t+1}=\lambda S_t+u_t.$$

An input that is $j$ steps old is then weighted by $\lambda^{j-1}$. Every so many steps it halves again, so it soon vanishes. Many real memories fade more slowly than that. A weight like $1/j$ has no fixed time after which half is gone, and to apply it directly you would have to keep every past input.

A few fading terms with different speeds can stand in for it:

$$\frac1j\approx\sum_{m=1}^{M}c_m\lambda_m^{\,j-1}.$$

Each term needs one stored number. At every step you do $M$ multiplications with addition for the stored numbers and $M$ more to add them up, however long the past is. The stored numbers give the weighted sum of the whole past, with these weights and no further error, for any inputs and any factors $\lambda_m$. This is `expSum_recurrence_exact`.

All of the error is therefore in the $\approx$ sign, and it can be measured lag by lag. For $1/j$, over every lag from 1 to 4,096:

| Terms | Largest relative error for $1/j$ | For $1/\sqrt j$ |
|---:|---:|---:|
| 4 | $11.5\%$ | $4.4\%$ |
| 8 | $0.22\%$ | $0.059\%$ |
| 12 | $0.0026\%$ | $0.00057\%$ |

[Figure 3](#figure-3) shows why it works. Switch one term off and a dent appears at the lags where that term did the work. Together the terms hand the curve on from one to the next. There is a formula behind this, $1/j=\int_0^1\lambda^{j-1}\,d\lambda$, which writes $1/j$ as a sum over all speeds.

:::figure 3 causal-expsum-kernel beta=one m=8
alt: >-
  A chart with two logarithmic scales. A broad gold line is the target 1/j, and a thin line on
  top of it is the sum of eight fading terms, each drawn below as its own curve. A strip shows
  the error. Beside the chart is a list of the terms, each of which can be switched off.

caption: >-
  Tap a term to switch it off, or choose one with the up and down keys and press Enter. Each one
  carries its own stretch of the curve. Tap the chart, or use left and right, to read a lag.
:::

The weights and factors were found by a search that nobody has to trust. What counts is the error, checked with 256 binary digits at every lag up to 4,096. The study certifies the plain errors, and we worked out the relative ones in the table from the same weights. Beyond that the slowest term takes over and the sum falls away much faster than $1/j$.

The gate of the last section returns here. Round the stored number of a term with factor $\lambda$, and its error is bounded by $\delta/(1-\lambda)$ if $0\le\lambda<1$. The slowest of the eight terms for $1/j$ has $1-\lambda\approx2.3\cdot10^{-4}$, so that bound is more than 4,000 times $\delta$. Long memory and sensitivity to rounding come together.

## Folding a chessboard

So far the directions that shrink and the ones that don't were easy to tell apart. In a system with 64 numbers they are mixed. Symmetry can separate them before any arithmetic is done.

Write a number on each cell of an $8\times8$ board. A *rule* turns one board of numbers into another, by a $64\times64$ matrix $M$ with 4,096 entries. Suppose the rule respects the square: turn or mirror the board first and then apply it, or the other way round, and the result is the same. "Replace each number by the sum of its neighbours" is such a rule.

The square has eight symmetries, four turns and four mirrors. This group is called $D_4$. It moves each cell to at most eight places, which make up the *orbit* of the cell. There are ten orbits: four of size 4 on the diagonals, and six of size 8.

This suggests a short cut. If the numbers are equal within each orbit, the board holds only 10 different numbers. The rule keeps such boards symmetric, so on them it is a $10\times10$ matrix (`board_compression`). Have we shrunk $M$ from 4,096 entries to 100?

Only for symmetric boards. The $10\times10$ matrix says nothing about what $M$ does to the others. The [study of this group](https://github.com/Foundation-0/math0/pull/328) proves it with an example: a rule that respects the square and isn't zero, but whose $10\times10$ matrix is zero. It is `board_compression_not_faithful`, and [Figure 4](#figure-4) has it as *A blind spot*.

:::figure 4 d4-isotypic-blocks rule=near keep=ten
alt: >-
  A chessboard with a painted letter F and cells numbered by orbit. Beside it a large square
  shows a matrix in blocks of 10, 6, 6, 10, 16 and 16 along its diagonal. Two small boards compare
  the true result of the rule with the result from the blocks that were kept.

caption: >-
  Paint cells by tapping, or with the arrow keys and Enter. With *Only the 10 × 10* the two
  small boards differ, unless every orbit is all painted or all empty. *All five blocks* always
  gives the right answer.
:::

What does it take to keep all of $M$? Fold the board left to right. Every pattern is the sum of an even part, the same on both sides, and an odd part, which changes sign. Fold it top to bottom as well. That makes four kinds of pattern, and each is fixed by its values on one quarter of the board, 16 numbers.

The mirror in the diagonal sorts these further:

- **Even both ways.** The mirror keeps this kind, and splits its 16 numbers into $10$ that are symmetric in the diagonal and $6$ that change sign.
- **Odd both ways.** The same happens, with $10$ and $6$ again.
- **Odd one way and even the other.** The mirror swaps the two kinds. So $M$ must act on both in the same way, by one block of size 16.

A rule that respects the square can't mix patterns of different kinds. In a basis sorted by kind, $M$ falls apart into blocks of size $10,6,6,10$ and one of size $16$ that occurs twice. Count the entries:

$$10^2+6^2+6^2+10^2+16^2=528.$$

So 528 numbers describe any such rule completely, instead of 4,096. They can be chosen freely, so none can be spared. The first block of 10 is the orbit matrix. The other four are what the short cut lost.

## What the blocks are good for

Solving equations with an $N\times N$ matrix takes a number of operations that grows like $N^3$. With blocks, you add the cubes of their sizes. If the block of 16 is handled twice the ratio is

$$\frac{64^3}{10^3+6^3+6^3+10^3+2\cdot16^3}=\frac{2048}{83}\approx24.7,$$

and if it is handled once, since the copies are equal, it is $2048/51\approx40.2$. These are ratios of $N^3$ counts. They leave out the work of folding, and nobody has timed anything.

The blocks are also compatible with taking unknowns out, the subject of [post 6](06-tusi-couple-incentre-cones-clebsch-cut-schur-quotients.md). Split a matrix $M$ into parts $A,B,C,D$, each of which respects the symmetry, with $A$ invertible. What is left after removing the first unknowns is the Schur complement $S=D-CA^{-1}B$. It respects the symmetry too, and its blocks are $S_i=D_i-C_iA_i^{-1}B_i$. So

$$\det M=\prod_i\det(A_i)^{d_i}\,\det(S_i)^{d_i},$$

where $d_i$ is the number of times block $i$ occurs. The Lean theorem `schur_factorization_finite_group` proves this for every finite group and positive definite $M$, with complex numbers. The complex numbers matter: with real ones, some groups have blocks that don't split this way. For $D_4$ real numbers are enough (`schur_factorization_D4`).

There is one question for which the $10\times10$ short cut is safe. A *linear program* asks for the best value of a linear score under linear constraints. Suppose that neither the score nor the set of allowed points changes under the symmetry. Take any allowed point and average its eight images. The average is allowed, because the set is convex, and it has the same score.

So the best value is reached by a symmetric point, if it is reached at all, and 64 unknowns become 10 with nothing lost (`lp_optimum_on_invariants`, `board_lp_reduction`). The averaging works for every finite group. The same ten orbits fail to describe a rule and suffice to optimise a symmetric score. What was asked makes the difference.

## Pushing a swing

A pattern that keeps or loses its size is one thing. A pattern that turns brings in timing.

Take a number that fades by the factor $e^{-\gamma}$ at each step and gets a push of size $\alpha$ every $P$ steps. After many pushes it settles into a rhythm. Its size just after a push is the sum of all pushes so far, each one faded:

$$A_0(P)=|\alpha|\bigl(1+e^{-\gamma P}+e^{-2\gamma P}+\cdots\bigr)=\frac{|\alpha|}{1-e^{-\gamma P}}.$$

Wait longer between pushes and this only gets smaller. A number that only fades can count pushes, but it can't prefer a rhythm.

Now let it turn as well. Make it a complex number $z$, a point in the plane, that turns by an angle $\omega$ at each step:

$$z_{t+1}=e^{-\gamma+i\omega}z_t+\alpha\,p_t,$$

where $p_t$ is 1 when there is a push and 0 otherwise. Let a full turn take $2h$ steps, so $\omega=\pi/h$. Compare a push on every full turn with a push on every half turn, and write $r=e^{-\gamma h}$ for the fading over half a turn.

After a full turn the point is back in its old direction and the pushes add up as before. After half a turn it points the opposite way, so each push meets what is left of the last one head on:

$$A(2h)=\frac{|\alpha|}{1-r^2},\qquad A(h)=|\alpha|\,\bigl(1-r+r^2-\cdots\bigr)=\frac{|\alpha|}{1+r}.$$

Pushing half as often gives a larger swing:

$$\frac{A(2h)}{A(h)}=\frac{1}{1-r}>1.$$

Without the turning the same comparison goes the other way:

$$\frac{A_0(2h)}{A_0(h)}=\frac{1-r}{1-r^2}=\frac{1}{1+r}<1.$$

Divide one ratio by the other and the advantage of turning is

$$\frac{1+r}{1-r}=\coth\frac{\gamma h}{2}.$$

It is always above 1, and grows like $2/(\gamma h)$ when the fading is slow. This is what anyone does who pushes a swing once per swing, and what the escapement of a pendulum clock does with its small kicks. Trains of radio pulses that act on spinning nuclei are timed on a similar principle. We mean these as pictures, not as models of a clock or a scanner.

In [Figure 5](#figure-5) the full turn takes 12 steps and $\gamma=0.03$. Going from a push every 6 steps to one every 12 multiplies the size by $6.07$ when the point turns and by $0.54$ when it doesn't. The advantage is $\coth(0.09)\approx11.14$.

:::figure 5 escapement-resonance kind=turn P=12 h=6 g=3
alt: >-
  A point spirals in the plane and jumps to the right at each push. A chart shows its settled
  size against the number of steps between pushes. The curve for fading alone always falls, and the
  other one rises from h to 2h. A bar below shows the crest, which stays under the root of 3.

caption: >-
  *Push every h* makes each push fight the last. *Push every 2h* makes them agree. Choose *It only
  fades* and the order flips. Tap the chart or use the arrow keys to try any other wait.
:::

One limit is easy to miss. The full turn beats every longer wait and beats the half turn. It need not beat very short waits, because many pushes in a small part of a turn nearly agree. With $h=12$ and $\gamma=0.05$, a push at every step gives a size of $3.86$ and a push on every full turn only $1.43$. What turning gives is a preference between $h$ and $2h$, not a single best rhythm among all of them.

## Numbers on a sphere have no spikes

Long lists of numbers are awkward to store when one of them is far larger than the rest. The grid has to reach the largest, so the small ones get few steps. The usual measure is the *crest factor*: the largest size divided by the root of the mean square.

Take $3m$ numbers whose squares add to 1, a point on a sphere in $3m$ dimensions. All of the size may sit in one number. The largest is then 1 and the root of the mean square is $1/\sqrt{3m}$, so the crest can reach $\sqrt{3m}$.

Now group the numbers in threes and ask that every triple has the same length, so that each is an arrow like the needle at the start. Scale the arrows to length 1. No number is larger than 1, and the mean square is exactly $1/3$. So

$$\text{crest}\le\frac{1}{\sqrt{1/3}}=\sqrt3\approx1.732,$$

for one arrow or a million. The worst case has become smaller by the factor $\sqrt m$. The price is freedom. The arrows fill only part of the large sphere, $2m$ dimensions out of $3m-1$, so a general point has to be changed to fit.

A low crest pays off at once in rounding. Put a grid of step $1/127$ on the numbers from $-1$ to $1$, which is what signed 8-bit storage allows. Each number moves by at most $1/254$. Squared and added over a triple, that is at most $3/254^2$, while the triple itself has squared length 1. So the squared error, relative to the squared size, is below

$$\frac{3}{4\cdot127^2}=\frac{3}{64516}\approx4.65001\cdot10^{-5}.$$

The bound is never reached. For that, all three numbers would have to be odd multiples of $1/254$, so three odd squares would add to $254^2$. An odd square leaves the remainder 1 when divided by 8. Three of them leave 3, and $254^2$ leaves 4.

The gauge in Figure 5 shows the crest for one arrow. It shrinks $z$ by $1-e^{-\gamma P}$, the inverse of the most that pushes at that pace could ever add up to, and lifts the point onto a sphere by adding a third coordinate. As the point turns, the gauge can move between 1, when all three coordinates are equal in size, and $\sqrt3$, when one of them holds everything.

## What ties them together

In all of these a step multiplies something by a factor, and the size of that factor decides the fate of errors.

- **Below 1**, errors are held at $\delta/(1-q)$. That covers the arrow on its cap and each fading term.
- **Equal to 1**, nothing is repaired. That is the length of the arrow. The cure is to put it right by hand at every step.
- **Above 1**, a gap past $\delta/(q-1)$ can't be closed. Below that point, the errors decide.

The other two sections are about direction. Symmetry says which patterns can never mix, so each block can be studied by itself. The angle of a complex factor says when two pushes agree. A size alone, or a symmetric average alone, misses both.

## What is proved and what is open

*Lean* means that the Lean kernel accepted the statement. *Paper* means a proof written out in this post. Neither has been refereed, and both studies are open pull requests: [the arrow, the rounding and the fading terms](https://github.com/Foundation-0/math0/pull/329), and the study of the square linked above.

| Statement | Status |
|---|---|
| The step keeps the length and pulls towards $n$ by the factor $\rho(z)$ | Lean |
| It isn't a contraction of the sphere, and an outward error adds up to $K\delta$ | Lean |
| Cutting off digits loses $17.3\%$ by step 4,096 in one run | Exact computation |
| Rounding to nearest shows no drift in the same run | Exact computation, no theorem |
| With the length reset, the error stays within $q^K\lvert s_0-n\rvert+\delta/(1-q)$ on a cap | Lean |
| The trap at $\delta/(1-q)$ and the escape past $\delta/(q-1)$ | Lean |
| The growth by $37/17$ near the far pole | Paper, by the formula for $\rho$ |
| $M$ stored numbers give the sum of $M$ fading terms exactly | Lean |
| The errors in the table of fits, up to lag 4,096 | Exact computation |
| Ten orbits, five blocks, and the rule that the $10\times10$ matrix can't see | Lean |
| The determinant rule and the averaged linear program | Lean |
| The ratios $1/(1-r)$ and $1/(1+r)$, and $\coth(\gamma h/2)$ | Paper |
| The crest bound $\sqrt3$ and the rounding bound $3/64516$ | Paper |

The Lean files of the first study hold 217 declarations, 118 of them named as theorems in its list. Its Python checker makes 103,414 exact checks and rejects 395 statements that were made false on purpose. The second study has 424 declarations with 165 named theorems, and 673 exact checks that pass for each of three random seeds.

The mathematics is classical or elementary, and we don't claim that any of it is new. Three questions stay with us:

- Is there a proof that rounding to nearest has no drift under a changing field, or a field for which it does?
- On the cap we know that arrows get closer to $n$. Do any two arrows also get closer to each other, and by what factor?
- Which rhythms does a turning number prefer when the pushes come a little early or late?

For this post we ran both studies again, proofs and checkers alike. The tests of this page rebuild what each figure shows by a second method. For the arrow, that means all 4,096 steps in whole numbers, with nothing rounded except where the figure rounds.
