# Arithmetic of the three-block formula

**Summary.** For every odd prime $p=k+1$ the fixed-anchor counts of [ANCHORS.md](ANCHORS.md) are integers, and after removing signed symmetries they remain divisible by the order of the symmetry group. So this whole family of counting tests excludes **no** prime parameter. The theorem is proved for all odd primes and checked numerically for $p\le31$ by [`check_profiles.py`](../checks/check_profiles.py), which also shows that the same test fails at every composite $p=9,15,21,25,27$.

The cubic coefficients and their real feasibility are prior work. See the
[November cubic and SDP notes](https://github.com/1337isnot1337/solved-conjectures/tree/7c2602b564c79f0c412bf220cbe8dc68d382169c/research/bounty-continuation-2026-11-21/erdos835)
and [issue 236](https://github.com/1337isnot1337/solved-conjectures/issues/236#issuecomment-7068101460).
Here we study a different necessary test, integrality after fixing the first
block and even after dividing out the free symmetries of the other two.
The arithmetic proof is independent of whether a colouring exists.

Let $p=k+1$ be an odd prime. Work with a realizable ordered Venn profile
$n=(n_{000},\dots,n_{111})$ of three $k$-sets $A,B,C$ in a
$2k$-set, with membership bits in that order. Define
$$N=\binom{2k}{k},\quad M=\frac{(k!)^2}{\prod_u n_u!},\qquad
 g_{IJ}=\frac{(-1)^{d_{IJ}} M}{\binom{k}{d_{IJ}}},\quad
 d_{IJ}=|I\setminus J|.$$
There are $M$ ordered pairs $(B,C)$ per fixed $A$. Every $g_{IJ}$
is integral. Indeed fixing one of $I,J$ and then the other gives
$\binom{k}{d_{IJ}}^2$ choices at that distance, with equal numbers of
completions to this profile. For the four complementary pairs of binary
triples write $a_i=x_i x_{7-i}$, $0\le i\le3$, in binary index notation.
Set
$$\Delta=\sum_i a_i^2-2\sum_{i<j}a_i a_j+
       4(x_0 x_3 x_5 x_6+x_1 x_2 x_4 x_7),\qquad
 D=[x^n]\Delta^{k/2}.$$
Specify a colour for each of $A,B,C$, allowing repetitions. Put
$b_{IJ}=p\,1_{\text{equal colours}}-1$ and
$t=p^2\,1_{\text{all equal}}-1-\sum b_{IJ}$, with sums over the three
unordered pairs.

**Arithmetic theorem.** The fixed-first-block expression
$$L=\frac{M+\sum b_{IJ}g_{IJ}+t D}{p^2}$$
is always integral. If the three blocks are pairwise distinct even up to
complementation, $L$ is divisible by the order of the subgroup $H$ of
signed permutations of $B,C$ preserving both profile and specified
colours. Here a sign complements a block and keeps its colour, and $A$
is unchanged. In this case $H$ acts freely on the actual pairs since
a nontrivial stabilizer would force equal or complementary blocks or a
self-complementary block. These divisibility tests yield no prime exclusion.

## The odd-prime denominator

Use the ring of rationals with denominator prime to $p$.
There is a vector $f$ over this ring indexed by the $k$-sets for which
each $(k-1)$-set has extension sum 1. Indeed, the incidence matrix has
full row rank modulo $p$. To see the general rank statement, take weights
on the $(j-1)$-sets of $m\ge 2j$ points whose sums within each $j$-set
are zero, with $1\le j\le k$. The assertion is immediate for $j=1$.
Comparing $T+x$ and $T+y$ for two different points outside $T$ gives
zero sums on each $(j-1)$-set $T$ avoiding $x,y$ for the weights
$w(U+x)-w(U+y)$ on $(j-2)$-sets. Induction gives equality of weights
under every single exchange. The common weight vanishes since $j$ is
invertible. Thus a square maximal minor is a unit and permits solving
for $f$, which need have no positivity or Boolean properties.

Let $y=p f-1$. Then its extension sums are zero and $\sum y=0$.
For the sum over ordered triples having this exact profile we use
$$\sum_n y_I y_J=g_{IJ}\sum_X y_X^2,\qquad
 \sum_n y_A y_B y_C=D\sum_X y_X^3. \tag{1}$$
For the first identity, summing the zero extension sums shows that
$\sum_{X\supseteq T}y_X=0$ for all $|T|<k$. For a fixed $I$,
$\sum_X y_X(1+z)^{|I\cap X|}=y_I z^k$, so the sum in shell $d$
is $(-1)^d\binom{k}{d}y_I$. Multiply by the completion count above.

For completeness, the second identity follows by considering the polynomial
$$F(x)=\sum_{A,B,C} y_Ay_By_C\prod_{j=1}^{2k}x_{1_A(j),1_B(j),1_C(j)} .$$
This is invariant under determinant-one changes of variables in each of the
three binary indices. Indeed the two elementary shear derivatives in each
index sum the entries of $y$ up or down one level. Both vanish. The
downward sum is zero by definition, and the upward sum is zero because the
up and down incidence operators $U,V=U^\top$ on the Boolean lattice
satisfy $VU-UV=(2k-2r)I$ at rank $r$ by single-exchange counting,
so $\|Uy\|^2=\|Vy\|^2$ at the middle rank. These derivatives vanish
identically, hence each shear preserves the polynomial, as do the diagonal
determinant-one changes by balance. Under general invertible changes the
polynomial scales by the product of the three determinants to the power
$k$, as is seen by also scaling just one coordinate. The same is true for
$\Delta^{k/2}$, since $\Delta$ is the discriminant of the binary
quadratic $\det(s X_0+t X_1)$ formed from the two matrix slices.
Over the complex numbers every tensor with nonzero discriminant is in the
orbit of $x_{000}=x_{111}=1$, other entries zero. In fact take the two
distinct roots as a new basis of the pencil. The resulting slices are
rank one with independent left factors and independent right factors,
since otherwise the pencil would be identically singular. Basis changes in
the two remaining indices give the stated tensor. There $\Delta=1$ and
$F=\sum y_X^3$. The identity on the open orbit extends polynomially,
which proves (1).

Put $G=\sum g_{IJ}$ and $Q=\sum f_X^2$. Multiplying out the product
of the three $1+y$ entries, each divisible by $p$, gives
$$0\equiv NM+G(-N+p^2Q)+D(2N-3p^2Q)
 =N(M-G+2D)+p^2Q(G-3D)\pmod{p^3}.$$
Here $\sum f=N/p$ and the omitted cubic term is a multiple of $p^3$.
Exactly one $p$ divides $N$, and each $g_{IJ}\equiv M\bmod p$
by $\binom{p-1}{d}\equiv(-1)^d$. First reducing modulo $p^2$
therefore gives $D\equiv M\bmod p$, so the term involving $Q$
vanishes modulo $p^3$. Consequently
$$M-G+2D\equiv0\pmod{p^2}.$$
The numerator of $L$ differs from this by
$p\sum_{\text{equal pairs}}(g_{IJ}-D)+p^2 1_{\text{all equal}}D$,
which proves integrality.

## Dividing out signed symmetries

Assume no two blocks equal or complementary. Write $r$ for the rank of
the pure flip subgroup of $H$. Then $|H|=2^{r+\epsilon}$, where
$\epsilon=1$ if there is a signed swap and zero otherwise. Since $p$
is odd it suffices to treat the numerator. The term $M$ is divisible by
$|H|$ by freeness. We give the remaining details because integrality of
individual profile counts need not automatically imply this stronger test.

Write $s(u)$ for the binary digit sum. Counting factors of two in
factorials gives
$$v_2(g_{IJ})=\sum_i s(n_i)-s(k)-s(d_{IJ})-s(k-d_{IJ}).$$
Write $P=\sum_i a_i$, so $\Delta\equiv P^2\bmod 4$ and
$\Delta^{k/2}\equiv P^k\bmod 4$, even modulo 8 when $4\mid k$.

* For $r=2$ all eight cells have size $k/4$ by balance. Each $g$
  has valuation $5s(k)$ and $D$ is divisible by 8 since the
  corresponding coefficient of $P^k$ has valuation $3s(k)$.
* For $r=1$, if there is a single-coordinate flip then the profile is
  antipodally symmetric ($n_i=n_{7-i}$). Indeed the two remaining
  coordinates form a balanced two-by-two table. In any antipodally
  symmetric profile with one flip generator, the four complementary-pair
  sizes are $x,x,y,y$ in some order, since the flip permutes the
  complementary pairs without fixed points. Both $x,y>0$ because support
  on only two complementary pairs forces two coordinates equal or opposite.
  Now $k=2(x+y)$, and $d,k-d$ are either $2x,2y$ in some order or
  both $x+y$. Thus all $g$ have valuation at least $s(x)+s(y)\ge2$.
  The matching coefficient of $P^k$ has valuation
  $2s(x)+2s(y)-s(k)\ge2$, so $4\mid D$.
* The remaining $r=1$ case has simultaneous flip of $B,C$ and
  non-antipodal profile $(x,y,y,x,u,v,v,u)$, where
  $x+y=u+v=k/2$. Then $4\mid D$ since $P^k$ has zero such
  coefficient. Write $w=s(x)+s(y)+s(u)+s(v)\ge 2s(k)$.
  The two distances involving $A$ are $k/2$, so the two corresponding
  $g$'s coincide and have valuation $2w-3s(k)\ge1$.
  For $B,C$ the distances $d,k-d$ are $2(y+v),2(x+u)$,
  giving valuation at least $w-s(k)\ge1$. If there is a signed swap,
  the colours of $B,C$ agree. Then $b_{BC}=k$ is even, and the
  equal contributions involving $A$ add to a multiple of 4.
* If $r=0$ and a signed swap occurs, it is a swap, possibly followed by
  flipping both entries, since a single flip combined with a swap squares
  to a nontrivial pure flip. Thus $g_{AB}=g_{AC}$, as replacing distance
  by $k-d$ preserves $g$. Also $b_{AB}=b_{AC}$ and $b_{BC}=k$.
  To prove $2\mid D$, only an antipodal profile need be considered.
  On the four complementary pairs the signed swap transposes two and fixes
  the other two. Its transposed sizes are equal and nonzero, since otherwise
  $B=C$ or $B=C^c$. Hence the multinomial coefficient of $P^k$
  is even by the binary carry in summing these equal positive sizes.
* If $r=\epsilon=0$ no further divisibility is required.

This proves the stated test. It supplies neither a consistent assignment
of the individual pairs across different anchors nor a colouring.

## Corollary for all three blocks

For the same nondegenerate profiles the global expression $(N/p)L$ is
divisible by the order of the **full** signed permutation group preserving
profile and colours, now allowing all three labels to move. Call this
subgroup $K$ of the order-48 signed permutation group. The expression
is symmetric in the three coordinates, so any can serve as the anchor.
If the induced permutation group on three coordinates is intransitive,
choose a coordinate fixed as an unsigned coordinate. Its signed orbit has
size at most two and its signed stabilizer is exactly $H$ above. The
result follows since $N/p$ is even.

In the transitive case the signed orbit size is 3 or 6, and all colours
are equal. For $k=2$ any nondegenerate triple chooses one edge from
each of the three complementary edge pairs on four points, giving a
star or triangle. Thus $M=4$, each $g=-2$, $D=4$, and $L=0$
for equal colours. It remains to handle $3\nmid N/p$ with $p>3$.
As $3\nmid N$, doubling $k$ in base 3 has
no carry and its digits are 0 or 1. For clarity, the factorial valuation
$v_3(m!)=(m-s_3(m))/2$, where $s_3$ is the ternary digit sum, follows
by summing the counts of multiples of each power of 3. It gives the
no-carry criterion immediately for all multinomials.

A signed three-cycle exists. Squaring it if necessary gives a three-cycle
with even flip parity, and complementing some coordinates for the analysis
makes it a pure three-cycle. Indeed the sign changes can be absorbed
successively around the cycle because their product is positive. These
changes preserve $M$ and the $g$'s up to permutation. In this new
profile the three weight-one cells have common size $a$, the three
weight-two cells common size $b$, with $a+b>0$. The multinomial $M$
is a product of two multinomials on the two sides of any one coordinate,
each summing to $k$. One contains two copies of $a$ and the other
two copies of $b$. Repeated positive sizes force a carry because the
digits of $k$ are only 0 or 1. Thus $3\mid M$. Also the three $g$'s
coincide and $t=k(k-1)$ is divisible by 3. Hence $3\mid L$.
Together with the power-of-two contribution this proves the corollary.
