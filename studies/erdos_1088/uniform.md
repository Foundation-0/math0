# Distinct distances when the target size grows

Write $D(x,y)=\|x-y\|^2$ and call a set rainbow if its unordered pairs have different labels $D$. For $n\ge3$ let $s_n(d)$ be the maximum size of a rainbow-$n$-free set in dimension $d$. We prove finiteness along with the following estimate, with base-two logarithms.

$$
\boxed{\log f_d(n)\le 2^{44}n^2\sqrt d}
\qquad(d\ge1,\ n\ge3).
$$

In particular $f_d(n)=2^{o(d)}$ whenever $n=o(d^{1/4})$. For fixed $n$ the square-root exponent is [Eibl's](https://github.com/friedrich-eibl/math/blob/45febcc0d7f1b361e62dc15ebd47e13b43fed078/erdos-1088/paper/Erdos1088.tex). Section 6 of that manuscript gives $O(n^4\sqrt d+n^{n+1}\log^2(d+3))$ when both variables vary.

The difficulty with reserving one frequent distance at a time is that there may be very few points at any given distance. We can instead keep many possible distances for each unchosen point, provided different positions have disjoint sets of possibilities. Two ingredients make this work. A polynomial argument gives a distribution with small atoms on the new distances. A random partition then separates the possibilities while keeping enough points in **every** position.

## A row with many options

Let $X$ be a finite rainbow-$n$-free set. Put $h=s_n(\lfloor d/2\rfloor)$, finite by induction from $s_n(0)=1$. Use

$$
q=32n^2,\quad k=34n^2,\quad
P=\binom{d+k}{k}+\binom{d+k-1}{k-1},\quad
L=2^{2^{32} k(\sqrt{d+4}+\log(k+1))},\quad H=Lh
$$

using the [rectangle theorem](rectangles.md).

No cross matrix $D$ between two subsets of $X$ both larger than $H$ is covered by $k$ row or column functions. Indeed $D$ has rank at most $d+2$ by expansion of the square. The theorem would give a rectangle with both sides larger than $h$ where one function suffices. Its mixed differences vanish,

$$
0=D(x,y)-D(x',y)-D(x,y')+D(x',y')=-2\langle x-x',y-y'\rangle .
$$

The two spaces of differences are orthogonal, so one side lies in an affine space of dimension at most $\lfloor d/2\rfloor$.

Now take disjoint pools $A,B$ and a fixed set $S$ of fewer than $n$ points, all in $X$, with $|B|>2H$. Except for at most $H$ choices of $c\in A$, the following holds **for every** list of at most $q+\binom n2$ forbidden numbers. More than $|B|/(2P)$ points $x\in B$ satisfy

* $D(c,x)$ avoids the list,
* $D(c,x)\ne D(s,x)$ for all $s\in S$.

Otherwise take a witnessing list for each exceptional row and pad to $k-|S|$ entries, allowing repetitions or arbitrary extra numbers. Form the matrix

$$
F(c,x)=\prod_i (D(c,x)-a_i(c))\prod_{s\in S}(D(c,x)-D(s,x)).
$$

Each row is a polynomial of degree at most $k$ in $(x,\|x\|^2)$. Its space has dimension at most $P$. Indeed in the extra variable $t=\|x\|^2$ replace $x_d^2$ by $t-\sum_{i<d}x_i^2$ until $x_d$ occurs at most once, then count the two groups of monomials. This reduces the rank cost of multiplying the factors. The supports of a basis of rows together occupy at most half the columns. On the remaining columns every entry vanishes, giving a forbidden cover if there were more than $H$ exceptional rows.

## Keeping disjoint choices

Choose the points one at a time. The chosen set $S$ is rainbow. Maintain a disjoint pool for each remaining position. For each candidate $x$ in a pool, the labels from $x$ to $S$ are distinct and avoid all labels in $S$. The unions of these candidate labels for different pools are disjoint. Initially $S$ is empty.

With at least two pools left, suppose each has more than $nH$ points. Pick $c$ from one pool $A$ satisfying the row conclusion for every other pool $B$, possible by the union bound. Discard $A$ and add $c$ to $S$. All old labels of candidates in the other pools avoid the newly realised labels by disjointness. Hereafter call the labels to the previous $S$ old and the label to $c$ new.

In each remaining $B$ keep candidates whose new label avoids their own old labels and the realised labels. Give each new label class of size $b$ total weight

$$
\min\{b, |B|/(2Pq)\},
$$

split equally among its members. Total weight is at least $|B|/(2P)$. If at least $q$ classes reach the cap this follows by summation. Otherwise forbid their labels as well as all realised labels in the row conclusion. The uncapped candidates alone then suffice. Normalise to a probability distribution. Each point has mass at most $2P/|B|$ and each new label has mass at most $1/q$.

Draw one candidate independently in each remaining pool. For a pair of pools a collision between their lists must involve a new label, so its probability is at most $(2n+1)/q$ by conditioning on the other draw. Each such event shares variables with at most $2n$ others. With $\theta=1/(4n)$,

$$
(2n+1)/q\le\theta(1-\theta)^{2n}.
$$

The probability of no collisions is at least $(1-\theta)^{\binom n2}$. For completeness, condition any event on avoidance of an arbitrary subfamily of other events. Its conditional probability is at most $\theta$, by induction on the size of that subfamily. First condition on avoidance of all non-neighbours, which leaves the original probability unchanged by independence. Conditioning further on avoidance of the neighbours costs at most $(1-\theta)^{-2n}$ by the chain rule and the induction hypothesis applied one neighbour at a time. This proves the claim and positivity of the conditioning events by the same chain rule.

Independently assign each possible label to a pool. With probability $1-1/n$ keep its old owner if it has one, otherwise choose uniformly among remaining pools. In the remaining probability $1/n$ choose uniformly regardless of owner. Retain a point only if its whole list is assigned to its own pool. For any collision-free tuple the probability all its points survive is at least $(1-1/n)^{n^2}n^{-2n}$, since there are at most $n^2$ old labels and $n$ new ones, all distinct. For fixed assignments the probability of retaining the whole random tuple is the product of the retained masses. Thus some assignment gives product at least

$$
\lambda=(1-\theta)^{\binom n2}(1-1/n)^{n^2} n^{-2n}.
$$

Every factor is at most one, so every pool retains mass at least $\lambda$ and size at least $\lambda |B|/(2P)$. The invariant is restored.

## Closing the estimate

Put $M=2P/\lambda$. If $|X|>2n^2 M^n H$, split off $n$ pools of size $\lfloor |X|/n\rfloor>nM^nH$. The preceding step can be repeated until one pool remains, and any final choice completes a rainbow set. Consequently

$$
s_n(d)\le 2n^2 M^n L\,s_n(\lfloor d/2\rfloor).
$$

For $n\le d$, the cost of this step is $O(n^2\sqrt d)$. Indeed $P\le\binom{d+1+k}{k}$. For positive integers $a,b$, the binomial theorem and $\ln(1+t)\le\sqrt t$ (integrate $1/(1+t)\le1/(2\sqrt t)$) give

$$
\ln\binom{a+b}b\le a\ln(1+b/a)+b\ln(1+a/b)\le 2\sqrt{ab}.
$$

Thus $\log P\le 32n\sqrt d$. Also $\log(1/\lambda)\le 8n\log n$ from the displayed product, using $-\log(1-x)\le3x$ for $0\le x\le1/2$. Since $\log d\le 2\sqrt d$ and $\log(k+1)\le6+2\log d$, we have $\log L\le 2^{41}n^2\sqrt d$. Including $\log(2n^2)+n\log M$ gives a total of at most $2^{42}n^2\sqrt d$ per step.

For a stopping estimate in **every** dimension, a rainbow-free set of $N\ge 2n$ points has a point seeing at least $N/(2n^4)$ others at the same distance. Draw $n$ different points uniformly in order. For each pair of distinct edges expose all positions except an endpoint belonging to just one edge. The conditional chance of equality is at most the largest such multiplicity divided by $N-n+1$. Summing over fewer than $n^4$ edge pairs proves the assertion.

Restrict to those equidistant points, now on a sphere. Each further such restriction in the current affine flat drops the available dimension by at least one. Indeed the old sphere in the flat and the new sphere have different centres since the latter centre lies on the former sphere of positive radius. Subtract their equations to obtain a proper hyperplane. On it the intersection is again a sphere, a singleton or empty. Thus $s_n(d)\le 2n(2n^4)^{d+1}$, giving $\log(s_n(d)+1)\le 20d\log n\le20n^2\sqrt d$ when $1\le d<n$.

Sum the halving costs down to this stopping range. The recursion remains valid with $s_n$ replaced on both sides by $s_n+1$. The square roots sum to at most $\sqrt d/(1-1/\sqrt2)<4\sqrt d$. Since $f_d(n)=s_n(d)+1$, this proves the estimate.

## A smaller kernel for the last two points

Here is a separate local estimate. Fix a rainbow set of $\ell=n-2$ anchors $a_i$ in $X$. Let $Y$ consist of points outside it extending it to a rainbow $(n-1)$-set. Suppose $Z\subseteq Y$ has no pair $y,z$ with $D(y,a_i)=D(z,a_i)$ for the same $i$. Write $s=\binom n2-1$. Then

$$
|Z|\le (1+\ell(\ell-1)) \binom{d+s}{s}.
$$

Indeed, with $T$ the set of internal anchor labels, put

$$
B(y,z)=\prod_{t\in T}(D(y,z)-t)
\prod_i (D(y,z)-D(y,a_i))(D(y,z)-D(z,a_i)).
$$

Multiplying by $\prod_{i\ne j}(D(y,a_i)-D(z,a_j))$ gives a nonzero diagonal and zero off it on $Z$, since a collision must occur. The resulting lifted degree bound is $s+\ell(\ell-1)$, seven for $n=4$.

Instead join any two candidates sharing an anchor label. Each candidate has at most $\ell(\ell-1)$ neighbours, one possible match per ordered pair of distinct anchors by injectivity. Greedily keep a point and delete its neighbours to retain a fraction at least $1/(1+\ell(\ell-1))$. Cross-anchor coincidences are now impossible. On this subset $B$ alone is diagonal with nonzero entries and has total ordinary degree at most $2s$.

If its size exceeds $\binom{d+s}{s}$, take a nonzero vector on the subset annihilating every evaluation vector of a monomial of ordinary degree at most $s$. In every monomial of $B$ at least one side has degree at most $s$, so the quadratic form on that vector vanishes. Yet every diagonal entry has sign $(-1)^s$. This proves the claim. It bounds a set with the stated injectivity, while the pool argument handles repeated labels.

For $n=4$ these are the original lifted bound, the greedy bound and the separate five-distance ceiling of [Bannai, Bannai and Stanton](https://www.erdosproblems.com/1089). The last column requires a global distance restriction.

| $d$ | $\binom{d+8}7$ | $3\binom{d+5}5$ | $\binom{d+5}5$ |
|---:|---:|---:|---:|
|4|792|378|126|
|8|11440|3861|1287|
|15|245157|46512|15504|
|24|3365856|356265|118755|
