> Source extracts from 1337isnot1337/solved-conjectures. Copyright 2026 Repository contributors, MIT. See [license](SC_LICENSE). Relative references within extracts resolve against their linked upstream source files. Headings and selection are local.

## alladi-erdos-hoggatt-additive-partitions

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/alladi-erdos-hoggatt-additive-partitions)

# When does a saturated set determine a unique additive partition?

OpenAI Codex and Cinna Davis · 26 December 2026

## The question and the criterion

Write $`\mathbb N=\{1,2,\ldots\}`$. A partition of $`\mathbb N`$ into two classes **avoids** $`S\subseteq\mathbb N`$ if distinct integers in the same class never sum to an element of $`S`$. We identify partitions that differ only by interchanging the classes. A set is **avoidable** if such a partition exists. It is **saturated** if it is avoidable and adjoining any missing integer $`m\ge3`$ destroys avoidability. Equivalently, $`S\cup\{1,2\}`$ is maximal among avoidable sets. Neither 1 nor 2 has a representation by distinct positive summands.

Alladi, Erdős and Hoggatt asked whether every saturated set determines a unique partition and, if this fails, under what conditions uniqueness holds. See Definition 3.5 on p. 207 and the end of p. 211, <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=11>. Evans answered the first question negatively by exhibiting a saturated set with two partitions, <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=6> and <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=7>. We address the conditional question.

Start with the lengths

```math
T_0=\{0,1\}\cup\{s-1:s\in S\}.
```

Obtain $`T_{j+1}`$ from $`T_j`$ by adjoining $`2a-b`$ for every $`a,b\in T_j`$ with $`a\lt b\lt 2a`$. Write $`T=\bigcup_{j\ge0}T_j`$. This is the least set containing $`T_0`$ closed under the rule, since any two lengths in the union occur together at some finite stage.

**Theorem 1.** A saturated set $`S`$ determines a unique additive partition if and only if for every positive $`a\in T`$ there is a $`b\in T`$ with $`a\lt b\le 2a`$. In other words, for the increasing enumeration $`0=t_0\lt t_1=1\lt t_2\lt\cdots`$ of $`T`$, the condition is

```math
t_{i+1}\le 2t_i\qquad(i\ge1).
```

Every saturated set is infinite. Indeed, if $`S`$ is finite and avoidable, put $`M=\max(S\cup\{1,2\})`$. Keep the colors of the first $`M`$ integers and add a sum $`m\gt2M`$. Its distinct pairs are disjoint and each has at most one endpoint already colored. Give each pair opposite colors and fill in the remaining positions arbitrarily. This preserves every old constraint.

One can also work on sums. Start with $`S\cup\{1,2\}`$ and adjoin $`2u-v`$ whenever $`u\lt v\lt2u`$ are present, repeating the rule as above. The resulting set is $`T+1`$. The extra boundary case $`v=2u-1`$ only gives 1. The test on successive sums $`u,v`$ of this set, starting at $`u=2`$, is $`v\lt 2u`$.

## Counting the components

The additive graph $`G(S)`$ joins distinct $`x,y\in\mathbb N`$ if $`x+y\in S`$. This is the graph of Alladi, Erdős and Hoggatt, Definition 3.1 and Proposition 3.2, <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=5>. An avoiding partition is a proper two-coloring up to a global swap.

**Theorem 2.** For every infinite $`S`$, including those for which no avoiding partition exists, the least vertices of the components of $`G(S)`$ are exactly the integers in the intervals

```math
t_i\lt n\le\left\lceil\frac{t_{i+1}}2\right\rceil
\qquad(i\ge0).
```

Thus the number of components is

```math
c(S)=\sum_{i\ge0}\max\left\{0,\left\lceil
                  \frac{t_{i+1}-2t_i}{2}
                  \right\rceil\right\}.
```

A divergent sum means countably many components.

**Proof.** Give each vertex a label, allowing any alphabet. The labels form a word $`w_1w_2\cdots`$. They are constant on each component exactly when the prefix of length $`s-1`$ is a palindrome for every $`s\in S`$. Indeed, reflection in this prefix exchanges $`x`$ and $`s-x`$. A position reflected to itself imposes no restriction. The labels record equality along edges. The two colors of an avoiding partition must instead differ along edges.

Suppose the prefixes of lengths $`a,b`$ are palindromes and $`a\lt b\lt 2a`$. In the longer palindrome the first and last $`a`$ letters are identical copies of the shorter palindrome. Their overlap has length $`r=2a-b`$ and is symmetric about the center of the longer word. It is a palindrome and, as the beginning of the last copy, agrees with the prefix of length $`r`$. This is the equal-length case of Fischler's Lemma 5.2 and Remark 5.3, <https://arxiv.org/pdf/math/0501420#page=13> and <https://arxiv.org/pdf/math/0501420#page=14>.

It follows by induction on the stages that the label words are exactly those with palindromic prefixes at all lengths in $`T`$. We need no assertion that these are all their palindromic prefixes.

Now take **successive** $`a,b`$ in $`T`$. Let $`P`$ be any word of length $`a`$ satisfying all the requirements through $`a`$, starting with the empty word at 0. We describe every extension through $`b`$.

[…] 

## baek-laced-cups

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/baek-laced-cups)

# Interweaving longest cups

OpenAI Codex and Cinna Davis

## Statement

Give the triples of a finite linearly ordered set one of two colours, cup or cap. An increasing sequence is a **cup** if each consecutive triple of the sequence has colour cup. Define a **cap** in the same way. In particular, a singleton or a pair qualifies as both. Size counts vertices, and length counts edges. An $`r`$-cup has size $`r`$.

An $`(n-1)`$-cup from $`p`$ to $`q`$ is **laced** if there are cups $`A,B`$ such that $`A`$ ends at $`p`$, $`B`$ starts at $`q`$, and

```math
|A|+|B|=n-1.
```

A family of cups with respective starts $`p_r`$ and ends $`q_r`$ is **mutually interweaved** if its members can be indexed so that

```math
p_1\lt\cdots\lt p_k\le q_1\lt\cdots\lt q_k.
```

For $`k\ge2`$ this is precisely pairwise interweaving in Jineon Baek’s Definition 4.4. Sort the starts and apply the pair condition to the first and last cups to get the middle inequality. There is no disjointness requirement.

**Theorem (Baek’s Conjecture 5).** Let $`n\ge3`$ and $`k\ge1`$ be integers. If the colouring has no $`4`$-cap and no $`n`$-cup and the set has at least

```math
\binom{n-1}{2}+k
```

vertices, there are $`k`$ mutually interweaved laced $`(n-1)`$-cups.

The reference is Baek, *On the Erdős–Tuza–Valtr conjecture*, Definitions 2.1, 2.2, 4.4 and 4.5 and Conjecture 5, <https://arxiv.org/pdf/2206.04260v2#page=15>. Baek asks for equality in the size hypothesis and $`1\le k\le n`$. One may always restrict to that size. The count below shows that $`k\ge n`$ is impossible.

## Labels and ranks

Put $`u=n-2`$. The desired paths have length $`u`$. We use Baek’s slope labelling (Theorem 3.2) for the case of two labels. Give each increasing edge label 2 if it begins a cap triple, and label 1 otherwise. In a cap triple the second edge cannot begin another cap triple, since the four vertices would form a $`4`$-cap. Thus the two labels on a cap triple are 2 followed by 1.

Call an increasing path **admissible** if its labels are nondecreasing. Every admissible path is a cup, so its length is at most $`u`$. We shall use admissible paths even for the two lacing witnesses.

The following notation applies to any complete ordered graph with edges labelled 1 or 2 in which admissible paths have length at most $`u`$. At $`v`$ let $`a(v)`$ and $`b(v)`$ denote the greatest lengths of an all-1 path and an admissible path ending there. Let $`c(v)`$ and $`d(v)`$ denote the greatest lengths of an all-2 path and an admissible path starting there. A path of length zero is allowed. Concatenating at $`v`$ gives

```math
a\le b,\qquad c\le d,\qquad a+d\le u,\qquad b+c\le u.
```

Both $`a`$ and $`u-d`$ strictly increase on a 1-edge. Indeed, one can append it to an all-1 path or prepend it to any admissible path. Both $`b`$ and $`u-c`$ strictly increase on a 2-edge by the reversed argument.

A path of length $`u`$ from $`p`$ to $`q`$ has admissible lacing witnesses exactly when

```math
b(p)+d(q)\ge u-1.
```

The two witness sizes sum to their total length plus two. For sufficiency take a suffix of length $`r=\min\{b(p),u-1\}`$ ending at $`p`$ and a prefix of length $`u-1-r`$ starting at $`q`$ from paths attaining the two ranks.

## Finding one laced path

Baek describes the one-cup case after Conjecture 5. We give the induction for arbitrary edge labels, since we will use it after changing both the order and the labels.

**Lemma.** In a complete ordered graph as above, let $`u\ge1`$. If there are more than $`\binom{u+1}{2}`$ vertices, some admissible path of length $`u`$ from $`p`$ to $`q`$ has $`b(p)+d(q)\ge u-1`$.

**Proof.** When $`u=1`$ any edge works. Suppose $`u\ge2`$. The pairs $`(a,b)`$ are distinct since every edge increases one coordinate. If $`b`$ never reached $`u`$, all these pairs would lie in $`0\le a\le b\le u-1`$, which has only $`\binom{u+1}{2}`$ cells. Take the first $`q`$ with $`b(q)=u`$. If $`d(q)\ge u-1`$, any admissible path of length $`u`$ ending there suffices.

Assume $`d(q)\lt u-1`$. Delete the first vertex of each nonempty level $`b=0,\ldots,u-1`$. Every surviving $`v\lt q`$ has a deleted predecessor $`x`$ of its own level. The edge $`xv`$ has label 1, since a 2-edge would increase $`b`$. Every edge from $`q`$ to a later vertex also has label 1, since a 2-edge would extend a path of length $`u`$ ending at $`q`$.

No surviving admissible path of length at least $`u-1`$ starts at or after $`q`$. A path starting later could be prefixed by $`q`$, contradicting the bound on $`d(q)`$. A surviving path starting before $`q`$ can be prefixed by the deleted predecessor of its start, so has length at most $`u-1`$.

[…] 

## bollobas-erdos-fixed-irrational

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/bollobas-erdos-fixed-irrational)

## Why the pair matters

For a potential common neighbor $`t`$, the two quadratic expressions differ by

```math
2\alpha(j-i)\left(t-\frac{i+j}{2}\right).
```

Choose $`j-i`$ so that the coefficient of $`t`$ is very close to an integer. Modulo one, the difference then moves slowly across the circle. Center the vertices and choose the graph order so that the difference travels one and a half turns, then use the same gap at another order for two and a half turns. The last half turn samples opposite halves of the circle in the two cases. This changes the sign of the error.

For each fixed $`\eta>0`$, only $`o(p)`$ vertex differences can give an error of at least $`\eta p`$. The graph remains $`(d,o(p))`$-jumbled. The proof gives an estimate valid for all pairs and compares it with the bounds in Thomason's Theorem 5.3 and Bollobás's Theorem 13.17.

A parameter chosen separately at each order can give the uniform count for all pairs. The original paper credits Cassels with a varying rational choice. Section 6 gives varying **irrationals** that work even when their irrational limit is prescribed.
 

## burr-erdos-perturbed-sequences

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/burr-erdos-perturbed-sequences)

# Two questions of Burr and Erdős on perturbed sequences

OpenAI Codex and Cinna Davis · 26 December 2026

Stefan A. Burr and Paul Erdős ask both questions in the last paragraph before the references in *Completeness properties of perturbed sequences*, Journal of Number Theory **13** (1981), 446–455, <https://doi.org/10.1016/0022-314X(81)90036-6>. See Theorem 3.6 on p. 453 and the questions on p. 455 at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=8> and <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=10>.

## 1. Statements

Write $`\varphi=(1+\sqrt5)/2`$ and $`\mathbb N_0=\{0,1,2,\ldots\}`$. For a sequence $`s=(s_n)_{n\ge1}`$ of positive integers let

```math
P(s)=\left\{\sum_{i\in I}s_i \ \middle|\ I\subseteq\{1,2,\ldots\},\ I\text{ finite}\right\}.
```

The indices must be distinct. Their values may agree. Including the empty sum gives zero and affects neither of the following properties. A sequence is **complete** if $`P(s)`$ contains every sufficiently large integer. It is **subcomplete** if $`P(s)`$ contains $`a+d\mathbb N_0`$ for some integers $`a\ge0`$ and $`d\ge1`$. For nonnegative integer bounds $`X=(X_n)`$, an $`X`$-perturbation has $`t_n=s_n+e_n`$ with $`e_n\in\{0,\ldots,X_n\}`$. A constant in place of $`X`$ gives the same bound at each index.

**Theorem 1.** For $`0\lt\beta\lt\varphi`$, put $`X_n=\lfloor\beta^n\rfloor`$. There exists a sequence $`s`$ with $`s_{n+1}/s_n\to\varphi`$ for which no $`X`$-perturbation is subcomplete **if and only if** $`\beta\le1`$.

We prove two more general assertions.

1. For each integer $`B\ge0`$ there is such a sequence for the constant bound $`B`$.
2. Fix a real $`p>1`$. Suppose $`X_n\ge\lfloor n^p\rfloor`$ for all sufficiently large $`n`$. Every sequence with $`s_{n+1}/s_n\to\varphi`$ has an $`X`$-perturbation for which $`r+d\mathbb N_0\subseteq P(t)`$ with $`0\le r\lt d`$.

Indeed $`0\lt\beta\lt1`$ gives zero bounds, and $`\beta=1`$ gives the unit bound. For every $`\beta>1`$, $`\beta^n`$ eventually exceeds $`n^2`$. Thus the second assertion also applies at and above $`\varphi`$, beyond the range of Theorem 3.6.

**Theorem 2.** There is a subcomplete sequence $`s`$ with $`s_n=o(2^n)`$ for which no 1-perturbation is complete. One example is $`s_n=3(F_{n+2}-1)`$, where $`F_0=0`$, $`F_1=1`$ and $`F_{n+2}=F_{n+1}+F_n`$. A second example allows the larger bounds $`X_n=\lfloor\varphi^n\rfloor`$. Both examples have successive ratios tending to $`\varphi`$.

## 2. Gaps at alternating sums

We use the argument of Burr and Erdős, Theorem 3.5 on pp. 452–453, with a gap of width $`J`$. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=7>.

Suppose $`J\ge1`$ is an integer, $`t_1\ge J+1`$, $`t_2\ge t_1`$ and $`t_n\ge t_{n-1}+t_{n-2}`$ for $`n\ge3`$. Set $`U_0=0`$ and $`U_n=t_n+t_{n-2}+\cdots`$, ending at index 1 or 2. Then for every odd $`n`$,

```math
[U_n-J,U_n-1]\cap P(t)=\varnothing.
```

In fact $`G_n=t_{n+1}-U_n`$ satisfies

```math
G_0=t_1,\qquad G_1=t_2-t_1,\qquad
G_n=G_{n-2}+t_{n+1}-t_n-t_{n-1}\quad(n\ge2).
```

Hence $`G_n\ge J+1`$ for even $`n`$ and $`G_n\ge0`$ for odd $`n`$. Fix $`1\le j\le J`$. The integer $`U_1-j`$ lies strictly between 0 and the smallest term. For odd $`n\ge3`$, the target $`U_n-j`$ is less than $`t_{n+1}`$, hence less than every later term. Also

```math
U_n-j-\sum_{i\lt n}t_i
=U_n-j-U_{n-1}-U_{n-2}=G_{n-1}-j\ge1.
```

Any representation must use index $`n`$. Removing it would represent $`U_{n-2}-j`$, which proves the claim by induction.

## 3. A subcomplete sequence with no complete perturbation

Take $`b_1=1`$, $`b_2=2`$ and $`b_n=b_{n-1}+b_{n-2}+1`$ for $`n\ge3`$. Then $`b_n=F_{n+2}-1`$, and $`b_n\le 1+\sum_{i\lt n}b_i`$ for all $`n`$. This inequality ensures that the sums of each prefix fill the interval of integers from zero to its total. At each step the preceding interval and its translate by $`b_n`$ overlap or are adjacent. Consequently $`s=3b`$ satisfies $`P(s)=3\mathbb N_0`$. Its ratio limit is $`\varphi\lt2`$, so $`s_n=o(2^n)`$.

Every 1-perturbation has $`t_1\ge3`$, $`t_2>t_1`$ and

```math
t_n-t_{n-1}-t_{n-2}=3+e_n-e_{n-1}-e_{n-2}\ge1.
```

Section 2 with $`J=1`$ gives arbitrarily large missing integers. This proves Theorem 2 for the unit bound.

For the larger bound, start again with $`b_1=1`$, $`b_2=2`$, now setting

```math
a_n=\lceil\varphi^{n-4}\rceil,\qquad
b_n=b_{n-1}+b_{n-2}+a_n\quad(n\ge3),\qquad s_n=8b_n.
```

We have $`a_3=1`$, and $`b_i\ge\varphi^{i-1}`$ by induction. Thus $`a_n\le b_{n-3}`$ for $`n\ge4`$. The interval argument still applies and gives $`P(s)=8\mathbb N_0`$.

To check growth, for any recurrence of this form iteration gives

```math
b_n=F_{n-2}b_1+F_{n-1}b_2+\sum_{j=3}^n F_{n-j+1}a_j\qquad(n\ge2).
```

[…] 

## chung-erdos-graham-ulam-decompositions

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/chung-erdos-graham-ulam-decompositions)

## Why a third graph changes the answer

Start with a spanning star. Every piece of it is a star. To cut a second graph into stars, we need a set of centers meeting every edge. For instance, when $`n=3a+1`$, take $`a`$ disjoint triangles and an isolated vertex. Each triangle needs two centers. This is the example of Chung, Erdős, Graham, Ulam and Yao (1979), pp. 6–7, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=4>.

For the three-graph construction, put a cycle of length $`n-1`$ and an isolated vertex alongside the spanning star. Now the stars in every part have at most two edges. In a third graph each component with an odd number of edges forces at least one single-edge part. Many isolated edges do this efficiently, but the remaining vertices must still hold enough edges to bring the total to $`n-1`$. Counting how many vertices that takes gives the square root. The parity of the remaining edge count determines the rounding.

Chung, Erdős and Graham used triangles in place of the cycle in their 1981 construction, pp. 14–15, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=3>. The upper bounds must also handle graphs with many more edges. The proof gives a common list for every edge count and shows that one triple already forces the full family maximum.
 

## conway-croft-erdos-guy-angle-distribution

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/conway-croft-erdos-guy-angle-distribution)

# Small and nearly straight angles in planar point sets

OpenAI Codex and Cinna Davis · 26 December 2026

## The two minima

Let $`P`$ consist of $`n\ge3`$ distinct points in the Euclidean plane, no three collinear. Each unordered triple gives three angles, one at each vertex. Count them with multiplicity, so the total is $`N_n=3\binom n3=n(n-1)(n-2)/2`$. For $`0\lt\alpha\lt\pi`$, in radians, let $`f(P,\alpha)`$ count angles strictly greater than $`\alpha`$ and $`g(P,\alpha)`$ count those strictly less than $`\alpha`$. Write

```math
F(\alpha)=\lim_{n\to\infty}\min_{|P|=n}\frac{f(P,\alpha)}{N_n},
\qquad
G(\alpha)=\lim_{n\to\infty}\min_{|P|=n}\frac{g(P,\alpha)}{N_n}.
```

The two minima are separate. Each exists because the counts take finitely many integer values and configurations exist on a circle. In a uniform $`l`$-point subset, $`3\le l\le n`$, each marked angle survives with probability $`\binom l3/\binom n3`$. The expected fraction therefore equals the original fraction. Each minimum is nondecreasing in $`n`$ and bounded by one. This proves existence of the limits and allows upper constructions along subsequences.

**Theorem.** For $`0\lt\varepsilon\lt\pi/3`$ put $`k=\lceil\pi/\varepsilon\rceil`$, $`s=k-1`$ and $`M=2^k`$. Then

```math
\frac{1}{3\binom M2}\ \le\ F(\pi-\varepsilon)\ \le\ \frac{16}{3}\,4^{-k},
```

```math
\frac{1}{2k}+\frac{k}{6}\sin^2\!\left(\frac{\pi}{2k}\right)
\ \le\ G(\varepsilon)\ \le\ \frac1s-\frac{1}{3s^2}.
```

Thus, as $`\varepsilon\downarrow0`$,

```math
F(\pi-\varepsilon)=\Theta(4^{-\pi/\varepsilon}),
\qquad G(\varepsilon)=\Theta(\varepsilon).
```

These are the two orders asked for by J. H. Conway, H. T. Croft, P. Erdős and M. J. T. Guy in §9(iii), p. 143, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=7>. We follow their planar definitions on p. 137, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=1>.

## Nearly straight angles from a sequence of translations

Call an angle large if it exceeds $`\pi-\varepsilon`$. A triple contains at most one large angle. We will double a point set repeatedly without creating a large angle in any triangle that meets both copies. Each doubling multiplies the count by two while the number of triples grows by a factor approaching eight.

The translation construction for the largest angle is classical. See Erdős and Füredi, §4, <https://users.renyi.hu/~p_erdos/1983-30.pdf#page=8>, and Lim and McCann, Appendix A, <https://arxiv.org/pdf/2007.13871#page=10>. Here we start with an arbitrarily large set in place of the initial pair. We reserve one direction for all of its secants.

Measure distance between line directions modulo $`\pi`$, so it is the smaller of the angle between two rays and its supplement. Choose $`s`$ directions spaced by $`\pi/s`$. Since $`s\lt\pi/\varepsilon`$, we can choose $`\eta\gt0`$ with $`2\eta\lt\pi/s-\varepsilon`$. Lines within $`\eta`$ of different chosen directions have distance greater than $`\varepsilon`$.

In coordinates with the first direction horizontal, start with $`m`$ distinct points $`(t,\lambda t^2)`$, $`0\lt t\lt1`$, where $`0\lt2\lambda\lt\tan\eta`$. No line meets this parabola in three points. All secants have slope $`\lambda(t+t')\lt2\lambda`$, so their directions lie within $`\eta`$ of the first direction.

For each remaining direction in turn, adjoin a disjoint translate of the entire current set far enough in that direction that every segment between the copies is within $`\eta`$ of it. Indeed each such vector has the form $`Ru+v`$, with $`u`$ the chosen unit vector, $`R`$ the translation length and $`v`$ in a fixed finite difference set. The directions converge uniformly as $`R\to\infty`$. Every segment within a copy still belongs to an earlier direction interval.

In a triple meeting both copies, two points lie in the same copy. At each of these two points the internal and crossing segments have line directions separated by more than $`\varepsilon`$. This rules out collinearity and puts both angles in $`(\varepsilon,\pi-\varepsilon)`$. The remaining angle is less than $`\pi-2\varepsilon`$ by the angle sum. Induction preserves general position and confines every large angle to a copy of the initial set.

After $`s-1`$ doublings there are $`q=2^{s-1}=2^{k-2}`$ such copies. At fixed $`\varepsilon`$, send $`m`$ to infinity to get

```math
F(\pi-\varepsilon)\le
\lim_{m\to\infty}\frac{q\binom m3}{3\binom{qm}3}
=\frac1{3q^2}=\frac{16}{3}\,4^{-k}.
```

## How many triples must have a large angle?

[…] 

## csaki-erdos-revesz-excursion-coverage

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/csaki-erdos-revesz-excursion-coverage)

# When do the longest excursions cover a prescribed fraction of a random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The coverage test

Start a simple symmetric random walk at zero. Cut the first $`n`$ steps at every return to zero and keep the last piece even if the walk has yet to return. How many of the longest pieces must we take to cover a fraction $`1-x`$ of the steps for all sufficiently large $`n`$, almost surely?

This is Question 1 of Csáki, Erdős and Révész, *On the Length of the Longest Excursion* (1985), p. 367, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3>. Their Question 2 asks when the covered fraction tends to one. We deduce its answer from the fixed-fraction test.

Write $`S_0=0`$, $`S_n=\sum_{i=1}^n X_i`$, where the $`X_i`$ are independent and take the values $`\pm1`$ with equal probabilities. If the returns through time $`n`$ are $`0<t_1<\cdots<t_p\le n`$, set $`t_0=0`$ and rank the lengths

```math
t_i-t_{i-1}\quad(1\le i\le p),\qquad n-t_p
```

in decreasing order, retaining multiplicities and padding by zeros. Call them $`L_i(n)`$. Put

```math
H_k(n)=\sum_{i=1}^k L_i(n),\qquad R_k(n)=n-H_k(n),\qquad R_0(n)=n.
```

Fix any deterministic sequence $`f(n)`$ of nonnegative integers, $`n\ge1`$. A real upper limit in a sum counts the positive indices up to that limit, so we can use its floor clipped below at zero. There is no monotonicity assumption. All logarithms are natural.

For $`0<x<1`$ define

```math
a=\frac{x}{1-x},\qquad
F(t)=\int_0^1 e^{-t/u^2}\,du\quad(t\ge0),\qquad
B(s)=\int_1^\infty(e^{s/v^2}-1)\,dv .
```

Define $`\beta`$ by $`B(\beta)=1`$. The positive root is unique since $`B`$ increases continuously from zero to infinity on the nonnegative half-line. Set

```math
\rho(x)=\min_{0\lt s<\beta}\frac{F(as)}{1-B(s)},\qquad
I(x)=-\log\rho(x),\qquad
w_k(x)=k^{-1/2}e^{-kI(x)}\quad(k\ge1).
```

Section 2 shows that the minimum is attained and $`0<\rho(x)<1`$.

For each $`k\ge1`$ divide the log-time axis into intervals of length $`1/k`$ starting at zero. Count the intervals containing at least one $`\log n`$ with $`f(n)=k`$. Thus

```math
N_k=\#\{\lfloor k\log n\rfloor:n\ge1,\ f(n)=k\},
```

possibly infinite. Multiple visits of the same rank to the same interval count once.

**Theorem (Question 1).** For each fixed $`f`$ and $`0<x<1`$, almost surely

```math
\begin{aligned}
&H_{f(n)}(n)\ge (1-x)n\quad\text{for all sufficiently large }n
\\ &\qquad\Longleftrightarrow\qquad
 f(n)\ge1\quad\text{eventually}\quad\text{and}\quad
 \sum_{k\ge1} N_k w_k(x)<\infty .
\end{aligned}
\tag{1}
```

If the condition fails, $`R_{f(n)}(n)>xn`$ infinitely often almost surely. This is a strict inequality. For $`x\ge1`$ coverage holds for every count at every time.

**Nondecreasing counts.** For eventually positive, eventually nondecreasing $`f`$, the series condition in (1) is equivalent to

```math
\sum_{n\ge1}\frac{\sqrt{f(n)}}{n}\,e^{-I(x)f(n)}<\infty .
\tag{2}
```

In particular, for any fixed real $`b`$ and all sufficiently large $`n`$ take

```math
f(n)=\left\lfloor
\frac{\log\log n+b\log\log\log n}{I(x)}
\right\rfloor .
```

Coverage holds eventually almost surely exactly when $`b>3/2`$. Both $`b=0`$ and $`b=3/2`$ give infinitely many strict failures almost surely.

**Consequence (Question 2).** For arbitrary $`f`$ put $`b_j=\min\{f(n):j\le\log n<j+1\}`$ for integers $`j\ge0`$. Almost surely

```math
\frac{H_{f(n)}(n)}n\longrightarrow1
\quad\Longleftrightarrow\quad
\sum_{j\ge0}e^{-c b_j}<\infty\quad\text{for every }c>0 .
\tag{3}
```

The null set may depend on the prescribed sequence and tolerance. Section 9 derives (3) from (1). The limit test also follows from earlier results by a restart argument, detailed in the source review at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/REVIEW.md>.

Hu and Shi obtained the Brownian exponential rate $`I(x)`$ and the exact Brownian limsup at constant multiples of $`\log\log t`$ in *Shortest excursion lengths* (1999), Theorems 4.1 and 4.4, <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=14> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=15>. At multiplier $`1/I(x)`$ that limsup is $`x`$ for the uncovered fraction. A limsup equal to $`x`$ allows approach from either side. To decide eventual coverage we keep the factor $`k^{-1/2}`$ in the probability at one time and estimate how long a failure can persist. The relevant log-time interval has length $`1/k`$. It gives about $`k`$ opportunities per unit of log time on a plateau of rank $`k`$, but just one for an isolated visit.

## 2. The Brownian ratios and the rate

[…] 

## erdos-167-fan-gain

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-167-fan-gain)

# The fan-gain criterion for triangle covers

OpenAI Codex and Cinna Davis

Vamshi Jandhyala asked whether one can always choose a maximum triangle packing and a vertex set $T$ for which the gain in his equation (2) reaches $|D|$. See Section 7, page 16 of https://hexagonmath.org/pdf/2612.03499v1#page=16 .

For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain.

**The answer is no for unrestricted lists.** There are graphs with an independent set meeting every triangle in which every maximum packing and every permitted $T$ give

```math
 \sum_{x\in T}d_x-|E(B[T])| < |D|.
```

Even the largest ratio of this gain to $|D|$ can tend to zero. The independent set meeting every triangle can be made unique. The particular covers produced from these choices cost more than twice the packing number, even when their cost is counted exactly.

The construction starts with copies of a triangle-free graph of small independence ratio. Connecting edges contribute to $D$ in every maximum packing. A path of consecutive color pairs at each center forces its fan closure to contain all the incident colors of one type. This puts nearly every edge inside a copy into the conflict graph $B$. A set large enough to collect the required degree sum then pays too much for its internal conflicts.

Every example has a triangle cover as small as the packing itself. The obstruction concerns the method. [Tuza’s conjecture for arbitrary graphs](https://www.erdosproblems.com/167) remains open.

**Six colors suffice.** Fix the base edges of any maximum packing. Suppose that at each vertex outside the independent set, either its list has size at most six or at most five of the fixed edges there have at least two common list colors at their ends. There is a recoloring on exactly those edges with enough gain. The proof builds on the [five-list argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/five.md) and the [six-list count](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/six.md). The [extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/degree-five.md) gives the alternative at five incident edges.

**The first possible failure is between 7 and 46 colors per list.** The [bounded construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/forty-eight.md) first gave 48. A [pairing argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/forty-six.md) brings that number down to 46. No maximum packing in these examples permits sufficient gain, even though the maximum packing size equals the minimum cover size.

The [review of the extensions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/EXTENSION-REVIEW.md) describes the comparison with earlier work, the endpoint counts and the new bound for random pairings.

OpenAI Codex developed the construction and the ratio estimate. An independent Codex reviewer checked both and suggested the observations about the unique independent set and the exact cost. Those observations were cross-checked in the addendum. The proofs are written arguments. No external refereeing or Lean verification is claimed.

## Proof and checks

[…] 

## erdos-450-divisor-windows

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-450-divisor-windows)

# How dense can a translated divisor window be?

**Erdős 450 · Quantitative partial result · Written proof**

OpenAI Codex and Cinna Davis, 24 November 2026

Mark each positive integer with a divisor strictly between $`n`$ and $`2n`$. How much can the number of marks in a window increase if we move the window arbitrarily far from the origin? Once both $`n`$ and the ratio of the window length to $`n`$ are large, the increase is bounded by an absolute factor.

For positive integers $`n,y`$, let $`D_n(y)`$ be the largest number of marks in $`(x,x+y)`$, over all nonnegative integer starts $`x`$, divided by $`y`$. There are $`y-1`$ available integers. Put

```math
H=\min(n,y/n),\qquad \delta=1-\frac{1+\log\log 2}{\log 2}.
```

For all sufficiently large $`H`$, with absolute comparison constants,

```math
D_n(y)\asymp \frac{1}{(\log H)^\delta(\log\log H)^{3/2}}.
```

The upper bound holds even in $`(x,x+y]`$ for real $`x\ge0`$. The lower bound already holds at $`x=0`$. For example, when $`y=n^2`$ the scale is $`H=n`$, and increasing the length further leaves the order unchanged.

Let $`Y_\epsilon(n)`$ be the least positive integer from which **every** integer length satisfies $`D_n(y)\le\epsilon`$, with value infinity if no such threshold exists. For every sufficiently small positive $`\epsilon`$ and all sufficiently large $`n`$ depending on it,

```math
\log\!\left(\frac{Y_\epsilon(n)}{n}\right)
 \asymp \epsilon^{-1/\delta}\bigl(\log(1/\epsilon)\bigr)^{-3/(2\delta)}.
```

The constants here are also absolute. This determines the order of the logarithm. It gives neither a leading constant nor a uniform estimate as the tolerance approaches the period density with vanishing relative gap.

[Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-450-divisor-windows/UNIFORM-WINDOW-ORDER.md) · [Source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-450-divisor-windows/REVIEW.md)

## Where the estimate comes from

Kevin Ford obtained the order at the origin. His short-interval theorem requires a lower bound on the length in terms of the far endpoint. OpenAI Codex developed the proof in this collection by stopping at the first prime whose full power pushes the accumulated small-prime part past a cutoff. This leaves enough room to sieve both factors of a marked integer, independently of the starting point.

- Ford, Corollary 2 and Theorem 2, printed p. 372, <https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6>
- Written proof, including both estimates, <https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-450/UNIFORM-WINDOW-ORDER.md>
- Original record, <https://github.com/1337isnot1337/solved-conjectures/issues/464>

## Which question this answers

Erdős and Graham asked about the necessary length, leaving the starting-point quantifier implicit. Erdős later asked about a translate of length proportional to $`n`$. The separate question on intervals contained in $`(n^2,n^3)`$ requires a different lower bound.

- Erdős and Graham, 1980, p. 89, <https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=85>
- Erdős, 1982, pp. 70–71, <https://old.renyi.hu/~p_erdos/1982-32.pdf#page=21>
- Current problem statement, <https://www.erdosproblems.com/450>

Colin Snyder had already proved linear order in $`n`$ for fixed tolerance. His report also states the period-density criterion for a finite threshold. The November theorem quantifies the dependence on tolerance by controlling the worst translate at each length. Plasma AI treated the half-open periodic reduction in October. Open Math Agents recorded an exact finite rule for open integer windows on 27 November. Adam Henriksson's December preprint gives the same large-scale order and an explicit range of varying tolerances. The 16 December draft by mrigankswork extends the logarithmic estimate to every fixed positive relative margin above the period density.

- Snyder, <https://www.erdosproblems.com/forum/thread/450/proof-claims#proof-claim-35> and <https://www.starfleetmath.com/solutions/84485327-f75e-4876-a9de-651a67efe31a>
- Plasma AI, <https://erdosproblems.ai/wiki/research/divisor_interval_window_thresholds>
- Open Math Agents, <https://github.com/lefttosolve2/open-math-agents/pull/9481>
- Henriksson, Theorems 1 and 2, <https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-450/Erdos-450-divisor-windows.pdf#page=1>
- mrigankswork, Theorem B on T3, <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/9417bb6149711d6f189ef5883a974e6443716334/paper/erdos-450.pdf#page=14>

[…] 

## erdos-503-isosceles

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-503-isosceles)

## Construction and upper bound

Take the midpoints of the edges of a regular simplex and add its center. The midpoints alone have just two distances. In any triple containing the center the two distances from it agree. This gives $`B+1`$ points, where $`B=d(d+1)/2`$.

For the upper bound we use [Yi’s reduction](https://arxiv.org/abs/2611.05421v2) to sets with just two distances. In these dimensions the remaining case has squared distances 4 and 6 after rescaling. An arithmetic argument gives the following bound in infinitely many dimensions.

**Two-distance bound.** Let $`d=8s+2`$ for a positive integer $s$. Suppose $`0<a<b`$ are integers and $`ab\equiv2\pmod4`$. If every squared distance between distinct points of a set in $`\mathbb R^d`$ belongs to $`\{2a,2b\}`$, the set has at most $`B+1`$ points. No common sphere is required.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-503-isosceles/PROOF.md) uses a congruence modulo four to control relations between the points. In dimensions 26, 34 and 42 it leaves two possibilities, $B$ and $`B+1`$, for the maximum in the two-distance problem [Erdős 502](https://www.erdosproblems.com/502). Adding the center for problem 503 avoids the need to distinguish them.
 

## erdos-628-antiprismatic

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-628-antiprismatic)

## How the ordinary antiprismatic proof works

In a minimal counterexample, deleting the endpoints of **any** edge must lower the chromatic number by two, even when the smaller prescribed side requires more than two colours. Six edges between two triads then force at least four disjoint triads to survive every such deletion. This excludes the small transversals in the structure theorems. In the remaining ordered decomposition, counting common neighbours across each pair of consecutive triads gives incompatible bounds on the total number of vertices between them.

The proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/PROOF.md>.
 

## erdos-adjacent-gcd-permutations

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-adjacent-gcd-permutations)

## Proof and review

Sections 1–3 give the first counterexample. Section 4 gives the second. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-adjacent-gcd-permutations/PROOF.md>

Chengshuang Ji reported a universal upper bound of $`13/20`$ in 2011, <https://www.oalib.com/research/5141837>. Appendix A proves $`13/24`$. Appendix B gives finite approximations to the supremum with an error bound and proves that some permutation attains it. We do not identify a closed form for the supremum.

The source comparison and checks are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-adjacent-gcd-permutations/REVIEW.md>. OpenAI Codex developed the constructions and bounds, wrote the proof and checked the arguments in separate reviews. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-adjacent-gcd-liminf) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *A counterexample to the adjacent gcd prediction of Erdős, Freud and Hegyvári*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-adjacent-gcd-permutations>. Please credit Erdős, Freud and Hegyvári for the question, the common multiples and the finite example, <https://doi.org/10.1007/BF01994075>. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-aggregate-power-sums

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-aggregate-power-sums)

## Proofs and scope

The finite proof takes consecutive differences of the prefixes. The resulting matrix gives a logarithmic trace bound. Pairing its entries with the nonnegative Fejér kernel lets us keep the diagonal even when points coincide. The same proof works on any block with arbitrary centers, so it also bounds the sum of the prefix limsups.

- Finite proof and the rotation example, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/PROOF.md>
- Weighted minimum and unweighted asymptotic for limsups, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/SHARP.md>
- Source comparison, dependencies and review record, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/REVIEW.md>

The second proof concerns $`L_k=\limsup_{m\to\infty}|\sum_{j=1}^m z_j^k|`$. It gives the exact minimum

```math
\min_z\sum_{k=1}^{q-1}\left(1-\frac{k}{q}\right)L_k
=\frac14\sum_{r=1}^{q-1}\frac1{\sin(\pi r/q)}
\qquad(q\ge2).
```

For the **unweighted limsups**, the infimum of the total through $`n`$ is asymptotic to $`n\log n/(2\pi)`$. The sequence may vary with $`n`$. This establishes optimality of the uniform coefficient for limsups. The construction uses an initial segment whose transient maxima can affect the original suprema, so their best coefficient remains undetermined here.
 

## erdos-balog-distinct-circumradii

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-balog-distinct-circumradii)

## Proof and review

* The proof derives the inverse theorem, counts the radii and classifies the extremizers. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-balog-distinct-circumradii/PROOF.md>
* The review checks the source wording, earlier work on distances, the unrestricted unit-circle theorem and the equality cases. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-balog-distinct-circumradii/REVIEW.md>

OpenAI Codex developed the argument and checked it in separate review passes. The proof uses the unrestricted solution of Erdős Problem 104 from ThVerg's project. The circumradius result is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-balog-radii-minimum) groups the statements from this paper. Each theorem awaits a proof.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The minimum number of distinct circumradii*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-balog-distinct-circumradii>. Please credit Erdős and Balog for the questions and Elekes for the linear bound. The review identifies the unit-circle proofs and the earlier arguments about distances on a circle. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-continuum-lemniscate-area

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-continuum-lemniscate-area)

## How the proof works

The lower bound compares two functions that vanish on different sets. One is the exterior Green function of the continuum. The other is the positive part of the normalized logarithm of the polynomial's modulus. Section 4 bounds the Dirichlet energy of their difference using integrals over the polynomial sublevel. Connectedness forces each sufficiently small circle centered on the continuum to meet it. The Green function has a zero there, which controls its average on the circle.

The gradient estimate needed for this argument follows from a weak fourth-power bound for inverse derivatives, Theorem 2. A smooth truncation in the count of Binder, Ivrii, Prause and Smirnov, equation (2.10), <https://arxiv.org/pdf/2610.23853v2#page=8>, gives the endpoint in Bishop's Question 5.1, <https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7780-11512_2006_Article_BF02384499.pdf#page=16>.

For the upper bound we move part of a probability measure on a shorter interval to a new endpoint. Outside the resulting segment its logarithmic potential is positive except possibly in a disk of radius less than $`4c`$. Approximation by finite sets of roots gives the claimed area. Tzachristas proves this passage to polynomials for arbitrary compact sets in Proposition 5.2, <https://arxiv.org/pdf/2609.06050v1#page=6>. Jaime Nistal and Codex (OpenAI) used endpoint relocation for a separate degree-dependent result on the capacity-one interval, <https://conjectures.nist.al/papers/ghra-interval-lemniscate-area/paper.pdf#page=1>.
 

## erdos-contracted-zeros

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-contracted-zeros)

# Contracted zeros of orthogonal polynomials with rapidly decaying weights

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The conjecture and the two main results

How fast must a weight on the real line decay for the zeros of its orthogonal polynomials to have the arcsine distribution after rescaling? Erdős conjectured that decay faster than every $`e^{-|x|^k}`$ suffices. We construct a weight with this decay for which the contracted zeros approach the semicircle law along a subsequence. We then characterize the weights with the arcsine limit among those that are eventually monotone on each tail.

Let $`w`$ be a bounded, strictly positive measurable function on $`\mathbb R`$ with

```math
 d\mu(x)=w(x)\,dx,\qquad
 \int_{\mathbb R}|x|^r\,d\mu(x)<\infty\quad(r=0,1,2,\ldots).
```

Write $`P_n`$ for the monic polynomial of degree $`n`$ orthogonal in $`L^2(\mu)`$ to all polynomials of smaller degree, including constants when $`n\ge1`$. The positive definite inner product gives these polynomials by Gram–Schmidt. Put

```math
 u_n=x_{1,n}<\cdots\lt x_{n,n}=v_n,\qquad K_n=[u_n,v_n],\qquad D_n=v_n-u_n
```

for the zeros and their span when $`n\ge2`$. We recall the proof of reality and simplicity in §2. For $`n\ge2`$ define

```math
 t_{i,n}=\frac{2x_{i,n}-u_n-v_n}{D_n},\qquad
 \theta_{i,n}=\arccos t_{i,n},\qquad
 \nu_n=\frac1n\sum_{i=1}^n\delta_{t_{i,n}} .
```

Thus the extreme zeros go to $`-1`$ and $`1`$. All $`n`$ zeros count equally. Erdős asks for

```math
 \frac1n\#\{i:a<\theta_{i,n}\lt b\}\longrightarrow\frac{b-a}{\pi}
 \qquad (0\le a\lt b\le\pi).
 \tag{1}
```

This is equivalent to weak convergence of $`\nu_n`$ to the arcsine law

```math
 d\rho(t)=\frac{dt}{\pi\sqrt{1-t^2}},\qquad -1\lt t<1 .
```

Indeed, cosine sends the uniform law on $`[0,\pi]`$ to $`\rho`$. Interval counts imply convergence against continuous functions by a partition into short arcs, since each division point carries at most $`1/n`$ of the mass. Conversely the limiting law gives the boundary of every arc mass zero.

In *On the distribution of the roots of orthogonal polynomials* (1972), Erdős gives (1) on p. 145, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=1>, and the whole-line normalization and conjecture on p. 146, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=2>. He returns to the question on p. 150, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=6>. His pairwise orthogonality display starts at degree one. His minimum property (4) fixes the convention above, since adding any lower-degree polynomial $`S`$ to $`P_n`$ increases the squared norm by $`\|S\|_{L^2(\mu)}^2`$.

The sufficient condition in the preceding theorem of Erdős is that for each $`\varepsilon>0`$ there is an $`x_0`$ such that

```math
 |x|>x_0,\quad xy>0,\quad |y|>(1+\varepsilon)|x|
 \quad\Longrightarrow\quad w(y)\lt w(x)^2 .
 \tag{2}
```

The theorem prints $`\varepsilon<0`$. With $`\varepsilon=-1/2`$ one could take $`y=x`$, forcing $`w(x)>1`$ throughout both tails. We use the positive sign, as in the proof on p. 147, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=3>, and in V. Totik, *Erdős on polynomials*, §7, (26), <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=19>. Totik uses a non-strict distance threshold, equivalent by reducing $`\varepsilon`$. He records the conjecture separately and credits D. S. Lubinsky with reservations about it in the absence of further regularity.

The conjecture asks whether (1) follows from

```math
 w(x)=o\big(\exp(-|x|^k)\big)\quad (|x|\to\infty)
 \qquad\text{for each fixed } k>0 .
 \tag{3}
```

The sign issue does not affect (3). To see that (2) is stronger, fix $`k>0`$ and choose $`\lambda>1`$ with $`\lambda^k<2`$. On either ray put $`q(r)=-\log w(\pm r)`$. Apply (2) with $`0<\varepsilon<\lambda-1`$. By integrability there is a radius $`r_0`$ beyond its threshold with $`q(r_0)>0`$. Then $`q(r)>2q(r_0)`$ for every $`r\ge\lambda r_0`$, and $`q(\lambda r)>2q(r)`$ there. Iterating on the intervals $`[\lambda^j r_0,\lambda^{j+1}r_0)`$ gives $`q(r)/r^k\to\infty`$. In the conjecture only (3) is assumed beyond the standing hypotheses. The same weight must work at every degree.

**Theorem 1.** There is an even entire function $`Q`$, real on $`\mathbb R`$, for which $`Q''\ge2`$ on $`\mathbb R`$ and $`Q'(x)/x`$ is nondecreasing on $`x>0`$, such that $`w=e^{-Q}`$ satisfies (3) and $`0<w(x)\le e^{-x^2}`$ on $`\mathbb R`$. For $`R_1=4`$, $`R_{j+1}=R_j^3`$ and $`n_j=2^{R_j}R_j^4`$,

```math
 \nu_{n_j}\ \Longrightarrow\ \sigma,\qquad d\sigma(t)=\frac2\pi\sqrt{1-t^2}\,dt
 \qquad(-1\lt t<1).
```

In particular the conjecture is false even for a weight strictly decreasing on the positive ray. For the fixed open arc $`(\pi/3,2\pi/3)`$ the limiting fraction along these degrees is

[…] 

## erdos-faudree-rousseau-schelp-tree-splits

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-faudree-rousseau-schelp-tree-splits)

## Reading the proof

Delete $`h`$ vertices and divide the rest into two parts with no edge between them. Let $`N_h(w)`$ be the least tree order at which $`w`$ consecutive sizes of the first part are impossible. Theorem 1 gives

```math
N_h(w)=(2h+w+O(1))3^h
```

uniformly for $`h,w\ge1`$. By Theorem 2, if $`n/3^h=2h+w+O(1)`$ and a gap of width $`w`$ occurs, then for large $`h`$ the tree has three nearly equal branches at its centroid. This holds recursively through every fixed fraction below $`2/11`$ of the $`h`$ levels. Sections 2–6 prove the lower bound and this structural conclusion.

Theorem D of *The least tree order with a gap in the split sizes* determines the first order at which $`w`$ consecutive sizes can be missing. For integers $`h\ge3`$, $`w\ge1`$ and $`B_0=2h+w`$ sufficiently large,

```math
 N_h(w)=(B_0-7/6)3^h-1/2 .
```

For two width-$`w`$ gaps in one tree whose starts differ by an integer $`0\le D\le B_0/3-C`$, the least order increases by exactly $`D3^h`$, with $`C`$ absolute. The theorem describes every tree attaining that order. Corollary E counts separated starts under an order cap. The cutoffs are implicit. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/EXACT.md>.

Section 7 gives matching witnesses and the exact vertex isoperimetric peak of each complete ternary tree. Readers interested in this special case can go from the definitions and Lemma 6 directly to the proof of Theorem 3.

Sections 8–9 narrow the deficit to two adjacent possibilities for all sufficiently large orders and give an exact $`n^{O(1)}1.88^n`$-time recurrence for every order. **The general analytic determination remains open.** At order two the original definition admits no value, and the recurrence uses the vacuous extension $`f(2)=1`$.

The [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/PROOF.md) gives the inverse threshold. The [companion on the number of missing sizes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/SPECTRUM.md) treats simultaneous exclusions, the count at its critical scales and the diameter of trees close to the least obstruction. The [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/REVIEW.md) explain the conventions, prior bounds, checks by hand and limits of the result.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-faudree-rousseau-schelp-tree-splits) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use a result, cite OpenAI Codex and Cinna Davis, *Complete bipartite graphs in complements of trees* (26 December 2026), with the theorem number, <https://itsdavis.com/> and the specific version you used from <https://github.com/1337isnot1337/solved-conjectures>. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-faudree-subdivided-stars

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-faudree-subdivided-stars)

## Why fewer edges cannot work

In any host with $`m`$ edges we can meet every $`T_d`$ with at most $`\lfloor m/(d+1)\rfloor`$ vertices. Color all edges touching those vertices red. Each red matching uses a different selected vertex for each edge, and the remaining blue graph has no $`T_d`$.

The key is what can survive the deletions. A vertex may still have degree $`d`$ if all its neighbors have become leaves. This lets us count the edges needed to extend a star, even when the host has many potential centers. The proof uses the domination bound of Shan, Sohn, Yuan and Henning, Theorem 2, <https://doi.org/10.1007/s10114-009-7617-6>.

Yuan Si proved the same formula for $`t=2,\ d\ge4`$ and for $`t\ge2,\ d\ge t(t+3)/2`$ in *Size Ramsey Numbers Involving Double Stars and Brooms* (2021), Theorems 2.2.4 and 2.2.6, <https://doi.org/10.57709/23973288>. The argument here works for arbitrarily large matchings at each fixed $`d\ge3`$. We could not verify the full range of Si's 2025 article <https://doi.org/10.1142/S1793557124501365> and make no priority claim.
 

## erdos-fowler-sos-wilson-lines

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-fowler-sos-wilson-lines)

# A sharp line bound for finite linear spaces

A finite linear space has $`v`$ points and $`b\ge 2`$ lines. Each line has at least two points and every pair of points lies on exactly one line. A near pencil has a line of size $`v-1`$ and the $`v-1`$ pairs joining its points to the remaining point. To **break** a line means to replace it by the lines of any finite linear space on its own points, leaving every other line unchanged.

**Theorem 1.** Let $`n\ge 3`$ be an integer and $`v=n^2+n+1`$. Exclude near pencils, projective planes of order $`n`$, and projective planes of order $`n`$ with one line broken. Then

```math
b\ge v+2n=n^2+3n+1.
```

**Theorem 2.** Under the same exclusions, for $`n\ge 5`$ the spaces with $`b=v+2n`$ are exactly those from constructions A, B and C below, up to isomorphism. In particular, equality is possible if and only if a projective plane of order $`n`$ or $`n+1`$ exists.

**Disjoint lines.** If two lines of size $`n+1`$ are disjoint, whether or not they are longest lines, the bound of Theorem 1 holds for every $`n\ge 3`$. For $`n\ge 5`$, equality in this problem occurs precisely in construction C. It is attainable exactly when a projective plane of order $`n+1`$ exists. For $`n\ge5`$ in the absence of such a plane, the bound increases by at least one. We do not determine the minimum above the bound.

These statements address Problems 1 and 5 of Erdős, Fowler, Sós and Wilson, *On 2-designs*, pp. 141–142, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=12>. We use $`n`$ for their $`p`$. The pair axiom on p. 131 alone admits a single full line. We impose $`b\ge 2`$ as in the minimum-line discussion on p. 132, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=2>.

## 1. The constructions

Write $`q=n+1`$, so $`v=q^2-q+1`$. We use a projective plane of order $`s`$ in its usual incidence sense. Each line has $`s+1`$ points, each point lies on $`s+1`$ lines, every pair of points determines a line and every pair of lines meets in one point. There are $`s^2+s+1`$ points and as many lines, by counting from one point and dually from one line.

**A. Two broken lines.** In a projective plane of order $`n`$, break two different lines, using exactly $`q`$ lines on the $`q`$ points of each. Each replacement is a near pencil or a projective plane, as proved in Section 2. Near pencils always suffice. The two original lines share only one point, so their replacements cover disjoint sets of pairs. Each adds $`q-1=n`$ lines. Exactly $`v-2`$ lines of size $`q`$ remain and any two of them meet. A single break leaves $`v-1`$ such lines.

For B and C take an affine plane of order $`q`$. Its $`q^2`$ points have $`q+1`$ parallel classes of lines, each a partition into $`q`$ sets of size $`q`$. Lines from different classes intersect once and any two points determine a line. Deleting one line of a projective plane of order $`q`$ and all its points gives such a plane. The points of the deleted line specify the classes. Conversely, adjoin one point to all lines in each class, distinct for different classes, and put these points on one new line. This restores the projective plane axioms.

Choose $`q-1=n`$ classes. For each chosen class make a **group** of $`q`$ new points, one for each affine line of that class. For each affine point $`t`$ make a **row** of $`n`$ entries, the points representing the chosen lines through $`t`$. Use the groups and rows as lines. Pairs in a group occur there, and pairs from different groups occur in exactly one row by affine intersection. There are $`nq=v-1`$ points and $`n+q^2=v+2n`$ lines.

**B. One common point.** Put one additional point in all the groups and in no row. Each old point belongs to exactly one group. The line sizes are $`q+1`$ and $`q-1`$.

**C. One or two marked points.** Take one affine line in an unused class, or take two, one in each unused class. For each such line add a distinct point to exactly the rows indexed by its points. In the two-line case also delete any one group entry from the group and all its rows. Each chosen-direction line meets each of the specified lines once. The two specified lines, when present, meet once. These facts give pair uniqueness for the new points, and deletion preserves it on the remaining points. Even after deletion each row has size at least $`n-1\ge 2`$, so no line disappears or coincides with another. At least $`n-1`$ groups remain as disjoint lines of size $`q`$.

[…] 

## erdos-galvin-hajnal-strong-valency

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-galvin-hajnal-strong-valency)

# Strong valency and countable colorings

OpenAI Codex and Cinna Davis · 26 December 2026

In Problem 1 (1975, p. 441), every edge is an uncountable subset of $\omega_1$. If no uncountable family of edges has all pairwise intersections equal to the same singleton, is there a countable coloring with no monochromatic edge? See <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=17>.

The transversal hypothesis gives an affirmative answer. Among $\aleph_2$ functions $\omega_1\to\omega$ with pairwise countable agreement sets, one can choose a single function and refine it to a proper countable coloring. Solovay's theorem and Galvin's argument supply such functions under $V=L$, so the affirmative answer is consistent relative to ZFC alone. Woodin's consistency theorem and Máté's conditional counterexample give the other direction. The question is independent of ZFC assuming the consistency of ZFC with infinitely many Woodin cardinals.

## Which implication is new here

The key step is to turn countably many exceptional rows at each vertex into one coloring of the entire hypergraph. We discard at most $\aleph_1$ of the $\aleph_2$ rows. For a remaining row, each vertex has a countable initial segment that meets the rest of any monochromatic edge through it. Dividing $\omega_1$ into countable intervals closed under these bounds gives a second coordinate that separates two points of each such edge.

The original paper already credits Máté with the conditional counterexample. The consistency of a suitable dense ideal follows from Woodin's theorem. These results supply an upper bound on the consistency strength needed for a negative answer. Its exact strength remains unresolved here.

* [Proof of the global coloring and both consistency implications](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/TRANSVERSALS.md)
* [Sources, comparisons and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/SOURCES.md)
* [Earlier reduction to colorings of vertex links](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/LOCAL-COLORINGS.md)

The proposed Lean statement covers the transversal implication and awaits proof. Independent mathematical reviews checked both directions of the relative consistency argument.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-galvin-hajnal-strong-valency) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *Transversals and the strong valency of uncountable sets*, 26 December 2026, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/TRANSVERSALS.md>. Please credit Erdős, Galvin and Hajnal for Problem 1 and Máté for the conditional counterexample. Author links are <https://itsdavis.com/>, <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-girth-six

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-girth-six)

## How the proof works

Deleting one edge from the Heawood graph leaves a graph in which no subgraph has minimum degree three. Attach a path so that all its vertices have degree three. Any subgraph of minimum degree at least three must then contain the path and its neighbours. The choice of neighbours forces all the old vertices while keeping short cycles out.

Conversely, reversing a deletion order shows that every graph attaining $`2n-7`$ above order 14 under the induced condition contains this same starting graph as an induced subgraph. At equality the whole graph has minimum degree three. Under the literal condition, deleting an edge between vertices of degree at least four would preserve this minimum. The resulting restrictions rule out every possible final insertion.

The order bound 26 is sufficient. We do not claim it is the least possible threshold or give a complete list of orders for the induced condition.
 

## erdos-hajnal-countable-cliques

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hajnal-countable-cliques)

## What the construction embeds

In fact every uncountable set induces copies of **all** countable well-ordered red-blue graphs omitting monochromatic $`\omega+2`$. The copies preserve order, colors and nonedges. To see why this gives the required cliques, inject any countable ordinal into the natural numbers. Color a pair red when the injection increases along it and blue when it decreases. Red cliques have type at most $`\omega`$, and blue cliques are finite. This complete colored graph is therefore among the patterns that occur in every uncountable set.

We assign an ordinal to each finite monochromatic clique of at least three points. Adding a point immediately before its final pair must decrease the ordinal. A monochromatic $`\omega+2`$ would force an infinite descent. To embed a permitted graph we first prepare successive countable sets of candidates in ordinal order. We then choose the images in an enumeration with only finitely many previous choices at each step. The construction preserves enough candidates to make a choice below previously chosen points.
 

## erdos-hajnal-finite-coloring-number

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hajnal-finite-coloring-number)

## Why an order exists on every smaller subgraph

Coloring number at most $`k`$ means that the vertices can be well-ordered so that each has fewer than $`k`$ earlier neighbors. At $`k=2`$ a single edge and isolated vertices suffice. For $`k\ge 3`$ we take many copies of a countable graph of Erdős and Hajnal. Each copy has a private core and two types of leaves. Leaves in different copies can represent the same vertex.

To get the local bound, it suffices at each copy to leave all but finitely many leaves of one type until after its core. Sections 2–3 construct the sets of shared vertices using a theorem of M. Magidor and S. Shelah. For any collection of fewer than $`\aleph_{\omega+1}`$ copies, we can order the copies so that each has one type with only finitely many leaves already used. The type may depend on the copy and on the collection.

For a small vertex set, we need only the copies whose cores it meets. A shared vertex can belong to many additional copies. None of those copies contributes an edge on the chosen vertices, since every edge touches its own core.
 

## erdos-hajnal-ordinal-pentagon

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hajnal-ordinal-pentagon)

## Why five is the boundary

In ZFC, a graph on $`\alpha`$ has an independent set of type $`\alpha`$ whenever the vertices within distance three of each center admit a finite coloring. A graph omitting any one fixed odd cycle of length at least seven has this property. In the Cohen example every ball of radius two is bipartite, but some ball of radius three has infinite chromatic number.

This gives the exact list of ordinary cycle lengths for which the positive assertion is provable in ZFC, assuming consistency.

- All even lengths from four onward follow from the complete bipartite alternative of Erdős, Hajnal and Milner. See Laver, p. 116, <https://www.cs.umd.edu/~gasarch/TOPICS/ramseydegrees/LaverSca.pdf#page=22>.
- All odd lengths from seven onward follow from the radius-three theorem and the level ordering of Erdős, Faudree, Rousseau and Schelp, <https://users.renyi.hu/~p_erdos/1978-18.pdf#page=4>.
- The triangle assertion is false in ZFC by Larson, <https://doi.org/10.1007/BF02762052> and <https://people.clas.ufl.edu/jal/files/jal30g.pdf#page=150>. For the pentagon we obtain relative consistency of failure.
 

## erdos-hanani-signed-cesaro

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hanani-signed-cesaro)

## How the construction works

If the averages tend to $`t`$, so does the average of the partial sums numbered $`N+1`$ through $`2N`$. On selected intervals we make this last average close to an even integer for **every** signing. The main difficulty is to keep all the intermediate averages small for **one** signing while putting a nonzero term at every index.

The construction in Erdős and Hanani’s Theorem 4 already yields $`SC(a)=2\mathbb Z`$ without the strict growth bounds. See <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>. Another unrestricted example follows from Jaime Nistal’s sparse-pair formula, Lemma 3 of *Analytic-complete attainable sets for signed Cesàro-summable series*. The gap and term bounds are essential here. <https://conjectures.nist.al/papers/erdos-hanani-1962-problem5/paper.pdf#page=2>

* For a short example at $`\gamma=9/16`$, see §§1–2 of the proof. Sections 3–5 cover the full range, including the case without zeros. Section 6 gives a separate proof with power savings for interior exponents. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hanani-signed-cesaro/PROOF.md>
* Source comparison, earlier work and mathematical checks appear at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hanani-signed-cesaro/REVIEW.md>.

OpenAI Codex developed the constructions, wrote the proof and checked the arguments in separate review passes.
**Lean status:** complete. The results of the paper are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hanani-problem-four) groups the statements with proof placeholders.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Signed Cesàro sums under the gap and size bounds of Erdős and Hanani*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-hanani-signed-cesaro>. Please credit Erdős and Hanani for the questions and the positive endpoint, and Nistal for the earlier sparse-pair formula. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-harary-klawe-residual-graphs

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-harary-klawe-residual-graphs)

# The smallest connected residually complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

## Statement and construction

All graphs are finite, simple and undirected. A move chooses a vertex of the current graph and deletes it and all its current neighbors. Let $`m,n`$ be positive integers. A graph is $`m`$-$`K_n`$-residual if every sequence of fewer than $`m`$ moves, including the empty sequence, leaves a nonempty graph and every sequence of $`m`$ moves leaves a graph isomorphic to $`K_n`$.

**Theorem.** If $`n\gt 2m(m+1)`$, the minimum order of a connected $`m`$-$`K_n`$-residual graph is $`(m+1)(n+m)`$. The unique minimizer up to isomorphism is the Cartesian product

```math
K_{m+1}\square K_{n+m}.
```

This proves Conjecture 2 of P. Erdős, F. Harary and M. Klawe, *Residually-Complete Graphs* (1980), for each fixed $`m`$. See the definition on p. 117, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=1>, and the conjecture on p. 123, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=7>. J. Liao, G. Long and M. Li announced a general large-$`n`$ determination in 2012, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=5>. The argument below is self-contained.

Write $`r=m+1`$ and $`s=r(r-1)`$, so $`n\gt 2s`$. The product is Example 2 on p. 122 of Erdős, Harary and Klawe, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=6>. Put its vertices in $`r`$ rows and $`n+r-1`$ columns. Two distinct vertices are adjacent if they share a row or a column. This graph is connected, and each move removes one remaining row and one remaining column. After $`r-1`$ moves a single row of $`n`$ vertices survives.

It remains to classify every connected $`m`$-$`K_n`$-residual graph $`G`$ with

```math
|V(G)|\le r(n+r-1)=rn+s.
```

We first recover the rows as large cliques. The main issue is to show they all have the same size. We control the edges into each row of size at most $`n+r-1`$, then show that any smaller rows would force too many vertices in the larger ones.

## Recovering the rows

The vertices chosen in a sequence of moves form an independent set. Conversely one may choose the vertices of any independent set in any order, since the surviving graph is induced on the vertices outside all their closed neighborhoods. Every independent set of size at most $`r-1`$ extends to one of size $`r`$ by nonemptiness and one final choice from $`K_n`$. No independent set has more than $`r`$ vertices, since after $`r-1`$ choices at most one further member can lie in the surviving clique.

Fix an independent set $`A=\{a_1,\ldots,a_r\}`$. For each $`i`$, choosing $`A\setminus\{a_i\}`$ leaves an $`n`$-clique $`B_i`$ containing $`a_i`$. The cliques are disjoint. A vertex of two of them would survive all of $`A`$, contradicting maximality. There are at most $`s`$ vertices outside their union.

The vertex $`a_i`$ has no neighbors in any $`B_j`$ with $`j\ne i`$. By extending any given vertex to such an $`A`$, we see that every vertex lies in an $`n`$-clique and has degree at most $`n-1+s`$. By extending any nonadjacent pair, we also see that the pair has at most $`s`$ common neighbors. In each $`B_j`$ at least one of the pair has no neighbors.

If two cliques of size at least $`n`$ meet at $`w`$, their union lies in the closed neighborhood of $`w`$, so their intersection has size at least $`n-s\gt s`$. A nonadjacent pair in the union would have this entire intersection as common neighbors. Thus the union is a clique.

Consequently the inclusion-maximal cliques of size at least $`n`$ partition the vertices. There are at least $`r`$ by independence and at most $`r`$ since $`(r+1)n\gt rn+s`$. Call them rows $`P_1,\ldots,P_r`$ and write

```math
|P_i|=n+d_i,\qquad d_i\ge0,\qquad \sum_i d_i\le s.
```

Each vertex in $`P_i`$ has at most $`s-d_i`$ neighbors outside it. Let $`Q`$ be the graph on row indices with an edge whenever some edge of $`G`$ joins the two rows. It is connected.

## What survives in a row

A transversal of a collection of rows will mean an independent choice of one vertex from each. Every independent set $`S`$ extends to a transversal of all rows, since an independent set of size $`r`$ uses each row once. Restricting the extension, we can fill any specified additional rows.

In a row $`P_k`$ missed by $`S`$, let $`P_k(S)`$ be the set surviving the moves in $`S`$. Extending $`S`$ to a transversal of all rows except $`k`$ leaves exactly $`n`$ vertices there, so

```math
|P_k(S)|=n+e_k(S),\qquad 0\le e_k(S)\le d_k.
```

A surviving vertex in another row has at most $`e_k(S)`$ neighbors in $`P_k(S)`$, since choosing it still leaves at least $`n`$ vertices there. In particular, for $`x\notin P_i`$ put $`F_i(x)=N_G(x)\cap P_i`$. We have $`|F_i(x)|\le d_i`$, and every transversal $`T`$ of all rows except $`i`$ satisfies

[…] 

## erdos-herzog-piranian-univalent-series

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-herzog-piranian-univalent-series)

# A restriction on the exponents of univalent Taylor series

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the answer

Erdős, Herzog and Piranian constructed functions injective on the closed unit disk whose Taylor series converge uniformly but fail to converge absolutely on the unit circle. In their second example the gaps between consecutive exponents tend to infinity. On p. 75, immediately after (2), they ask whether their hypotheses force a restriction on the exponents stronger than divergence of the sum of their reciprocals. See *Schlicht Taylor series whose convergence on the unit circle is uniform but not absolute*, Pacific J. Math. **1** (1951), 75–82, <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=2>.

**Yes.** The exponents must also meet a positive proportion of the dyadic intervals along arbitrarily long initial segments. The sum of the squared moduli of the derivative's Taylor coefficients can grow by at most a fixed factor on each occupied interval. It stays constant on each empty one.

Let $`f(z)=a_0+\sum_{n\ge1}a_nz^n`$ be holomorphic and one-to-one in the open unit disk $`\mathbb D`$. Let $`E`$ be any set of positive integers containing every positive degree with nonzero coefficient. Thus we may use the exponents as listed, even if some coefficients vanish. A constant term plays no role. Write

```math
B_j=(2^j,2^{j+1}]\cap\mathbb Z,\qquad
D(J)=\#\{0\le j\lt J:E\cap B_j\ne\varnothing\},\qquad
d_E=\limsup_{J\to\infty}\frac{D(J)}{J}.
```

Here $`j,J`$ are nonnegative integers and $`D(0)=0`$. For $`J\ge1`$ set

```math
S_J=\sum_{n\in E\cap B_{J-1}}\frac1n,\qquad
R_J=\max_{0\le i\le J}\big\{J-i-16\big(D(J)-D(i)\big)\big\}.
```

The choice $`i=J`$ gives $`R_J\ge0`$. For instance, if an occupied interval immediately follows $`g`$ empty ones, its endpoint index $`J`$ satisfies $`R_J\ge g-15`$.

**Theorem 1.** Put $`K_0=64828`$. If $`\sum_{n\ge1}|a_n|=\infty`$, then

```math
d_E\ \ge\ \frac{1}{\log_2 K_0}\ >\ \frac1{16}.
```

More generally, for $`s\ge0`$,

```math
2s+d_E\log_2 K_0\lt 1
\quad\Longrightarrow\quad
\sum_{n\ge1} n^s|a_n|\lt\infty .
```

If $`\sum_{n\ge1}|a_n|=\infty`$ and $`A=\sum_{n\ge1}n|a_n|^2\lt\infty`$, then also

```math
\sum_{J\ge1} 2^{-R_J} S_J=\infty .
```

This last restriction implies $`\sum_{n\in E}1/n=\infty`$ since all the weights are at most one.

To apply the theorem, uniform convergence on the circle makes the Taylor polynomials uniformly Cauchy on the closed disk by the maximum principle. In particular $`f`$ is bounded. Change of variables on concentric subdisks, followed by integration of the power series and passage to the limit, gives

```math
\pi A=\int_{\mathbb D}|f'(z)|^2\,dx\,dy
=\mathop{\mathrm{area}}(f(\mathbb D))\lt\infty .
```

Absolute convergence at any point of the circle is equivalent to $`\sum_{n\ge1}|a_n|\lt\infty`$. Thus the source hypotheses imply all the necessary conditions above. The original reciprocal condition also follows directly by applying Cauchy–Schwarz to $`\sqrt n\,|a_n|`$ and $`1/\sqrt n`$ on finite subsets of $`E`$.

**Strictness with growing gaps.** Put $`N_k=2^{k^2}`$ and take

```math
E=\{1\}\ \cup
\ \bigcup_{k\ge2}\{N_k+1+kt:t\in\mathbb Z_{\ge0},\ kt\lt N_k\}.
```

The block in $`B_{k^2}`$ contains $`\lceil N_k/k\rceil`$ terms at most $`2N_k`$, so its reciprocal sum is at least $`1/(2k)`$. The gaps are $`k`$ within blocks and at least $`N_{k+1}+1-2N_k`$ between blocks. Yet $`D(J)\le\sqrt J`$. Theorem 1 forces absolute convergence on this set for every univalent function, even after weighting by $`n^s`$ for any $`0\le s\lt1/2`$. This proves that adding the density bound to (2) gives a strictly stronger restriction.

This set actually occurs as the exact positive support of a radius-one series injective on the closed disk. Take

```math
F(z)=z+\sum_{n\in E,\ n>1}n^{-3}z^n .
```

The perturbation has derivative bounded by $`\sum_{n\ge2}n^{-2}\lt\sum_{n\ge2}1/(n(n-1))=1`$. Integration along segments and continuity give injectivity up to the boundary. The coefficients along $`E`$ give radius one by the root test. The series converges absolutely there, as required by the obstruction.

## 2. Growth of the derivative coefficients

Set $`b_m=(m+1)a_{m+1}`$ for $`m\ge0`$ and $`H(N)=\sum_{0\le m\lt N}|b_m|^2`$. We prove, for every integer $`N\ge1`$,

```math
H(2N)\le K_0 H(N).
```

Injectivity implies that $`f'`$ never vanishes. For fixed $`z\in\mathbb D`$ the univalent function

```math
w\longmapsto
\frac{f((z+w)/(1+\bar z w))-f(z)}{(1-|z|^2)f'(z)}
```

[…] 

## erdos-interpolation-length

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-interpolation-length)

# Erdős’s question on superlevel lengths for Lagrange interpolation

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős asked how much of $`[-1,1]`$ must satisfy $`L_n(x)>c_1\log n`$ and suggested that the roots of the Chebyshev polynomial might minimize this length. For instance, take $`c_1=2/(\pi\sqrt3)`$. The Chebyshev roots give limiting length greater than one. The roots of $`T_n-1/2`$ give limiting length one. The infimum over all rows tends to $`2-2/\sqrt3`$.

The question follows the first (3) on p. 492 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=8>. The definitions are on p. 491, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=7>. The paragraph gives no explicit cutoff on the row size. We separate the eventual guarantee from the guarantee required at every size.

## 1. Statements

A row $`X`$ consists of $`n\ge1`$ distinct real nodes in $`[-1,1]`$. Put

```math
\ell_j(x)=\prod_{k\ne j}\frac{x-x_k}{x_j-x_k},
\qquad L_X(x)=\sum_{j=1}^n|\ell_j(x)|.
```

Thus the interpolation degree is at most $`n-1`$. Rows may be chosen independently. All logarithms are natural, $`|E|`$ is ordinary Lebesgue length, and $`r_+=\max(r,0)`$. Write

```math
t=\pi c_1/2,\qquad h_n(t)=(2/\pi)t\log n,\qquad
S_X(E,t)=\frac{|\{x\in E:L_X(x)\le h_n(t)\}|}{|E|}.
```

We use the weak inequality here because Erdős asks for a lower bound on the length of the **strict** superlevel. Abbreviate $`S_X([-1,1],t)`$ to $`S_X(t)`$.

**Theorem 1 (limit).** For every fixed measurable $`E\subset[-1,1]`$ of positive length and every fixed $`t\ge0`$,

```math
\lim_{n\to\infty}\inf_{\#X=n}(1-S_X(E,t))=(1-t)_+.
\tag{1}
```

The matching rows can be chosen for every sufficiently large size, with one sequence for all fixed sets $`E`$ at the chosen level. The sequence may depend on $`t`$.

**Theorem 2 (eventual guarantee).** Put $`N=n+1`$, $`B=1+\log N`$, and let $`\gamma`$ be Euler's constant. For $`n\ge n_0=10^{500}`$, every row and all $`u>0`$,

```math
|\{x\in[-1,1]:L_X(x)\le u\}|
\le\frac{\pi u}{D_N},\qquad
D_N=\log N+\gamma-\tfrac12-10^6 B^2 N^{-1/20}
>\log n+\tfrac1{100}.
\tag{2}
```

The cutoff is deliberately large. The absolute error in the denominator tends to zero. We do not assert optimality of the additive constant.

Consequently the **greatest** length guaranteed on the whole interval for every row of every sufficiently large size at $`c_1\log n`$, $`c_1\ge0`$, is

```math
(2-\pi c_1)_+ .
\tag{3}
```

Indeed (1) rules out any larger number. For $`0<c_1<2/\pi`$ the estimate (2) gives strictly more than $`2-\pi c_1`$ at each size beyond the cutoff. At zero use $`L_X\ge|\sum_j\ell_j|=1`$. Equivalently, for prescribed $`0<c_2<2`$, the largest eventual coefficient is $`(2-c_2)/\pi`$, including that coefficient itself.

**Theorem 3 (comparison over all sizes).** Write $`C_n`$ for the zeros of $`T_n`$, where $`T_n(\cos\theta)=\cos(n\theta)`$. For $`0\le t\le1`$,

```math
\sup_{n\ge1} S_{C_n}(t)=\lim_{n\to\infty}S_{C_n}(t)
=\frac2\pi\arcsin t,\qquad
F(t)=\sup_{n\ge1}\sup_{\#X=n}S_X(t)\ \ge t.
\tag{4}
```

The first value is strictly less than $`t`$ for $`0<t<1`$ by strict convexity. Thus Chebyshev fails both in the limit and when the guarantee must hold for **all** sizes. In the latter problem the length is $`2(1-F(t))`$. Section 9 gives a separate proof that the guarantee over all sizes equals (3).

We first give the examples and prove the Chebyshev comparison. Sections 5–8 prove the universal estimate. Section 9 treats all sizes with a second kernel. The source history and review are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-interpolation-length/REVIEW.md>.

## 2. A sum over perturbed angular grids

Here and below $`0\le\theta\le\pi`$. For $`0<v<\pi`$, $`v\ne\theta`$, put

```math
f_\theta(v)=\frac{\sin v}{|\cos v-\cos\theta|}.
```

This function increases to the left of the singularity and decreases to its right. Concavity of sine bounds the integral of sine between $`v`$ and $`\theta`$ below by the trapezoid area, so $`f_\theta(v)\le 2/|v-\theta|`$. Set it to zero on $`|v-\theta|<\rho`$ and use one-sided endpoint values, obtaining $`f_{\theta,\rho}`$. For $`0<\rho\le1/2`$,

```math
\mathop{\mathrm{Var}}(f_{\theta,\rho})=O(1/\rho),\qquad
\int_0^\pi f_{\theta,\rho}(v)\,dv=2\log(1/\rho)+O(1).
\tag{5}
```

Both bounds are uniform in $`\theta`$. The variation bound follows from monotonicity on the two remaining pieces and the jump sizes. For $`\rho\le\theta\le\pi-\rho`$ the integral is the logarithm of

```math
\frac{\sin^2\theta}{4\sin^2(\rho/2)(\sin^2\theta-\sin^2(\rho/2))}.
```

[…] 

## erdos-irregular-path-hosts

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-irregular-path-hosts)

# Induced embeddings in path irregular graphs for each even length

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question

A connected graph is $`k`$-path irregular if the endpoints of each path of exactly $`k`$ edges have different degrees in the graph. Throughout, graphs are finite and simple. The vertices of a path are distinct. The path may have chords, and its endpoints may also be joined by a shorter path.

In *K-Path Irregular Graphs*, Congressus Numerantium **65** (1988), 201–210, Y. Alavi, A. J. Boals, G. Chartrand, O. R. Oellermann and P. Erdős ask which even integers $`k\ge2`$ allow every graph to occur as an induced subgraph of a $`k`$-path irregular graph. See Problem 3 on p. 209, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=9>.

**Theorem.** Every even integer $`k\ge2`$ works. For each such $`k`$ and each graph $`G`$ there is a connected graph $`H`$ containing $`G`$ as an induced subgraph such that every path of length $`k`$ in $`H`$ has endpoints of different degrees in $`H`$.

For $`k=2t`$ with $`t\ge2`$, we can require the same $`H`$ to be $`\ell`$-path irregular for every length in

```math
S_t=\{2t\}\cup\{\ell\ge1:\ \ell\text{ is odd and }\ell\le 3t-2\}.
```

For example, $`S_2=\{1,3,4\}`$ and $`S_3=\{1,3,5,6,7\}`$. We prove this assertion first. Section 4 recalls the theorem of Alavi, Chartrand, Chung, Erdős, Graham and Oellermann for $`k=2`$.

## 2. Growing the trees

Adjoin one vertex to $`G`$ and join it to every vertex of $`G`$. This gives a connected graph $`B`$ even when $`G`$ is empty. Number its vertices $`b_1,\ldots,b_N`$, where $`N=|V(G)|+1`$. We attach a rooted tree to each $`b_i`$, using $`b_i`$ as its root. Each new vertex has a single parent. There are no other new edges.

Give each vertex whose depth is a multiple of $`t`$, including each root, a positive integer called its *rank*. The rank of a vertex will prescribe the degrees of its descendants exactly $`t-1`$ steps below it. For example, when $`t=2`$, all children of a vertex of rank 3 will have degree 3. Each of those children will in turn have two children, of ranks 1 and 2.

Grow the trees in order of increasing depth, starting with the roots at depth zero. Write $`d(x)`$ for the degree we prescribe for $`x`$ in the finished graph.

* Give $`b_i`$ rank $`i`$ and degree $`N+i`$. Add $`N+i-\deg_B(b_i)`$ children to it. This number is at least $`i+1`$.
* Call depths $`jt-1`$ with $`j\ge1`$ the *special levels*. For each vertex $`x`$ on a special level, go up $`t-1`$ edges and set $`d(x)`$ equal to the rank found there.
* At every other positive depth, give each vertex a degree greater than $`2N`$, using the next unused integer each time across all the trees.
* Each nonroot vertex $`x`$ gets $`d(x)-1`$ children. If $`x`$ is on a special level and $`d(x)=q`$, give these children distinct ranks $`1,\ldots,q-1`$. For $`q=1`$ there are no children.

Thus a rank is assigned when its vertex is created. The degree of a nonroot vertex with a rank comes from the third rule. In particular the rank and the degree of that vertex play different roles.

Every level is finite by induction. Along a downward path, a vertex of rank $`q`$ can have only smaller ranks exactly $`t`$ steps below it. Indeed the parents of those vertices have degree $`q`$. Hence at depth $`jt`$ each rank is at most $`N-j`$. No vertex reaches depth $`Nt`$, since all ranks are positive. This proves finiteness, and the child counts realize every prescribed degree. The result is connected and simple, and no edge between two vertices of $`G`$ has changed.

## 3. Paths between vertices of equal degree

Take distinct vertices $`x,y`$ of equal degree. Both must be on special levels. Their degrees are at most $`N`$, whereas all degrees off those levels are greater than $`N`$ and occur only once.

Go up $`t-1`$ edges from $`x`$ and from $`y`$ to vertices $`u`$ and $`v`$, respectively. These two vertices have the same rank.

**Different trees.** Every path from $`x`$ to $`y`$ goes through the two roots. Its portion in $`B`$ has positive length. Since different roots have different ranks, at least one of $`u,v`$ has depth at least $`t`$. The path therefore has length at least

```math
(t-1)+(2t-1)+1=3t-1.
```

This bound applies to every choice of route in $`B`$.

**One tree.** The only way out of the tree is through its root. A path leaving it and returning would repeat the root. Thus the unique tree path is the only path to check.

[…] 

## erdos-kleitman-maximal-unions

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-kleitman-maximal-unions)

## Why the colors matter

In a two-family representation call a set red or blue if it belongs exclusively to the first or the second family, respectively. Maximality implies that blue sets are exactly those comparable by inclusion to no red set. Complementation swaps red and blue. After a short preliminary description of the two families, a carefully chosen coordinate lets us recover the union from red membership on one side of the cube and a small number of further bits.

For the lower bound we need choices that remain visible after recoloring. We keep $`k`$ disjoint sets in the collection, one for each color up to relabelling. Other sets block unwanted colors at the places where we make choices. With two colors this yields many pairs of candidates, of which exactly one can remain. With three colors we arrange triples in which any two candidates can remain and the third is then excluded. Each triple records one of three outcomes.
 

## erdos-lemniscate-component-deficit

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-lemniscate-component-deficit)

## Why parity matters

Suppose the most populated open component contains $`M`$ zeros, counting multiplicities. Section 2 shows that the numbers of zeros on the two ovals differ by at most a constant times $`M^2/n`$. In odd degree this difference cannot vanish. Hence a single component accounts for at least $`\sqrt n/100`$ zeros.

For the matching construction we prescribe a logarithmic potential that is positive except on a short arc of each oval. We divide each circle in the $`Q`$ coordinate into arcs of unit mass and put a zero at each mean angle. This choice cancels the linear term in the discretization error. It leaves a strict barrier $`|P|>1`$ around every zero except for $`O(\sqrt n)`$ of them.
 

## erdos-lemniscate-integral-maximum

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-lemniscate-integral-maximum)

## How to find the maximum

Put $`J(a)=I(z^n+a)/\pi`$ for real $`a\ge0`$. The equation

```math
(n+2)\pi J(a)=\int_0^{2\pi}|e^{i\theta}-a|^{2/n-2}\,d\theta
```

has just one solution $`a_n`$ in $`(0,1)`$. The answer is $`\pi J(a_n)`$. Equation (6) of the proof gives another way to find the radius using only unweighted areas.

For any Borel set, its preimage area under $`P`$ is an average of its preimage areas under $`z^n+b`$. The same probability measure on $`b`$ works for every set. Consequently $`I(P)/\pi`$ is an average of $`J(|b|)`$. Unless $`P`$ is a translated power plus a constant, the measure gives zero mass to every circle, including the one where $`J`$ is largest.

All maximizers have connected sublevel sets, even if we drop connectedness from the hypotheses. The general minimum under the connectedness condition remains open here.
 

## erdos-linial-moran-dihedral-displacement

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-linial-moran-dihedral-displacement)

## Proof and review

* The proof derives the two alternatives in §§1–3, bounds the last exceptional length in §§4–7, constructs matching circles and counts exceptions in §8, and gives the exact test in §9. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-linial-moran-dihedral-displacement/PROOF.md>
* The review checks the earlier predictions, the deletion argument, the constants and the algorithm. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-linial-moran-dihedral-displacement/REVIEW.md>

OpenAI Codex developed the written proof and checked the arguments in separate review passes. There has been no Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-linial-moran-displacement-threshold) groups the statements from this paper. Each theorem awaits a proof.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *The exceptional lengths for maximum displacement under rotation and reversal*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-linial-moran-dihedral-displacement>. Please credit the original papers for their questions, bounds and algorithms, and the specific source of any numerical values you use. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-lovasz-simmons-straus-line-crossings

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-lovasz-simmons-straus-line-crossings)

## How the proof uses three cuts

Average the numbers of crossings of two lines. An edge that has just one endpoint changing sides contributes a half. In one count this leads to subtracting half the sum of the degrees of the vertices changing sides. A second count with one more line gives the same degree term with a plus sign. Its proof tracks edges incident to vertices that change sides twice.

We choose three oriented lines so the vertices changing sides at the first step are disjoint from those changing at the second. The degree sum between the first and last lines then equals the other two sums combined. This lets us cancel all three terms. Choosing the two change sizes separately makes the final box sizes differ by at most one, even when $`n`$ is odd.

The proof includes the splitting argument of Alon and Perles and derives the needed case of J. G. Ceder’s six-sector partition, Theorem 3, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3>. It also gives the passage from continuous masses to cuts avoiding every vertex.
 

## erdos-loxton-chain-sums

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-loxton-chain-sums)

## How the proof works

Start with $`m`$ and divide out its prime factors one at a time. Sum the $`h`$ resulting quotients, including 1. Group the primes into intervals $`(t,2t]`$ and use the intervals from left to right. When two orders first differ, the smaller prime gives the larger sum. Permuting within the intervals gives enough different sums to answer the question.
 

## erdos-moser-bilevel-subgraphs

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-moser-bilevel-subgraphs)

## How the constant arises

We build complete bipartite components in decreasing order of the size of their small side. A vertex already used on a large side may move to a later small side. This rule lets us estimate how many edges can run between classes of vertices used at different stages. The key inequality $`z^2\exp(-z)\le4/\mathrm e^2`$ is sharp only at $`z=2`$. A star set aside at the outset fills the gap when the next whole component would overshoot the requested edge count.

The equality case also explains the shape of graphs near the minimum. If the longest initial interval of attainable counts ends at $`(c+o(1))Xh`$, then $`(\sqrt2\,\mathrm e+o(1))X`$ vertices span all but $`o(m)`$ edges. Within this set the edge density is $`\mathrm e^{-2}+o(1)`$ between any two subsets of positive limiting relative size.

For graphs with a prescribed number $`n`$ of vertices, including isolates, suppose $`2m/n^2\to p`$ with $`0\lt p\lt1`$. The largest guaranteed exact count is $`(F(p)+o(1))n\log n`$, where

```math
F(p)=
\begin{cases}
\mathrm e\sqrt p/2 & 0\lt p\le\mathrm e^{-2},
\\ 1/\log(1/p) & \mathrm e^{-2}\le p\lt1.
\end{cases}
```

A deterministic polynomial-time construction attains the leading term in both settings. It finds an exact requested count up to its guarantee using counts of common neighbors.
 

## erdos-nathanson-squarefree-partitions

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-nathanson-squarefree-partitions)

## How to make both parts work

Choose a sparse sequence of sums. At each chosen sum, test one part by prescribing exactly which old summands can still participate after an exchange. Set aside fresh pairs that give the other part representations of that same sum. Every exchange that should destroy the basis property then has infinitely many witnesses.

At all other sums, both parts must keep representing every sufficiently large integer after any fixed finite deletion. The proof first chooses where the prescribed points will be. It then splits the remaining pairs of each chosen sum by independent fair coins. An estimate of Erdős and Nathanson bounds the chance of missing any other sum. The locations of the prescribed points ensure these bounds have finite sum.

Theorem 2 gives a criterion for more general sets of summands $`X`$ and infinite target sets $`U`$. Let $`r(n)`$ count pairs $`x<y`$ in $`X`$ with $`x+y=n`$. Under $`\sum_{n\in U}(3/4)^{r(n)}<\infty`$, the partition exists exactly when every finite $`H\subseteq X`$ admits arbitrarily large $`w\in U`$ with $`w-H\subseteq X`$. The same condition characterizes existence of the basis alone.

OpenAI Codex developed the simultaneous construction and wrote the proof. Separate OpenAI Codex reviews examined the underlying partition argument and its sources. The existence theorem is [proved in Lean](FORMALIZATION.md). There has been no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/PROOF.md>
- Mathematical review and the shorter argument for the basis alone · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/REVIEW.md>
**Lean status:** complete. The theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-nathanson-squarefree-partitions) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Infinitely oscillating partitions of the squarefree integers* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Nathanson for the questions and the results of theirs you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-ney-random-intervals

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-ney-random-intervals)

# Crossings of the origin in the one-sided Erdős–Ney interval model

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the crossing criterion

Erdős and Ney asked how many intervals cross the origin in Question 2′ of *Some Problems on Random Intervals and Annihilating Particles*, Annals of Probability **2** (1974), 828–839, <https://doi.org/10.1214/aop/1176996551>. We answer the almost sure finite-or-infinite question of their Section 5 for the one-sided model and give an asymptotic count in the infinite case. The model and question are on pp. 828–829, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=2>.

Site $`i\in\mathbb Z`$ represents $`[i,i+1)`$. A white interval extends its left end by one with probability $`p`$, a black interval with probability $`q`$. Throughout the proof

```math
0\lt q\lt p\le1.
```

The choices are independent at distinct boundaries and fresh at each integer step. All moves are simultaneous. Equivalently, each site whose right neighbour has a different colour takes that neighbour's old colour with the probability for that colour. Other sites keep their colour. A run of length one translates if both its ends move. It vanishes if its right end alone moves.

Write $`C(t)`$ for the number of changes of colour at site zero in steps $`1,\ldots,t`$. This is the crossing interpretation by changes of state on p. 829. The initial colours at $`i\ge0`$ are independent with white probabilities $`u_i\in[0,1]`$ and are independent of the updates. Sites to the left have no influence on site zero. The original proof uses independence of initial colours in its block estimates on pp. 831 and 837, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=10>.

Set

```math
R=\frac pq,\qquad
\theta=\frac{q(1-p)}{p(1-q)},\qquad
\rho=1-\theta=\frac{p-q}{p(1-q)},\qquad b_i=\rho u_i.
```

Let $`T_a(k)`$ be the number of independent Bernoulli trials of parameter $`a`$ through the $`k`$th success. Use independent trial sequences for the two waiting times in the next probability. For integers $`1\le i\lt j`$ put

```math
\begin{aligned}
h(i,j)&=\Pr\bigl(T_q(i+1)\lt T_p(j)\bigr),
\\ w_i&=\sum_{j>i} b_i b_j\left(\prod_{i\lt k\lt j}(1-b_k)\right)h(i,j),
\\ W(t)&=\sum_{1\le i\le t} w_i,\qquad W(\infty)=\sum_{i\ge1}w_i .
\end{aligned}
\tag{1}
```

The empty product is one. The coefficients before $`h(i,j)`$ sum over $`j`$ to at most $`b_i`$, by telescoping.

**Theorem 1.** For every such profile the following conclusions hold almost surely.

- If $`W(\infty)\lt\infty`$, there are only finitely many changes. The final colour is black when $`\sum_i u_i\lt\infty`$ and white when $`\sum_i u_i=\infty`$.
- If $`W(\infty)=\infty`$, each colour occurs arbitrarily late and
  $`C(t)\sim 2W(t)`$.

This includes **every deterministic colouring** by taking $`u_i`$ equal to zero or one. For any random initial colouring independent of the dynamics, condition on that colouring and use its zero-one sequence in (1). The resulting test can depend on the realised sequence. Marginal probabilities alone need not suffice for dependent colours.

The strict inequality in (1) compares the departure of the last white site of one growing interval with the arrival of the first white site of the next. Ties leave no black time. The main issue is that the two intervals can meet before reaching the origin. We prove that the independent comparison in (1) still gives the right sum, with summable errors across dyadic scales.

### The logarithmic threshold

Erdős and Ney proved infinitely many crossings under $`\sum_i u_i=\infty`$ and an upper bound $`a\log\log i/i`$ with $`a\lt q/p`$. They proved finiteness for a lower bound of the same form with a sufficiently large constant. See pp. 830 and 839, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=12>. All profile bounds here are eventual and all logarithms are natural. Define

```math
a_* = \frac{1}{\rho\log R}.
```

**Theorem 2.** If $`u_i=O(\log\log i/i)`$, crossings occur infinitely often almost surely exactly when

```math
\sum_{i\ge3} b_i\exp\left(-\sum_{i\lt k\le Ri} b_k\right)=\infty .
\tag{2}
```

In particular, suppose $`a>0`$, $`c\in\mathbb R`$ and

```math
u_i=\frac{a\log\log i+c\log\log\log i+O(1)}{i}.
\tag{3}
```

There are infinitely many crossings almost surely precisely when

```math
a\lt a_*\qquad\text{or}\qquad a=a_*\ \text{ and }\ c\le 2a_* .
```

Otherwise the origin eventually stays white almost surely. At the pure critical profile $`u_i=a_*\log\log i/i`$ for all sufficiently large $`i`$,

```math
C(t)\sim \frac{(\log\log t)^2}{\log R}\qquad\text{almost surely}.
\tag{4}
```

[…] 

## erdos-polynomial-sampling

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-polynomial-sampling)

## Why the restriction on the zeros matters

An unrestricted monic polynomial could use $`z^n`$, with sampled modulus one everywhere. To keep the zeros on the circle, we remove a phase from the polynomial values. The remaining data are real. Lagrange interpolation expresses the leading coefficient as a sum of planar vectors with these real multipliers.

At a maximum, the signs follow from projecting onto the direction of the sum. The resulting real function changes sign in all but one sample gap. This supplies the full degree's worth of zeros on the circle and turns a bound on a coefficient into an attained minimum.

For any distinct samples and positive weights the proof gives the exact weighted minimum and all minimizing polynomials. Every weighted modulus reaches the maximum. A separate argument shows that the regular polygon is also uniquely optimal for every symmetric norm of the sample magnitudes, including the sum of the $`k`$ largest. For unnormalized $`\ell^1`$ and $`\ell^2`$ the sharp values are $`N`$ and $`\sqrt{2N}`$.
 

## erdos-prescribed-critical-points

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-prescribed-critical-points)

## How to choose the integration constant

Once we fix the derivative, the only choice is the constant in a primitive $`F-C`$. If we require $`C=F(0)`$, a result of P. B. Borwein, W. Chen and K. Dilcher gives the sharp uniform radius 2, <https://doi.org/10.4153/CJM-1995-004-1>. For example, $`F(z)=(z-1)^4/4`$ gives a root at 2 with this choice. Taking $`C=0`$ instead puts all four roots at 1.

For $`n\ge3`$ we compare $`F(z)-C`$ with $`F(z)-F(z/3)`$. The latter has all its roots strictly inside the required circle. As $`z`$ runs around the circle, each point gives a disk of possible constants $`C`$ for the comparison. A bound on chords of the smaller circle shows that all these disks have a common point. Rouché’s theorem then gives the same root count for $`F-C`$.
 

## erdos-purdy-isosceles-triangles

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-isosceles-triangles)

## Proofs and review

* The standalone three-dimensional proof derives the circle and axis from the triangle count and constructs the optimal heights and angles. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/PROOF.md>
* The companion proves the formulas for every fixed $`d\ge3`$, including the bounded integer search and the change of counting convention. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/DIMENSIONS.md>
* The review traces the earlier constructions and checks the hypotheses, counts and equality arguments. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/REVIEW.md>

OpenAI Codex developed the written argument and checked its components in separate mathematical and source reviews. No Lean verification or external refereeing is claimed.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-purdy-isosceles-space](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-isosceles-space) · [erdos-purdy-isosceles-higher-dimensions](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-isosceles-higher-dimensions)

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *The maximum number of isosceles triangles in space*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-purdy-isosceles-triangles>. Please credit Erdős and Erdős–Purdy for the question and spatial lower bound, Lenz, Erdős and Oppenheim for the orthogonal constructions, Swanepoel for the predecessor map and Motzkin–Straus for the graph inequality. See the review for related work. Author profiles are at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-purdy-spherical-triangles

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-spherical-triangles)

## Reading the proof

The proof counts pairs of triangles with a common site. Keeping their two other pairs of sites in common partition classes reduces the number of surfaces and points in a four-dimensional incidence problem. The main exception occurs when a curve of shared sites causes a differential test to fail for many pairs. Rotation symmetry and a cubic equation for the triangle scale control that exception.

* The complete argument and the lower-bound example are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/PROOF.md>.
* The source comparisons and the state of mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/REVIEW.md>.

This research note contains a written proof. It has no Lean formalization. It makes no claim about the exact maximum for unrestricted point sets in higher dimensions.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-spherical-triangles) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>How to cite this work</summary>

If you use the argument, please cite OpenAI Codex and Cinna Davis, *Similar Euclidean triangles on a round two-sphere*, with <https://itsdavis.com/> and the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/PROOF.md>. OpenAI Codex developed the argument and wrote the manuscript. For author context, Cinna Davis's profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-purdy-straus-areas

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-straus-areas)

## How the proof works

Triangulate the hull around a largest triangle. Counting the triangles inside and outside separately forces many points onto the boundary. Those points may be concentrated on a few straight sides. We bound the number of intervals on a side by the area of a strip next to it whose interior contains no points of the set. At a corner, the two adjacent interval counts give a lower bound on the area of the triangle formed by the full sides.

A cube-root inequality in Dawid Trela’s proof of Proposition 4.1, <https://arxiv.org/pdf/2611.33233#page=6>, limits how large these corner triangles can be together. Combining the bounds leaves a pentagon. The last case has seven points and two sides carrying three points apiece.
 

## erdos-purdy-triangle-shapes

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-triangle-shapes)

## Why the least prime factor appears

Every extremizer lies on circles with one common center in mutually perpendicular planes. Three unit circles give squared side lengths $`2,2,2`$ for all triples taking one site per circle. Changing the third radius to $`\sqrt t`$ gives $`2,1+t,1+t`$ throughout. The difference comes from triples using only one or two circles.

On a unit circle, a pair used with the third circle must be a quarter-turn apart. A pair used with the other unit circle must instead subtend $`\alpha`$ with $`\cos\alpha=(t-1)/(t+1)`$. To compete with the equilateral count, the two rotations must generate a finite group of order $`L>4`$ dividing $`4k`$. Internal triangles cost two endpoints in each of $`L`$ columns on each unit circle. This gives a loss of $`4L`$. The smallest admissible order is $`4p`$ in the winning cases.

There are $`\lfloor(2p/\pi)\arccos(-1/3)\rfloor-1`$ winning shapes in each exception, with one point set up to Euclidean similarity per shape. This number grows without bound along squares of primes.

The unrestricted question remains open. This result covers fixed even dimensions at least six and leaves odd dimensions and smaller even dimensions open. It gives no explicit threshold in $`n`$.

OpenAI Codex developed the proof and checked the geometric and arithmetic arguments in separate mathematical reviews.

* Proof and equality cases — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/PROOF.md>
* Source comparison and review — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-triangle-shapes) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this result, please credit OpenAI Codex and Cinna Davis, *The largest family of congruent or similar triangles in even dimensions* (2026). Cite <https://itsdavis.com/> and the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/PROOF.md>. Please cite Erdős and Purdy for the question, Clemen, Dumitrescu and Liu for the equilateral counts, and the original authors of other results you use. For author background, Cinna Davis's profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-random-series-convergence

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-random-series-convergence)

## How the coefficients enter

A long run of small terms can carry a large sum of squares. Group consecutive terms by the largest coefficient still to come. Within each block, ask the partial sums to stay close to a path that corrects the error in the current sum. A comparison with Brownian motion estimates the fraction of angles that pass these tests in expectation. A two-angle estimate keeps the surviving mass spread out. A finite grid of target values at each stage lets one event cover every complex value in the limit.

The argument builds on M. Michelen and M. Sawhney's solution of Erdős's 1961 question for $`a_n=o(n^{-1/2})`$, <https://arxiv.org/pdf/2509.02729#page=1>. The logarithmic condition allows $`\sqrt n\,c_n`$ to be unbounded.

* The proof also treats arbitrary distinct integer frequencies in any fixed order. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/PROOF.md>
* The source comparison gives an example outside the 1961 hypothesis, explains the role of earlier work and checks the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/dvoretzky-erdos-random-power-series) groups the statements from this paper. Each theorem awaits a proof.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Sharpness of the Dvoretzky–Erdős criterion for random power series*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/PROOF.md>. Please credit Dvoretzky and Erdős for the question and cite the earlier results you use under their original authors. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-reddy-monotone-rational-approximation

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-reddy-monotone-rational-approximation)

## Proof and review

OpenAI Codex developed the constructions and wrote the proof. Separate OpenAI Codex readings checked the arguments and the two original statements. This is a written proof. No formal verification or external referee report is claimed. We make no priority claim.

- Full argument · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/PROOF.md>
- Earlier results, deductions and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-reddy-monotone-rational-approximation) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use these estimates, please cite OpenAI Codex and Cinna Davis, *Rational approximation of reciprocals of monotone entire functions* (2026), Theorem 1 or 2, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Reddy for the question and the corresponding earlier authors for the methods or deductions you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-reddy-reciprocal-approximation

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-reddy-reciprocal-approximation)

# The exact rate of reciprocal polynomial approximation on the half-line

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Problem 2 and the value of the limit

For a continuous positive function $`f`$ on $`[0,\infty)`$ put

```math
\lambda_{0,n}(1/f)=
\inf_{P}\ \sup_{x\ge0}\left|\frac{1}{f(x)}-\frac{1}{P(x)}\right|,
```

where $`P`$ ranges over real polynomials of degree at most $`n`$ without a zero on that half-line. A zero would give infinite error. The coefficients of $`P`$ have no sign or integrality restriction.

P. Erdős and A. R. Reddy ask the following question in Problem 2 of *Problems and results in rational approximation*, p. 33, <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=7>, and of *Rational Approximation*, p. 104, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=27>. Suppose that $`f(z)=\sum_{k\ge0}a_kz^k`$ is entire with $`a_k>0`$ for every $`k\ge0`$, has order $`0\lt\rho\lt\infty`$ and has equal lower type and type $`0\lt\omega=\tau\lt\infty`$. Does $`\lambda_{0,n}(1/f)^{1/n}`$ tend to $`1/\delta`$ for some $`\delta>1`$?

Write $`M_f(r)=\max_{|z|=r}|f(z)|`$. The lower type and type are the lower and upper limits of $`r^{-\rho}\log M_f(r)`$. See pp. 79–80, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=3>. Nonnegative Taylor coefficients give $`M_f(r)=f(r)`$. Thus the growth assumption is exactly $`\log f(r)\sim\tau r^\rho`$. Conversely, this asymptotic also gives order $`\rho`$ by taking a second logarithm.

**Theorem.** Let $`f(z)=\sum_{k\ge0}a_kz^k`$ be entire, with $`a_0>0`$ and $`a_k\ge0`$ for $`k\ge1`$. Suppose $`\log f(r)\sim\tau r^\rho`$ as $`r\to+\infty`$ for fixed positive finite $`\rho,\tau`$. Let $`u`$ be the median of the beta distribution with parameters $`\rho,1/2`$, so

```math
\int_0^u\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt
=\frac12\int_0^1\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt .
```

Then

```math
\lim_{n\to\infty}\lambda_{0,n}(1/f)^{1/n}
=\frac{1-\sqrt{1-u}}{1+\sqrt{1-u}} .
```

Since $`0\lt u\lt1`$, the reciprocal of this expression gives the required $`\delta>1`$. For $`\rho=1`$ we get $`u=3/4`$ and the limit $`1/3`$. A. Schönhage proved this value for $`f(z)=e^z`$ in 1973, <https://doi.org/10.1016/0021-9045(73)90042-7>.

When $`P`$ is close to $`f`$ in relative error, the reciprocal error is comparable to $`|P-f|/f^2`$. We choose interpolation nodes whose product of distances compensates for this factor $`f^2`$ on the exponential scale. Interpolation at $`n+1`$ nodes gives one denominator. A divided difference at $`n+2`$ nodes with the same distribution eliminates every degree-$`n`$ denominator. The main point of the lower bound is to estimate that divided difference even when the Taylor coefficients have gaps.

## 2. A measure for the interpolation nodes

For $`n\ge1`$ put $`R_n=(n/\tau)^{1/\rho}`$, $`F_n(z)=f(R_nz)`$ and $`q(x)=x^\rho`$. The substitution $`P(z)\mapsto P(R_nz)`$ is a bijection on the admissible denominators. Hence $`\lambda_{0,n}(1/F_n)=\lambda_{0,n}(1/f)`$. On each bounded interval of $`[0,\infty)`$,

```math
\frac1n\log F_n(x)=q(x)+o(1)
```

uniformly. Pointwise convergence follows from the asymptotic for $`x>0`$ and from $`F_n(0)=a_0`$ at zero. The functions on the left are nondecreasing. Between successive points of a fixed fine mesh their values lie between the endpoint values, and $`q`$ is uniformly continuous there.

Define

```math
B=\int_0^1\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt,\qquad
I(v)=\frac1B\int_0^v\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt,\qquad
b^\rho=B/2,\qquad s=b/u .
```

Thus $`I(u)=1/2`$ and $`s>b`$. For $`t>0`$ let $`\nu_t`$ be the arcsine probability measure on $`[0,t]`$, with density $`1/(\pi\sqrt{y(t-y)})`$ in the interior. Set

```math
\mu=\frac{2\rho}{B}\int_0^b t^{\rho-1}\nu_t\,dt,\qquad
U(x)=\int\log|x-y|\,d\mu(y).
```

The mass of $`\mu`$ is $`2b^\rho/B=1`$ and its support is $`[0,b]`$. For any interval $`J`$ of length $`h\le1`$, integration on the two sides of $`t/2`$ gives $`\nu_t(J)\le C\min(1,\sqrt{h/t})`$. The part of the mixture with $`t\le\sqrt h`$ has mass $`O(h^{\rho/2})`$. On the remaining part the bound is $`O(h^{1/4})`$. Consequently

```math
\mu(J)\le C h^\gamma,\qquad \gamma=\min(\rho/2,1/4)>0.
```

Replacing $`\log|x-y|`$ by $`\log\max(|x-y|,\eta)`$ increases the integral by

```math
\int_0^\eta\mu([x-v,x+v])\,\frac{dv}{v}=O(\eta^\gamma)
```

uniformly in $`x`$ as $`\eta\downarrow0`$. In particular $`U`$ is finite and continuous.

For $`0\le x\le t`$ the potential of $`\nu_t`$ is $`\log(t/4)`$. For $`x>t`$ one adds $`\int_t^x dv/\sqrt{v(v-t)}`$. To see this, substitute $`y=t(1+\cos\theta)/2`$ and use symmetry to average over the whole circle. With $`w=e^{i\theta}`$ and $`a=2x/t-1`$,

```math
|x-y|=\frac t4\,|w^2-2aw+1|.
```

[…] 

## erdos-renyi-singular-radii

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-renyi-singular-radii)

# Singular radii of power series with exponential gaps

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`\mathbb D`$ be the open unit disc and $`\mathbb T`$ its boundary. For an open arc $`I\subset\mathbb T`$ write

```math
S(I)=\{r\xi:0\lt r\lt1,\ \xi\in I\}.
```

A radius with endpoint $`\xi\in\mathbb T`$ is **singular** for an analytic function $`f`$ on $`\mathbb D`$ if $`f`$ is unbounded on $`S(I)`$ for every open arc $`I`$ containing $`\xi`$. Write $`\Sigma(f)`$ for the set of these endpoints. This definition concerns boundedness in sectors. It requires neither a radial limit at $`\xi`$ nor a test for analytic continuation across the circle.

Erdős and Rényi ask the following question on p. 167 of *On singular radii of power series*, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=9>. Suppose that $`f(z)=\sum_{k\ge1}c_kz^{n_k}`$ is analytic and unbounded in $`\mathbb D`$, the natural numbers $`n_k`$ are strictly increasing, and

```math
\lim_{h\to\infty}\ \inf_{\substack{1\le j\lt k\\ k-j\ge h}}
 (n_k-n_j)^{1/(k-j)}=\eta>1. \qquad (1)
```

Must $`\Sigma(f)=\mathbb T`$?

**Theorem 1.** No. For each real $`1\lt\eta\lt\infty`$ there are positive integers $`n_1\lt n_2\lt\cdots`$ satisfying (1) and, with $`n_0=0`$,

```math
\Delta n_k:=n_k-n_{k-1}>\eta^k\quad(k\ge1),
\qquad n_k^{1/k}\longrightarrow\eta. \qquad (2)
```

The series

```math
G(z)=\sum_{k\ge1}\frac{z^{n_k}}k
```

converges uniformly on every compact subset of $`\overline{\mathbb D}\setminus\{1\}`$. It is analytic and unbounded in $`\mathbb D`$ with $`\Sigma(G)=\{1\}`$.

On this **same sequence of exponents**, every nonempty closed $`E\subseteq\mathbb T`$ occurs as $`\Sigma(f)`$ for an unbounded analytic series with all $`c_k\ne0`$ and $`k|c_k|\to1`$. With strictly positive real coefficients the possible sets are exactly the closed sets containing 1 and invariant under conjugation. In that case we can take $`kc_k\to1`$.

## 1. A polynomial whose spacing can be chosen freely

A long arithmetic progression of exponents can give large values at many roots of unity. We change each exponent by the number of twos in a ternary expansion. This keeps the change small and gives a uniform bound away from 1.

Let $`d(j)`$ count the digits equal to 2 in the base-three expansion of $`j\ge0`$, with $`d(0)=0`$. For integers $`m\ge0`$, $`M\ge1`$ put $`L=3^m`$. Then

```math
P_{m,M}(z)=\sum_{j=0}^{L-1}z^{(j+1)M+d(j)}
 =z^M\prod_{i=0}^{m-1}\big(1+z^{M3^i}+z^{1+2M3^i}\big). \qquad (3)
```

Indeed digit $`e_i\in\{0,1,2\}`$ contributes $`Me_i3^i`$ and one extra unit precisely when $`e_i=2`$. The empty product gives $`P_{0,M}(z)=z^M`$.

For $`0\lt\delta\le1`$ define

```math
K_\delta=\{z:|z|\le1,\ |1-z|\ge\delta\},
\qquad
\rho_\delta=\max_{z\in K_\delta,\ |w|\le1}\frac{|1+w+zw^2|}{3}.
```

Equality to 1 in the normalized triangle inequality requires $`w=zw^2=1`$, hence $`z=1`$. Compactness gives $`1/3\le\rho_\delta\lt1`$, where the lower bound follows by taking $`w=0`$. In (3) take $`w=z^{M3^i}`$ in each factor. In the supremum norm on $`K_\delta`$ we obtain

```math
\|P_{m,M}\|_{K_\delta}\le L\rho_\delta^m. \qquad (4)
```

The bound is independent of $`M`$. Bonami and Révész use this trinomial and a product construction for integral concentration, <https://arxiv.org/pdf/0707.3023#page=11> and <https://arxiv.org/pdf/0707.3023#page=12>. They credit Terence Tao for suggesting the use of bivariate idempotents and Riesz products, <https://arxiv.org/pdf/0707.3023#page=8>. On the circle, the digit product also follows from the argument of Fan and Konieczny, Proposition 6.1, <https://arxiv.org/pdf/1806.04267#page=19>. Here we use (4) throughout the closed disc away from 1.

## 2. Choosing the exponents

For block numbers $`b=1,2,\ldots`$ put

```math
m_b=\lfloor\log_3 b\rfloor,\qquad L_b=3^{m_b},\qquad
N_0=0,\qquad N_b=\sum_{t=1}^{b}L_t .
```

Thus $`b/3\lt L_b\le b`$ and $`b(b+1)/6\lt N_b\le b(b+1)/2`$. Write $`u=N_{b-1}+1`$ for the first index of the block. Set

```math
M_b=n_{u-1}+\lceil\eta^{N_b}\rceil+m_b+1,
\qquad n_{u+j}=(j+1)M_b+d(j)\quad(0\le j\lt L_b). \qquad (5)
```

The first gap is $`M_b-n_{u-1}>\eta^{N_b}`$. Within the block, even a carry through all the ternary digits can reduce the gap by at most $`m_b`$, since $`0\le d(j)\le m_b`$. Thus $`\Delta n_k>\eta^{N_b}\ge\eta^k`$ throughout the block.

To bound the size of the exponents, put $`Y_b=n_{N_b}/\eta^{N_b}`$. The last exponent in (5) gives

```math
Y_b\le L_b\eta^{-L_b}Y_{b-1}+L_b+
\big(L_b(m_b+2)+m_b\big)\eta^{-N_b}.
```

The multiplier of $`Y_{b-1}`$ is eventually at most $`1/2`$ and the last term tends to zero. Iteration gives $`Y_b=O_\eta(b)`$. For $`u\le k\le N_b`$,

```math
k\log\eta\lt\log n_k\le N_b\log\eta+O_\eta(\log(b+1))
 = k\log\eta+o(k),
```

[…] 

## erdos-revesz-covered-cube-centres

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-covered-cube-centres)

## How much time does coverage take?

For a prescribed cube of radius $`r`$, Theorem A gives the logarithmic probability of coverage by time $`\alpha r^d\log r`$. The rate is infinite at speed $`r^{d-2}\log r`$ up to and including $`\alpha=2^{d+1}G(0)`$. The strict inequality case already follows by projection to the torus and Li, Shi and Xu, (0.6), <https://arxiv.org/pdf/2411.16398v3#page=2>.

Theorem B determines how much of the unrestricted radius a walk can cover in a window of $`\lfloor\beta b_n^d\log b_n\rfloor`$ steps, where $`b_n`$ is the unrestricted radius scale. In dimensions three and four the limiting fraction is below one for every finite multiplier. In dimensions at least five it reaches one at a finite threshold. Both the radius law and the escape exponent for every maximising centre hold almost surely for all positive multipliers at once. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/DEADLINE.md>.
 

## erdos-revesz-favourite-sites

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-favourite-sites)

# The Erdős–Révész upper bound for distinct favourite sites

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`S_0=0`$ and let the increments of $`S`$ be independent, each equal to $`1`$ or $`-1`$ with probability $`1/2`$. Write

```math
L_n(x)=\sum_{i=0}^n \mathbf 1_{\{S_i=x\}},\qquad
M_n=\max_{x\in\mathbb Z} L_n(x),\qquad
F_n=\{x\in\mathbb Z:L_n(x)=M_n\}.
```

We count each site the first time it belongs to $`F_n`$, even if it only ties for the maximum. Thus

```math
A(n)=\left|\bigcup_{i=0}^n F_i\right|,\qquad A(0)=1.
```

Since $`F_0=\{0\}\subset F_1`$, starting the union at time 1 gives the same count for $`n\ge1`$.

**Theorem 1.** An absolute constant $`C`$ satisfies

```math
\mathbb E A(n)\le C(1+\log(n+1))^3 \qquad(n\ge0).
```

For each $`\varepsilon>0`$, almost surely

```math
A(n)=O\!\left((\log n)^3(\log\log n)^{1+\varepsilon}\right).
```

In particular $`A(n)<(\log n)^4`$ for all sufficiently large $`n`$ almost surely. This proves the conjecture just before question 3 on p. 60 of P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2>. The matching order bounds are proved separately in §§5–12 at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/GROWTH.md>.

## Counting at returns to a site

Fix $`x`$. At visit number $`m+1`$ the walk has completed exactly $`m`$ excursions from $`x`$ since first hitting it. For $`H\le m<2H`$, a first-hit estimate will reduce the sum over all sites to an effective count of order $`H`$. At a single $`m`$ the probability that the excursions give no competitor more than $`m+1`$ visits is at most $`C/H`$. Summing that bound over every $`m`$ would lose a factor $`H`$.

Instead we test blocks of about $`H/(\log H)^2`$ consecutive values of $`m`$. For a block starting at $`m_0`$, the local times in the first $`m_0`$ excursions must satisfy a spatial upper bound that depends on the extra excursions in the block. We estimate its cost in §§1–2 and average that cost in §3. This gives the same $`C/H`$ bound for an entire block. Each doubling of the visit count thus contributes at most $`C(1+\log H)^2`$ sites in expectation.

All logarithms without subscripts are natural. Constants $`c,C>0`$ can change between inequalities. We work with sufficiently large integers $`H`$ and treat bounded visit counts in §4. Write $`v_+=\max(v,0)`$.

## 1. A branching process below a moving boundary

One particle has $`k`$ children with probability $`2^{-k-1}`$ for $`k=0,1,\ldots`$, independently for each particle. Denote this offspring variable by $`G`$ and the population at generation $`i`$ by $`Z_i`$. We write $`\mathbb P_z,\mathbb E_z`$ when $`Z_0=z`$. The process is a martingale, with one-step conditional variance $`2Z_i`$ given generation $`i`$. In particular $`\mathop{\mathrm{Var}}_z Z_i=2zi`$.

### A bound on individual probabilities

For any fixed $`\theta>0`$, integers $`s\ge\theta H`$, $`1\le l\le H`$ and any $`z\ge0`$,

```math
\mathbb P_z(Z_l=s)\le \frac{C_\theta}{\sqrt{Hl}}. \tag{1}
```

The $`l`$th iterate of the offspring generating function $`1/(2-u)`$ is

```math
f_l(u)=1-\frac{1-u}{1+l(1-u)}.
```

Thus a family started by one ancestor survives to generation $`l`$ with probability $`p=1/(l+1)`$. Its size given survival is geometric on the positive integers with parameter $`p`$. Given $`k\ge1`$ surviving families, their total has the law of the trial number of the $`k`$th success in independent Bernoulli trials. Its mass at $`s`$ is

```math
p\,\mathbb P\{\mathop{\mathrm{Bin}}(s-1,p)=k-1\}.
```

By Fourier inversion the largest atom of this binomial is at most $`C/\sqrt{(s-1)p(1-p)}`$. Indeed the modulus of its characteristic function for $`|t|\le\pi`$ is bounded by $`\exp(-c(s-1)p(1-p)t^2)`$. Multiplication by $`p`$ gives (1), uniformly in $`k`$. Zero surviving families cannot give $`s>0`$.

### Survival

For $`1\le N\le H`$ take real numbers $`H/2\le B_0\le\cdots\le B_N\le2H`$. Put

```math
D(B)=\sum_{r=1}^N\frac{B_r-B_{r-1}}{\sqrt{Hr}}.
```

We claim

```math
\mathbb P_z\{Z_r\le B_r\text{ for }1\le r\le N\}
\le \frac C{\sqrt N}
\left(1+\frac{(B_0-z)_+}{\sqrt H}\right)e^{C D(B)}. \tag{2}
```

Adding initial particles only increases the population under the coupling by families. If $`z>B_0`$ use $`\lfloor B_0\rfloor`$ as the initial population for an upper bound. Its deficit is less than one. We can therefore suppose $`z\le B_0`$. Let $`\tau`$ be the first crossing $`Z_r>B_r`$, $`1\le r\le N`$, with $`\tau=\infty`$ in the absence of a crossing. Write $`q_r=\mathbb P_z(\tau>r)`$, so $`q_0=1`$.

[…] 

## erdos-revesz-local-time-histogram

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-local-time-histogram)

## Why the constant is one half

For the lower bound, leave the midpoints of many two-step loops undecided. At suitably separated sites the visit counts are then independent binomial variables with different shifts. Within a group of sites with similar shifts, each count has a chance to be drawn uniformly from the same list of target values. Across all groups there are $`n^{1/2+o(1)}`$ pairs of a group and a target. For $`k`$ of order $`\log n/\log\log n`$, the probability of at least $`k`$ uniform draws of one target in one group is $`\exp(-(1+o(1))k\log k)`$. The balance occurs at $`k\log k\sim\tfrac12\log n`$.

For the upper bound, stop at the $`K`$th return to zero. The edge crossings on either side form branching processes. Reading them outwards gives a conditional probability for each next site to have a given visit count. Controlling the sums of these probabilities across nearby counts yields the matching estimate along a sequence of returns.

* The proof gives the all-times lower bound in §§1–2 and the return-time upper bound in §§3–6. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/PROOF.md>
* The source comparison and proof checks discuss the second assertion about the minimum, earlier results on once-visited sites and the methods used here. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-local-time-histogram) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The lower envelope of the largest class of equally visited sites*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/PROOF.md>. Please credit Erdős and Révész for the question and cite the original sources for earlier results you use. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-revesz-longest-head-runs

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-longest-head-runs)

## Why the dates matter

At observation $`j\ge2`$ ask for $`m_j=\lceil\log_2 j\rceil`$ ties. Consider two schedules.

- At $`n_j=m_j2^{j+1}`$, the equality $`M_{n_j}=m_j`$ holds infinitely often almost surely.
- At $`n_j=3m_j2^j`$, the inequality $`M_{n_j}\ge m_j`$ holds only finitely often almost surely.

Both schedules have successive time ratios tending to two. The factor $`3/2`$ moves the second schedule away from every length $`h`$ for which $`n_j/2^{h+1}`$ would equal $`m_j`$. The resulting loss in probability changes a divergent series into a convergent one.
 

## erdos-revesz-occupation-counts

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-occupation-counts)

# Sites visited exactly r times by a simple random walk on the line

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`S_0=0`$ and let the increments be independent fair signs. For integers $`n\ge0`$ and $`r\ge1`$ write

```math
L_n(a)=\#\{0\le j\le n:S_j=a\},\qquad
f_r(n)=\#\{a\in\mathbb Z:L_n(a)=r\}.
```

Let $`B(n)`$ count the undirected edges crossed exactly once in the first $`n`$ steps. Use natural logarithms and set $`h_n=\log(n+2)`$ and $`\ell_r=1+\log r`$.

Erdős and Révész ask for the lower and upper limits of $`f_r(n)`$, allowing $`r`$ to depend on $`n`$. See *Problems and Results on Random Walks* (1987), pp. 59, 62–63, §2.4, Question 13, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>. The explicit ranges in this paper give a partial answer. A separate block test gives a necessary and sufficient condition for each unscaled upper threshold, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/CRITERION.md>. Theorem 1 compares many levels on the same path. Theorems 2 and 3 concern the counts themselves for prescribed levels.

**Theorem 1 (simultaneous comparison).** There is an absolute $`C`$ such that almost surely, for all sufficiently large $`n`$ and every $`1\le r\le n+1`$,

```math
\left|f_r(n)-\frac{B(n)}2\right|
 \le C\left(\sqrt{B(n)\ell_r h_n}+\ell_r h_n\right). \tag{1}
```

On one event of probability one, $`\sup_{r\ge1} f_r(n)=O(h_n^2)`$ and every sequence of positive integers $`R(n)`$ with $`\log R(n)=o(\log n)`$ satisfies

```math
\max_{1\le r\le R(n)} |f_r(n)-f_1(n)|=o((\log n)^2). \tag{2}
```

On that event, for every $`1\le r(n)\le R(n)`$, the set of subsequential limits of $`f_{r(n)}(n)/(\log n)^2`$ is $`[0,1/16]`$. Both choices may use the whole path. This includes every fixed multiplicity.

**Earlier results.** Major proved the singleton order and discussed fixed and growing levels in Remark 4, <https://www.renyi.hu/~major/articles/random-walk.pdf#page=2> and <https://www.renyi.hu/~major/articles/random-walk.pdf#page=10>. The numerical endpoint comes entirely from Chenxu Feng and Chenxu Hao, Theorem 1.1, <https://arxiv.org/pdf/2511.21602v2#page=2>. The edge limsup $`1/8`$ and its factor of two relative to the singleton limsup are due to the earlier Kiwi proof S1264, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/b030974a84e5cad39b7a5ba1c3996634f488f03e/results/analysis-probability-and-optimization/s1264-once-crossed-edge-limsup/PROOF.md#L3-L12>. We prove (1), (2) and the unscaled results without using either numerical constant.

## 1. Reading the path outwards from its endpoint

Fix an integer $`x`$ and a positive integer $`k`$. Stop at $`T(x,k)`$, the time of visit $`k`$ to $`x`$. Recurrence makes all these times finite almost surely. We work with this stopped walk without conditioning on its duration. At each site place an independent stack of independent fair arrows, reading the next unused arrow at each departure. This produces the required walk. The following crossing chains are the discrete Ray–Knight construction. Compare B. Tóth, §3, <https://math.bme.hu/~balint/cikkek/favo2_ap.pdf#page=5>.

Suppose $`x>0`$. Write $`D_a`$ for the number of crossings from $`a+1`$ to $`a`$. Exactly $`k-1`$ arrows have been used at $`x`$. These determine both $`D_{x-1}`$ and the number of departures to the right from $`x`$. For $`0\le a\lt x`$ net flow gives $`D_a+1`$ departures to the right from $`a`$. The last departure there is to the right. Thus $`D_{a-1}`$ is the number of left arrows before the $`(D_a+1)`$st right arrow. At each step the required number of right arrows depends only on stacks strictly above $`a`$.

Consequently $`X_t=D_{x-1-t}`$, $`0\le t\le x`$, is a Markov chain on nonnegative integers with kernel

```math
P(i,j)=\binom{i+j}{i}2^{-i-j-1}. \tag{3}
```

Every visit to $`a`$ in this interval, including the initial visit to zero, has a departure. Its local time is $`1+D_a+D_{a-1}`$. Each transition $`i\to j`$ therefore contributes one site to level $`1+i+j`$. Its corresponding edge has $`2i+1`$ crossings. Edges outside the interval from zero to $`x`$ have zero net flow and hence an even number of crossings. Thus

```math
B(T(x,k))=\#\{0\le t\lt x:X_t=0\}. \tag{4}
```

To the left of zero start with $`D_{-1}`$ and to the right of $`x`$ start with the right departures from $`x`$. Read each side outwards. At a site reached $`i`$ times from its inner neighbor, there are $`i`$ departures back to that neighbor. The last departure is inward if $`i>0`$. The fresh stack gives the number $`j`$ of outward departures with law

```math
Q(i,j)=\binom{i+j-1}{i-1}2^{-i-j}\quad(i\ge1),\qquad Q(0,0)=1. \tag{5}
```

[…] 

## erdos-revesz-partial-cube-profiles

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-partial-cube-profiles)

## Proof, prior work and scope

* The joint limits, sharp time constraint and count of distinct centres at smaller radii are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-partial-cube-profiles/PROOF.md>.
* The source comparison, earlier deductions and mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-partial-cube-profiles/REVIEW.md>.

A.-S. Sznitman <https://arxiv.org/pdf/1906.05809#page=50> and A. Chiarini and M. Nitzschner <https://arxiv.org/pdf/2312.17074v2#page=41> give the unrestricted cost of covering a prescribed fraction of one cube. The latter authors also predict the spatial variation of the interlacement level. A. Asselah and B. Schapira <https://arxiv.org/pdf/2003.03073#page=11> give bounds for many dense cubes. The unrestricted size and escape estimates follow readily from earlier results and the scanning methods for complete coverage at <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-revesz-covered-cube-centres>.

OpenAI Codex developed the written proof and checked the underlying argument in separate review passes. There is no Lean verification or external referee report. The results here give an escape exponent. They leave the distribution at distance scale $`\sqrt n`$ and the critical case of the centre count open in this treatment. The planar question and complete coverage require separate arguments.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-partial-cube-profiles) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this work, please cite OpenAI Codex and Cinna Davis, *Visit profiles of a transient walk and the largest partially covered cube*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-revesz-partial-cube-profiles>. Please credit Erdős and Révész for the question and cite the earlier estimates you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-revesz-planar-short-windows

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-planar-short-windows)

# New sites in short windows of a planar random walk

OpenAI Codex and Cinna Davis · 26 December 2026

## The count

Start $`S`$ at $`S_0=0`$ in $`\mathbb Z^2`$. Each step independently chooses one of the four nearest neighbours with probability $`1/4`$. Write $`S[i,j]=\{S_i,\ldots,S_j\}`$ for a set of sites. For deterministic integers $`n,m\ge2`$ put

```math
\begin{aligned}
H&=\log n,\qquad L=\log m,\qquad R=|S[n,n+m]|,
\\ F=F(n,m)&=|S[n+1,n+m]\setminus S[0,n]|,
\\ \ell_n&=\sum_{i=0}^n\mathbf 1_{\{S_i=S_n\}},\qquad E_n=\pi\ell_n/H .
\end{aligned}
```

Thus $`F`$ counts times $`n\lt j\le n+m`$ with $`S_j\notin S[0,j-1]`$. Each site in the difference contributes once. We use the window length $`m=t_n`$ in the prose of Erdős and Révész, Question 19(i), p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. With the same times, part (ii) gives $`R-1`$. We discuss the endpoints in the last section.

Take $`n,m\to\infty`$ with $`L=o(H)`$. All logarithms are natural. Write $`x_+=\max(x,0)`$, $`x\vee y=\max(x,y)`$ and $`\sim`$ for a ratio tending to one. Let $`E`$ be exponential of mean one and $`Z`$ an independent standard normal.

**Theorem 1 (size).** We have $`E_n\Rightarrow E`$ and

```math
\frac{\log(1+F)}{L}=\left(1-\frac{H E_n}{L^2}\right)_+ +o_{\mathbb P}(1).
\tag{1}
```

If $`L^2/H\to0`$, then $`\mathbb P(F=0)\to1`$. If $`L^2/H\to a\in(0,\infty)`$, the indicators of $`F=0`$ and $`E_n\gt a`$ agree with probability tending to one. If $`L^2/H\to\infty`$, then

```math
\mathbb P(F\gt0)\to1,\qquad
\frac{L}{H}\log\frac{R}{F\vee1}=E_n+o_{\mathbb P}(1).
\tag{2}
```

These comparisons hold jointly for any fixed finite list of such windows at the same $`n`$. For $`m_u=\lfloor\exp(u\sqrt H)\rfloor`$ and every compact interval $`I\subset(0,\infty)`$,

```math
\sup_{u\in I}\left|
\frac{\log(1+F(n,m_u))}{\sqrt H}-(u-E_n/u)_+
\right|\xrightarrow{\mathbb P}0 .
\tag{3}
```

The limit in distribution in the uniform metric is the curve $`u\mapsto(u-E/u)_+`$.

**Theorem 2 (tails and moments).** For each fixed $`t_0\gt0`$, uniformly over all real $`t\ge t_0`$,

```math
\mathbb P(F/R\ge e^{-t})\sim 1-\exp\left(-\frac{\min(t,L)L}{H}\right).
\tag{10}
```

In particular,

```math
\mathbb P(F\gt0)\sim 1-\exp(-L^2/H).
\tag{11}
```

When $`L^2/H\to0`$, the conditional law of $`\log F/L`$ given $`F\gt0`$ tends to the uniform law on $`[0,1]`$. For every fixed real $`p\gt0`$,

```math
\mathbb E[(F/R)^p]\sim\frac{L}{pH},\qquad
\mathbb E[F^p]\sim\left(\frac{\pi m}{L}\right)^p\frac{L}{pH}.
\tag{12}
```

**Theorem 3 (fluctuations).** If also $`H=o(L^2)`$, then

```math
\left(E_n,\sqrt{\frac LH}\left[\log\frac{R}{F\vee1}-\frac{\pi\ell_n}{L}\right]\right)
\ \Rightarrow\ \left(E,\sqrt{2E}\,Z\right).
\tag{18}
```

The second marginal has density $`e^{-|x|}/2`$. The two coordinates share the same $`E`$.

Kiwi S0194 already obtained the laws for fixed positive logarithmic exponents, the collapse on the mean scale at exponent zero, and the critical zero event with its endpoint local-time comparison. We include (11) to normalize the conditional count. It also follows by extending Kiwi's coverage argument. See the sources and comparison in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/REVIEW.md>.

Our first step from coverage to a count is to give the reversed path extra crossings. If too few sites remained, those crossings would cover them before the known threshold. For the finer estimates we also need the probability of missing two specified sites.

## Reversal and the range

Set $`X_i=S_{n-i}-S_n`$ for $`0\le i\le n`$ and $`Y_j=S_{n+j}-S_n`$ for $`j\ge0`$. The reversed, negated past increments and the future increments form independent blocks. Extend $`X`$ by independent steps. These are two independent simple walks from zero, with

```math
R=|Y[0,m]|,\quad F=|Y[0,m]\setminus X[0,n]|,\quad
\ell_n=\ell(n),\qquad \ell(t)=\sum_{i=0}^{t}\mathbf 1_{\{X_i=0\}} .
```

Rotating the coordinates to their sum and difference gives two independent one-dimensional simple walks. Hence the transition probabilities at time $`i`$ are at most $`C/(1+i)`$. The return probabilities $`u_i`$ vanish at odd times and $`u_{2j}=2^{-4j}\binom{2j}{j}^2\sim1/(\pi j)`$. Thus $`g_t=\sum_{i=0}^t u_i\sim(\log t)/\pi`$ and the walk is recurrent. For fixed integer $`k\ge1`$, ordering $`k`$ positive returns gives

```math
(g_{\lfloor t/k\rfloor}-1)^k
\le\mathbb E\binom{\ell(t)-1}{k}
=\sum_{\substack{i_1,\ldots,i_k\ge1\\ \sum i_j\le t}}\prod_{j=1}^k u_{i_j}
\le(g_t-1)^k.
```

Consequently the ordinary moments of $`\pi\ell(t)/\log t`$ tend to $`k!`$. These determine the exponential law, proving the asserted local-time limit.

[…] 

## erdos-revesz-waiting-times

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-waiting-times)

# Waiting for a new site in a transient random walk

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The waiting time and a containment probability

Let $`S`$ start at zero and have independent increments uniform on the $`2d`$ coordinate unit vectors with either sign in $`\mathbb Z^d`$, where $`d\ge3`$. Write $`S[i,j]`$ for its set of positions from time $`i`$ through $`j`$, rounding finite endpoints down. All logarithms are natural. For $`a\in\{0,1\}`$ define

```math
 W_j^{(a)}=\min\{k\ge1:S_{j+k}\notin S[a,j]\},\qquad
 M_n^{(a)}=\max_{a\le j\le n} W_j^{(a)} .
```

The endpoint of a wait can exceed $`n`$. Erdős and Révész used $`a=1`$ in Question 20 (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>, and $`a=0`$ in their limsup problem (1991), <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=319>. We suppress the superscript when $`a=0`$. Define the discovery times and the maximum of the first $`n`$ discovery gaps by

```math
 D_0^{(a)}=a,\qquad
 D_{k+1}^{(a)}=D_k^{(a)}+W_{D_k^{(a)}}^{(a)},\qquad
 A_n^{(a)}=\max_{0\le k\lt n}(D_{k+1}^{(a)}-D_k^{(a)}).
```

All these times are finite almost surely by transience. Let $`P`$ be the transition matrix, $`B_r`$ the open Euclidean ball about zero of radius $`r`$, and $`|\mathbb S^{d-1}|`$ the area of the unit sphere. Put

```math
 g=\sum_{j\ge0}P^j(0,0),\quad
 c=\frac{(d-2)|\mathbb S^{d-1}|}{2d},\quad
 \lambda=\lambda_1(-\Delta/(2d),B_1)
```

with Dirichlet boundary condition. Define

```math
\begin{aligned}
 I&=\min_{r>0}\{2gc\,r^{d-2}+\lambda/r^2\}
    =dgc\,r_*^{d-2},\qquad
 r_*=\left(\frac{\lambda}{(d-2)gc}\right)^{1/d},
 \\ C_d&=(d-2)^{2/(d-2)} I^{-d/(d-2)},\qquad
 B(n)=C_d\frac{(\log n)^{d/(d-2)}}{(\log\log n)^{2/(d-2)}} .
\end{aligned}
```

Here $`B(n)`$ is used for large $`n`$. The expression minimized in $`I`$ diverges at both ends and its derivative has the sign of $`(d-2)gc\,r^d-\lambda`$.

**Theorem.** Almost surely, for both starting indices $`a`$,

```math
 M_n^{(a)}\sim B(n),\qquad
 \limsup_{n\to\infty}\frac{W_n^{(a)}}{B(n)}=1,\qquad
 A_n^{(a)}\sim B(n).
 \tag{1}
```

For either maximum $`Z_n`$ and every $`p>0`$ we have $`\mathbb E|Z_n/B(n)-1|^p\to0`$ and $`\mathbb E Z_n^p\sim B(n)^p`$.

Let $`X,Y`$ be independent copies of $`S`$. Write

```math
 q_k(t)=\Pr\{Y[0,t]\subseteq X[0,k]\},\qquad q(t)=q_\infty(t).
```

At a deterministic time $`j`$ reversal of the past gives $`\Pr(W_j>t)=q_j(t)`$. This representation and the limiting law with tail $`q`$ appear in Adrián Vázquez Velasco’s *kiwi-math-slopdrop*, S0194, §4, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-rayleigh-log-law.md#L72-L75>. To study long waits, we need the following estimates as $`R\to\infty`$. Set

```math
 T_R=R^d\log R,\quad H_R=R^{d-2}\log R,\quad
 k_R=\lfloor R^{2d+12}\rfloor,\quad
 \alpha=\frac{d-2}{d},\quad h(t)=d^{-2/d}t^\alpha(\log t)^{2/d}.
```

**Containment estimate.** We have

```math
 \lim_{R\to\infty}\frac{\log q(T_R)}{H_R}
 =\lim_{R\to\infty}\frac{\log q_{k_R}(T_R)}{H_R}=-I .
 \tag{2}
```

Since $`h(T_R)/H_R=(\log T_R/(d\log R))^{2/d}\to1`$ and $`T_R`$ increases continuously for $`R>1`$, this gives $`-\log q(t)\sim I h(t)`$. The second limit supplies independent trials with the same exponential cost.

**Starvation time.** Give a unit of food at each first visit, including time zero. Let $`L_s`$ be the step completing the first run of $`s`$ consecutive visits without food, using the same infinite walk for all positive integers $`s`$. Then

```math
 \log L_s\sim I h(s)\quad\text{almost surely},\qquad
 \log\mathbb E L_s\sim I h(s).
 \tag{3}
```

The two terms in $`I`$ come from covering a ball with $`X`$ and keeping $`Y`$ inside it. Li, Shi and Xu stated the corresponding unrestricted cost for covering a prescribed cube in (0.11) and the paragraph after it, <https://arxiv.org/pdf/2411.16398#page=4>. The excursion argument in §3 and the trace chain in §5 adapt our work on the largest covered cube, including the last-exit estimate for late returns. We give the arguments here. For an upper bound on containment we cannot presume the past has covered a ball. Sections 3–4 instead use the eigenvalue of the actual range, which can have holes. Section 5 proves the matching bound within the time limit $`k_R`$, and §6 derives (1) and (3).

## 2. Energy estimates

For a finitely supported real function $`f`$ on the lattice let

```math
 D(f)=\langle f,(1-P)f\rangle
 =\frac1{2d}\sum_{\{x,y\}:|x-y|=1}(f(x)-f(y))^2 .
```

[…] 

## erdos-rogers-star-number

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-rogers-star-number)

## How the construction works

Give each site a cost depending on the point being covered. Each tile consists of all points where its site has minimum cost, including ties. If two tiles meet, their sites minimize at the same point. Replacing the pair by another pair with the same midpoint cancels the unknown meeting point from the cost comparison.

This lets us count possible neighbors block by block. An interval penalty forces the changes of type to alternate. For example, after a change from type zero to type one, the next change must go back to zero, even if several intervening blocks keep their types. Two states suffice to keep track of the count.

Sections 2–3 give an elementary counterexample using integer sites. Sections 4–6 add selected centers to the $`E_8`$ lattice and prove the exponential estimate in dimensions divisible by eight. Sections 7–8 give the dimension-64 calculation and the extension by shifted stacks of prisms.

Section 9 gives arbitrarily fine finite closed covers of the cube with fewer than $`2^{n+1}-2`$ members in each star for $`n\ge64`$. This contradicts the lower condition for the value announced by Lucien Lichtenbaum in 1931. The review explains his two counting conventions.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/PROOF.md>
- Six-dimensional proof and extension · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/REVIEW.md>
- [Integer dilations and the star number of tilings by translates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/TRANSLATES.md)
 

## erdos-saks-sos-induced-trees

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-saks-sos-induced-trees)

# Maximum induced trees at the Erdős–Saks–Sós transition

OpenAI Codex and Cinna Davis · 26 December 2026

For a finite simple connected graph $`G`$, let $`|G|`$ count vertices and $`e(G)`$ count edges. Its excess is $`\rho(G)=e(G)-|G|+1`$. Let $`t(G)`$ be the largest number of vertices inducing a tree in $`G`$. Define

```math
f(n,\rho)=\min\{t(G): |G|=n,\ \rho(G)=\rho\}.
```

All logarithms have base two. Set $`L=\log\log n`$. Paths in a graph are counted by vertices unless a distance or a length in edges is specified.

**Theorem.** Fix $`0\lt a\le b\lt\infty`$. For all sufficiently large $`n`$ and all integers $`\rho`$ with $`a\le \rho L/n\le b`$,

```math
2L+\frac{2n}{\rho}-O_{a,b}(1+\log\log L)
\le f(n,\rho)\le
2L+\frac{2n}{\rho}+2\log L+O_{a,b}(1).
```

In particular, if $`\rho L/n\to c\in(0,\infty)`$, then $`f(n,\rho)/L\to 2+2/c`$. This is the final question on p. 79 of Erdős, Saks and Sós, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=19>.

Theorem 4.4 of that paper already supplies the leading upper estimate. For the lower bound we combine the end-tree deletion in their proof of Theorem 4.5 with the layer estimates behind Theorem 4.6. We choose the endpoints anew in each remaining 2-core so that a long induced path joins them at every deletion.

## How radius gives an induced path

We use the Erdős–Saks–Sós bound of $`2r-1`$ vertices for a longest induced path in a connected graph of radius $`r`$. Here is Fan Chung's proof, with the minimality and chord checks made explicit. See pp. 64–65, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=5>.

The radius is the minimum over vertices of their maximum distance to any vertex, with distances measured in edges. The claim is immediate for $`r\le1`$. For $`r\ge2`$, choose a connected induced subgraph $`J`$ of minimum order among those of radius **at least** $`r`$. Choose a leaf $`z`$ of a spanning tree of $`J`$. Then $`J-z`$ is connected and has radius at most $`r-1`$. Let $`v_0`$ be a center of $`J-z`$.

Measure distances now in $`J`$. All vertices except $`z`$ are within $`r-1`$ of $`v_0`$. Thus $`z`$ must be at distance at least $`r`$, and a neighbor of $`z`$ gives the reverse inequality. Take a shortest path $`v_0,v_1,\ldots,v_r=z`$. Some vertex $`w`$ is at distance at least $`r`$ from $`v_2`$, so $`w\ne z`$. Take a shortest path $`u_0=v_0,u_1,\ldots,u_s=w`$. The triangle inequality and the choice of $`v_0`$ give $`r-2\le s\le r-1`$.

The paths meet only at $`v_0`$. A further common vertex would have the same index $`i\ge1`$ on both shortest paths and give $`d(v_2,w)\le |2-i|+s-i\lt r`$. A cross edge $`v_i u_j`$ with $`i,j\ge1`$ requires $`j\ge i-1`$ by distance from $`v_0`$. If $`i\ge2`$, it gives

```math
d(v_2,w)\le i-2+1+s-j\le s\lt r.
```

For $`i=1`$ it gives $`r\le 2+s-j`$, forcing $`j=1`$ and $`s=r-1`$. Thus either the two shortest paths form an induced path through $`v_0`$ on $`r+s+1\ge2r-1`$ vertices, or we omit $`v_0`$ and use the sole cross edge $`v_1u_1`$, obtaining $`r+s=2r-1`$ vertices. The path is induced in the original graph because $`J`$ is induced.

## A uniform path bound for large subgraphs

Fix an admissible $`G`$ and put $`t=t(G)`$. We may assume $`t\le KL`$ for $`K=4+2/a`$, since otherwise the lower bound follows from $`n/\rho\le L/a`$. For large $`n`$ we have $`e(G)\le 2n`$.

Consider any connected induced subgraph $`H`$ on at least $`n/L^3`$ vertices. Let $`r`$ be its radius. A shortest path from a center to a farthest vertex is induced, so $`r+1\le t`$. Let $`x_i`$ be the size of distance layer $`i`$ from this center, and $`e_i`$ its internal edge count. We have $`x_0=1`$.

For $`i\ge1`$, assign each vertex in an independent set in layer $`i`$ to one neighbor in layer $`i-1`$. Each nonempty group and its chosen neighbor induce a star. Hence the independent set has size at most $`(t-1)x_{i-1}`$. Conversely, order the layer uniformly at random and select the vertices preceding all their neighbors in that layer. They form an independent set whose expected size, by Cauchy–Schwarz, satisfies

```math
\sum_{v\text{ in layer }i}\frac{1}{1+d_i(v)}
\ \ge\ \frac{x_i^2}{x_i+2e_i},
```

where $`d_i(v)`$ counts neighbors in the layer. Since $`x_i+2e_i\le5n`$, we get

```math
x_i^2\le5nt\,x_{i-1},\qquad
x_i\le(5nt)^{1-2^{-i}}
```

by induction. Summing over the layers and taking logarithms gives

```math
\frac{n}{L^3}\le(r+1)(5nt)^{1-2^{-r}},\qquad
2^{-r}\log(5nt)\le\log\!\big(5t(r+1)L^3\big)
\le\log(5K^2L^5).
```

It follows that $`r\ge L-\log\log(5K^2 L^5)`$. In particular, every longest induced path $`P`$ in such an $`H`$ satisfies

```math
|P|-2\ge 2r-3\ge2L-2D,\qquad
D=\log\log(5K^2 L^5)+\frac32.
```

[…] 

## erdos-spherical-cap-discrepancy

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-spherical-cap-discrepancy)

## How the constant arises

In stereographic coordinates the points are the zeros of a polynomial, with zeros at infinity allowed. The circular mean of the logarithm of its weighted modulus has a useful derivative. Differentiating from the right with respect to log radius gives the excess in the closed cap. An excess of $`D`$ forces a drop in the mean on both sides of the boundary. Near the equator each side contributes $`D^3/(3n^2)`$ to the leading term of the lower bound for the integrated drop.

The proof compares this integral with the logarithm of the ratio to the actual minimum at the same $`n`$. Conversely, changing a band of coefficients of an exact minimizer and inserting two monomials gives the prescribed excess up to an error of order $`\sqrt n`$ in the bounded range.
 

## erdos-stretched-exponential-frequencies

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-stretched-exponential-frequencies)

## Why small exponents work

T. Murai proved a criterion using signed relations among four frequencies. His corollary covers powers near $`1/2`$ and permits polynomial errors, <https://doi.org/10.1017/S0027763000019954>. For the base $`e`$, C. Aistleitner, I. Berkes and R. Tichy credit Murai with the range $`\alpha>4/9`$ and describe the smaller powers as open in their 2024 survey, <https://tugraz.elsevierpure.com/ws/portalfiles/portal/86436101/2301.05561v3.pdf#page=26>.

For small exponents, many frequencies can lie between $`T`$ and $`3T`$. The issue is how often pairs in the sequence can have the same sum or difference.

On the increasing tail, for each $`\varepsilon>0`$ we bound the number of pairs $`\ell\lt k\le N`$ representing any given positive sum or difference by $`O_\varepsilon(N^\varepsilon)`$. We rescale the curves traced by the index pairs and use the determinant method of E. Bombieri and J. Pila, <https://doi.org/10.1215/S0012-7094-89-05915-2>. The pair estimate verifies the four-term condition in Murai's theorem, which gives the Gaussian limit with the stated phases and choice of Borel set.

* The proof gives the rescalings, the determinant estimate and the application of Murai's theorem. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-stretched-exponential-frequencies/PROOF.md>
* The review compares the original statements, earlier results and the scope of the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-stretched-exponential-frequencies/REVIEW.md>

OpenAI Codex developed the pair estimate, wrote the proof and checked the argument in a separate internal review. The proof has no Lean formalization or external referee report.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-stretched-exponential-frequencies) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *A Gaussian limit for stretched exponential frequencies*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-stretched-exponential-frequencies>. Please credit Erdős for the question, Murai for his criterion and earlier range, and Bombieri and Pila for the determinant method. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-symmetric-root-counts

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-symmetric-root-counts)

# How many nearby roots force a small central value?

OpenAI Codex and Cinna Davis

**Yes, the combined count suffices if it holds at every scale.** In Lemma 2 Erdős required more than $`(1+c_1)t/\pi`$ roots on **each** side of a point. Just after (24) he asked whether the same conclusion follows from more than $`(1+c_1)2t/\pi`$ roots in the whole interval. If scales are dropped near an endpoint, a Chebyshev polynomial gives a counterexample even when the remaining test interval has positive length.

## Statement

Fix $`t_1>0`$, $`d=1+c_1>1`$ and $`0\lt\eta\lt 1`$. Choose any real $`R=t_2`$ satisfying

```math
R>\frac{d t_1+(\pi/2)\log(1/\eta)}{d-1}.
```

Let $`n\ge 1`$ be an integer, $`P`$ a nonzero polynomial of degree at most $`n`$ with real or complex coefficients, and $`x_0=\cos\theta_0`$ with $`0\lt\theta_0\lt\pi`$. Write $`M=\max_{-1\le x\le 1}|P(x)|`$. Denote by $`N_n(-t/n,t/n)`$ the number of real roots of $`P`$, counted with multiplicity, in the closed interval between the two numbers

```math
\cos(\theta_0-t/n),\qquad \cos(\theta_0+t/n).
```

If

```math
N_n(-t/n,t/n)>\frac{2dt}{\pi}
\qquad\text{for every real } t_1\lt t\lt R,
```

then $`|P(x_0)|\lt\eta M`$. The choice $`\eta=1/2`$ gives (13). No lower bound on $`n`$ beyond $`n\ge 1`$ is needed.

**Which scales count?** The statement uses the cosine endpoints literally, in either order, throughout the range. One may instead require the entire angular window to fit by assuming $`R\le n\min(\theta_0,\pi-\theta_0)`$. One may also intersect each angular window with $`[0,\pi]`$ before taking its cosine image, keeping the same lower bound $`2dt/\pi`$. All three conventions test every scale. Omitting tests is a different hypothesis, treated below.

## Proof

The function $`F(z)=P(\cos(\theta_0+z/n))/M`$ is entire and satisfies

```math
|F(z)|\le e^{|\mathop{\mathrm{Im}} z|}.
```

Indeed, $`w^nP((w+w^{-1})/2)/M`$ extends to a polynomial in $`w`$ with modulus at most one on the unit circle. Apply the maximum principle at $`w=\exp(\pm i(\theta_0+z/n))`$, choosing the sign so that $`|w|=\exp(-|\mathop{\mathrm{Im}} z|/n)`$.

Every counted root has a preimage in $`[-t,t]`$ under $`s\mapsto\cos(\theta_0+s/n)`$, by continuity. This remains true if the cosine turns around within the window, or if the angular window was clipped. Distinct roots have distinct preimages, and composition preserves or increases multiplicity. Thus the number $`C(t)`$ of zeros of $`F`$ in $`|z|\le t`$, with multiplicity, is at least the required count at each scale.

Suppose $`F(0)\ne 0`$. For $`t_1\lt r\lt R`$ with no zero on $`|z|=r`$, Jensen's formula gives

```math
\begin{aligned}
\log|F(0)|
&=\frac{1}{2\pi}\int_0^{2\pi}\log|F(re^{iu})|\,du
  -\int_0^r C(t)\,\frac{dt}{t}
\\ &\le \frac{2r}{\pi}-\frac{2d}{\pi}(r-t_1).
\end{aligned}
```

For the identity, divide out all zeros $`a`$ in the disk, repeated according to multiplicity, and apply the mean value property to the logarithm of the modulus of the zero-free quotient. Each factor $`z-a`$ has mean log modulus $`\log r`$ on the circle, since $`\log|1-(a/r)e^{-iu}|`$ has mean zero. The contribution $`\log(r/|a|)`$ is $`\int_{|a|}^r dt/t`$. The inequality uses the mean $`2/\pi`$ of $`|\sin u|`$.

Letting $`r`$ increase to $`R`$ gives

```math
\frac{|P(x_0)|}{M}\le
\exp\!\left(\frac{2}{\pi}\bigl(d t_1-(d-1)R\bigr)\right)\lt\eta.
```

The conclusion also holds if $`F(0)=0`$. Counting only distinct roots or only roots strictly inside the interval makes the hypothesis stronger. If $`t_1=0`$, the count on arbitrarily small windows forces a root at the center.

## What fails if some scales are skipped?

The remark on page 140 concerns (12) and prints only $`0\le\theta_0+t/n\le\pi`$. The question on page 142 asks for every $`t_1\lt t\lt t_2`$. Suppose one tests the combined count only when the printed positive endpoint lies in range, or only when both endpoints do. Neither rule gives a bound uniform in the center.

In both cases take

```math
P=T_n,\qquad T_n(\cos\theta)=\cos(n\theta),\qquad
\theta_0=\pi-\frac{3\pi}{10n},\qquad
t_1=\frac{\pi}{4},\qquad d=\frac65 .
```

For every $`R>t_1`$ the surviving radii form an interval of positive length, with $`t\le 3\pi/10`$. Each window contains the root at angle $`\pi-\pi/(2n)`$, whose scaled distance is $`\pi/5\lt t_1`$. The required threshold is at most $`18/25\lt 1`$. But

```math
\frac{|T_n(x_0)|}{\|T_n\|_{[-1,1]}}
=\cos(3\pi/10)>\frac12 .
```

This works for every $`n`$, and rescaling to a monic polynomial changes nothing. For a fixed interior center all scales eventually fit, with a sufficient degree $`n\ge R/\min(\theta_0,\pi-\theta_0)`$ that depends on that center.

## Source and method

[…] 

## erdos-szemeredi-weak-delta-systems

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-szemeredi-weak-delta-systems)

## How large a family?

Write $`G(n,k,3)`$ for the maximum with set size $`k`$. The excluded configuration is a **weak Δ-system**. Only the sizes of the intersections must coincide. For instance, the three edges of a triangle qualify.

When $`k/\log_2 n\to\infty`$ and $`\log k=o(\log n)`$, we obtain

```math
\log_2 G(n,k,3)\ge
\bigl(\sqrt 2-o(1)\bigr)\sqrt{k\log_2 n}.
```

The sets follow paths down a binary tree. At a split, every pair that stays together shares more points than any pair that separates. Linear maps let many paths reuse ground points while keeping this strict inequality. For sets of size $`\lfloor(\log_2 n)^2\rfloor`$, this gives at least $`2^{(\sqrt 2-o(1))(\log_2 n)^{3/2}}`$ sets.

The constant $`\sqrt 2`$ is sharp **within the binary tree model of §1 of the proof**. The model requires nested common sets whose sizes exceed all intersections across the preceding split. Even the four edges of a four-cycle avoid weak triples without admitting such a tree. The proof leaves the optimal growth of $`G(n,k,3)`$ and of the maximum with varying set sizes undetermined.
 

## erdos-three-colour-clique-covers

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-three-colour-clique-covers)

## Proof and review

* The proof gives the order-15 example in §1, finds the five large green cliques in §§2–3 and proves the exact bound and equality conditions in §§4–6. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-three-colour-clique-covers/PROOF.md>
* The review compares the printed question with the theorem, checks the argument and describes the scope of the literature search. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-three-colour-clique-covers/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate review passes. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-three-color-clique-cover-maximum) groups the statements from this paper. Each theorem awaits a proof.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Monochromatic clique covers of three-coloured complete graphs*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-three-colour-clique-covers>. Please credit the 1986 authors for the question and R. E. Greenwood and A. M. Gleason for the finite-field colouring used at order 15. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-threshold-subgraphs

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-threshold-subgraphs)

## Proof and review

* The proof gives the stronger finite inequality, examples at every order and equality cases for the inequality. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-threshold-subgraphs/PROOF.md>
* The review compares the two source statements, checks the counting argument and describes the earlier results on books in graphs. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-threshold-subgraphs/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate passes. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-threshold-subgraphs-above-mantel) states them with proof placeholders.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The sharp threshold subgraph bound above Mantel’s theorem*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-threshold-subgraphs>. Credit the 1989 authors for the question. For the prism and array constructions, see the attributions in §§4–5 of the proof. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-triangle-degree-triples

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-triangle-degree-triples)

## Proof and review

* The proof covers exact densities, strict edge thresholds and all integer rounding, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-triangle-degree-triples/PROOF.md>.
* The review gives sources, an obstruction to a greedy choice and checks of sharpness, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-triangle-degree-triples/REVIEW.md>.

OpenAI Codex developed the weighted argument, checked the bounds in separate mathematical reviews and wrote the proof. The result concerns triangle degree triples. The degree sum in Problem 1 and the suggested extension to longer cycles are separate questions.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The mission files below state two of them with proof placeholders.

[cev-feasible-triples](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/cev-feasible-triples) · [cev-triangle-degrees](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/cev-triangle-degrees)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Sharp degree bounds on one triangle*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-triangle-degree-triples>. Please credit the question and the earlier individual bounds to Caccetta, Erdős and Vijayan. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-turan-conjugacy-class-orders

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-turan-conjugacy-class-orders)

## Why the exponential appears

The number of missing powers up to $`B_n(x)`$ tends to a Poisson variable of mean $`8\sqrt\pi\,e^{-x/2}`$. The question asks for the probability of zero. At the other end, count the prime powers dividing the order that are at least

```math
C_n(y)=\frac{\sqrt n}{2b}(L-2\log L+y).
```

For fixed $`x,y`$ the two counts converge jointly to independent Poisson variables. The second Poisson variable has mean $`(2/b)e^{-y/2}`$. Theorem B gives a total variation error of $`O_{x,y}((\log L)^2/L)`$ and treats disjoint intervals at both ends.

Theorem A models the order by a random integer with independent prime exponents. The total variation error is $`O((\log L)/L)`$. Small powers are almost always present. For each prime, take its first power at or above a common cutoff and record which multiples of that power occur as parts. If a part appears in two such records it must be at least as large as the square of the cutoff. Such large parts are rare. The proof also bounds the dependence introduced by conditioning the sum of the parts to equal $`n`$.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying mathematics and the source statement. This is a written proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-turan-conjugacy-class-orders) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The first missing prime power in a random conjugacy class* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Turán for the question and cite the original sources for the results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
 

## erdos-vertex-critical-orientations

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-vertex-critical-orientations)

## How many edges must remain?

Put $`q=k-1`$. If $`J`$ is a subgraph of $`G`$ with $`d(J)=d(G)=k`$ and $`G`$ is vertex-critical, then $`J`$ spans $`G`$. Indeed, $`d`$ is monotone under taking subgraphs, since any orientation of a subgraph extends to the whole graph. Omitting $`v`$ would give $`d(J)\le d(G-v)\lt k`$.

Every vertex of $`J`$ has at least $`2q`$ neighbours. Otherwise, in any orientation of $`J`$, remove a vertex of degree less than $`2q`$ and $`q`$-dicolour the rest by vertex criticality of $`G`$. Some colour occurs on at most one neighbour of the removed vertex. Giving the removed vertex that colour cannot create a monochromatic directed cycle, since such a cycle would need two distinct neighbours of that colour. This contradicts $`d(J)=k`$.

An $`e`$-edge simple graph has at least $`\sqrt{2e}`$ vertices. Summing degrees in $`J`$ gives

```math
|E(J)|\ge q|V(G)|\ge q\sqrt{2e}.
```
 

## erdos-weiss-dot-product-rearrangements

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-weiss-dot-product-rearrangements)

# Full rays of rearranged dot products without the Erdős–Weiss subsequences

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Two questions of Erdős and Weiss

Let $`a_n\uparrow\infty`$ and $`x_n\downarrow0`$ be positive real sequences, indexed from 1. Write

```math
C(\pi)=\sum_{j\ge1}a_jx_{\pi(j)},\qquad
D=\sum_{j\ge1}a_jx_j.
```

Let $`S(a,x)`$ consist of the values of $`C(\pi)`$ for all bijections of the positive integers, and $`I(a,x)`$ of the values for which we can take $`\pi^2=\mathrm{id}`$. Thus fixed points and infinitely many disjoint swaps are allowed in $`I(a,x)`$. Sums may be infinite.

In Theorem 1 of *Dot product rearrangements*, Paul Erdős and Gary Weiss prove that the following condition implies $`S(a,x)=[D,\infty]`$.

**Condition (2).** There are positive integers $`n_1\lt n_2\lt\cdots`$ and $`m_1\lt m_2\lt\cdots`$ such that

```math
a_{n_k}x_{m_k}\longrightarrow 0,\qquad
\sum_{k\ge1}a_{n_k}x_{m_k}=\infty.
```

Question 1 asks whether the full ray, condition (3), implies (2) for the given pair. The preceding Note asks whether $`I(a,x)=S(a,x)`$ always holds. See Theorem 1 on p. 412 and both questions on p. 417. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=4> · <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=9>

**Theorem.** Both answers are negative. The constructions in §§3 and 4 each give a pair of strictly monotone positive sequences with integer $`a_n`$ and $`D\lt\infty`$ for which (2) fails and $`I(a,x)\ne S(a,x)=[D,\infty]`$. Every value in the ray occurs using only finite cycles.

* In §3 at most one three-cycle in addition to disjoint swaps suffices for every value. Involutions miss the interval $`(D+5/2,D+3)`$.
* In §4 exactly one permutation gives $`D+1`$. It has one cycle of each length $`n\ge2`$ and infinitely many fixed points. For each fixed positive integer $`r`$, permutations with all cycle lengths at most $`r`$ miss an interval ending at $`D+1`$.

Robert Young's example on p. 411 already gives a negative answer to the Note by a short deduction in §2. His pair has a gap above the minimum. To answer Question 1 we fill the ray while bounding the sum of the products below 1 in any selection with distinct column indices.

## 2. The cost of crossing a cut

For strictly monotone sequences as above, put

```math
d_i=a_{i+1}-a_i,\qquad b_i=x_i-x_{i+1},\qquad w_i=d_i b_i.
```

Use $`\sigma=\pi^{-1}`$, so column $`x_m`$ is paired with row $`a_{\sigma(m)}`$. For $`[i]=\{1,\ldots,i\}`$ put

```math
H_i=\sum_{m\le i}a_{\sigma(m)}-\sum_{m\le i}a_m.
```

The first $`i`$ rows have the smallest sum among all sets of $`i`$ rows, so $`H_i\ge0`$. Using $`x_m=\sum_{i\ge m}b_i`$ and changing the order of summation of nonnegative terms gives

```math
C(\pi)=\sum_{i\ge1}b_i\sum_{m\le i}a_{\sigma(m)}
      =D+\sum_{i\ge1}b_i H_i.
```

The last equality splits each finite inner sum into the sum of the first $`i`$ rows and $`H_i`$. It holds even at infinity and proves that $`D`$ is the minimum. We call $`\sum_i b_iH_i`$ the excess.

A cut $`i`$ is preserved if $`\sigma([i])=[i]`$. Otherwise at least one row of index at most $`i`$ is replaced by one of index at least $`i+1`$, so $`H_i\ge d_i`$. Crossing the cut costs at least $`w_i`$. If $`\sigma(i)\ge i+2`$, the other $`i-1`$ rows cost at least $`\sum_{j\lt i}a_j`$, so

```math
H_i\ge a_{i+2}-a_i\ge d_{i+1}.
```

An adjacent swap at $`i`$ crosses just cut $`i`$ and costs exactly $`w_i`$ in excess. More generally the swap of $`i\lt j`$ costs $`(a_j-a_i)(x_i-x_j)`$. For disjoint swaps these excesses add, even for infinitely many swaps, by grouping nonnegative costs on the pairs and singletons. When permutations act separately on consecutive finite blocks, all cuts between blocks are preserved and the contributions inside each block depend only on that block.

### What follows from Young's example

Erdős and Weiss credit Robert Young with the pair $`a_i=2^{2^i}`$, $`x_i=1/a_{i+1}`$ as an example where the ray fails. The comparison with involutions below is a further deduction from this pair. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=3>

Here $`a_{i+1}=a_i^2`$, so $`D=\sum_i 1/a_i\lt\infty`$ and

```math
w_i=(1-1/a_i)(1-1/a_{i+1})
```

increases strictly to 1. Every nonidentity permutation crosses some cut, hence costs at least $`D+w_1`$. For the three-cycle $`(\sigma(1),\sigma(2),\sigma(3))=(2,3,1)`$ fixing all later indices, the excess is

```math
T=w_1+(a_3-a_1)b_2
 =w_1+(1-4/256)(1-1/256).
```

Thus $`1\lt T\lt w_1+w_3\lt2`$, since $`w_1=45/64`$ and $`w_3=(1-1/256)(1-1/65536)`$. A single adjacent swap costs less than 1. Two disjoint adjacent swaps cost at least $`w_1+w_3`$ together, since the later one starts at 3 or beyond. A nonadjacent swap starting at $`i`$ costs at least

```math
(a_{i+2}-a_i)b_i=(a_i^2-1)(1-a_i^{-3})\gt2.
```

[…] 

## gyarfas-sarkozy-equal-matchings

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/gyarfas-sarkozy-equal-matchings)

# The largest equal matchings in a star edge coloring

OpenAI Codex and Cinna Davis, 26 December 2026

In a balanced bipartite graph with $`n`$ vertices per part, how large can $`r/n`$ be if a star edge coloring partitions the edges into $`t`$ matchings of size $`r`$? For each $`t\ge 1`$, we determine the maximum as $`n`$ varies. Each optimum can be attained in a graph without four-cycles. The largest fixed fraction attainable with arbitrarily many colors is $`2/3`$.

**Scope.** We use the extremal reading of the A-variant in the first question after Theorem 2.2 of [Gyárfás and Sárközy, pp. 113–114](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=6). The question starts with A, then prints B and says “for any sequence”. We fix $`r/n`$ and maximize $`t`$ over graphs at each admissible size. For A, this maximum tends to infinity at $`r=2n/3`$ through all multiples of three. The same holds for C. An arbitrary sequence can keep just one matching at every admissible size. For B alone, the authors already give unboundedly many perfect matchings. [Erdős 1178](https://www.erdosproblems.com/1178) remains open.

## Statement

Both parts of the simple bipartite graph have $`n`$ vertices. In an **A-coloring**, the edges are properly colored and no path or cycle of four edges uses just two colors. This is a star edge coloring. In a **B-coloring**, the edges are properly colored and every four-cycle has four distinct colors. A **C-coloring** satisfies both conditions.

Let $`c_t`$ be the largest $`r/n`$ obtainable, as $`n`$ varies, by partitioning the edges into $`t`$ color classes of size $`r`$ in an A-coloring.

**Theorem.** For $`t\ge 1`$, we have

```math
\begin{array}{c|c}
 t & c_t\\ \hline
 3s,\ s\ge 1 & (2s+1)/(3s+1)
 \\ 3s+1,\ s\ge 0 & (2s+1)/(3s+1)
 \\ 3s+2,\ s\ge 0 & 3(s+1)(2s+1)/(3s+2)^2 .
\end{array}
```

The same formula holds for C-colorings.

Gyárfás and Sárközy proved $`c_t\le (2t+1)/(3t)`$ for $`c_t>2/3`$ in [Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=5). Their cube, with colors removed as needed, attains $`c_t=3/4`$ for $`t=2,3,4`$. The theorem above attains their bound for every $`t\equiv 1\pmod 3`$. For the other two residues, keeping the integrality of the degrees gives the sharp upper bound.

## Upper bound

The [proof of Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=9) bounds intersections of the sets of vertices covered by two colors. Keeping the degree squares in that count gives the moment bound below. We prove it by a local orientation, since the same orientation will specify the construction. Omoomi, Roshanbin and Vahid Dastjerdi use this representation of colors at the root of a height-two tree in [Theorem 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p6/pdf/#page=7).

For each vertex $`x`$, let $`S_x`$ be its set of incident colors and let $`d_x=|S_x|`$. At $`x`$ draw an arrow from an incident edge $`xy`$ to another incident edge $`xz`$ if the color of $`xz`$ also occurs at $`y`$.

There cannot be arrows in both directions between two incident edges. Such arrows would extend the two-edge path at both ends to an alternating path or cycle of four edges. In a bipartite simple graph, the two added vertices are either distinct new vertices or one new vertex closing the cycle.

At each end of $`xy`$ the edge sends $`|S_x\cap S_y|-1`$ arrows. Hence

```math
 2\sum_{xy\in E}(d_x+d_y-t-1)
 \ \le\ 2\sum_{xy\in E}(|S_x\cap S_y|-1)
 \ \le\ \sum_x\binom{d_x}{2}.
```

Write $`D`$ for the degree of a uniformly random vertex, and set $`b=(2t+1)/3`$. Using $`\sum_{xy\in E}(d_x+d_y)=\sum_x d_x^2`$ gives

```math
 \mathbb E D^2\le b\,\mathbb E D,\qquad
 \mathbb E D=tr/n.
```

Set $`a=\lfloor b\rfloor`$. The integer $`D`$ satisfies $`(D-a)(D-a-1)\ge 0`$. Thus

```math
 (2a+1-b)\mathbb E D\le a(a+1).
```

Dividing by $`t(2a+1-b)`$ gives the three entries of the table.

## From local tournaments to an edge coloring

Dvořák, Mohar and Šámal show in [Theorem 5.1(b)](https://arxiv.org/pdf/1011.3376#page=7) that a simple cubic graph admits a star edge coloring with four colors exactly when it covers the cube. Here we construct a cover from tournaments at the vertices of a base graph. The step is to make the two local prescriptions agree along each edge and give every color the same number of edges.

Start with a simple balanced bipartite graph $`G`$ of maximum degree at most $`t`$. At each vertex $`x`$ orient every pair of incident edges, obtaining a tournament. Suppose the outdegree of the edge $`e=xy`$ in the tournament at $`x`$ is

```math
 d_x+d_y-t-1. \tag{1}
```

The requirement at $`y`$ gives the same outdegree. We first explain why an appropriate graph with such tournaments suffices.

[…] 

## hajnal-singular-cardinal-threshold

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/hajnal-singular-cardinal-threshold)

## How small can the test sets be?

Let $`\mu`$ be any infinite singular cardinal and put $`\theta=\mathop{\mathrm{cf}}(\mu)`$. Assume $`2^\mu=\mu^+`$. On $`\mu^+`$ there is one family with all three properties below.

- Each member has order type $`\mu`$.
- Distinct members have intersection of size less than $`\mu`$.
- Every set of order type at least $`\mu\cdot\theta`$ contains exactly $`\mu^+`$ distinct members.

The product is ordinal. At $`\aleph_\omega`$ the threshold consists of countably many successive blocks, each of type $`\omega_\omega`$. The whole test still has just $`\aleph_\omega`$ points.

**The lower bound holds in ZFC.** Given any family of almost disjoint $`\mu`$-element sets on $`\mu^+`$ and any smaller order type, some set of that type leaves $`\mu`$ points of each member outside it. This holds even if the family members have arbitrary order types.

Section 2 adapts the interval argument in Komjáth’s Theorem 5(b), <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=96>. Fix a partition into intervals below each possible supremum of a test. A test consisting of $`\theta`$ successive blocks of type $`\mu`$ must have $`\mu`$ points in arbitrarily late intervals. On each such interval we bound both the number of points chosen and the number of previous sets avoided by the same infinite cardinal below $`\mu`$. These bounds grow to $`\mu`$. Each previous member with the same supremum is eventually avoided, and at every step there are enough points left to choose.
 

## kvwx-colorability

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/kvwx-colorability)

## How the proof works

1. [The rooted-block construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED.md) assigns random colors, excludes edges within a color class and compensates for the resulting correlations by changing the probabilities of small graphs. It gives a positive distribution and bounds each signed edge moment through degree $`\lceil\log^6 n\rceil`$. The sum of squares through degree $`\lfloor(\log n)^{3/2}\rfloor`$ already proves Conjecture 19.
2. [The correction argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT.md) changes every positive probability by a factor of $`1+o(1)`$ uniformly on the same support. Counting distinct endpoints controls the inverse moment matrix and high moments of the correction. A finite-dimensional extension argument gives exact independence.

The [construction review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED-REVIEW.md) checks the cancellations and compares earlier models. The [review of exactness](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT-REVIEW.md) covers positivity, prior methods of matching moments and the relation to limited independence in random graphs. Independent OpenAI Codex reviewers checked the written arguments. There is no Lean proof or external referee report.

The distribution is an existence result. It supplies neither an efficient sampler nor the deterministic Ramsey construction asked for in [Erdős 78](https://www.erdosproblems.com/78).

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/kvwx-colorability) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *Exact edge independence in colorable graphs*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/README.md). Please cite the earlier work credited in the paper separately.

</details>
 

## nguyen-splitting

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/nguyen-splitting)

# Nguyen's splitting question for induced paths

OpenAI Codex and Cinna Davis · 26 December 2026

The last two vertices of an induced four-vertex path are adjacent and both miss the first vertex. We construct graphs in which every induced subgraph has a cut that prevents these two vertices from lying on the required side. The graphs have no large pure pair. This gives a negative answer to the question before Lemma 3.6 in Tung H. Nguyen's *Erdős–Hajnal for excluding paths*, <https://arxiv.org/pdf/2610.24887v2#page=16>.

We also determine which fixed rooted patterns satisfy the exact alternative. For paths of arbitrary length, permitting a small proportion of missing edges at each vertex of a dense pair gives a positive theorem.

## The two outcomes

Graphs are finite and simple. Copies are induced. Write $`|F|`$ for the number of vertices of a graph $`F`$. For a graph $`H`$ with a specified root $`z`$, call $`F`$ *splittable for* $`(H,z,x)`$ if every partition $`X,Y`$ of $`V(F)`$ satisfying

```math
|X|\ge x|F|,\qquad Y\ne\varnothing
```

admits a copy of $`H`$ with $`z`$ in $`Y`$ and all other vertices in $`X`$. The copy may depend on the partition. For the path on $`r`$ vertices rooted at an endpoint this is Nguyen's $`(r,x)`$-splittability.

A blockade of length $`k`$ and width at least $`w`$ is a list of $`k`$ pairwise disjoint nonempty vertex sets, each of size at least $`w`$. It is pure if each pair is complete or anticomplete. The choice can vary with the pair.

Take real parameters and an integer order satisfying

```math
0\lt x\le y\le 2^{-8},\qquad n>x^{-4}.
```

Nguyen's Lemma 3.5, <https://arxiv.org/pdf/2610.24887v2#page=15>, gives one of the following in every graph on $`n`$ vertices.

1. A pure blockade of width at least $`n/k^8`$ for some integer length $`y^{-1/2}\le k\le 1/x`$.
2. A single induced subgraph $`F`$ of order at least $`y^2n`$ that is $`(3,x)`$-splittable.

The question is whether one can replace $`3`$ by $`4`$.

## A cut excluding every long path in the required position

**Theorem 1.** For every $`0\lt\alpha\lt 1/2`$ there are arbitrarily large graphs $`K`$ of order $`n`$ with the following properties.

- No pure pair has both sides of size at least $`\alpha n`$.
- Every induced $`F`$ of order at least two has a partition with $`|X|\ge |F|/2`$ and $`Y\ne\varnothing`$ such that, for each $`v\in Y`$, the nonneighbors of $`v`$ in $`X`$ form a stable set.

In particular no such $`F`$ is $`(r,x)`$-splittable for any $`r\ge 4`$ and $`0\lt x\le 1/2`$.

**Proof.** We build the complement $`G`$ of $`K`$. Fix positive integers $`t,D`$ with

```math
2^{-t}\lt\alpha/2,\qquad D\alpha^2>\log 3,
```

where the logarithm is natural. Let $`n`$ be a sufficiently large multiple of $`2^t`$.

First choose a graph $`G_0`$ of maximum degree at most $`2D`$ in which every two disjoint sets of size at least $`\alpha n`$ have an edge between them. To do so, choose $`D`$ independent uniform permutations of the vertices. Join every vertex to each of its images, discarding loops and duplicate edges. Each permutation contributes at most two neighbors per vertex. For fixed disjoint sets $`U,V`$ of the indicated sizes, sampling without replacement gives

```math
\Pr\bigl(\pi(U)\cap V=\varnothing\bigr)
=\prod_{i=0}^{|U|-1}\left(1-\frac{|V|}{n-i}\right)
\le \exp(-|U||V|/n).
```

If there is no edge between $`U`$ and $`V`$, every permutation has this avoidance property. There are at most $`3^n`$ ordered disjoint pairs, so the probability of any failure is at most $`3^n\exp(-D\alpha^2n)\lt 1`$.

Recursively bisect the vertex set into equal parts for $`t`$ levels. Process the levels from the root down. At a split into $`A,B`$, join every pair in $`A`$ with a common neighbor in $`B`$, and every pair in $`B`$ with a common neighbor in $`A`$. This uses the current graph, including edges added at earlier levels. The operation leaves the edges from $`A`$ to $`B`$ unchanged, as do all later operations. Thus every vertex on either side has a clique of neighbors on the other side.

If the maximum degree before one level is $`d`$, each new neighbor of a vertex is reached by a two-edge walk through the opposite child. The new maximum degree is at most $`d+d^2`$. After $`t`$ levels it is bounded by a constant depending only on $`D,t`$. Complete each terminal part to a clique. This preserves all earlier clique conditions and adds at most $`2^{-t}n-1`$ neighbors per vertex. The resulting graph $`G`$ has maximum degree below $`\alpha n`$ for large $`n`$. Hence it has no complete pair of the specified size. It still contains $`G_0`$, so it has no anticomplete pair of that size either. Complementation gives the first assertion for $`K`$.

[…] 

## pach-raz-solymosi-rigidity

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/pach-raz-solymosi-rigidity)

# Dense planar frameworks with no rigid part on three or more vertices

OpenAI Codex and Cinna Davis

A classical flexible framework puts the two classes of a complete bipartite graph on perpendicular lines. Each vertex then has all its neighbors on one line. Take a translated copy and join corresponding vertices. The new neighbor at each vertex lies off that line. Rotating the translation vector gives a second motion, which prevents a rigid part from spanning the two copies.

## The question

Let $`G=(V,E)`$ be a finite simple graph on $`n`$ vertices. A planar framework consists of $`G`$ and a placement $`p:V\to\mathbb R^2`$. Its bars are the edges of $`G`$. Two placements are equivalent if they agree on all bar lengths. They are congruent if they agree on the distances between all pairs of labeled vertices. The framework is rigid if every sufficiently close equivalent placement is congruent to $`p`$.

In *Erdős’s unit distance problem and rigidity*, Pach, Raz and Solymosi ask whether the following two conditions force a rigid subgraph on at least four vertices, with the placement inherited from $`p`$.

* The graph has $`\lvert E\rvert\gtrsim n^{7/6}`$.
* For every vertex $`v`$, there is no line containing all of $`p(N_G(v))`$.

See Definition 2 and Conjecture 7 in <https://doi.org/10.4230/LIPIcs.SoCG.2026.83>. The placement in this question can have different bar lengths.

**Theorem.** For every integer $`m\ge 2`$ there is an injectively placed bipartite framework with

```math
n=4m,\qquad \lvert E\rvert=\frac{n^2}{8}+\frac n2
```

such that every neighborhood meets the second condition, no two bars at a vertex are parallel, and every subframework on at least three vertices is flexible.

The ratio of this edge count to $`n^{7/6}`$ tends to infinity. This disproves Conjecture 7. The same examples disprove Theorem 5 as stated in that paper, which assumes $`\lvert E\rvert=\Omega(n^{1+\alpha})`$ for fixed $`\alpha>1/2`$ and sufficiently large $`n`$. Take $`\alpha=3/4`$.

## How to exclude every rigid part

Suppose $`G`$ is triangle-free. Assume that for each nonedge $`uv`$ of $`G`$ there are placements arbitrarily close to $`p`$ that preserve every bar length and change the distance between $`u`$ and $`v`$.

Take any subgraph on at least three vertices. Among any three of its vertices there is a nonedge of the **whole graph**. Restrict placements that change this distance to the vertices of the subgraph. They are arbitrarily close and equivalent to its inherited placement, yet they change a pair distance. This rules out rigidity even if the subgraph omits some of the available edges. We may choose a different motion for each nonedge.

## Two copies and a matching

Write $`H=K_{m,m}`$ with classes $`a_1,\ldots,a_m`$ and $`b_1,\ldots,b_m`$. Use the Dixon mechanism of the first kind, described on page 4 of Hellmuth Stachel’s *On the Flexibility and Symmetry of Overconstrained Mechanisms*, <https://www.geometrie.tuwien.ac.at/stachel/royal_preprint.pdf#page=4>. For $`\lvert t\rvert\lt 1/2`$ set

```math
q_{a_i}(t)=(\sqrt{i^2+t},0),\qquad
q_{b_j}(t)=(0,\sqrt{j^2-t}).
```

The squared length of $`a_i b_j`$ is always $`i^2+j^2`$. In either class the distance between distinct indices $`i,j`$ is

```math
\frac{\lvert i^2-j^2\rvert}{\sqrt{i^2\pm t}+\sqrt{j^2\pm t}},
```

where both signs are positive for the first class and both negative for the second. The denominator is strictly monotone, so this motion changes every within-class distance.

For each label $`u`$ of $`H`$ put one vertex in each of two copies and join the two by a bar. Keep all edges of both copies. With $`d=(4m,4m)`$ and $`R_\theta`$ the rotation about the origin through angle $`\theta`$, place the two vertices at

```math
q_u(t),\qquad q_u(t)+R_\theta d.
```

At $`t=\theta=0`$ the copies lie in disjoint squares $`[0,m]^2`$ and $`[4m,5m]^2`$, with all vertices distinct. This is the specified placement. Small parameter changes preserve injectivity by continuity. Each matching bar has length $`\lVert d\rVert`$, and both copies retain every original bar length.

At each vertex the $`m`$ neighbors in its copy lie on the opposite axis of that copy. The matching neighbor lies in the other square, off that axis. Since $`m\ge 2`$, the neighbors cannot all lie on a line. At a fixed vertex the original bars have distinct negative slopes $`-j/i`$, and the matching bar has slope one.

The Dixon motion handles all nonedges within a copy. A nonedge across the copies joins different labels, say $`u`$ in the shifted copy and $`v`$ in the first. Fix $`t=0`$ and put $`c=q_u(0)-q_v(0)\ne 0`$. Its squared distance is

```math
\lVert c+R_\theta d\rVert^2
=\lVert c\rVert^2+\lVert d\rVert^2+2c\cdot R_\theta d.
```

[…] 

## sidon-four-basis

[Source](https://github.com/1337isnot1337/solved-conjectures/tree/71c3345fe29f46745f264ee48e197e57b29719df/results/sidon-four-basis)

## How the construction works

Some integers have a unique four-term representation that uses a designated element. Each element receives infinitely many such witnesses. To retain enough triple sums elsewhere, the proof counts several representations of the same integer together with the equations that could force a member of each representation to be deleted. A separate counting argument produces the matching lower bound on the number missed.

[Construction and proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/SIDON.md) · [Earlier results and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/SOURCES.md) · [Previous interval results](https://github.com/1337isnot1337/solved-conjectures/tree/11da9814602f48c91e837994e8d2c00025237da0/research/grekos-minimum-order)

Independent written reviews covered the construction, the estimates for deletion witnesses, the lower bound, the interval estimates and the deductions from prior work. The proof has not been formally verified.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/sidon-four-basis) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *A minimal Sidon basis of order four with few missing triple sums*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/README.md). Please cite the earlier work credited in the paper separately.

</details>
 

