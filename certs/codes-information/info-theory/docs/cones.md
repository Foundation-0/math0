# Polymatroids and information inequalities

The 30 cone records comprise 17 cover or chain identities, two identities
with an auxiliary variable, four rational vectors, six binary linear
images, and one nonlinear distribution. A record verifies a specific
claim. The extension arguments and the passage from entropy to volume are
given below.

## Coordinates and elemental inequalities

A set is a bit mask. Bits of value 1, 2, 4, 8, 16 denote $A,B,C,D,E$.
An entropy vector or coefficient vector lists the nonempty masks in
increasing order. $h(0)=0$ is implicit. For $n$ variables the elementary
rows are ordered as follows.

1. For each bit $i$ in increasing order, use $H(i\mid [n] \setminus i)$.
2. For each pair of bits $i<j$ in lexicographic order, use
   $I(i;j\mid K)=h(iK)+h(jK)-h(K)-h(ijK)$ for each disjoint mask
   $K$ in increasing order, including zero. Juxtaposition means union.

This gives $n+\binom n2 2^{n-2}$ rows, hence 3, 9, 28, 85 for $n=2,3,4,5$.
Decreasing a conditioning set one variable at a time expresses the
increase in conditional entropy as a sum of the second kind of row.
This recovers monotonicity for any conditioning set and diminishing
returns, hence all submodularity inequalities.

A `shannon` payload gives $n$, mode, $h$, and every elemental slack.
Mode 0 checks feasibility. Mode 1 requires only $I(A;B)$ to be negative,
with value $-1/10^7$. Mode 2 requires only the first monotonicity slack
to be negative, with value $-1$. Mode 3 checks the Vámos ranks and
appends the Zhang–Yeung slack.

## Covers and projections

A `farkas` payload gives $n$, form, multiplicity $k$, set count $r$,
the $r$ nonempty masks, the target coefficients, then one nonnegative
rational multiplier per elemental row. Each bit must be covered exactly
$k$ times. Repetitions are allowed and $1\le k,r\le64$.
Let $F=[n]$ and $T=\sum_S h(S)-k h(F)$.

| Form | Target |
| --- | --- |
| 0 | Chain rule, $h(F)-\sum_i H(i\mid 1,\ldots,i-1)$ in variable order |
| 1 | Subadditivity, $T$ for the partition into the first variable and its complement |
| 2 | Han, $T/(n-1)$ for all single deletions |
| 3 | Shearer, $T$ for the given regular cover |
| 4 | Loomis–Whitney, $T$ for all single deletions |

For the chain rule, expansion telescopes and the conic combination is
empty. For each cover set, expand entropy by the chain rule in bit order.
In the term for $i\in S$, add each missing predecessor $j$ to the current
conditioning set $K$. The difference between the old and new term is
$I(i;j\mid K)$. The new terms sum to $k h(F)$ across the cover, yielding
the multipliers. Both verifiers compare every coefficient and check that
the independent fair-bit vector $h(S)=|S|$ attains equality. The
`iid2`, `iid3`, and `iid4` records supply the corresponding distributions.

For finite nonempty $U$ in a product of $n$ sets, draw a point uniformly
from $U$. Its entropy is $\log_2|U|$ and the entropy of a projection is
bounded by the log of its support size. Applying form 4 and exponentiating
gives $|U|^{n-1}\le\prod_i |\pi_{F\setminus i}(U)|$. The empty case is
immediate. Cartesian boxes give equality. The same volume inequality for
compact subsets of Euclidean space follows by taking decreasing dyadic
outer covers by closed cubes. The projection counts are the counts of the
projected cubes, and multiplying by the respective powers of the side
length cancels the common scale. The projected covers decrease to the
projections of the compact set, so continuity of measure gives the limit.

## Zhang–Yeung and the four-variable gap

The `zy` and `ingleton` records give 15 target coefficients, 85 nonnegative
elemental multipliers on five variables and signed multipliers for specified
equalities. The remaining 16 target coefficients must vanish. Python
evaluates the expressions on each coordinate basis vector. C accumulates
the signed coefficients of every entropy term.

Use the valid inequality in the orientation

$$Z= I(A;B)+I(A;CD)+3I(C;D\mid A)+I(C;D\mid B)-2I(C;D)\ge 0.$$

Its target in mask order is

```text
-1 0 -1 -2 3 1 0 -2 3 1 0 3 -4 -1 0
```

For any finite joint law, sample $E$ from $P(A\mid C,D)$ independently
of $(A,B)$ given $(C,D)$. The kernel on null conditioning events is
arbitrary. The law of $ECD$ equals the law of $ACD$. The five equalities,
in order, are $H(ES)-H(AS)=0$ for $S=\varnothing,C,D,CD$, then
$I(E;AB\mid CD)=0$. Their signed multipliers are $(1,-2,-2,3,-3)$.
Add the following eleven elemental terms, each with unit weight.

$$
\begin{aligned}
 &I(A;B\mid E)+I(A;E\mid C)+I(A;E\mid D)+I(A;E\mid BCD)\\
+{}&I(B;E\mid C)+I(B;E\mid D)+I(B;E\mid ACD)\\
+{}&I(C;D\mid AE)+I(C;D\mid BE)+I(C;E\mid ABD)+I(D;E\mid AB).
\end{aligned}
$$

The sum including the signed equalities is exactly $Z$. Thus the copy
construction makes $Z$ nonnegative for entropic vectors. See also
[Dougherty, Freiling and Zeger on non-Shannon inequalities and the copy lemma](https://arxiv.org/abs/1104.3602).

Group the eight Vámos elements into four pairs. Single pairs have rank
2, unions of two have rank 3 except $AB$ of rank 4, and larger unions
have rank 4. Of the 28 elemental slacks, 14 vanish and 14 equal one.
The five quantities $I(A;B), I(A;CD), I(C;D\mid A), I(C;D\mid B), I(C;D)$
are $0,1,0,0,1$, respectively. Hence $Z=-1$. The closed halfspace $Z\ge0$
contains the closure of the entropic region and excludes this feasible
polymatroid. This proves $\overline{\Gamma_4^*}\subsetneq\Gamma_4$.

## The scope of Ingleton's inequality

Let $G=I(A;B\mid C)+I(A;B\mid D)+I(C;D)-I(A;B)$. For subspaces over
any field take $h(S)$ to be the dimension of the sum and take $E=A\cap B$.
Dimension is monotone and submodular by the dimension formula. The
equalities $H(E)-I(A;B)=0$, $H(E\mid A)=0$, $H(E\mid B)=0$ follow by
the same formula and inclusion. The `ingleton` record uses multipliers
$(1,-2,-2)$ in this order and checks a decomposition of $G$ with 12
nonzero elemental multipliers. To see the choice of terms, for $X=C,D$
expand

$$
\begin{aligned}
I(A;B\mid X)-H(E\mid X)
={}&I(A;B\mid EX)+H(E\mid ABX)\\
&+I(E;X\mid A)+I(E;X\mid B)-H(E\mid A)-H(E\mid B).
\end{aligned}
$$

The remaining terms use
$H(E\mid C)+H(E\mid D)+I(C;D)-H(E)=I(C;D\mid E)+H(E\mid CD)$.
Expand each conditional entropy with a positive sign down to
$H(E\mid ABCD)$. This proves $G\ge0$ for representable ranks. Uniform
linear images over a finite field scale the dimensions by the common
positive factor $\log_2|\mathbb F|$.

A `subspace` payload lists $n$, input dimension $r$, the $n$ group
sizes, the grouped binary row masks, minimum distance, all nonempty
entropies, then $G,Z$ when $n=4$. Feed all $2^r$ equiprobable inputs
to the indicated linear forms. Python counts projected fibers and
checks uniformity, while C computes ranks over $\mathbb F_2$. Both
enumerate the nonzero inputs to check minimum Hamming weight and require
an injective full map. The examples include the $[3,2,2]$ parity code
meeting the Singleton bound, a $[7,4,3]$ Hamming code grouped as
$2+2+2+1$ bits, and a nontrivial intersection attaining $G=0$.

Finally let $C,D$ be independent fair bits, $A=C\land D$, $B=C\lor D$.
The `nonlinear` record begins with the four equiprobable atom masks
$0,6,10,15$. Its remaining six fields give $2^{4x}$ for
$x=I(A;B), I(A;B\mid C), I(A;B\mid D), I(C;D), G, Z$ in order.
For projection multiplicities $m_j$, use
$2^{4H(S)}=4^4/\prod_j m_j^{m_j}$. All comparisons are rational.
The conditional informations vanish since fixing either input makes
one output constant. Here $2^{4G}=729/1024<1$ and $2^{4Z}=108>1$.
The entropic counterexample requires no group search or rationality
assumption on the logarithms.
