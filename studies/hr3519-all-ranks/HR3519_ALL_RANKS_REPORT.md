# The sharp universal gap for the $(k+2)$-nd degree of an intersecting family

**Research report • 30 December 2026 • N1_provisional**

## Result

**Theorem.** Let $k\ge2$ and $n\ge2k+3$. Suppose any two members of $\mathcal F\subseteq\binom{[n]}k$ intersect. With vertex degrees in decreasing order, including ties,
$$
d_{k+2}(\mathcal F)\le D(n,k):=\binom{n-2}{k-2}.
$$
A full star attains equality. The least universal additive gap is three.

This report gives a computer-assisted proof of the all-ranks assertion in [Huang–Rao, Question 5.1](https://arxiv.org/pdf/2602.01692#page=12) tracked in [#3519](https://github.com/1337isnot1337/solved-conjectures/issues/3519). The proof is proposed for independent review. The exact programs check finite inequalities and witnesses. The mathematical reductions are written proofs.

Define $n_0(k)$ as the least starting value in the domain $n\ge k+2$ for which the inequality holds forever. The results include

| $k$ | $n_0(k)$ | Last failure | $d_{k+2}$ there | $D$ there |
|---:|---:|---:|---:|---:|
| 2 | 4 | none in domain | none | none |
| 3 | 8 | 7 | 6 | 5 |
| 4 | 11 | 10 | 30 | 28 |
| 5 | 13 | 12 | 125 | 120 |
| 7 | 17 | 16 | 2023 | 2002 |

For every $k\ge3$ the threshold is either $2k+2$ or $2k+3$. The cached proof for [#3494](https://github.com/1337isnot1337/solved-conjectures/issues/3494) gives the former for all sufficiently large $k$, with an unspecified starting rank. That proof and the contents of Huang–Rao are external citations; the proof below does not depend on them. The present cutoff of 599 applies **only to the analytic proof of gap three**. The table does not classify all failures at gap two.

### Proof strategy

First descend in $n$ by shifting and taking a shadow. This leaves $n=2k+3$, where complements of certain traces differ in size by exactly three. Pairing them gives a lower bound on the loss of total degree on the top $k+2$ points relative to a star. Applying the same bound to one more point also controls the largest outside degree. The Kneser spectrum forces a lower bound on the sum of squared degrees. Together these bounds would force very few exceptional edges outside the largest star. The shadow of those edges forces too many. Sections 1–6 give the reductions, Section 7 the finite certificate, and Section 8 the infinite tail. Sections 9–10 document the examples and verification.

## 1. Preliminary facts and descent

Write $[m]=\{1,\ldots,m\}$. Binomials with inadmissible integer lower indices are zero. The $u$-shadow of a family consists of all $u$-sets contained in a member. A point is high when its degree strictly exceeds $D$.

**Shifts.** A shift $j\to i$ replaces $j$ by $i$ in each edge containing $j$ but missing $i$ whenever the new edge is absent. This preserves size and intersection. Indeed, two newly moved edges meet at $i$. If a moved edge were disjoint from an unmoved one, the latter would contain $j$ and miss $i$. Its own replacement must already have existed and would have missed the original of the moved edge. Repeated effective shifts toward earlier points terminate by the sum of the labels. A family stable under the allowed shifts contains every replacement obtained by those moves.

**Shadow estimate.** For a nonempty family of $w$-sets of size $\binom{x}{w}$, real $x\ge w$, the $u$-shadow has size at least $\binom{x}{u}$ for $0\le u<w$. In particular if the size is at most $\binom{z}{w}$, the shadow is at least the size times $\binom{z}{u}/\binom{z}{w}$, since this ratio decreases with $z$.

A proof of the Lovász estimate follows for completeness. It suffices to descend one level repeatedly. For $w=1$ it is immediate. For $w\ge2$ the curve $F_w(\binom{x}{w})=\binom{x}{w-1}$ is concave for $x\ge w-1$. Its derivative with respect to the binomial argument, in the interior, is
$$
\frac{w}{x-w+1+1/\sum_{i=0}^{w-2}(x-i)^{-1}},
$$
which decreases. Induct on the size of the ground set, with single-edge families immediate. Choose a point of minimum positive degree on the support of size $m$. The degree $d$ is at most $w\binom{x}{w}/m\le\binom{x-1}{w-1}$ since $m\ge x$. Set $a=\binom{x}{w}-d\ge\binom{x-1}w$. If $a=0$ then the minimum degree equals the family size, so every support point lies in every member and $|\mathcal F|=1$, the base case. The shadow away from the point has at least $F_w(a)$ elements by induction on the deletion, and the part through the point has at least $\binom{z}{w-2}$ by induction on its link, where $d=\binom{z}{w-1}$ and $z\le x-1$. The last secant of length $d$ ending at $\binom{x}{w}$ has slope at most that of the secant on $[\binom{x-1}{w},\binom{x}{w}]$. Thus
$$
F_w\left(\binom{x}{w}\right)-F_w(a)
\le d\frac{\binom{x-1}{w-2}}{\binom{x-1}{w-1}}\le\binom{z}{w-2}.
$$
This proves the claim.

**Descent in $n$.** For $k\ge3$ fix $k+2$ high points and choose a last point $v$ outside them. Shift $v$ into all other points until stable. No chosen degree decreases. Fix a chosen point $i$. On the $n-2$ points other than $i,v$, let $\mathcal A$ be the $(k-2)$-sets completing $\{i,v\}$ and $\mathcal B$ the $(k-1)$-sets completing $i$ without $v$. Every one-step extension of $\mathcal A$ belongs to $\mathcal B$. If $|\mathcal A|>\binom{n-3}{k-3}$, its complements have size $n-k$ and count greater than $\binom{n-3}{n-k}$. Their one-step shadow gives $|\mathcal B|>\binom{n-3}{k-2}$. If $|\mathcal A|\le\binom{n-3}{k-3}$, the same conclusion follows from $|\mathcal A|+|\mathcal B|>D$ by Pascal's identity. Thus all chosen points remain high after deleting $v$. Iterate down to the desired starting size.

**Normalization at the boundary.** Let $T$ consist of $k+2$ high points. Shift all outside points toward $T$ and also impose a fixed shift order within the outside. These operations never decrease degrees in $T$. Stability implies that each point in $T$ has degree at least each outside degree, by replacing an outside point with the chosen point whenever it is absent. The outside degrees are likewise ordered. Relabel within $T$ by degree. In particular the family is stable under all shifts from outside $[l]$ into $[l]$ for both $l=k+2,k+3$ when these are needed.

For any such $l$, disjoint traces $X,X'$ on $[l]$ of two members require
$$
|\text{common outside points}|\ge l+1-|X|-|X'|. \tag{1}
$$
Otherwise replace the common outside points in one member by distinct unused points inside $[l]$, giving disjoint members. The same reasoning applies to an empty trace paired with itself.

## 2. Ranks two, three and four

A graph with meeting edges $ab,ac$ has all edges through $a$ unless $bc$ occurs, in which case all edges lie in the triangle. This proves rank two, including the trivial smaller families.

For ranks three and four use $(k,n)=(3,8),(4,11)$ and normalize as above. A trace of size $i\le2$ has to meet every edge. Indeed a disjoint trace of size $j$ would require at least $k+3-i-j>k-j$ common outside points. A singleton cover gives a subfamily of a star, which cannot fail.

Suppose two points $x,y$ of $T$ cover the family. On the other $n-2$ points form the two families $A,B$ of $(k-1)$-sets obtained by removing $x$ or $y$ from edges containing exactly that one of the pair. Every member of $A$ meets every member of $B$. Let $\mathcal J=A\cap B$ have size $g$ and let $\mathcal K$ be all $(k-1)$-sets disjoint from at least one member of $\mathcal J$. Then $A\cup B$ misses $\mathcal K$. For each $v\in T\setminus\{x,y\}$,
$$
d_v\le\binom{n-3}{k-3}+\binom{n-3}{k-2}+d_{\mathcal J}(v)-d_{\mathcal K}(v).
$$
So $g>0$ and $d_{\mathcal J}(v)>d_{\mathcal K}(v)$ throughout that $k$-set. By Erdős–Ko–Rado (EKR, also proved in Section 4), $g\le5$ or $28$. At most $k$ members omit only one of these $k$ points. Some $v$ is missed by at least
$r=\lceil(g+\max(0,g-k))/k\rceil$ members. Complement them off $x,y,v$. Their $(k-2)$-shadow belongs to the link of $v$ in $\mathcal K$. At rank three this gives at least 3 points, whereas $g-r\le2$. At rank four a single complementary 5-set gives 10 pairs. If $r\ge6$, the shadow estimate with $\binom65=6$ gives at least 15 pairs. For $r<6$ we have $g-r\le10$, and otherwise $g-r\le15$. This excludes both cases.

With no trace of size at most two, triples are confined to the five chosen points, with degrees at most 6. For rank four, the fifteen internal edges contribute at most 60 incidences. There are ten complementary pairs of possible triple traces. If both traces in a pair occur, their outside singletons must all coincide. Otherwise at most five completions occur. Total degree on $T$ is at most $60+10\cdot5\cdot3=210<6\cdot37$. This finishes both ranks by descent.

## 3. A bound for two sums of largest degrees

From now on assume a normalized counterexample at $k\ge5$, $n=2k+3$. Use
$$
b=k+1,\quad t=k+2,\quad M=\binom{n-1}{k-1},\quad
D=\binom{n-2}{k-2},\quad L=M-D=\binom{n-2}{k-1}.
$$
Put $e_i=d_i-D$, $q=M-|\mathcal F|$, $g=|\mathcal F|-d_1$. EKR gives $q\ge0$. A subfamily of a star cannot fail, so $g\ge1$. For $l=t,t+1$ put $C_l=L-\sum_{i=1}^l e_i$. Write $C=C_t$, $U=L-t$. We have $C\le U$ by integrality.

For $1\le i<l/2$ put
$$
a_i=\binom{n-l}{k-i},\quad d'_i=\binom{n-l}{k+i-l},\quad
X_i=\binom{l-1}{i-1}(a_i-d'_i),\quad
Y_i=\binom{l-1}{i-1}\big(i a_i-(l-i)d'_i\big).
$$

**Trace bound.** For every real $0\le h\le l/2$,
$$
C_l\ \ge\ hq-\sum_{1\le i<l/2}(hX_i-Y_i)_+,\qquad x_+=\max(x,0). \tag{2}
$$

*Proof.* Give a member with trace size $i$ weight $i-h$. The difference between the total weights of a full star centered in $[l]$ and of $\mathcal F$ is $C_l-hq$.

Pair a trace $X$ of size $i<l/2$ with its complement in $[l]$. Order the outside points in reverse of the shift preference, so families of **omitted** outside points are left shifted. For trace $X$ let $\mathcal Y_X$ be the family of omission sets, each of size $s=n-l-k+i$. For the complementary trace the **used** outside sets have size $k+i-l=s-3$. Every $(s-3)$-subset of an omission set is forbidden there by intersection. Let $y=|\mathcal Y_X|$, $w=|\partial_3\mathcal Y_X|$, using $\partial_3$ for the shadow three levels down, empty if $s<3$. The contribution above the baseline of taking all completions on the larger side alone is at most
$$
(i-h)y-(l-i-h)w. \tag{3}
$$

We show that traces satisfying $w<y$ form an intersecting family at each level $i$. Two disjoint traces would require every pair of omission sets $Y,Y'$ to satisfy $|Y\cap Y'|\ge4$, because the common outside points number $n-l-2s+|Y\cap Y'|$, and (1) applies.

For a set $Y$ write $p_Y(j)=2|Y\cap[j]|-j$ in the omission order. If every member reaches 3, reflect membership in the prefix up to the first visit to 3. This injects into the three-step shadow. Indeed the first visit to $-3$ recovers the reflected prefix. Up to that visit the new prefix counts are $j-|Y\cap[j]|\ge |Y\cap[j]|-3$, and thereafter the counts are exactly the old counts minus three. The new set is therefore coordinatewise no later than $Y$ with its first three points deleted. A shadow of a left-shifted family is left shifted, since an earlier replacement either stays inside the same parent or can be made in that parent. This proves the injection.

Thus if $w<y$ one may choose $Y$ with $p_Y(j)\le2$ for all $j$. Two such choices satisfy $|Y\cap[j]|+|Y'\cap[j]|\le j+2$. The complement of $Y$ together with its first two points (or all if fewer) has at least $|Y'\cap[j]|$ positions available up to every $j$. Replace $Y'$ by the earliest $s$ available positions. This is a left shift in the coordinatewise order, attainable by elementary shifts, and gives intersection at most two with $Y$. This contradicts the required four and proves the assertion.

For $w\ge y$, (3) is nonpositive. Otherwise a uniform inclusion count gives $w\ge yd'_i/a_i$ by counting contained pairs of outside sets. Consequently (3) is at most $\big((i-h)a_i-(l-i-h)d'_i\big)_+$. EKR bounds the number of traces with $w<y$ by $\binom{l-1}{i-1}$. In the comparison star exactly this many pairs take the smaller side in full instead of the larger. Hence the maximum possible improvement over the star on this level is $(hX_i-Y_i)_+$. Trace zero is absent by (1). If $2i=l$, both sides have the same nonnegative weight and identical numbers of possible completions. The same inclusion count gives $w\ge y$, so the combined count is at most one full side, attained by the star. This proves (2).

For positive $X_i,Y_i$ with slopes $Y_i/X_i\le l/2$, sort the increments $(X_i,Y_i)$ by nondecreasing slope and start at the origin. Follow them in order and finish with a ray of slope $l/2$. Denote this polygonal function by $P_l$. At any point on a segment choose its slope for $h$ in (2). The earlier increments contribute exactly $hX_i-Y_i$ and the later ones zero. Thus $C_l\ge P_l(q)$. Wherever this representation is used, the numerical checks verify that the slopes $Y_i/X_i$ are nondecreasing in $i$ and at most $l/2$. In particular, writing $P=P_t$ and $R=P_{t+1}$, we have
$$
P(q)\le C\le U,\qquad e_{t+1}=C-C_{t+1}\le C-R(q). \tag{4}
$$
In the analytic tail we use (2) directly.

## 4. Degree squares

The spectral calculation follows the disjointness argument of the cached gap-two proof cited in the Result section (external citation). Write $N=\binom nk$, $m=|\mathcal F|$, $p=m/N$, $\alpha=k/n$. On functions on the $k$-sets use uniform expectation and let $K$ average over disjoint $k$-sets. If $x_i$ is the coordinate indicator and $|S|=j$, then
$$
K\prod_{i\in S}x_i=\lambda_j\prod_{i\in S}(1-x_i),\qquad
\lambda_j=\binom kj\big/\binom{n-k}j.
$$
The operator is self-adjoint. On degree at most $j$ modulo lower degrees the action is multiplication by $(-1)^j\lambda_j$, hence the same holds on the corresponding orthogonal difference. Degree $k$ spans the whole space. For $n\ge2k$ the least eigenvalue is $-\lambda_1$. The indicator $f$ of an intersecting family has $\langle f,Kf\rangle=0$, so $p^2\le\lambda_1 p(1-p)$, proving EKR in every rank needed above.

Let $W$ be the squared norm of the centered linear projection of $f$. On the remaining nonconstant levels the eigenvalues are at least $-\lambda_3$. Therefore
$$
W\ge p(1-p)-\frac{1+\lambda_1}{\lambda_1-\lambda_3}p(\alpha-p).
$$
The covariance matrix of the coordinates acts on vectors of sum zero by $L/N$, since the difference between its diagonal and off-diagonal entries is $(M-D)/N$. The covariances with $f$ are $(d_i-km/n)/N$, of sum zero. Thus $\sum_i(d_i-km/n)^2=NLW$. Adding $n(km/n-D)^2$ gives
$$
\sum e_i^2\ge L(m-m^2/N-Jmq/N)+n(km/n-D)^2,\quad
J=\frac{1+\lambda_1}{\lambda_1-\lambda_3}.
$$
Substitute $m=M-q$ and $Jk/n=(k+1)(k+2)/(6k)$ to obtain
$$
\sum e_i^2\ge L^2-(1+A)Lq+Bq^2,\quad
A=\frac{(k+1)(k+2)}{6k},\quad
B=\frac{k^2}{n}+(A-k/n)\frac LM,\quad H=k-B. \tag{5}
$$

### A deletion estimate

Deleting an outside point $i$ leaves $M-q-d_i=L-q-e_i$ edges. EKR on $n-1$ points gives $e_i\ge-q$. For $5\le k\le11$ use also that the deletion has no common point. If all remaining edges contained $v$, some original edge avoiding $v$ would contain $i$. Replacing $i$ by an unused point of $T$ other than $v$ contradicts that assertion. By Hilton–Milner the deletion has at most $L-\binom{k+1}2+1$ edges. We use
$$
e_i\ge c-q\quad(i>t),\qquad
c=\begin{cases}\binom{k+1}2-1&5\le k\le11,\\0&k\ge12.\end{cases} \tag{6}
$$

For completeness, the needed Hilton–Milner argument follows [Frankl's injection](https://www.renyi.hu/~pfrankl/FP_Hilton_Milner170818.pdf). Take a largest intersecting family on $m>2k$ points with empty common intersection, $k\ge3$. Shift until stable or until the next shift would create a common point. In the latter case, before that shift its two points cover all members, and each point occurs without the other. Relabel them 1 and 2. All edges containing both occur by maximal size. Shift just the remaining points among themselves. The first $k-1$ of them now occur with either 1 or 2 alone, so all $k$-sets of $[k+1]$ occur. This subfamily survives all further left shifts, allowing full shifting with no common point.

In a fully shifted intersecting family any two members $F,G$ have a prefix with combined count greater than its length. Otherwise move $G$ to the earliest $k$ positions off $F$ as in Section 3. In particular each $F$ has a strict majority prefix. The set $B_0=[2,k+1]$ occurs because some edge avoids 1. Keep $B_0$ and the edges through 1 unchanged. For each other edge $F$, flip membership on its last balanced prefix, of length $2j$ with exactly $j$ of its points. This prefix exists after a strict majority and $j\ge2$ since $F$ misses 1. The image contains 1 and meets $B_0$. Indeed if the prefix ends by $k+1$ it supplies at least one more point there, and otherwise a point of $B_0$ missing from $F$ is flipped in. The image is absent from the original family because its combined count with $F$ equals the prefix length up to the flip and is strictly smaller afterwards. Its last balanced prefix is unchanged, so the map is injective. Counting its possible images gives $1+\binom{m-1}{k-1}-\binom{m-k-1}{k-1}$ as required.

## 5. Combining the two degree estimates

Put $E=L-C$, $u=e_t>0$, $z=e_1=L-q-g$. The sum of all excesses is $L-kq$, so the outside sum is $S=C-kq$. Suppose $0\le G\le g$ and
$$
Z=L-q-G,\qquad tZ\ge L+q.
$$
Thus $z\le Z$. The elementary bound $x^2\le(a+b)x-ab$ on $[a,b]$ applies inside to $[u,Z]$ and outside to $[c-q,u]$. Summing yields
$$
\sum_i e_i^2 \le ZE-(q-c)S+u(L+q-bc-tZ)\le ZE-(q-c)S. \tag{7}
$$
When $v=C-R(q)<0$, use $e_i^2\le Ze_i$ inside and $[c-q,v]$ outside by (4). This gives the stronger right side $ZE-(q-c)S+v(S+b(q-c))$. Here $S+b(q-c)=C+q-bc\ge0$ by (6). Thus (5) and (7) force
$$
\boxed{
\Phi(q,C)=LG-ALq-Hq^2+ckq+(L-G-c)C+(R(q)-C)_+(C+q-bc)\le0.
} \tag{8}
$$
The last term can be omitted whenever we use only (7). The sign of $v$ matters. The additional factor in (8) comes from the outside sum alone.

## 6. A lower bound on exceptions

Delete vertex 1. The remaining ground set consists of two parts of size $b$, the other high points in $T$ and the outside. Let $\mathcal G$ be the $g$ surviving edges. Let $v$ be one of the $b$ specified high points, and $r_v$ the number of those edges missing $v$. Complement these edges off $1,v$. Their complements have size $b$. Every $(b-3)$-set in their shadow completes $\{1,v\}$ to a missing star edge. Comparing with degree $D$ at $v$ in the full star gives
$$
g-r_v>\text{size of this shadow}. \tag{9}
$$
If $i$ specified points are omitted, then $i-1$ outside points are chosen. There are $W_i=\binom bi\binom b{i-1}$ possibilities. Let $S(y)$ be the sum of the $y$ smallest integers in the multiset having $W_i$ copies of $i$ for $1\le i\le b$. Take $v$ maximizing $r_v=r$. Then
$$
r\ge S(g)/b\ge g/b,\qquad g\ge1+\binom b3.
$$
The second bound follows already from one complement in (9). If $g\le\binom{b+j}j$ with integral $j\ge0$, apply Section 1 at top parameter $b+j$ to the $r$ complements to get
$$
g>r\left(1+\frac{b(b-1)(b-2)}{(j+1)(j+2)(j+3)}\right). \tag{10}
$$

## 7. Exact verification for $5\le k\le598$

Complete instructions for the finite calculation follow. They specify inequalities over reals, verified by rational arithmetic. The accompanying programs also check the witness and exploratory data independently.

1. Set $y_0=1$, $y_{j+1}=1+\binom{b+j}j$ and $p_j=(j+1)(j+2)(j+3)$. Starting at $j=0$, continue as long as
$$
S(y_j)(p_j+b(b-1)(b-2))\ge b y_j p_j.
$$
For $y_j\le g<y_{j+1}$ this contradicts (10) because $S(g)/g$ is nondecreasing. At the first failed test $J$ set $G=\max(1+\binom b3,\min(y_J,\lfloor L/10\rfloor))$. We have $g\ge G$. The cap keeps the hypothesis on $Z$ in Section 5 easy to satisfy. The 594 records in claims.json give $k,J$ for cross-checking. Both checkers recompute the stopping index.

2. Form $P$ as in Section 3. Let $P(Q)=U$. Its slopes are positive, so (4) implies $0\le q\le Q$. Check $H>0$, $0<G<L-c$, $L\ge bc$ and $t(L-Q-G)\ge L+Q$. This verifies all needed sign and sorting conditions.

3. For $k\ge12$ use (8) without the last term and substitute $P(q)$ for $C$. Check
$$
LG-ALq-Hq^2+(L-G)P(q)>0
$$
at 0, every bend up to $Q$, and $Q$ itself. Each intervening polynomial is concave. This contradicts (8).

4. For $5\le k\le11$ also use $R$. For fixed $q$, on either side of $C=R(q)$ the function in (8) is concave or linear in $C$. Its minimum on $[P(q),U]$ occurs at an endpoint or at $R(q)$ clipped to this interval. Split $[0,Q]$ at every bend, every crossing of $P,R$ and every crossing of $R,U$. Each candidate gives a quadratic in $q$ on each piece. The first program recovers its coefficients from the two endpoints and midpoint, tests both endpoints and compares $4ac$ with $b^2$ for an interior minimum of $ax^2+bx+c$ in local coordinates. All minima are positive.

The second program uses a different test for step 4. On $a\le q\le d$ enlarge the domain to $P(a)\le C\le U$. Bound the negative terms using $d$ and $ckq$ using $a$. The last term in (8) is bounded below by the smaller of
$$
(p-C)_+(C+a-bc)\quad\text{for } p=R(a),R(d).
$$
Indeed the first factor is nonnegative and ranges between the corresponding endpoint values. This handles both signs of the second factor. Minimize each bound at the two domain ends and its clipped bend. Bisect if necessary. Every interval is certified with strict inequality before the depth limit. For the larger ranks this verifier obtains (5) from the eigenvalue ratios and works directly with the consecutive vertices of the polygon. Both tests give the same contradiction.

| Ranks | Number | Check | Result of each verifier |
|---|---:|---|---|
| 5–11 | 7 | Both degree sums, deletion correction | $\Phi>0$ |
| 12–598 | 587 | Single degree sum, concavity | Lower bound for $\Phi>0$ |
| 599 and up | infinite | Section 8, six constant comparisons | All six certified |

For a short reproducibility check, the first seven $(k,J,G)$ are $(5,2,21),(6,2,36),(7,2,57),(8,4,221),(9,4,287),(10,5,1366),(11,6,6189)$. The last row has $k=598,J=429$.

## 8. Analytic proof for $b=k+1\ge600$

Write $\mathcal H(x)=-x\log x-(1-x)\log(1-x)$ with continuous endpoint values. Use natural logarithms. The following strict bounds suffice, with $f(x)=(1+x)\log(1+x)-x\log x$.
$$
\log 2<7/10,\quad 2\mathcal H(1/5)<501/500,\quad
f(59/100)>26/25,\quad f(3/5)>(7/4)(3/5),
$$
$$
2\mathcal H(1/9)<3/4,\qquad 2\mathcal H(27/152)<24/25. \tag{11}
$$
One can verify these using $w=(z-1)/(z+1)$ and the first 52 terms of $2\sum_{i\ge0} w^{2i+1}/(2i+1)$ for $\log z$, with error at most $2|w|^{105}/(105(1-w^2))$. The second program instead raises rational ratios to integer powers and compares to enclosures of the exponential. For $0<x<2$ the exponential series through degree 40 has remainder at most its last term times $2/39$, by geometric summation.

**A single slope suffices.** In (2) take $l=t$, $h=19t/100$. Since $t=b+1$, the ratio for $i<t/2$ is
$$
\frac{d'_i}{a_i}=\frac{(i-1)i(i+1)}{(t-i-1)(t-i)(t-i+1)}
\le\left(\frac i{t-i}\right)^3.
$$
Consequently
$$
\frac{Y_i}{X_i}
=i-\frac{(t-2i)d'_i}{a_i-d'_i}
\ge\frac{t i(t-i)}{t^2-i(t-i)}.
$$
The lower bound increases to the midpoint and at $i=t/5$ is $4t/21>h$. Each nonzero penalty therefore has $i<t/5$ and is at most $h\binom{b}{i-1}\binom b{i+1}\le h\binom ti^2$ by log concavity. For $i\le t/5$, $(1/5)^i(4/5)^{t-i}\ge\exp(-t\mathcal H(1/5))$. Summing the binomial probabilities gives $\sum_{i\le t/5}\binom ti\le\exp(t\mathcal H(1/5))$. We have proved
$$
C\ge hq-P_*,\qquad P_*=h\exp(2t\mathcal H(1/5)). \tag{12}
$$

**Size comparisons.** For integers $u\ge1$,
$$
\log\binom{b+u}u\ge b f(u/b)-\log(b+u+1). \tag{13}
$$
In the binomial distribution with parameters $b+u,u/(b+u)$ the term at $u$ is a mode, of mass at least $1/(b+u+1)$, giving (13). Let $u=\lfloor59b/100\rfloor$. Rounding changes $bf(59/100)$ by at most 2, since $f'(x)=\log(1+1/x)<2$ for $x\ge1/2$. From (11)–(13),
$$
\log\binom{b+u}u > (26/25)b-2-\log(2b)
> (501/500)(b+1)+\log(6(b+1)) > \log(30P_*).
$$
For the middle strict inequality at 600 use $1200<2^{11}$ and $3606<2^{12}$ with (11). The difference increases thereafter since $19/500>1/b+1/(b+1)$. Also $L=\binom{2b-1}{b+1}\ge\binom{2b-2}b\ge 2\binom{b+u}b$, since even one extra top step from $b+u$ more than doubles the coefficient. Thus $30P_*<L/2$.

By $C\le L$ and (12), $q\le(L+P_*)/h<6L/k$. We may use (7) with $G=\min(g,L/2)$ since $t(L-q-G)\ge L+q$ follows already from $k\ge599$. Here $c=0$, $H\le k$. Equation (8) without its last term gives
$$
LG+(L-G)C\le (A+6)Lq.
$$
By (2) with $h=0$ we have $C\ge0$ from the positive slope bounds just proved. Also $C\le L$, hence the left hand side is at least each of $LC$ and $LG$. Direct substitution of $A=(k+1)(k+2)/(6k)$ gives $h-A-6>k/150$ and $A+6<k/5$ for $k\ge599$. Using (12) again,
$$
q\le150P_*/k,\qquad G\le(A+6)q\le30P_*<L/2.
$$
In particular $g=G<\binom{b+u}u$.

**Too few possible exceptions.** Take the least nonnegative $j$ with $g\le\binom{b+j}j$ and put $x=(j+3)/(b-2)$. We have $1\le j\le u$ and $x\le3/5$. For a uniform random exceptional edge let $d$ be its mean number of omissions among the $b$ specified points. Its mean number of chosen outside points is $d-1$. Equation (10) gives
$$
1/b\le d/b\le r/g<\frac{x^3}{1+x^3}<1/2.
$$
Using entropy subadditivity on the two blocks of binary coordinates, concavity, and monotonicity below $1/2$ gives
$$
\log g\le b\mathcal H(d/b)+b\mathcal H((d-1)/b)
\le 2b\mathcal H\left(\frac{x^3}{1+x^3}\right). \tag{14}
$$
Equivalently the first inequality follows by assigning independent omission and selection probabilities $d/b,(d-1)/b$ in the two blocks. The geometric mean of the probabilities of the $g$ distinct outcomes is at most $1/g$ by the arithmetic mean bound.

The ratio $f(y)/y$ decreases because $yf'(y)-f(y)=-\log(1+y)$. The ratio $\mathcal H(x^3/(1+x^3))/x$ increases on $(0,3/5]$. Indeed writing $z=x^3$, the numerator of its derivative after multiplication by $x^2$ is
$$
-\log(1+z)+\frac{z(2-z)}{(1+z)^2}\log(1/z)>0,
$$
since $z\le27/125<1/4$, $\log(1/z)>1$ and $2-z>(1+z)^2$. By minimality of $j$, (13) and (11) now give
$$
\log g>(7/4)(j-1)-\log(2b).
$$
The bound also holds for $j=1$ directly. By (14) and (11) the upper bound is $(3/2)bx$ for $x\le1/2$ and $(8/5)bx$ otherwise. Since $b/(b-2)\le600/598$, these are at most $(151/100)(j+3)$ and $(161/100)(j+3)$ respectively.

For clarity, $\log(2b)<b^{2/3}/9$ for $b\ge600$, by (11) at 600 using $600^{2/3}>70$, and by derivatives thereafter. When $x\le1/2$ we have $j+3>(b-2)b^{-1/3}\ge(99/100)b^{2/3}$ from $x^3>1/b$. Hence $(24/100)(j+3)>7+\log(2b)$, using $(24\cdot99/10000-1/9)70>7$. When $x>1/2$, $j+3>(b-2)/2\ge49b/100$, so $(14/100)(j+3)>7+\log(2b)$ as well, using $b^{1/3}>8$. In both cases the lower bound on $\log g$ exceeds the upper bound. This completes the proof for the infinite range and therefore the theorem.

## 9. Sharpness and adversarial tests

### General core formulas

For a core of size $s$, let $a_j$ count winning traces of size $j$ and $a_{j,v}$ count those containing $v$. With an intersecting trace family every lift remains intersecting. For any admissible $n,k$ the exact degrees are
$$
d_v=\sum_j a_{j,v}\binom{n-s}{k-j}\quad(v\text{ in the core}),\qquad
d_{\rm out}=\sum_j a_j\binom{n-s-1}{k-j-1}.
$$
The second formula is used only when $n>s$. For a transitive core $a_{j,v}=ja_j/s$. At gap three one simply uses $n-s=2k+3-s$. These formulas also cover unions of generators, including Steiner and cyclic systems. For a family generated by blocks, winning traces are those containing at least one block. For an arbitrary projective plane of order $q_0$, the $s=q_0^2+q_0+1$ lines meet pairwise. If $u_J$ counts points in the union of a nonempty subcollection $J$ of lines, inclusion–exclusion gives $a_j=\sum_J(-1)^{|J|+1}\binom{s-u_J}{j-u_J}$. For $a_{j,v}$ take the union with $\{v\}$ in this formula. This also works for nontransitive blocks.

With nonnegative weights the strict majority of total weight is intersecting. For weights $w,1,0$ on groups of sizes $a,s-a,n-s$, the degree at a light core point is
$$
\sum_{2(wi+j+1)>wa+s-a}\binom ai\binom{s-a-1}j\binom{n-s}{k-1-i-j}.
$$
The other groups use the same formula with the distinguished point removed from its own group and its weight counted. A swap toward larger weight proves the degree order. For $s\ge k+2$ the requested statistic is the light degree if $a<k+2$, otherwise the heavy degree.

For strict majority on $s=2r-1\ge k+2$ the statistic is exactly
$$
\sum_{j=r}^k\binom{2r-2}{j-1}\binom{n-2r+1}{k-j}.
$$
For fixed $n\ge2k+2$ it decreases as $r$ increases through $r\le k$ with the larger core still in range. For a point of the old core the change on adding two points is
$$
\binom{2r-2}{r-2}\binom{n-2r-1}{k-r-1}
-\binom{2r-2}{r-1}\binom{n-2r-1}{k-r}.
$$
The first term gains sets using both new points and the second loses sets using neither. The ratio of the first to the second is $(r-1)(k-r)/(r(n-k-r))<1$. An even core strict majority is contained in the odd majority obtained by adjoining one outside point. Thus the theorem deals with all these families at gap three and beyond.

### Strict majority also fails to give a gap-two counterexample at any rank

At $n=2k+2$ it suffices by the monotonicity just proved to test the smallest eligible odd core $2a+1$, where $a=\lceil(k+1)/2\rceil$. Cores of size at least $2k$ give no edges. For $4\le k\le12$ the first sweep below gives strict inequality. For $k\ge13$, condition on a fixed core point being chosen. Among the other $N=2k+1$ points mark the $2a$ remaining core points. Let $J_m$ count marks in the first $m$ places of a random ordering, let $p_m=\Pr(J_m=a)$, and let $Q=\Pr(J_{k-1}\ge a)$. We need $Q\le(k-1)/(2k+1)$.

By complementing the first $k-1$ places, $\Pr(J_{k+2}>a)=1-Q$. The probability of exceeding $a$ increases at step $m+1$ by $p_m a/(N-m)$. Therefore
$$
1-2Q=\sum_{m=k-1}^{k+1}p_m\frac{a}{N-m}-p_{k-1}.
$$
Put $d=k-a$. We have $p_{k+1}=p_k$ by symmetry and $p_{k-1}/p_k=d(k+2)/((d+2)k)\le1$. Since $a/(k+2)-1<0$, replacing $p_{k-1}$ by $p_k$ gives a lower bound. Convexity of the reciprocal then gives $1-2Q\ge(3a/(k+1)-1)p_k\ge p_k/2$.

Write $u_j=4^{-j}\binom{2j}j$. The recurrence $u_{j+1}/u_j=(2j+1)/(2j+2)$ yields $1/\sqrt{4j}\le u_j\le1/\sqrt{3j+1}$ for $j\ge1$ by squaring and induction. Counting samples,
$$
p_k=\frac{\binom{2a}a\binom{2d+1}d}{\binom{2k+1}k}
=\frac{u_a u_{d+1}}{u_{k+1}}
\ge\frac{\sqrt{3k+4}}{2(k+1)}.
$$
Hence $1-2Q\ge\sqrt{3k+4}/(4(k+1))>3/(2k+1)$, since $\sqrt{3k+4}>13/2>12(k+1)/(2k+1)$ for $k\ge13$. This proves the strict majority assertion at $n=2k+2$; for $n\ge2k+3$ the main theorem applies directly. The extra choice of triples in the six-point design at rank four matters.

### Explicit examples

The following list uses zero-based labels to match claims.json. The constructions at gaps two in ranks 4, 5 and 7 are Huang–Rao Examples 5.2–5.4, an external citation listed in the Result section.

* At $(3,7)$ take all triples on five points. They meet and each of these points has degree 6.
* Let $H_6$ consist of the five translates each of 015 and 013, translating modulo five and fixing 5. These ten triples intersect, contain each pair twice, and include exactly one of each complementary pair. Every four-set on six points contains a block. For example each block lies in three four-sets, and the two blocks containing a given pair account for one repeated four-set incidence for that pair. Equivalently, for each omitted pair there are $10-5-5+2=2$ blocks disjoint from it. At $(4,10)$ take sets containing a block. Every core degree is $10+5\cdot4=30$ and every outside degree is 10.
* The cached 231 edges at $(5,12)$ have precisely the minimal traces 012, 036, 045, 134, 156, 235 and 246. Every pair belongs to exactly one of these Fano lines, which meet pairwise. The winning counts at levels 3 through 7 are $7,28,21,7,1$. At every rank the lifted core degree has coefficients $3,16,15,6,1$ against $\binom{n-7}{k-j}$ for $j=3,\ldots,7$. At $(5,12)$ this gives $3\binom52+16\binom51+15=125$ on seven points, and 56 on each other point. At $(5,13)$ it gives 156 against 165. For $k\ge6$ there are too few core points. Any outside point has degree at most $D$ by deleting that point from its link and using EKR on the resulting intersecting $(k-1)$-family on $n-1$ points. This last observation holds for every intersecting core when $n\ge2k-1$.
* On nine points take all blocks of $H_6$ with one of 6,7,8 appended, and the sets $\{i,6,7,8\}$ for $0\le i<6$. Two generators meet by the original intersection or in the last three points. At $(7,16)$ the degrees in the three groups are 2023, 2030 and 1163, giving the claimed violation.

| Rank | Gap-two family size | $d_{k+2}$ | $D$ | Same generators at gap three | $D$ there |
|---:|---:|---:|---:|---:|---:|
| 4 | 55 | 30 | 28 | 35 | 36 |
| 5 | 231 | 125 | 120 | 156 | 165 |
| 7 | 3767 | 2023 | 2002 | 2764 | 3003 |

Rank four is the first gap-two failure. At gap one for every $k\ge4$ use the construction from the cached gap-two proof cited in the Result section (external citation). Choose a point $z$, $k+1$ points $A$ and $k-1$ others. Take all $k$-subsets of $A$ and all $k$-sets through $z$ using at least two points of $A$. These sets intersect. Each point in $A$ gains $k$ members and loses $k-1$ from the star. The centre loses $k^2$ and stays high because $\binom{2k-1}{k-1}>k^2$ for $k\ge4$ (start at 35 and use the successive ratio $2(2k+1)/(k+1)$). This also gives the claimed lower threshold at every rank beyond the table.

### Search scope and cache checks

| Tested families | Domain | Exact result |
|---|---|---|
| Odd majorities | Ranks 4–64, all eligible $r\le k$, gaps 2–5 | 3964 cases, largest margin $-5$ |
| Two positive weights | Ranks 4–12, $k+2\le s<2k$, all nonempty splits, $w=2,3,5$, gaps 2–5 | 8532 cases, largest margin 0 |
| Cyclic translates of 013, 0139, 13459 | Core sizes 7, 13, 11, ranks 4–10, 7–11, 6–9 respectively, gaps 2–4 | Only the Fano lift at $(5,12)$ exceeds the bound |

The 13-point system is the order-three projective plane, as each nonzero difference modulo 13 occurs exactly once among the ordered differences of 0139. These are finite exploratory sweeps. The all-ranks conclusions follow from the proof.

The supplied rank-four orbit split records membership on $\binom{T}k$. Complementing within $T$ encodes an ordinary graph on $k+2$ points. Up to relabeling the counts are 34 at rank three and 156 at rank four. One checker uses Burnside's lemma, the other generates the orbits. The cached raw logs available here go from 476193 nodes at 11 to 190411 at 17 and 191933 at 21. The raw file for 22 was empty when inspected. The separate junta log has an infeasible row for 22 with 1966 nodes. With the core patterns fixed the raw search still branches on completions. Shifting makes these choices dependent, and many branches are already infeasible from the core decisions. Near constancy of a solver's node count gives no uniform cutoff. Section 1 supplies the rigorous extrapolation.

## 10. Verification and limitations

Use Python 3.10 or later in the release directory. The commands below need no network access. The last two programs build their disposable copies in the system temporary directory, so the release directory can be read-only. Run them as a nonprivileged user so the read-only permission test is meaningful. The verification programs themselves only read files.

~~~sh
export CUDA_VISIBLE_DEVICES=""
sha256sum --check SHA256SUMS
python3 -I -B verify_hr3519.py
python3 -I -B independent_recheck.py
python3 -I -B mutate_hr3519.py
python3 -I -B run_r4.py
~~~

The verifiers have no shared imports from the release. Each pins the specification and input, checks the entire manifest, checks its own syntax and recomputes the numerical assertions. For the eight-vertex triple case the first program branches on inclusion and exclusion with degree pruning. The second searches maximal cliques in the intersection graph with a pivot. A feasible family can be extended to a maximal one. For log comparisons and the seven smallest spectral checks their methods also differ. Both programs were authored in this session, so transcription errors common to both are a reason to seek outside review.

| Test | Primary | Independent |
|---|---:|---:|
| Unmodified input | accepted | accepted |
| Mutations rejected | 59 of 59 | 59 of 59 |
| Survivors / crashes | 0 / 0 | 0 / 0 |
| Read-only parity | 9 of 9 | 9 of 9 |

The mutation tests include canonical candidate replacements supplied after integrity checks, altered checksums, resealed modifications to pinned files and forbidden syntax in disposable copies. Success on this finite suite has no implication for arbitrary changes. R4.json records three repetitions of each of the isolated, optimized and warnings-as-errors modes with bytecode writing disabled. Each paired run requires equal stdout bytes, exit zero, empty stderr and an unchanged read-only copy. SHA256SUMS covers all release files except itself. The original task brief and live workspace log are outside the release. The hash list verifies integrity relative to a trusted copy. It does not authenticate the source.

The novelty assessment and references are in PRIOR_ART_HR3519.md. The number of finite ranks, the cutoff, and the tests were chosen for a straightforward exact verification. No formal proof assistant, external referee or public submission is implied.

## Appendix A. Commentary on external material

The paragraph below comments on material supplied outside this release. The proof does not use it, and it cannot be checked from the release files.

**Commentary on the supplied triple argument.** The maximal-family kernel observation is valid for $n\ge2k$ by disjoint extension of disjoint covers. Its Lemma 1 infers three triples with empty total intersection from witnesses for all points of a chosen triple. This inference fails for the four triples of a tetrahedron. To repair it, take a minimal subfamily with empty intersection. There are at most four members, since each has a private witness lying in all the others. In the four-member case these witnesses force the tetrahedron, with six two-covers. In the three-member case the three pairwise overlaps are disjoint and have sizes $(1,1,1)$ or $(2,1,1)$ up to order. For the first pattern there are three pairs of overlap points and three pairs matching an overlap with the opposite singleton. For the second there are five pairs from different overlaps and two pairing a point of the double overlap with the opposite singleton. Thus seven is correct. In the one-leaf star case the degree of an isolated point in the graph of allowed pairs is at most one in the star subcase, with equality requiring saturation. For a non-star, an edge avoiding the point bounds this degree by two. The other star and triangle counts follow by requiring the generators to meet each two-cover. The main proof avoids the maximality argument and includes $n=8$ by hand. Two exhaustive searches also check that boundary.
