# Three distances, forbidden periods and permanental inequalities

*Joint work by Cinna Davis and Ahraz Arifuddin, building on [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/dadaaae8c4a91f953740c790566281c5850c27d4/results).*

At gap seven the smallest winding gives the right density from $k=3$ onwards, yet the formula within that winding changes again at $41$. How far apart can these two phenomena be? Even the question of how many windings one needs has two very different answers, depending on parity.

## Five disjoint mathematical supplements

|Subject|Additional statement|Input already available|
|---|---|---|
|Distance graphs|Arbitrary gap minimisation, last exception, all even exceptions and unbounded odd minimisers|[Gap five and seven tables](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/distance-graph-densities/CLASSIFICATION.md) and the three-distance equality|
|Nonmixed packing|Forbidden multiples and all single extra distances for $\{1,3,4\}$|Two anchored counts|
|Pair sums|The bound with a forced empty site and the interval for $\{1,50,57,58\}$|Finite interval theorem and pair-sum attainment|
|Second permanental compound|Variance gain, reflected contractions and a directed obstruction|Subpermanent sum and the squarefree transfer|
|Unequal capacities|Resilient labelled permanents, exact two-row minimum, missed points and sharp mixed covers|Weighted nonvanishing and the Boolean cover theorem|

## Three distances with an arbitrary gap

Write $\mu(D)$ for the supremum of upper asymptotic densities of a set of integers avoiding the positive differences in $D$. For $k,s\ge1$ put
```math
E=1-2\mu(\{1,k,k+s\}),\qquad w_0=s\bmod2 .
```
By the [three-difference theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/haralambis-three-differences/PROOF.md), the density is the maximum over $t$ of the least of the distances of $t,kt,(k+s)t$ to the nearest integer. The repeated case $k=1$ also follows from the two-distance formula, or just alternating sites for even $s$ and the odd cycle of length $s+2$ for odd $s$.

For each winding $w=w_0,w_0+2,\ldots$, let
```math
F_w(u)=\max\left\{\frac u{k+1},\frac{u+w}{k+s+1},
                     \frac{|su-kw|}{2k+s}\right\}.
```
Take the nearest members on either side of $(k-1)w/(s+2)$ in the progression $u\equiv k-1\pmod2$, discarding negative values. If the centre is admissible it alone suffices. Denote the minimum available value of $F_w$ by $e_w$. Then
```math
\boxed{E=\min_{w\le(s+2)e_{w_0}}e_w.}
```

Indeed we can take $0\le t\le1/2$. Putting $x=1-2t$, a loss of at most $e$ means
```math
0\le x\le e,\qquad |kx-u|\le e,\qquad |(k+s)x-u-w|\le e
```
for integers $u\equiv k-1$ and $w\equiv s$ modulo two. Greedy colouring in increasing order on every finite interval needs at most four colours. Padding a largest class by $k+s$ zeros and repeating gives $\mu\ge1/4$ in the limit. Hence $E\le1/2$, both target integers are nonnegative and $w\ge sx-2E\ge-1$. Equality at $-1$ would force $x=0$ and both targets zero, impossible. Also $w\le(s+2)e$.

The three closed intervals in $x$ intersect exactly when they intersect in pairs. This gives precisely $e\ge F_w(u)$. The decreasing line $(kw-su)/(2k+s)$ first meets the larger of the two increasing fractions at $u=(k-1)w/(s+2)$, with value $w/(s+2)$. Beyond this point the maximum is nondecreasing. This proves the formula. For a maximizing rotation take
```math
x=\max\{0,(u-E)/k,(u+w-E)/(k+s)\},\quad t=(1-x)/2 .
```

## The exact last exception

Call $k$ exceptional if $E<e_{w_0}$. A tie still gives the true density at the smallest winding. Write $K(s)$ for the largest exception, with zero for an empty set. Our formula is

| Gap | $K(s)$ |
|---|---|
| $s=2m$ | $\max(0,m(m-(m\bmod2))-2)$ |
| $s=1,3,5$ | $0$ |
| $s=6a+1\ge7$ | $s(a-1)+2$ |
| $s=6a+3$ or $6a+5$, $a\ge1$ | $sa-2$ |

### Every exception at an even gap

Odd $k$ gives zero loss. For even $k$, $e_0=m/(k+m)$, attained at $u=1$. Every other winding costs at least $1/(m+1)$, so $k\ge m^2$ suffices. If $m\ge3$ is odd, already $k\ge m(m-1)$ suffices. Windings at least four cost at least $2/(m+1)$. At winding two, $u\le m-2$ gives
```math
(k-mu)/(k+m)\ge m/(k+m),
```
and $u\ge m$ gives $(u+2)/(k+2m+1)\ge m/(k+m)$. These exhaust odd $u$. The case $m=1$ has no exception.

In fact the full list is
```math
k=2mj+r,\qquad 0\le j<\lfloor m/2\rfloor,\qquad r=2,4,\ldots,2m-2.
```
Thus there are $(m-1)\lfloor m/2\rfloor$ exceptions. At $2m\mid k$ the determinant term for any even winding is at least $m/(k+m)$ since $u$ is odd. In the remaining range below the cutoff put $u=2j+1\le m-1$ and $w=2$. Then $|mu-k|=|m-r|<m$. The other two strict margins after clearing denominators are
```math
\begin{aligned}
m(k+1)-u(k+m)&=m(u-1)(m-u-1)+(m-u)r,\\
m(k+2m+1)-(u+2)(k+m)&=(m-u-2)k+m(2m-u-1).
\end{aligned}
```
The first is positive, and the second is positive even when $u=m-1$, where it becomes $m^2-k$. Winding two therefore detects every strict exception, although a later winding can lower the loss further.

### Odd gaps

For $s\ge13,\ k>K(s)$ we have $k\ge s$ and $10k\ge s(s-3)$ by the table. Take the allowed $u$ nearest $k/s$, so $d=|k-su|\le s$. The first two terms of $F_1(u)$ are at most $3/(s+2)$, using $u\le k/s+1$. The third is at most $5/(s+2)$. A strict improvement therefore requires $w=3$ and
```math
F_3(v)<d/(2k+s).
```
If $s\mid k$, every odd winding has determinant of magnitude at least $s$, by parity. Otherwise write $k=sj+r,\ 0<r<s$. Then $j\ge1$, and $d$ is odd with $d\le s-2$.

* If $r$ is odd, $u=j,\ d=r$. Since $v-3u$ is even, $|3k-sv|<d$ forces $v=3j+2$ and $d>s/2$. The second fraction of $F_3$ forces
```math
d>6j+10-\frac{(3j+5)(s+2)}{k+s+1}>6j+6.
```
The subtracted term is less than four since $k>s(j+1/2)$. Thus $6j+7\le s-2$, and $k\le s(j+1)-2$.
* If $r$ is even, $u=j+1,\ d=s-r$. Now $v=3j+1$ and $d>s/2$. The first fraction gives
```math
d>6j+2+\frac{(3j+1)(s-2)}{k+1}>6j+3 .
```
Thus $6j+5\le s-2$, and $k\le s(j+1)-6j-5$.

The odd-remainder bound increases with $j\le\lfloor(s-9)/6\rfloor$ and the even-remainder bound increases with $j\le\lfloor(s-7)/6\rfloor$. Substituting the two endpoints gives the displayed cutoff on taking the larger bound, contradicting $k>K(s)$.

At $k=K(s)>0$, the minimum determinant at winding one has magnitude $s-2$. At winding three use $v=3a-2$ in class one and $v=3a-1$ in classes three and five. The new determinant has magnitude $|s-6|$. For $b=a-2$ the two remaining margins
```math
(s-2)(k+1)-v(2k+s),\qquad
(s-2)(k+s+1)-(v+3)(2k+s)
```
are respectively $(4,12b+18)$, $(12b+22,4)$ and $(12b^2+70b+90,12b^2+70b+102)$, all positive even at $a=1$.

For completeness, the small odd cases have the following complete exceptional sets.

| $s$ | $k$ |
|---|---|
| $1,3,5$ | none |
| $7$ | $2$ |
| $9$ | $2,4,7$ |
| $11$ | $2,4,7,9$ |

For each row one can evaluate the two adjacent integers for winding one and then each odd winding through the integer part of $(s+2)e_1$. Comparing by cross multiplication gives the listed sets for $1\le k\le s^2+1$. For larger $k$, taking $u$ nearest $k/s$ again bounds the first two terms by $3/(s+2)$, and $s/(2k+s)\le3/(s+2)$.

In particular $k=2,s=7$ changes the density from the restricted $3/11$ to $3/10$. For $k\equiv5\pmod9,\ k\ge14$, take $u=(k+13)/9$ at winding one. The determinant term is at most the first fraction, since $|91-2k|(k+1)\le(k+13)(2k+7)$. These are the adjacent candidates since $(k-1)/9=u-14/9$. For the lower neighbour $u-2$ the determinant term is $(2k+35)/(9(2k+7))$, at least both increasing fractions at $u$. Thus the density is the smaller of
```math
\frac{4k-2}{9(k+1)},\qquad \frac{4k+25}{9(k+8)}.
```

The two expressions coincide at $41$, and the second gives $25/58$ at $50$.

### An arbitrarily late unique minimiser

For any odd $q\ge5$ let $k=4q+1$ and $s=qk+2$. The unique minimising pair is
```math
 (u,w)=(2,2q+1),\qquad E=\frac{k-4}{2k+s}.
```
Indeed $u$ is even and $w$ odd. At $u=0$ the determinant has magnitude at least $k$. At $u\ge4$ even the first fraction exceeds $k/(2k+s)$ since $4(2k+s)>k(k+1)$. For $u=2$ the determinant is $4+(2q-w)k$. Only the stated $w$ brings its magnitude below $k$. At that pair the two remaining margins against $k-4$ are
```math
(k-4)(k+1)-2(2k+s)=8q^2-22q-14,
\qquad
(k-4)(k+s+1)-(2q+3)(2k+s)=8q^3-22q^2-34q-24.
```
Both are positive for $q\ge5$. In particular no fixed number of odd windings suffices for all gaps.

## Forbidding a multiple of an optimal period

The [two interval counts](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/nonmixed-gap-packing/PROOF.md) imply a strict loss even when the new forbidden distance is arbitrarily large.

Fix positive integers $p,q,h$ and an integer $c$. Suppose each occupied site starts either a block of length $p$ containing at most $h$ occupied sites or one of length $q$ containing at most $c$, with $c/q<h/p$. Assume these alternatives for every set avoiding $D$. For each integer $t\ge1$,
```math
\boxed{\mu(D\cup\{tp\})\le
 \max\left\{\frac{th}{tp+1},\frac{th+c}{tp+q}\right\}<\frac hp .}
```
At each occupied site take a permitted block and at an empty site take a singleton. After $t$ consecutive first blocks the next site must be empty. Group each run of first blocks with the following singleton or second block. Both ratios increase with the length of the run. The unused final segment has length at most $tp+q+1$, independently of the interval.

In the nonmixed case take coprime $a>b>0$, positive $k,m$, $D=\{ia+jb:0\le i\le k,0\le j\le m,i+j>0\}$, $L=ka+mb$, and $a-b=(k+m+1)z+r$ with $0<r<k+m+1$. For $r\le m$ use
```math
(p,h)=(L+b,b+kz),\qquad(q,c)=(L+a,a-m(z+1)).
```
Exchange the two pairs for $r>m$. The integer in the counting lemma falls on one side or the other of $z+1$. This gives the required alternatives, including when the smaller count is impossible.

In particular the three-distance and two-gap results meet at $a=3,b=k=m=1$. We get an exact four-distance family
```math
\boxed{\mu(\{1,3,4,7t\})=\frac{2t}{7t+1}.}
```
Here the two pairs are $(7,2),(5,1)$. Cross multiplication gives a difference of $t-1$ in favour of the first ratio. Modulo $7t+1$ take $7j,7j+2$ for $0\le j<t$. Successive gaps are $2,5$ with the last $5$ increased to $6$. This avoids $1,3,4$ and also $7t\equiv-1$. The arithmetic restriction matters. Adding $8$ leaves the original density $2/7$ unchanged, witnessed by $0,2$ modulo seven.

### Every single added distance

For every nonempty subset $H\subseteq\{7t-2,7t,7t+2\}$, $t\ge1$, we have
```math
 \mu(\{1,3,4\}\cup H)=\frac{2t}{7t+1}.
```
The same packing works simultaneously since the three differences reduce to $-3,-1,1$. This settles every extra distance $d$ individually. For $d=2$ the four consecutive forbidden differences give $1/5$. All remaining $d$ outside the three classes preserve $2/7$ because the differences of $0,2$ modulo seven lie in $0,\pm2$.

For the upper bound read successive gaps in any finite packing. Each is $2$ or at least $5$ and two consecutive twos are impossible. Pair each two with the gap after it, leaving at most one unfinished two. A pair $(2,5)$ has length seven. Every other pair has length at least eight. Each unpaired long gap has length at least five.

Forbidding $7t$ or $7t-2$ rules out $t$ consecutive length-seven pairs, by taking their full span or dropping the initial two. Forbidding $7t+2$ rules out $t$ such pairs followed by any pair, since its initial gap is two. Thus a run before a longer pair has length $j\le t-1$, and a run before an unpaired long gap has $j\le t$. The respective bounds on gaps per unit length are
```math
 \frac{2j+2}{7j+8}\le\frac{2t}{7t+1},\qquad
 \frac{2j+1}{7j+5}\le\frac{2t}{7t+1}.
```
In the second comparison the smallest cleared margin is $t-1$. The final run, unfinished two and initial point contribute at most $2t+2$ to the count. Dividing by interval length proves the result.

## Sums of admissible lengths

The same argument applies to a primitive triple $D$ of distinct distances. Let $P$ be the three pair sums, $\delta=\mu(D)$ and $S=\{p\in P:p\delta\in\mathbb Z\}$. The finite interval inequality for three distances gives a block with count at most $\lfloor p\delta\rfloor$ for some $p\in P$. If we forbid every sum of $t$ elements of $S$, with repetitions, at most $t$ successive blocks can have density $\delta$ when we take singletons at empty sites. Indeed the starts of the first and the $(t+1)$st such block would be occupied and differ by a forbidden sum. Writing $M=\max S$, we obtain
```math
\mu(D\cup tS)\le
\max_{(q,c)\in B}\frac{tM\delta+c}{tM+q}<\delta,
\quad
B=\{(1,0)\}\cup
\{(q,\lceil q\delta\rceil-1): q\in P\}.
```
Indeed $S$ is nonempty by pair-sum attainment, and the total length of any run of equalities is at most $tM$. For $D=\{1,50,57\}$, only $58$ belongs to $S$. Adding $58$ gives the upper bound $71/165<25/58$. This is a first, weak bound. The sharper bounds $46/107$ below and $287/920$ in the four-distance subsection are the ones to use for this set.

### The last block has a prescribed successor

After exactly $t$ equality blocks the next site must be empty, so a strict block starting at an occupied site can follow at most $t-1$ equalities. For a finite list of strict alternatives starting at occupied sites $(q,c)$, with counts bounded by $c<q\delta$, this gives
```math
\boxed{\max\left\{\frac{tM\delta}{tM+1},
  \max_{(q,c)}\frac{(t-1)M\delta+c}{(t-1)M+q}\right\}}
```
as an upper bound. For the triple take the strict alternatives indexed by $P$ above. For a single admissible length put $M=p$ and $\delta=h/p$ in the nonmixed case. The ratio $(x\delta+c)/(x+q)$ increases with $x$ by the sign of $q\delta-c$. In the relaxation that retains only block lengths, counts and run limits, discard infeasible alternatives with $c<1$. Repeating a maximising group of full length-$M$ blocks and its specified successor then attains the bound. Actual packings may have additional restrictions. In the example the new bound is $\max(25/59,21/51,24/58,46/107)=46/107$. The four-distance argument in the next subsection lowers it further to $287/920$.

### The four distances retain more information

For $r\ge9$ with $r\equiv\pm1\pmod8$ put $D_r=\{1,r-7,r,r+1\}$. Then
```math
 \mu(D_r)\le \frac5{16}-\frac{1}{16(2r+1)},\qquad
 \frac{33}{107}\le\mu(\{1,50,57,58\})\le\frac{287}{920}.
```
Let $a_i$ indicate occupation and $c_i=a_i+a_{i+r}\le1$. Interleave the positions $r,0,r+1,1,\ldots,r+7,7$ and translate by any integer. Positions one or two steps apart conflict, as do the endpoints. Six occupied positions would need five separations of at least three steps in fifteen steps, forcing both endpoints. Thus eight consecutive columns sum to at most five. Three consecutive columns sum to at most two by the same spacing bound on six positions.

If $2r+1$ consecutive eight-column sums all equal five, their differences give $c_{i+8}=c_i$ throughout the resulting $2r+8$ columns. The cyclic word of length eight has five ones and no run of three. Some one is isolated since five is odd. Choose its occurrence $i$ in the middle eight columns. Both $c_{i-r}$ and $c_{i+r}$ are zero by the residue condition. These two columns contain $a_i$ and $a_{i+r}$ respectively, a contradiction. Summing the $2r+1$ windows therefore loses at least one. Averaging all translates over a long interval counts each site $16(2r+1)$ times up to bounded end effects. For the lower bound at $r=57$, take $67x\bmod107<33$. The four differences map to $67,33,74,34$, all outside the difference set of the selected residues.

## Malek’s transform on the second permanental compound

Let $A$ be a nonnegative doubly stochastic matrix of order $n\ge3$. Put $J=\mathbf1\mathbf1^\top/n$, $T=J-(A-J)/(n-1)$, and write $P(A)$ for the matrix of two-by-two permanents indexed by unordered pairs. The [subpermanent sum](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/malek-subpermanent/proof.md) is the sum of all entries of the [degree-two transfer matrix](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/perron-root-permanental-compounds/proof.md). The same sharp difference survives taking the largest singular value.

Write $\ell=1/(n-1),\ N=\binom n2,\ R=\|A-J\|_F^2$. Let $V$ be the population variance of the combined list of $N$ row sums and $N$ column sums of $P(A)$. Then
```math
\boxed{\|P(A)\|_2-\|P(T)\|_2
\ \ge\ \frac{(1-\ell^2)R}{2N}
+\left(\frac12-\frac{\ell^4}{1-1/n-\ell}\right)V .}
```
The variance coefficient is positive already at $n=3$. The coefficient of $R$ is sharp. Equality in the bound with the variance term omitted holds exactly when
$AA^\top=J+\lambda(I-J)$ for some $\lambda\ge0$. This includes every permutation matrix. For symmetric $A$ both norms equal the Perron roots.

To see this, the row indexed by $i,j$ sums to $1-\langle A_i,A_j\rangle$, and the same identity holds for columns. The mean is $m=1-1/n+R/(2N)$. For $T$ every deviation from $1-1/n$ is multiplied by $\ell^2$, so its mean is $m'=m-(1-\ell^2)R/(2N)$ and its variance is $\ell^4 V$.

### A stronger coefficient from the missing diagonal

Allow $T_t=J-t(A-J)$ for $0\le t\le1/2$ whenever $T_t$ is nonnegative. Put $b=1-1/n$, $m_t=b+t^2(m-b)$ and
```math
 \gamma_t=\frac{(n-2)t+2t^2}{n}.
```
Then
```math
 \|P(A)\|_2-\|P(T_t)\|_2\ge
 (1-t^2)\frac{R}{2N}+
 \left(\frac1{1+m}-\frac{t^4}{m_t-\gamma_t}\right)V.
```
For the uniform unit vector $f$ in pair space the average of $\|P(A)f\|^2$ and $\|P(A)^\top f\|^2$ is $m^2+V$. Since both lists of sums lie in $[0,1]$, $\sqrt{m^2+V}\le1$. Rationalising gives the lower bound $m+V/(1+m)$ on the norm.

Embed a pair as $(e_i\otimes e_j+e_j\otimes e_i)/\sqrt2$. The compression of $T_t\otimes T_t$ is exactly $P(T_t)$. Let $e$ be the uniform unit vector in the original $n$ dimensions. Both $A$ and its transpose fix $e$ and are contractions by weighted Cauchy–Schwarz. On symmetric tensors perpendicular to $e\otimes e$ the two invariant summands are
```math
 W=\{(e\otimes z+z\otimes e)/\sqrt2:z\perp e\},
 \qquad \operatorname{Sym}^2(e^\perp).
```
The operator bounds on these summands are $t$ and $t^2$. A unit vector of $W$ has exactly $2/n$ of its squared norm on the diagonal. A unit pair vector perpendicular to $f$ has diagonal zero and is perpendicular to $e\otimes e$, so by projection its squared component in $W$ is at most $1-2/n$. For two such vectors the absolute bilinear form is bounded by $\gamma_t$ by Cauchy–Schwarz with weights $t,t^2$.

Write $H=P(T_t)$ and take unit vectors $\alpha f+x,\beta f+y$ with $x,y\perp f$. Put $a=\|Hf-m_tf\|$ and $d=\|H^\top f-m_tf\|$. Then $a^2+d^2=2t^4V$. Bounding $|\alpha\beta|$ by $(\alpha^2+\beta^2)/2$ and the two mixed terms separately gives
```math
 |(\alpha f+x)^\top H(\beta f+y)|
 \le m_t+a\|x\|+d\|y\|-\tfrac12(m_t-\gamma_t)(\|x\|^2+\|y\|^2)
 \le m_t+\frac{t^4 V}{m_t-\gamma_t}.
```
Here $m_t-\gamma_t\ge (n-1)/(2n)\ge1/3$. In fact the variance coefficient is at least $7/20$ throughout this range. For fixed $n,t$ its derivative in $m$ is
```math
 -\frac{1}{(1+m)^2}+\frac{t^6}{(m_t-\gamma_t)^2}
 \le -\frac14+\frac9{64}<0.
```
Thus take $m=1$. The denominator $b+t^2/n-\gamma_t=b-((n-2)t+t^2)/n$ decreases with $t$, so the worst choice is $t=1/2$. The resulting coefficient $1/2-n/(4(2n-1))$ is smallest at $n=3$. At $t=\ell$ this proves the first inequality since $\gamma_\ell<\ell$, $m_\ell\ge b$ and $m\le1$. The new uniform estimate at order three improves the former $1/8$ variance coefficient to $7/20$.

Zero variance means the distinct rows have constant pairwise inner product, and row sums of $AA^\top$ are one. This gives the stated Gram identity. Conversely restriction to $\mathbf1^\perp$ shows that $A^\top A$ has the same Gram form, so the two compounds each have constant row and column sums. Their norms are their means by the row and column norm bound. Permutations have $R>0$ and attain the leading term. For symmetric $A$, the two nonnegative compounds are symmetric and their Perron roots are their norms.

For a directed example take
```math
A=\tfrac12\begin{pmatrix}1&1&0\\0&0&2\\1&1&0\end{pmatrix}.
```
In pair order $12,13,23$, $P(A)(13,8,13)^\top\le(13/16)(13,8,13)^\top$, while $P(T)(136,112,136)^\top\ge(79/112)(136,112,136)^\top$. Thus the Perron difference is at most $3/28<1/8$, the sharp norm term here. Whether simple Perron monotonicity holds in greater generality is a separate question.

The two roots can also be read off exactly. Rows one and three coincide in each compound. On vectors $(x,y,x)$ the quotient matrices for $4P(A)$ and $16P(T)$ are respectively
```math
 \begin{pmatrix}2&2\\2&0\end{pmatrix},\qquad
 \begin{pmatrix}8&4\\6&4\end{pmatrix}.
```
Every nonzero eigenvalue occurs there. The Perron roots of the unscaled compounds are $(1+\sqrt5)/4$ and $(3+\sqrt7)/8$.

## Products of forms on unequal grids

The [weighted Saxton–Yu theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/saxton-yu/PROOF.md) also gives a quantitative statement about how many points a family of affine hyperplanes misses.

Let $X=\prod_j X_j$ over a characteristic-zero field, with $|X_j|=b_j+1\ge2$. For a nonempty family of affine forms $L_i$ with linear parts $u_i$, let $N(S)$ be the union of the supports of $u_i$ for $i\in S$. Give the forms positive integral weights $a_i$, put $D=\sum_i a_i,\ B=\sum_j b_j$, and suppose
```math
\sum_{j\in N(S)}b_j\ge \sum_{i\in S}a_i+|S|-1+c
```
for each nonempty $S$ and an integer $c\ge0$. Then the number of points missed is at least
```math
\min_{\sum e_j=D,\ 0\le e_j\le b_j}\prod_j(b_j+1-e_j),
```
where the exponents are integers.

Replace each variable by a sum of $b_j$ distinct variables. Even after deleting any $c$ of these slots, the theorem gives a surviving squarefree coefficient of the product of the linear parts with their multiplicities. For a choice using $e_j$ slots from coordinate $j$, it equals $\prod e_j!$ times the original coefficient at $x^e$. Thus the polynomial $\prod L_i^{a_i}$ retains degree $D$ after reduction by the monic vanishing polynomial on each $X_j$, since reducing an excessive exponent strictly lowers total degree. Let $x^e$ now denote its leading monomial in graded lexicographic order. Multiplying by all monomials $x^f$ with $0\le f_j\le b_j-e_j$ gives independent functions after reduction, since their distinct leading terms remain inside the box and interpolation in each coordinate is injective there. All vanish off the missed points. This is the [Alon–Füredi grid bound](https://cage.ugent.be/geometry/Files/421/AlonFuredi.pdf) applied to the surviving degree.

The same coefficient identity counts permanental minors. In the matrix with rows repeated $a_i$ times and columns repeated $b_j$ times, let $M$ count the nonzero maximal permanents by labelled column sets. Each surviving coefficient is one such permanent. Their supports evade every deletion of $c$ slots, so
```math
M\ge\max\left\{c+1,\left\lceil\binom Bc\big/\binom{B-D}c\right\rceil\right\}.
```
Indeed one slot from each support would hit them all, and each support misses exactly $\binom{B-D}c$ deletion sets. The loss of a single slot from the hypothesis can already permit cancellation, as in the rows $(1,1),(1,-1)$ with unit weights and capacities.

### Counting the surviving sets

Let $L(B,D,0)=1$ and for $c>0$ put
```math
 L(B,D,c)=\left\lceil\frac{B}{B-D} L(B-1,D,c-1)\right\rceil.
```
Then $M\ge L(B,D,c)$. Delete each possible first slot in turn. Each surviving $D$-set is counted $B-D$ times, and every smaller problem retains slack $c-1$. This is the Schönheim covering recursion on complements. Dropping intermediate ceilings yields the binomial quotient, while each step increases the integer by at least one. At $(B,D,c)=(6,2,3)$ the estimate increases from five to six.

For two rows of weight one the sharp bound independent of the number of unused slots is
```math
 M\ge\left\lfloor (c+2)^2/4\right\rfloor .
```
Discard zero columns and let $n\ge c+3$ be the remaining count. Of these, $x,y$ meet only the first or only the second row, and $l=n-x-y$ meet both. Among the last $l$ columns, cancellation occurs exactly between opposite nonzero ratios of entries. Each pair of opposite classes gives a complete bipartite graph of vanishing pairs. Hence there are at most $l^2/4$ such pairs, by placing the two classes on opposite sides for each pair of ratios.

If $x$ or $y$ exceeds $n/2$, each of those exclusive columns pairs successfully with at least $c+1$ columns by the other singleton condition. This gives more than $(c+2)^2/4$ since $2(c+3)(c+1)>(c+2)^2$. Otherwise the total number of vanishing pairs is at most
```math
 \binom{x}{2}+\binom{y}{2}+l^2/4
 \le n(x+y)/4+nl/4=n^2/4.
```
Thus $M\ge\binom n2-\lfloor n^2/4\rfloor=\lfloor(n-1)^2/4\rfloor$. Take $n=c+3$ columns $(1,\pm1)^\top$ with the two signs as equally numerous as possible. Precisely the equal-sign pairs survive, attaining the bound.

### Evaluating the product and covering the grid

To evaluate the missed-point bound put $r_j=b_j-e_j$. Fill $B-D$ units into the largest capacities first, saturating each before going on. Indeed, after sorting capacities in decreasing order we can sort the $r_j$ in the same order by swapping inversions. If $r_i\ge r_j>0$ and the earlier entry has room, moving one unit from $j$ to $i$ changes the product of their two factors by $r_j-r_i-1<0$. This proves the formula. For a general degree-$D$ polynomial the product is attained by vanishing on $e_j$ chosen levels in each coordinate.

Finally every inclusion-minimal hyperplane cover using every coordinate has at least $\lceil B/2\rceil+1$ members. Otherwise $B\ge2m-1$ for $m$ members. With unit weights maximise $2|S|-\sum_{j\in N(S)}b_j$. If the maximum is at most one use $S=\varnothing$. Otherwise a maximiser is proper. Fix its coordinates at a private point of a member outside $S$, avoiding all members of $S$. If the chosen maximum exceeds one, comparing $S$ with $S\cup T$ gives $\sum_{j\in N(T)\setminus N(S)} b_j\ge2|T|$ for every nonempty remaining subfamily $T$. In the empty case the direct bound is $2|T|-1$. Either way the remaining forms on the free coordinates satisfy the hypothesis with $c=0$, so they miss a point.

This is sharp on $\{0,1,2\}\times\{0,1\}^{2k+1}$ for every $k\ge0$. Use $x-y=0,1$, equality within each of the other $k$ Boolean pairs, and
```math
x+2y+\sum_{i=1}^{k}(z_i+z_i')=k+2 .
```
Avoiding the first two leaves $(x,y)=(0,1),(2,0)$, both contributing two. Each unequal pair contributes one. For a private point of either first equation use $(0,0)$ or $(1,0)$ and make all pairs unequal. A single zero pair gives a private point of its equality with the first two equations avoided. Taking all pairs unequal and $(x,y)=(0,1)$ makes the last equation necessary.

### Larger sharp mixed grids

There is a second lower bound. For each coordinate $j$ choose a member using it and a private point of that member. On the fibre through that point every member independent of $j$ misses the entire fibre. Each other member covers at most one of its points. Consequently the number of members is at least
```math
 \max\left(\lceil B/2\rceil+1,\ 1+\max_j b_j\right).
```
This can be strictly stronger, already on four levels times two.

For $n=2^a$ or $3\cdot2^a$ with $a\ge0$ and $n\ge2$, take one coordinate $x\in\{0,\ldots,n-1\}$ and $n-1$ Boolean coordinates. There are $n$ affine functions of the bits whose values permute the $n$ levels at every vertex and collectively use every bit. Start at size one with the constant zero. For size three use
```math
 2-u-v,\quad 1-u+v,\quad 2u.
```
To double size $h$, take two copies on disjoint bits and add $hz$ to every value of the first and $h(1-z)$ to every value of the second, using one fresh bit $z$. The two ranges partition the $2h$ levels. Thus the equations $x=f_i$ give a cover in which every point belongs to exactly one member.

One can combine arbitrarily many such grids. In each factor keep all but the last equation and sum the omitted residuals $x-f_n$ into a single equation with right side zero. Avoiding all kept equations forces each residual to vanish. A private point of any kept equation is obtained by satisfying it in its own factor and choosing the omitted equation in every other factor. Its residual is nonzero. Taking all omitted equations gives a private point of the sum. No coordinate disappears because the factors have disjoint variables. Each factor contributes $2(n-1)$ to $B$ and $n-1$ kept equations.

Optionally include one ternary–Boolean factor with the two kept equations $x-y=0,1$ and residual $x+2y-2$. The same argument uses $(0,0),(1,0)$ as private choices and $(0,1)$ for zero residual. This adds three to $B$ and two kept equations. The combined size is always $\lceil B/2\rceil+1$, recovering $k+3$ for the ternary factor together with $k$ size-two factors.
