# Erdős #361: what reflection counts

## Executive verdict

Tags indicate evidence here. **N0** covers known results and direct reductions, **N1** covers exact finite certificates and counterexamples, **N2** marks general deductions proved here without a priority claim.

|Tag|Verdict|
|---|---|
|N0|For every $c\ge1$, $f(c,n)=\lfloor cn\rfloor-\lceil n/2\rceil$. There is no divisor-driven drop there.|
|N0|For $1/2<d<1$, $V_G(\nu;d)=d-1/2+B_G(\nu;1-d)$. The transfer is elementary. Identifying the small-cutoff capacity with the budget uses a separate theorem.|
|N2|A labelled integer grid needs a fixed-point correction. Distinct summands need a further loss, given exactly below.|
|N1|First strict distinct losses occur at $(6,3),(8,5),(9,5)$ under the three conventions below. At half cutoff the maximum falls from 10 to 8 at $41\to42$.|
|N2|Explicit ranges near 0 and 1 give exact formulas. A low interval can gain $q-2$ exceptional elements. Its reflected extension loses that entire bonus.|
|N1/N2|The repetition LP drops from $5/2$ to 2 with a core cut. The scalar continuum LP admits $3/8$ against capacity $3/10$. Fourier phases matter even with both power spectra known.|

### Models and source boundary

Write $[m]=\{1,\ldots,m\}$, $[0]=\varnothing$ in integer notation. For $n\ge1$, $c>0$, $m=\lfloor cn\rfloor$, put
$$
f(c,n)=F(n,m)=\max_{A\subseteq[m],\ n\notin\Sigma A}|A|,
\qquad \Sigma A=\{\textstyle\sum_{a\in D}a:D\subseteq A\}.
$$
Write $R$ for the variant replacing $\Sigma A$ by the monoid $\langle A\rangle$ of sums with repetition. Both include the empty sum.

The conventions, scalar integer monoid recurrence and small-cutoff input are from [Zhuang, Li, Cai and Yang, §§1, 4](https://arxiv.org/pdf/2612.28414). Their Theorem 1.6 is the only deep input used below. We prove the reflection, the scalar reciprocal case and the finite results independently. The verifier checks finite certificates, without assuming the paper's asymptotic formula or replaying its Lean proof.

## 1. Continuum capacity

Let $G$ be finite abelian, $T=(1,\nu)$, and $\mu$ the product of Lebesgue measure and uniform probability on $G$. Take the supremum $V_G(\nu;d)$ of $\mu(\Omega\cap([0,d]\times G))$ over closed additive submonoids of $[0,\infty)\times G$ containing $(0,0)$ and omitting $T$. Suppress $G,\nu$ when clear. For $0\le t\le1/2$ define
$$
\begin{aligned}
U_l&=\bigcup_{j\ge1}(j/(l+1),j/l),\quad S(t)=\sup_{l\ge1}|U_l\cap[0,t]|,\\
P_p(t)&=p^{-1}\sum_{j=0}^{p-1}(t-j/(p-1))_+,\quad
\delta=\max_{H\le G,\ \nu\notin H}1/[G:H],\\
B_G(\nu;t)&=\max\{S(t),t\delta,\max_{p\ {\rm prime},\ \nu\notin pG}P_p(t)\}.
\end{aligned}
$$
Empty maxima are zero. [Theorem 1.6](https://arxiv.org/pdf/2612.28414#page=4) gives $V(t)=B(t)$ for $0<t\le1/2$.

**Transfer proof.** For $1/2<d<1$ set $t=1-d$, $W=[t,d]\times G$. Reflection $\phi z=T-z$ preserves $W$ and its measure. The two sets $\Omega\cap W$ and $\phi(\Omega\cap W)$ are disjoint by additivity. Fixed points are exactly $(1/2,g)$ with $2g=\nu$. The full window can have them, but all are forbidden and null. Removing the middle slice makes the action free. The window contributes at most $\mu(W)/2=d-1/2$, and the prefix at most $V(t)$.

Conversely start with any admissible $\Omega$. Use its points through time $1/2$ and every point $z$ of time in $(1/2,d]$ with $\phi z\notin\Omega$. This Borel set cannot sum to $T$. Two high terms exceed time 1, one would require its missing reflection, and low terms alone lie in $\Omega$. Its area is exactly the original prefix area plus $d-1/2$, since the missing upper points reflect precisely the occupied lower half of the window up to null endpoints. Take a compact subset of positive times losing arbitrarily little area by inner regularity. If nonempty it has minimum time $\alpha>0$, so its generated monoid is closed, being locally a finite union of compact sumsets (at most $\lfloor L/\alpha\rfloor$ terms up to time $L$). Include the identity. Taking suprema proves
$$
\boxed{V(d)=d-1/2+V(1-d)=d-1/2+B(1-d).}
$$
This also covers $d=1/2,1$ with $V(0)=0$. For $d>1$ the same half bound through 1 and the free tail give $V(d)=d-1/2$, approached using $(1/2,d]$. It determines a value, without classifying every maximizer.

The three lower witnesses are explicit. $U_l$ is additive by adding indices and misses 1 since no integer lies strictly between $l$ and $l+1$. Use all labels there. Alternatively take all times over $H$. Finally choose a linear functional on $G/pG$ sending $\nu$ to $-1$, possible by extending its nonzero image to a basis. For representative $j\in[0,p-1]$ of the output require time $>j/(p-1)$. A target sum would have total index at least $p-1$ and time $>1$. Equal fibre sizes give $P_p$. Compact approximation handles open endpoints. Reflect any of these witnesses as above.

**Hypotheses and smallest obstructions.** The half bound uses pair exclusion and equal mass under reflection. Additive closure suffices for exclusion and safe extension. Closedness specifies the model but Borel generators avoiding all repeated sums give the same supremum by the compact argument. Simply taking the closure fails already for the trivial group starting with the identity alone. The added interval $(1/2,3/4]$ accumulates at $1/2$, whose double is forbidden. Omitting only the target without sum avoidance permits all of $[0,3/4]$. In the trivial group $1/2$ itself disproves literal freeness.

On one two-point orbit, keeping only the upper point breaks symmetry and allows its entire mass. On the full orbit, masses $1/3,2/3$ allow $2/3$ on the upper point. Both are realized by times $1,2$ at integer target 3, the first distinct positive pair. A fixed atom instead requires deletion in the repetition model. More generally a weighted pair contributes at most its larger weight, sharp for unconstrained pair selection. In the continuum even normalized label weights can break the formula. On $C_2$ with $\nu=1$, put weight $3/4$ on label zero. At $d=3/4$ the zero-label ray gives $9/16>1/4+V(1/4)$ since $V(1/4)\le1/4$ under those weights. Unnormalized counting on this smallest nontrivial group doubles the uniform area and the transfer increment. Normalization fixes the coefficient.

## 2. A direct scalar proof and reciprocal budgets

For $k\ge2$ integral, the trivial group satisfies
$$
V(1/k)=S(1/k)=1/[k(k+1)].
$$
The first band of $U_k$ gives the lower bound. For the upper let $E=\Omega\cap[0,1/k]$, $a=|E|$, $b=\max E>0$ (otherwise done), $l=\lfloor1/b\rfloor\ge k$. For projection $\pi$ modulo $b$ in length measure,
$$
|jE|\ge |(j-1)E|+|\pi(jE)|,\qquad |\pi(jE)|\ge\min(ja,b).
$$
Indeed on each occupied fibre of $(j-1)E$ the translates by $0,b\in E$ add at least one point in cardinality. Each new fibre also contributes at least one. Integrate over $[0,b)$. The second inequality follows by iterating circle sumset growth, since projection of $E$ loses at most an endpoint.

For completeness, compact nonempty circle sets $X,Y$ have sum length at least $\min(b,|X|+|Y|)$. Divide the circle into $p$ equal half-open cells for primes $p$ and take the occupied indices $I,J$. Every cell indexed by $I+J$ lies within $2b/p$ of $X+Y$. In $\mathbb F_p$, $|I+J|\ge\min(p,|I|+|J|-1)$. If sizes sum to more than $p$, translated sets intersect. Otherwise put $u=|I|-1,v=|J|-1$. If a set $D$ of size $u+v$ covers the sum, $\prod_{z\in D}(X+Y-z)$ vanishes on the grid but has nonzero $X^uY^v$ coefficient $\binom{u+v}u$. Impossible, since reducing by the two monic grid polynomials leaves that top coefficient unchanged by total degree and yields the zero remainder by univariate root counting in each variable. Let primes tend to infinity and use compactness and continuity of measure from above.

Now $lE\subseteq\Omega\cap[0,1]$ has length at most $1/2$ by reflection. If $a>1/[k(k+1)]$, each $\min(ja,b)>j/[l(l+1)]$ for $1\le j\le l$, since $b>1/(l+1)$. Summing contradicts the half bound.

Thus for general groups the quoted low theorem simplifies at these points to
$$
V_G(\nu;1/k)=\max\{1/[k(k+1)],\delta/k\}.
$$
Indeed for $p\le k+1$, $P_p=1/(kp)$ and the functional gives $\delta\ge1/p$. For $p>k+1$ put $r=\lceil(p-1)/k\rceil$. Then $P_p=(r/k-r(r-1)/(2(p-1)))/p$. For $r=2$ the desired $P_p\le1/[k(k+1)]$ reduces to $(p-k-1)(p-k-2)\ge0$. For $r\ge3$, $P_p\le(r+1)/(2kp)$ and $2p\ge2((r-1)k+2)\ge(r+1)(k+1)$.

## 3. Discrete reflection, with and without labels

Use positive integer times, labels in $G$, target $(n,\nu)$ and generators in $[m]\times G$. Let $R_G$ count the maximum number of generators avoiding the target with repetition. Put
$$
h=\lfloor n/2\rfloor,\quad h\le m<n,\quad x=n-m-1,\quad
s=|\{g:2g=\nu\}|,\quad e=\mathbf1_{2\mid n}.
$$
Then
$$
\boxed{R_G(n,\nu;m)=R_G(n,\nu;x)+
\big((2m-n+1)|G|-es\big)/2.}
$$
The window $[n-m,m]\times G$ has $es$ forbidden fixed points, with the usual empty interval convention. All remaining orbits have size two. To attain the bound generate $\Lambda$ from an optimal prefix. For each orbit crossing the middle take its lower point if in $\Lambda$, otherwise its upper point. At time $n/2$ take the member in $\Lambda$ if present in a two-point orbit, otherwise either member. Choices strictly below the middle preserve $\Lambda$. A sum using one upper choice would need its missing lower mate. Two upper choices or one upper and a middle term exceed time $n$. A lone middle choice with lower terms would need a mate in $\Lambda$, and two middle choices cannot be mates, even allowing repetition. This exhausts the possibilities.

In $C_M=\mathbb Z/M\mathbb Z$, $s=\gcd(2,M)$ if that gcd divides $\nu$, else zero, by solving the congruence after cancelling the gcd. In general $s=|G[2]|$ if $\nu\in2G$, else zero, by the kernel coset description. The smallest even target $n=2,m=1$ gives 0 with trivial labels but 1 with $C_2,\nu=1$, where the two middle labels are paired.

For trivial labels this reads $R(n,m)=m-h+R(n,x)$. With $m=\lfloor cn\rfloor$, $x=\lceil(1-c)n\rceil-1$. The alternative $\lfloor(1-c)n\rfloor$ differs precisely for integral $cn$, equivalently the reduced denominator divides $n$ for rational $c$. Replacing $x$ by $x+1$ first fails at $(3,1)$ in the floor range and $(5,3)$ strictly above half. At $(5,3)$ the prefix $\{1\}$ is unusable but $\{2\}$ avoids 5 with repetition. Counting the latter plus a pair double counts capacity. Bounds past $n-1$ need a separate tail since $n$ itself is forbidden, already at $n=m=1$.

**Pure group variant.** Without time, for target $\nu\ne0$ the repetition optimum is $|G|\delta$. Every generated monoid is a subgroup by finite orders, and a maximizing subgroup is feasible. In $C_M$ its index is the least $a\mid M$ with $a\nmid\nu$ because index-$a$ subgroups are the multiples of $a$. This gives $\delta=1/a$ and $\nu\notin pG$ exactly for $p\mid M,\ p\nmid\nu$. For $\nu=0$ no set avoids the empty sum in the pure group.

For distinct sums write $D_G(\nu)$ for the pure optimum. Pairing gives
$$
|G|\delta\le D_G(\nu)\le (|G|+s)/2.
$$
The fixed points can each be used once subject to other sums. The orbit $\{0,\nu\}$ can take zero. The lower and upper bounds coincide for even $M$ and odd $\nu$. At $C_3,\nu=1$, $\{0,2\}$ beats the subgroup bound 1, the first possible order since $C_2$ has equality. At $C_{13},\nu=1$ the upper 7 exceeds the exact 6. Thus unconstrained pair selection alone gives no general attainment proof.

## 4. Distinct integer sums and an exact dual count

Keep $h,m,x,e$ from §3 and put $I=[n-m,\lceil n/2\rceil-1]$ in integer notation. For $L\subseteq[h]$ with $n\notin\Sigma L$, all high numbers whose complements miss $\Sigma L$ can be used simultaneously, since two high numbers exceed $n$. Every optimum includes all of them for its $L$. Thus
$$
\begin{aligned}
 F(n,m)&=m-h+\max_L\big(|L|-|I\cap\Sigma L|\big)\\
 &=m-h+e+F(n,x)-\min_L\left(
 F(n,x)-|L\cap[x]|+e\mathbf1_{h\notin L}
 +|I\cap(\Sigma L\setminus L)|\right).
\end{aligned}
$$
Indeed $[h]$ splits into $[x]$, $I$, and possibly the midpoint. All three losses are nonnegative. This is a necessary and sufficient zero-loss criterion for the naive reflection formula. If one instead imports the repetition formula literally, even the midpoint term is lost at $(2,1)$, where $\{1\}$ is safe.

|First positive loss ordered by $(n,m)$|Naive|True|Witness|
|---|---:|---:|---|
|$m\ge n/2$, $(6,3)$|3|2|$\{1,2\}$|
|$m> n/2$, $(8,5)$|4|3|$\{1,2,3\}$|
|odd $n$, $(9,5)$|4|3|$\{1,2,3\}$|

At 6 the whole interval sums to 6. At 8 an avoiding set of four must contain $1,2,4$ and one of $3,5$, forcing $1+3+4$ or $1+2+5$. At 9 it needs $1,2,3$ and one of $4,5$, forcing $2+3+4$ or $1+3+5$. Minimality follows from the exhaustive recurrence in §7.

For every $m\ge n-1$ the first $n-1$ positions contribute at most $h$ by pairing, attained by $[\lceil n/2\rceil,n-1]$. Adjoin every integer above $n$. Hence
$$
F(n,m)=h+(m-n)_+,\qquad f(c,n)=\lfloor cn\rfloor-\lceil n/2\rceil\quad(c\ge1).
$$
For fixed $c\ge1$ the floor grows by at least one per step while the ceiling grows by at most one. There is no change of regime at 2.

For arbitrary cutoffs an exact, potentially expensive, closed count is available. Let $\mathcal E=\{E\subseteq[m]:\sum E=n\}$. Put
$$
N_j=\sum_{\mathcal J\subseteq\mathcal E}(-1)^{|\mathcal J|}
\binom{m-|\bigcup\mathcal J|}{m-j},\qquad
F(n,m)=\sum_{j=1}^m\mathbf1_{N_j>0}.
$$
Containment of all chosen edges forces their union, giving the first expression by inclusion-exclusion with out-of-range coefficients zero. Avoidance is hereditary, proving the second. $N_F$ counts maximizers.

Useful elementary witnesses below 1 include $[r]$ for $r\le m$ with $r(r+1)<2n$, and all multiples up to $m$ of any $a\nmid n$. In the repetition problem the latter criterion is necessary if $a\le m$, since $a$ alone generates every multiple. With distinct terms the full ray works exactly if $a\nmid n$ or $n/a>u(u+1)/2$ with $u=\lfloor m/a\rfloor$, since $[u]$ makes every sum through its total by induction. Dropping nondivisibility already fails for $a=n=m=2$, or $2+4=6$ with $a=2,m=4<n$, the smallest proper-cutoff failure for $a\ge2$. Taking **nonmultiples** can fail even for $a\nmid n$, first at $n=9$ for $a=2,m<n$ by $1+3+5$ (three distinct odds are necessary). For even $n\ge4$ at half cutoff $[\lfloor n/3\rfloor,n/2]$ gives $\lceil n/6\rceil+1$ elements since two distinct terms fall short and three already exceed $n$.

## 5. Two sharp ranges with explicit sufficient thresholds

Let $q=\min\{i\ge2:i\nmid n\}$, $K=72q^2$, $C=7K^2$. The integer $q$ is a prime power, since otherwise it factors into coprime proper factors both dividing $n$. For an integer $x$ assume
$$
x\ge64K^4,\qquad n\le x^2/(16q^2).
$$
Then, with $u=\lfloor x/q\rfloor$,
$$
\begin{array}{lll}
 n\ge Cx &\Longrightarrow& F(n,x)=u+q-2,\quad R(n,x)=u,\\
 n\ge(2C+4q)x,\quad m=n-x-1 &\Longrightarrow&
 F(n,m)=m-h+e+u,\quad R(n,m)=m-h+u .
\end{array}
$$
These are sufficient thresholds. The low cutoff corresponds to $x/n\le c<(x+1)/n$ and the high cutoff to $1-(x+1)/n\le c<1-x/n$.

**Interior sums lemma.** For $A\subseteq[x]$ of size at least $u$ there is $t\le q$ such that every integer
$$
 Cx\le z\le x^2/(16q^2),\qquad z\bmod t\in\Sigma A\bmod t
$$
is in $\Sigma A$. Moreover at most $t-1$ elements are off the multiples of $t$, and if the residue set is proper at most $t-2$ are off them.

*Building many distinct pairs.* Reserve $D\subseteq A$ of size $\lfloor x/(2q)\rfloor\ge x/(3q)$. Among the ordered pairs from $D^2$ some sum $s$ has
$$
 B=D\cap(s-D),\qquad |B|\ge |D|^2/(2x)\ge 4x/K.
$$
On the integers $0,\ldots,x$ join different $i,j$ when $|(B+i)\cap(B+j)|\ge16K^2$. No $K$ vertices are independent. Otherwise their translates occupy at least $4x-8K^4>2x$ positions by the first two inclusion-exclusion terms. An edge among $0,\ldots,K-1$ therefore has step $1\le r<K$. The edge test is translation invariant, so every multiple of $r$ through $x$ connects to 0. Shortest paths have length at most $2K$, because alternate vertices are independent.

Every multiple $w$ of $r$ in $[0,rx]$ splits into at most $r+1$ such multiples through $x$, since $(r+1)\lfloor x/r\rfloor\ge x$. Concatenate their lists of directed path increments, padding with zeros to exactly $H=2K(K+1)$ increments. Each increment $\Delta=j-i$ has at least $16K^2$ representations $b-b'$ from $B$ by the intersection test, including for zero by the size bound. Thus $s+\Delta=b+(s-b')$ has that many ordered choices in $D^2$. Forbid any prescribed $\le K$ elements and choose pairs successively disjoint. Each used or forbidden element spoils at most two choices and a diagonal spoils at most one, with $2(K+2H)+1<16K^2$. Consequently **every** $Hs+w$ is obtainable in $D$ avoiding that prescribed set.

*Filling the interval.* Scan $A$ modulo $r$, retaining an element in $T$ exactly when it increases the current subset residue set. Hence $|T|\le r-1$ and $S=\Sigma T\bmod r=\Sigma A\bmod r$. Each skipped element stabilizes the set at its step by translation and thus stabilizes the final set, as later steps take unions with translates. The stabilizer $\{a:S+a=S\}$ is a subgroup, the multiples of some $t\mid r$. Therefore $A\setminus T$ consists of multiples of $t$ and $S$ is the full preimage of $\Sigma A\bmod t$. If $t\ge q+1$ then $|A|\le x/(q+1)+K<\lfloor x/q\rfloor$, impossible.

Modulo $t$ the final subset residue set has trivial stabilizer by the preimage description. Every nonzero entry must therefore increase its running size, since otherwise it would stabilize the final set. Starting at size one proves both exception bounds. Also $t\mid s$, since some pair summing to $s$ avoids $T$ by $|B|>2|T|$.

There are at least $x/(2q)-1-K\ge 2x/(5q)$ elements in $A\setminus(D\cup T)$. Their sum is at least $(2x/(5q))^2/2>x^2/(16q^2)$. Subtract these multiples of $t$ one by one from $z$ until the remainder $y$ is at most $Hs+rx$. It starts at least that high by $s\le2x$ and $2H+K\le C$ and ends above $Hs+(r-1)x$. Since $(y-Hs)\bmod t=z\bmod t$, its lift $(y-Hs)\bmod r$ belongs to $S$. Now take a subset of $T$ with that residue and sum $v\le(r-1)x$. Now $w=y-Hs-v$ is a multiple of $r$ in $[0,rx]$. Use the reserved pairs avoiding $T$ to finish with distinct terms. This proves the lemma.

**Low interval.** Apply the lemma to an avoiding set of at least $u$ elements. If $t<q$ then $t\mid n$ and the empty residue suffices to make $n$. Hence $t=q$ and $b=n\bmod q\in\{1,\ldots,q-1\}$ is missing from its subset residues. This bounds the size by $u+q-2$. Use every multiple of $q$, the first $b-1$ positive numbers congruent to $1$ and the first $q-b-1$ congruent to $-1$. These fit below $q^2$ for the exceptions and their signed index sums run from $b+1-q$ to $b-1$, missing $b$ modulo $q$. For $q=2$ there are no exceptions. In the repetition model any exception $a$ would permit $ja\equiv n\bmod q$ for $1\le j<q$, since $\gcd(a,q)<q$ divides $n$. The remaining $n-ja$ is an attainable multiple by the lemma if it is at least $Cx$. Even at the lower boundary one can instead use the pair proof above, which only needs $z\ge(2H+K)x$ and $2H+K+q\le C$. Repetition permits reusing $a$. The ray alone attains $u$.

**High interval.** The monoid result follows from §3. For distinct terms use the low ray alone. For $x<y<n/2$ take $y$ if $q\mid y$, otherwise $n-y$. Include the midpoint if integral. Lower terms are multiples of $q$. A high term cannot be completed, and the midpoint cannot be completed since $q\mid n/2$ would imply $q\mid n$. This gives the claimed size.

Conversely the pair bound suffices unless the selected prefix $A\subseteq[x]$ has more than $u$ elements. Then it has an exception $a$ and at most $q-2$ of them. Every multiple of $q$ between $Cx$ and $n$ is a subset sum of $A$. Let $j$ be the first positive solution of $ja\equiv n\bmod q$ as above. For each of the first $q-1$ multiples $y$ of $q$ at or above $Cx$, consider the chain
$$
 y,\ y+a,\ \ldots,\ y+ja .
$$
They all lie strictly between $x$ and $n/2$ by $y<Cx+q^2$, $ja<qx$ and the high threshold. The chains are disjoint because $0,a,\ldots,ja$ have distinct residues (the first hit precedes return to zero). If every complementary pair along one chain were occupied, $y$ must be selected since its complement is blocked by the prefix. Each selected term with the separate prefix element $a$ blocks the next complement and forces the next term. But the last term is blocked by the prefix sum $n-y-ja$, a multiple of $q$ larger than $Cx$. This argument uses $a$ once in each separate implication. Thus at least $q-1$ pairs are empty, more than the possible gain.

**Consequences.** Odd primes and odd prime powers use $q=2$. For $2p$ with prime $p\ne3$ and for $2^k$ with $k\ge1$, use $q=3$. For $6$ use 4. For highly composite targets the same formulas apply with the actual $q$, for instance $q=4$ if $6\mid n,4\nmid n$ and $q=5$ if $12\mid n,5\nmid n$. The thresholds still apply. At $n=60$ the separate census below handles a smaller example. For fixed $0<\epsilon<1/6000000$ both $c=\epsilon$ and $c=1-\epsilon$ give arbitrarily large downward jumps from $6j+1$ to $6j+2$. Indeed $x/n\to\epsilon$, the two thresholds hold eventually for $q=2,3$ since $2C(3)+12=5878668$, and the drop divided by $6j+1$ tends to $\epsilon/6$ in either formula.

## 6. Two strict cuts and a spectral obstruction

For repetition generators use variables $0\le z_i\le1$ and impose $\sum_{i\in E}z_i\le |E|-1$ on every finite support generating the target, maximizing total mass. Minimal supports suffice by the box constraints.

* At $(14,8)$ the minimal supports are $\{1\},\{2\},\{7\}$ and the edges $34,35,38,45,46,68$ (digits denote vertices). Exhaustion by the recurrence below checks the list. Put $1/2$ on $3,4,5,6,8$ and zero elsewhere. Half the three triangle constraints on $3,4,5$ plus the edge $68$ and the singleton bounds give the matching upper $5/2$. The integral prefix through 5 takes at most one by the triangle, and reflection contributes one. The strengthened optimum is 2, attained by $\{5,8\}$. Here $F(14,8)=4$. The extra strength comes from the integral core constraint. Pair inequalities alone already occur in the LP.
* With Lebesgue objective on $[0,3/4]$ and trivial labels the measurable assignment $1/2$ except zero at $1/j$ for positive integers $j$ in range satisfies every such support constraint. Singletons are handled separately and $r/2\le r-1$ for $r\ge2$. Its mass is $3/8$. Sections 1–2 give the sharp monoid cut $1/4+1/20=3/10$. For example use $(1/5,1/4)$ in the prefix, retain its generated lower sums $(2/5,1/2)$ and add $[3/5,3/4]$. Trimming each open end inward by $0<\eta<1/40$ gives compact generators of mass $3/10-4\eta$.

**Fourier certificate.** In $\mathbb Z[X]/(X^M-1)$ the coefficient $w(t)$ in $\prod_{a\in A}(1+X^a)$ counts subsets. For a primitive $M$th root $\zeta$,
$$
M w(t)=\sum_{j=0}^{M-1}\zeta^{-jt}\prod_{a\in A}(1+\zeta^{ja})
$$
by the finite geometric sum. Thus zero is an exact phase-sensitive test, evaluated by integer cyclic shifts. For the indicator $g(b)$ of hitting $t$ on the Boolean cube, the Walsh sums $W(S)=\sum_b(-1)^{S\cdot b}g(b)$ satisfy $\sum_S W(S)^2=2^{|A|}W(0)=2^{|A|}w(t)$ by cancellation for unequal inputs. This uses the target indicator itself. Converting to signed sums gives $2\sum b_i a_i-\sum a_i$, reversible on residues only for odd $M$. Modulo 2 with $A=\{1\}$ both signs agree.

|$M,t$|$A$ with count 2|$B$ with count 0|$w_A$ in residue order|$w_B$|
|---|---|---|---|---|
|8,4|0,1,5,6|0,1,2,5|2 2 0 2 2 2 4 2|4 2 2 2 0 2 2 2|
|12,3|3,4,11|1,8,9|1 0 1 2 1 0 1 1 0 0 0 1|1 1 0 0 0 1 1 0 1 2 1 0|

In each row both the set indicators and the count vectors have equal respective autocorrelations $\sum_i v_i v_{i+j}$, checked at every shift. Expanding the squared Fourier magnitude gives the transform of that correlation. In the second row negation interchanges the sets and the ordinary sums are both 18, so even the unwrapped mean subset sum agrees at 9. Even both magnitude spectra and that mean together fail to determine avoidance. This does not conceal every divisor test. For $a\mid M$ the indicator magnitude at frequency $M/a$ equals $|A|$ exactly when all elements lie in one class modulo $a$, by equality in the triangle inequality. If $0\in A$ this detects containment in the subgroup of multiples.

## 7. Reproducible census

`verify_erdos361.py` prints value, multiplicity and a witness for $1\le n\le18$ at $c=1/3,1/2,2/3,3/4,1,3/2,2,5/2$, and for every nonzero cyclic target through order 16. It prints all maximizers in the last three integer rows below.

|$n,m$|$F$|number|example|
|---|---:|---:|---|
|8,5|3|5|1,4,5|
|9,5|3|5|1,2,5|
|14,8|4|24|1,2,3,4|
|41,20|10|1|2,4,…,20|
|42,21|8|85|14 through 21|
|60,20|10|12|1 through 10|

|$M,\nu$|$D$|number|example|repeat|$V(3/4)$|
|---|---:|---:|---|---:|---:|
|8,1|4|6|0,2,3,5|4|3/8|
|8,2|4|9|0,1,3,4|2|5/16|
|8,4|5|2|0,1,2,6,7|1|3/10|
|13,1|6|13|0,2,3,5,8,10|1|3/10|

Start the reachability bitset at 1. Appending $a$ takes the union with its shift by $a$, exactly partitioning subsets by use of $a$. Repeat $\lfloor n/a\rfloor$ times for unlimited copies, truncating above $n$ by positivity. Traverse increasing choices, pruning only when $n$ is already hit. Every avoiding set occurs once. Combine bins by largest element, adding counts on ties. The independent inclusion-exclusion check runs through $n=12$. Cyclic shifts wrap and all masks are enumerated. The cyclic repetition check also computes the subgroup index as $\gcd(M,A)$ by Bézout. For labelled grids keep the largest size per identical truncated generated set since all future transitions coincide. This checks 120 identities for $M\le4,n\le6$. The continuum column applies §2. Large parameter checks test the proved conditions and constructions, without exhaustive search at those sizes.
