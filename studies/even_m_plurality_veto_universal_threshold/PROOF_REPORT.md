# Even plurality-with-veto electorates

**The proposed universal threshold is correct for every $q\ge2$.** Section 2 proves it without a computational base case. It also proves the sharp maxima separately for three levels and for four or more levels. The repair supplies the missing proof, distinguishes minimum mass from minimum positive electorate for a complete tie, and corrects the scope of several companion claims. The numerical formula survives unchanged.

This answers the specific even-size question in [Flowers, final section, second question](https://github.com/lflowers01/karpov-karabekyan-scoring-range/blob/5eec18a3f162d918f9c998d7f7103d2f9a58a221/paper/karpov-karabekyan-scoring-range.tex#L355-L359). This is a mathematical proof with executable checks. No Lean certification of the new theorem or claim of publication priority is implied.

## 1. Definition and adversarial audit

### Source and quantifiers

I read the complete original verifier, its results JSON and the primary repository. The repository record gives commit `5eec18a3f162d918f9c998d7f7103d2f9a58a221`. The README, `Challenge.lean`, paper TeX and Python verifier had matching local and GitHub blob IDs.

[Karpov and Karabekyan §1.2](https://arxiv.org/pdf/2612.15764v1#page=2) give the ballot, level-order and relabeling conventions for Borda. Their §11 motivates the broader scoring-rule question. The balanced three-valued specialization and fixed-electorate criterion used here are from Flowers. See [ballots and weights](https://github.com/lflowers01/karpov-karabekyan-scoring-range/blob/5eec18a3f162d918f9c998d7f7103d2f9a58a221/Challenge.lean#L52-L83), [patterns and attainability](https://github.com/lflowers01/karpov-karabekyan-scoring-range/blob/5eec18a3f162d918f9c998d7f7103d2f9a58a221/Challenge.lean#L116-L132), [fixed-$n$ theorem](https://github.com/lflowers01/karpov-karabekyan-scoring-range/blob/5eec18a3f162d918f9c998d7f7103d2f9a58a221/Solution.lean#L3714-L3725) and [threshold search](https://github.com/lflowers01/karpov-karabekyan-scoring-range/blob/5eec18a3f162d918f9c998d7f7103d2f9a58a221/verify/verify_scoring_range.py#L517-L547). The verifier's “Theorem 11” is item 11 in the README list, Theorem 5.1(ii) in the companion paper.

* A ballot is a bijection from the $m$ alternatives to ranks $0,\ldots,m-1$, lowest first. The points are $0,1,\ldots,1,2$. Voters may submit identical ballots. Sum scores over exactly $n$ voters.
* A weak order consists of all equal-score classes in order of **strictly increasing** class score. Their sizes $L=(l_1,\ldots,l_T)$ are positive and sum to $m$. There is no tie-breaking. Blocks become consecutive after sorting the scores. No contiguity of voters' rankings or preassigned labels is required. Relabel each class bijectively onto any desired class of the same size and apply the resulting permutation to every ballot. Thus every labeled order of that pattern is attainable. Sorting the *sizes* would lose information. For example $(1,2,3)$ costs 3 while $(2,1,3)$ costs 6.
* $n_{\rm univ}(m)$ is the least **positive** $n$ for which every composition of $m$ occurs, each with its own profile of that same size. This coincides here with the least eventual threshold. Reversing every ballot negates centered scores and reverses the pattern. There are $2^{m-1}$ patterns, one per subset of inter-alternative cuts.

### Why the block criterion is exact

Subtract one point per voter from each alternative. A ballot becomes the directed arc from its bottom to its top, with net contribution $-1,+1$ at distinct endpoints. For integer centered scores $c_1<\cdots<c_T$, the conditions are

$$
  \sum_i l_i c_i=0,\qquad P=\sum_i l_i\max(c_i,0)\le n.
$$

Balance and the bound on $P$ are necessary because each ballot contributes only one positive unit. The negative mass also equals $P$, so each $|c_i|\le P$ automatically. This explains the apparently absent box constraint in C07.

Conversely, duplicate each $c_i$ on its $l_i$ alternatives. Match every negative unit to a positive unit, giving $P$ loopless arcs. For $n\ge2$ fill any slack of at least two with neutral directed 2-cycles and, for odd slack, one 3-cycle. For slack one, $P=n-1\ge1$. Replace one arc $u\to v$ by $u\to z\to v$ with a third vertex $z$. All balances are unchanged. Fill the middle ranks of each ballot arbitrarily. This works for $m\ge3$ and also handles $P=0$ whenever $n\ge2$.

One voter gives precisely $(1,m-2,1)$. Hence the least positive electorate $n_{\min}(L)$ equals 2 for $T=1$, and equals the minimum $P$ for $T\ge2$, including $P=1$. Every larger electorate works. In particular one may maximize these minima to obtain $n_{\rm univ}$. Allowing zero voters changes the complete-tie minimum alone.

### Audit of the original C07 and T07

The audited original script has SHA-256 prefix `19a1a584a43a`. Running a copy to preserve the source JSON reproduced stdout `0c4a7746e458` and JSON `b9e57f4b1ab0`.

| Original lines | Finding |
|---|---|
| 703–710 | The first-part recursion enumerates every ordered composition once. The empty list is only the zero-remainder base case. |
| 713–719 | The tie shortcut is correct on the declared $n\ge2$ domain. The two-level branch is exactly the LCM law proved below. The helper assumes a positive composition and $m\ge3$. At $m=2$ a tie fails for odd $n$ because each voter assigns opposite centered scores. Dropping the voter precondition also fails at $m=4$. For example `pv_attainable_exact([4],1)` returns true, although one voter cannot tie all four. Malformed input such as `[0,4]` is also unchecked. All actual C07/T07 calls satisfy the preconditions. |
| 721–733 | Each width is mandatory once. The final shift by the sum of widths accounts for this. Shifts by $w,2w,4w,\ldots$ allow every extra multiplicity by binary expansion. Masking is safe since all widths are positive. |
| 735–754 | With $s$ negative classes, their absolute scores are a strictly decreasing positive sequence. Its successive differences, including the last drop to zero, are arbitrary positive integers. Their coefficients in the mass are the successive prefix sizes. Reverse the positive classes for the suffix analogue. The positive side starts at zero-based index $s$ or $s+1$, skipping zero or one zero-score class. Both signs are necessary for $T>1$. A common mass bit is necessary and sufficient, including a jump directly across zero. |
| 757–806 | Testing a proposed threshold and its predecessor is decisive by the padding proof. The seven even sizes contain $\sum_{q=2}^8 2^{2q-1}=43{,}688$ patterns. The factor 256 compares the single endpoints $m=16$ and 8. The cumulative even count through 8 is 168. The loop through $q=30$ checks a finite sample of the two-level law. Neither this loop nor the table proves an infinite assertion. |
| 928–938 | T07 correctly checks $(1^6)$ at 5 and 6 and $(3,7)$ at 20 and 21. The latter calls the LCM shortcut directly. These tests alone cannot certify any universal upper bound. |

I separately compared the old decision function against the new minimum for every one of those 43,688 compositions. It passed at $\max(2,n_{\min})$ and failed at $n_{\min}-1$ whenever that predecessor lay in its domain. There was no in-domain discrepancy.

## 2. Proof for every even number of alternatives

Let $m=2q$, $q\ge2$, and set $H=q(q+1)/2$, $J=(q-1)(q+3)/2$. Each entry in the following table is the maximum of $n_{\min}$ over the indicated patterns.

| Number of levels | $q$ even | $q$ odd | A maximizing pattern |
|---|---:|---:|---|
| $T=1$ | 2 | 2 | $(2q)$ |
| $T=2$ | $q^2-1$ | $q^2-4$ | $(q-e,q+e)$, with $e=1,2$ respectively |
| $T=3$ | $H-1$ | $J$ | $(q-1,1,q)$ |
| $T\ge4$ | $H$ | $H$ | $(1^{2q})$ |

The proof encodes gaps between class scores. The only arithmetic constraint on the gaps is a single congruence. We bound the cost of meeting it by studying how rapidly sums of cut positions fill a cyclic group.

### 2.1. One and two levels

The complete tie was settled in §1. For $(a,b)$, balance forces scores $-u,v$ with $u,v>0$ and $au=bv=P$. Every positive common multiple works. Thus $n_{\min}=\operatorname{lcm}(a,b)$. Write $a=q-d,\ b=q+d$ up to reversal, $0\le d<q$.

At $d=0$ the LCM is $q$. At $d>0$ it is at most $q^2-d^2$. If $q$ is even, the two odd neighbors at $d=1$ have gcd dividing 2, hence gcd 1. They alone maximize up to reversal. If $q$ is odd, then $q\ge3$. At $d=1$ both neighbors are even, so the LCM is at most $(q^2-1)/2<q^2-4$, since $q^2>7$. The odd neighbors at $d=2$ have gcd dividing 4, hence gcd 1. They give $q^2-4>q$, and every $d>2$ is strictly worse. This proves the two-level row, including $q=3$.

### 2.2. Cut positions, congruence and cost

For the rest of the proof put $r=T-1\ge2$. Let $S\subseteq\{1,\ldots,m-1\}$ consist of the $r$ proper partial sums of the class sizes. A sorted list of centered scores $z_1,\ldots,z_m$ has a positive integer gap $g_a$ after position $a\in S$ and no other jumps. Its zero-sum normalization is

$$
 z_i=-\frac1m\sum_{a\in S}(m-a)g_a+\sum_{\substack{a\in S\\a<i}}g_a.
$$

Thus its entries are integers exactly when

$$
                  \sum_{a\in S}a g_a\equiv0\pmod m.                 \tag{1}
$$

Each gap is mandatory once. In $G=\mathbb Z/m\mathbb Z$ put $A=S\cup\{0\}$, $x=-\sum_{a\in S}a$, and let $jA$ denote all sums of $j$ elements of $A$, with repetitions and $0A=\{0\}$. If $x\in jA$, add one to the gap at each nonzero summand, with multiplicity. This solves (1) with at most $r+j$ total gap units. Write $\ell$ for the fewest extra units.

For $0\le b\le m$ define
$$
 K_b(a)=\frac{\min(a,b)(m-\max(a,b))}{m}
       =\min(a,b)-\frac{ab}{m} \quad (0\le a\le m).
$$
The maximum of the negated prefix sums of a sorted zero-sum list is its negative mass, hence its positive mass. Summing the formula for $z_i$ gives

$$
 P=\max_{0\le b\le m}\left(-\sum_{i=1}^b z_i\right)
   =\max_b\sum_{a\in S}g_a K_b(a).                                  \tag{2}
$$

In particular, a componentwise smallest feasible gap choice, whenever one exists, minimizes $P$. Put $d=|q-b|$. The function of $a$ is linear on each side of its peak at $a=b$, with slopes $(m-b)/m$ and $-b/m$. Consequently

$$
\begin{aligned}
 0\le K_b(a)&\le \frac{q^2-d^2-(q-d)|a-b|}{2q}\le q/2,\\
 \sum_{a=1}^{m-1}K_b(a)&=\frac{b(m-b)}2=\frac{q^2-d^2}{2},
 &K_b(q)&=\frac{q-d}2 .
\end{aligned}\tag{3}
$$

The sum follows by adding the two arithmetic progressions on $a\le b$ and $a>b$. Only $a=b=q$ can give $q/2$. Thus **at most $q+1$ gap units give $P<H$** when $r\ge2$, because the cuts include at least two distinct positions. Integrality then gives $P\le H-1$.

We will also use $K_b((u+v)\bmod m)\le K_b(u)+K_b(v)$. For representatives with $u+v\le m$ this follows from subadditivity of $\min(a,b)$ in $a$ and cancellation of the linear term. For $u+v>m$ apply that case to $m-u,m-v$ with $b$ replaced by $m-b$, using $K_b(a)=K_{m-b}(m-a)$. Both endpoints have value zero.

### 2.3. Many cuts and proper subgroups

**If $r\ge q$**, then $|A|>m/2$, so $A$ intersects $x-A$. Two extras always suffice. If $x\in A$, use at most one. By (3) the cost is at most $q^2/2+q/2=H$, strictly less whenever a cut is missing. Indeed a missing cut contributes strictly positively at every interior $b$, and the endpoints in (2) give zero.

If $x\notin A$, write $R=G\setminus A$ using representatives $1,\ldots,m-1$. Since $\sum_{a=1}^{m-1}a\equiv q\pmod{2q}$, we have $x\in R$ and $\sum_{a\in R\setminus\{x\}}a\equiv q\pmod{2q}$. Subadditivity shows that those missing cuts alone remove at least $K_b(q)$ from the full sum. Two extras cost at most $q$. The expression at $b$ in (2) is thus at most
$$
 \frac{q^2-d^2}{2}-\frac{q-d}{2}-K_b(x)+q
   =H-\frac{d(d-1)}2-K_b(x).
$$
This is strictly below $H$ for interior $b$, since $d$ is an integer and $K_b(x)>0$. We have proved that among $r\ge q$ only the all-cuts pattern can reach $H$.

For that strict order there are $2q$ distinct integer scores. At most one is zero, so at least $q$ are positive or at least $q$ are negative. Either side forces mass at least $1+\cdots+q=H$. The list $-q,\ldots,-1,1,\ldots,q$ attains it.

**If $A$ generates a proper subgroup** of size $N$, then $N\le q$. Inside it the nested sets $A,2A,\ldots$ grow by at least one at every step until full. Equality at successive steps would imply invariance under all generators and hence fullness. Starting with $r+1$ elements gives $\ell\le N-r$ because $x$ belongs to the subgroup. So the total number of gap units is at most $q$. From now on assume $r<q$ and $A$ generates $G$.

### 2.4. Elementary expansion lemma

Let $G$ be a finite abelian group and $A\subsetneq G$ a generating set with $0\in A$. Define
$$
 \kappa=\min_{\varnothing\ne X,\ X+A\ne G} (|X+A|-|X|).
$$
The minimum is over nonempty subsets $X\subseteq G$ with a proper sumset. It exists by taking $X=\{0\}$. We prove that some minimizing $B$ is a subgroup. In particular, with $h=|B|$,

$$
       h\mid\kappa,\qquad \kappa\ge h,\qquad |A|\le h+\kappa\le2\kappa.       \tag{4}
$$

Choose a smallest minimizer $B$ and translate it to contain 0. Let $Y=G\setminus(B+A)$. Then $(-Y)+A$ misses $-B$, since $-y+a=-b$ would imply $y=b+a$. Its size is at most $|G|-h=|Y|+\kappa$. By minimal expansion, $-Y$ is another minimizer, so $|Y|\ge h$ and $|G|\ge2h+\kappa$.

If $B'=B+u$ meets $B$, let $I=B\cap B'$ and $U=B\cup B'$. The nonempty $I$ has $I+A\subseteq(B+A)\cap(B'+A)$ and hence $|I+A|\ge |I|+\kappa$, as $B+A$ is proper. Therefore
$$
 |U+A|\le 2(h+\kappa)-(|I|+\kappa)<|G|.
$$
Both $I,U$ are eligible, and $|I+A|+|U+A|\le2(h+\kappa)=|I|+|U|+2\kappa$. Both must minimize. Minimality of $h$ gives $I=B=B'$. Taking $u$ in $B$ proves invariance under every element of $B$, hence $B$ is a subgroup. The union $B+A$ comprises at least two whole $B$-cosets since $A$ generates $G$ and $B+A$ is proper. This proves (4).

In our application $\kappa\ge2$ as $|A|\ge3$. If $x\notin tA$ for $t\ge2$, then $(t-1)A$ and $x-A$ are disjoint. Every intermediate sumset up to $tA$ is proper. Growing from $A$ to $(t-1)A$ gives
$$
              2q\ \ge\ 2(r+1)+(t-2)\kappa.                          \tag{5}
$$

**Short route to the universal bound.** Equation (5) suffices for the universal threshold without the finer case analysis below. For $q\ge4$ and $2\le r<q$ in the generating case, set $t=2q-2-r\ge q-1$. If $x\notin tA$, (5) would give
$$
 2q\ge 2(r+1)+2(t-2)=4q-6>2q,
$$
a contradiction. Thus at most $2q-2$ total units suffice, giving $P<q(q-1)\le q^2-4$ by (3) and distinctness of the cuts. The proper subgroup case uses even fewer units. For $r\ge q$, §2.3 gives $P\le H<q^2-4$ since $q^2-q-8>0$. Thus no pattern with $T\ge3$ can attain the two-level maximum for $q\ge4$. The next two subsections sharpen this result and settle the remaining small cases.

### 2.5. Four or more levels with fewer than $q$ cuts

Suppose first $3\le r\le q-2$. Put $t=q+1-r\ge3$. If $x\notin tA$, then (5) gives
$$
 (t-2)\kappa\le 2q-2(r+1)=2(t-2).
$$
Thus $\kappa=2$. Since $r+1\ge4$, (4) forces $h=2,\ r=3,\ A=B+A$. The order-two subgroup is $\{0,q\}$, so $A=\{0,q,a,a+q\}$ with $1\le a<q$. Now $x\equiv-2a\pmod q$. Take $q-2$ copies of $a$. Their sum has the desired residue modulo $q$, and replacing one copy by $a+q$ if necessary corrects the residue modulo $2q$. There is a copy available since $q\ge5$. This uses $q-2=t$ extras, a contradiction. Hence $r+\ell\le q+1$ and $P<H$.

It remains to handle $r=q-1\ge3$. Here $|A|=q$. Since $A$ generates $G$, $2A$ strictly contains $A$, and so $2A$ meets $x-A$. Thus $\ell\le3$. Only $\ell=3$ needs work, giving $q+2$ gap units.

At a fixed $b$, the $r$ distinct cuts have
$$
 \sum_{a\in S}|a-b|\ \ge\ F=\left\lfloor\frac{(q-1)^2}{4}\right\rfloor
 =q-2+\left\lfloor\frac{(q-3)^2}{4}\right\rfloor .
$$
Indeed the sorted distances are termwise at least $0,1,1,2,2,\ldots$. Charge the distance loss in (3) only on the mandatory copies. The expression in (2) is at most
$$
 \frac{q(q+2)}{2}
 -\frac{(q+2)d^2+(q-d)F}{2q}.
$$
The numerator of the subtracted term exceeds or equals $q(q-2)$, since the difference is
$$
        (q+2)d(d-1)+4d+(q-d)(F-q+2)\ \ge\ 0.
$$
Equality requires $q=4,\ d=0$. To have equality also in the distance estimate then requires $S=\{3,4,5\}$, for which $x=4\in A$, contrary to $\ell=3$. Thus the cost is strictly below $q(q+2)/2-(q-2)/2=H+1$. It is integral, so $P\le H$. Together with §2.3 this proves the sharp $T\ge4$ row, including all small $q$.

### 2.6. Three levels and the parity obstruction

There are two cuts. For $q=2$, §2.3 already gives $P<H$ since a cut is missing. For $q\ge3$ the proper subgroup case is also settled, so suppose $A=\{0,a,c\}$ generates $G$. If $x\in(q-1)A$ then at most $q+1$ total units suffice, giving $P\le H-1$.

Otherwise $(q-1)A$ is proper. From $2A$ to $(q-1)A$ there are $q-3$ steps, each growing by at least two by (4). This includes zero steps when $q=3$. Consequently
$$
 |2A|\le 2q-1-2(q-3)=5.
$$
Two of $0,a,c,2a,a+c,2c$ must coincide modulo $2q$. Cancelling equal terms and using $a,c\ne0,\ a\ne c$ leaves just the following possibilities up to interchanging the cuts.

* If $a+c=0$ in $G$, no extras are needed.
* If $c=2a$ in $G$, take $q-2$ copies of $c$ and one of $a$. The sum is $(2q-3)a=-a-c$ in $G$.
* If $2a=2c$, the cuts differ by $q$. Again $x\equiv-2a\pmod q$. Take $q-2\ge1$ copies of $a$, replacing one by $c$ if needed.
* If $2c=0$, then $c=q$. Generation gives $\gcd(a,q)=1$. For odd $a$, the total gaps $g_a=q,\ g_q=1$ work, since $q(a+1)$ is divisible by $2q$. They require only $q-1$ extras.

All these give the short completion except the last case with **even $a$**. Then $q$ is odd. Reducing (1) modulo $q$ forces $q\mid g_a$, and reducing modulo 2 forces $2\mid g_q$. Conversely $g_a=q,\ g_q=2$ satisfy (1). They are componentwise minimal.

For $b\ne q$, (3) gives
$$
 qK_b(a)+2K_b(q)\le (q^2-1)/2+q-1=J.
$$
At $b=q$, $K_q(a)\le(q-1)/2$, giving at most $q(q-1)/2+q=H\le J$ because $J-H=(q-3)/2$. Thus $P\le J$ in this exceptional case.

**Sharpness for both parities.** Take $S=\{q-1,q\}$, giving $(q-1,1,q)$. Congruence (1) forces $q\mid g_{q-1}$. If $q$ is even the componentwise minimum is $(q,1)$, and if $q$ is odd it is $(q,2)$, by the preceding parity computation. Both choices satisfy (1), including $q=2$. At $b=q-1$, (2) gives the lower bound
$$
               \frac{q^2-1}{2}+g_q\frac{q-1}{2}
               =
               \begin{cases}
                  H-1 & q\text{ even},\\
                  J & q\text{ odd}.
               \end{cases}
$$
It matches the upper bounds. For odd $q$ only this triple and its reversal can reach $J$. Indeed the short cases give $P<H$. In the exceptional case, at $b=q$ equality with $J$ requires $q=3$ and $|a-q|=1$. At $b\ne q$ equality requires $|b-q|=1$ and $a=b$, by the unique interior peak in (3).

### 2.7. Conclusion and extremizers

The exact maximum for $T\ge3$ is $H$ for even $q$ and for $q=3$, and $J$ for odd $q\ge5$. In fact, for every $q\ge4$ both are **strictly** below $q^2-4$. The doubled differences are $q^2-q-8$ and $q^2-2q-5$, positive at 4 and strictly increasing thereafter. Comparing the four rows gives
$$
 \boxed{\displaystyle
 n_{\rm univ}(2q)=
 \begin{cases}
 q^2-1 & q\text{ even},\\
 6 & q=3,\\
 q^2-4 & q\ge5\text{ odd}.
 \end{cases}}
$$

For $q\ge4$ the only universal maximizers are $(q-e,q+e)$ and its reversal with $e=1$ for even $q$, $e=2$ for odd $q$. For $q=2$ the full list is $(1,3),(3,1),(1^4)$. For $q=3$ it is $(2,1,3),(3,1,2),(1^6)$. In both small cases §2.3 excludes any other pattern of four or more levels. Thus $q=3$ is exactly the exception to the odd two-level formula. There is no large-$q$ counterexample. $\square$

## 3. Sanity audit of C01–C06

All six checks and their traps passed on rerun. The limits on what each test establishes matter.

**C01/T01, lines 211–305 and 852–864.** The auxiliary degrees 13, 22, 35 and vanishing Hasse derivatives of orders 0 through 2 give the stated bounds 4, 7, 11. The function enumerates the sets of sizes 3, 5, 8 before fitting the polynomials. This limits its force as a counting method. The search skips bases of size at most three times the set size and tries one null vector. It gives no guarantee of minimality. Ordinary derivatives through order two would also work at these primes. The order-$p$ trap correctly distinguishes Hasse derivatives.

**C02/T02, lines 308–353 and 866–878.** The map and the comment at line 318 have a sign error. Under the code's convention $W=ab'-a'b$, $b=4-a$ gives $W=-4a'=12(1-t^2)$. The coefficient array `[12,0,-12]` is correct. The given factors directly establish the four roots hardcoded in the test. Sharp equality survives. The Frobenius triples demonstrate the need for the derivative hypothesis in polynomial ABC. They establish no general conclusion about Vojta's conjectures.

**C03/T03, lines 357–425 and 880–893.** Only $N_1$ is counted directly. The code assumes the elliptic zeta expression $(1-a_pt+pt^2)/((1-t)(1-pt))$ and checks its series through degree 10, with ghost coefficients through degree 6 derived from the same quadratic. Identification with the geometric zeta function uses the elliptic-curve zeta theorem. For any integral series $F$ with constant term 1, reduction modulo $p$ gives $F(t)^p\equiv F(t^p)$, and division by the unit preserves the congruence. The $1+t/5$ failure and four carry values are correct. Nonadditivity of the literal power map does not preclude Frobenius lifts. The identity on $\mathbb Z$ itself lifts Frobenius modulo $p$. No general descent obstruction follows.

**C04/T04, lines 428–515 and 895–904.** Smith operations act invertibly modulo $5^n$. A diagonal factor of valuation $e$ contributes $5^{\min(e,n)}$ kernel elements. The smaller exponent for a nonzero matrix is the minimum entry valuation. The larger is the determinant valuation minus that minimum at full rank, and is $\infty$ at rank one. Both are infinite for the zero matrix. Thus the formula, increments in $[0,2]$, five samples and chosen gaps $-2,0$ check out. The sentinel 999 only stands in for infinity at small depths. [Foundation-0's next experiment](https://github.com/Foundation-0/definition/blob/main/PEELING_AND_FRONTIERS.md) also asks for actual Rees pairings. Freely choosing four matrices and subtracting indices does not test such a compatibility condition or implement a general place module.

**C05/T05, lines 521–587 and 906–916.** The [Bulka transcript, pp. 994–996](https://nicholasbulka.com/pdf/gravity-and-spacetime-curvature.pdf#page=994) contains the recurrence across the page break, the erroneous factorial on p. 995 and the companion recurrence on p. 996. The first failure is $p_2(0)=-2$ versus $-1$. For all $n$, take the branch $W(0)=0$. Differentiating $W'=e^{-W}/(1+W)$ inductively gives $W^{(n)}=e^{-nW}p_n(W)/(1+W)^{2n-1}$ with the stated recurrence. Lagrange inversion gives $[x^n]W=[u^{n-1}]e^{-nu}/n=(-n)^{n-1}/n!$, hence $p_n(0)=W^{(n)}(0)=(-n)^{n-1}$. The finite checks alone stop at $n=8$, with ratios through 5. The companion polynomial rows agree through 6. The [stage calculation on pp. 559–561](https://nicholasbulka.com/pdf/gravity-and-spacetime-curvature.pdf#page=559) checks the rescaling identities under the supplied formulas. It cannot validate a gravity model. The erratum is attributed only to the inspected transcript.

**C06/T06, lines 593–696 and 919–926.** Uniform subsets and within-subset normalization agree with [Meta-Rubrics, Appendix D, equations (5)–(6)](https://arxiv.org/pdf/2612.49083v1#page=24) on these varying gold lists. Constant gold would leave `valid=0`, an unhandled input. The spike example and 256-world variance identities are consistent. The latter assume additive independent centered rubric and judgment effects. Subtracting the within-rubric mean cancels the common effect, while the grand mean retains variance $\sigma_R^2/m+\sigma_J^2/(mn)$. The paper's branching design alone does not establish these model assumptions.

### Filling the C06 quantifier gap

The original loop runs only $D=6,\ldots,10$. Here is a proof of the sign change for the specified linear gold model for $D\ge2$. Let $H_D=\sum_{i=1}^D1/i$ and measure loss from normalized reward 1. A size-$n$ subset incurs loss only if it contains the poisoned item 0, with probability $n/D$. Conditional on this and maximum $M$, the loss is $n/(1+X)$, where $X$ sums the $n-2$ intermediate deficits $1-i/M$. Those deficits form a uniform sample without replacement from $\{1/M,\ldots,(M-1)/M\}$. For $n=2$ the sum is empty. Otherwise each draw has mean $1/2$ and variance $(M-2)/(12M)$, and distinct draws have nonpositive covariance by exchangeability and the fixed sum of the whole population.

For $Y=X-(n-2)/2$ we have $\mathbb E Y=0$, $\mathbb E Y^2\le(n-2)/12$, and
$$
 \frac{n}{1+X}=2-\frac{4Y}{n}+\frac{4Y^2}{n(1+X)}.
$$
Expected conditional loss is at most $2+(n-2)/(3n)$. Summing the harmonic weights yields
$$
 R_{\rm HBoK}\ge H_D-1-\frac{7D-5-2H_D}{3D}.
$$
The right side is positive if $H_D>(10D-5)/(3D+2)$. At $D=11$ the latter fraction is 3 and $H_{11}=83711/27720>3$. Thereafter the increment $1/(D+1)$ dominates $35/((3D+5)(3D+2))$ by cross multiplication. For $D=2,3,4,5$ direct subset sums give $-1/2,-1/2,-101/240,-4099/12600$. The exact rational rerun for $6,\ldots,10$ gives signs $-,-,-,+,+$. Thus $D^*=9$ is valid for this model. At $D=1$ there is no informative subset.

## 4. Independent verifier and three-mode receipt

[`verify_karpov_karabekyan_all_q_certified.py`](verify_karpov_karabekyan_all_q_certified.py) uses only the standard library. It reads no external data and imports no part of the original verifier. Execution and source inspection used CPython 3.14.8.

### What was checked

* **Ballots.** For $3\le m\le8,\ 1\le n\le6$, start at zero and append every ordered distinct bottom/top pair. Sorting each new net score vector only quotients out relabeling. This independently tests 1,512 composition/electorate decisions, including the one-voter exception.
* **Exact minima.** The mass oracle treats even two levels by the general recurrence. For side widths $W$ it computes the support of $\prod_{w\in W}z^w/(1-z^w)$ through $\lfloor m^2/4\rfloor$. Each new width is required once and iterated to a fixed point. It intersects the two sides at every sign split, with and without a zero class. The least common positive mass across splits is the minimum. An exhausted cap fails the run. The cap is also justified by §2 for these even sizes and by [Flowers, Proposition 5.4](https://github.com/lflowers01/karpov-karabekyan-scoring-range/blob/5eec18a3f162d918f9c998d7f7103d2f9a58a221/paper/karpov-karabekyan-scoring-range.tex#L280-L286).
* **Exact pruning.** For every even $m=4,\ldots,32$, decompose a cut set uniquely into positions left of $q$, a central flag and reflected positions right of $q$. For each left subset, one bit per right subset records a common positive mass below $H$. With no central cut, the middle class takes score zero. With a central cut, width $q$ can appear on the left, the right, or both, giving a zero on one side or a direct transition between signs. These are sufficient witnesses. A miss makes no negative claim. All unresolved patterns are evaluated by the full oracle up to reversal, and every $T\le3$ is evaluated directly. The strict pattern costs $H$, so pruning below $H$ cannot lose a universal or $T\ge4$ maximizer. The unpruned loop through $m=16$ checks every minimum and validates every pruning decision. A separate unpruned comparison of $T\ge4$ at $m=18,20$ also found no lost maximizer.
* **Proof checks.** The script computes exact Newton coefficients for polynomial identities and inequalities of degree at most three per variable. Nonnegative coefficients in the product binomial basis suffice on nonnegative integer inputs. It also tests LCM maxima and separation through $q=256$, the kernel identities and cyclic subadditivity through $q=18$, 479 generating sets in groups of orders 3 through 9, and 7,727 gap witnesses. These include all $T\ge3$ cases through $q=6$, all triples through $q=20$, and selected larger patterns at $q=97,128,257$. Additional arithmetic checks reach $10^{50}+1$. The 13 traps include invalid inputs, one-voter ties, sign splits, block order, parity and failed short completions. The finite tests support the proof in §2. Their coverage alone cannot imply an infinite theorem.

### Recorded run

The final source was 19,481 bytes and 515 lines. AST and text scans found zero assertion statements, floating or complex literals, `float` calls, true divisions or absolute home-directory paths. All three processes exited successfully. The captured stdout byte strings were compared directly.

| Interpreter options | Exit | Elapsed seconds | Stdout bytes | Stderr bytes |
|---|---:|---:|---:|---:|
| `-I -B` | 0 | 3.681 | 659 | 0 |
| `-I -O -B` | 0 | 3.506 | 659 | 0 |
| `-I -B -W error` | 0 | 3.591 | 659 | 0 |

| Object | SHA-256 |
|---|---|
| Python source | `ab3ec2774fd693dedad63e780e75749a5e602c2e91a79ddad938cd9427cd197c` |
| Each stdout | `3dc9a35e441c6a4ee2c70d23f3bc002b3dfb503c9b52fafefc5db57b159b42ae` |

The census covers **2,863,311,528 ordered patterns** across the even sizes. “Unresolved” counts patterns remaining after the central split test, before full evaluation. The four $T$ columns are exact maxima. Individual minima for the pruned large patterns are unnecessary and are not claimed.

```text
Arithmetic and polynomial certificates PASS
Generating sets 479 gap witnesses 7727
Direct ballot comparisons 1512 traps 13
m patterns unresolved T1 T2 T3 T4plus universal
4 8 4 2 3 2 3 3
6 32 10 2 5 6 6 6
8 128 18 2 15 9 10 15
10 512 42 2 21 16 15 21
12 2048 70 2 35 20 21 35
14 8192 142 2 45 30 28 45
16 32768 272 2 63 35 36 63
18 131072 534 2 77 48 45 77
20 524288 1046 2 99 54 55 99
22 2097152 2082 2 117 70 66 117
24 8388608 4134 2 143 77 78 143
26 33554432 8236 2 165 96 91 165
28 134217728 16434 2 195 104 105 195
30 536870912 32828 2 221 126 120 221
32 2147483648 65596 2 255 135 136 255
PASS patterns 2863311528 unpruned through 16 batched through 32
```

To reproduce, run the following commands from this directory.

```sh
python3 -I -B verify_karpov_karabekyan_all_q_certified.py
python3 -I -O -B verify_karpov_karabekyan_all_q_certified.py
python3 -I -B -W error verify_karpov_karabekyan_all_q_certified.py
```
