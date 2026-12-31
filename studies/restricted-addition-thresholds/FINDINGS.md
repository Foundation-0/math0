# A family with two exact orders

For a set $A$ of positive integers, let $hA$ consist of sums of exactly $h$ members with repetition allowed. Write $k\times A$ for sums of exactly $k$ distinct members. A set is cofinite if it contains every sufficiently large integer. It has bounded gaps if some fixed length suffices for every sufficiently late interval to meet the set.

## Theorem

Set $b_0=26$, $K_0=35$ and define

$$
b_{m+1}=b_m(b_m+1)/2,\qquad K_{m+1}=K_m+b_{m+1}.
$$

For each $m\ge0$ there is a positive integer set $A_m$ with the following properties. They hold for every positive integer set $A$ that differs from $A_m$ in only finitely many places.

1. The least $h$ for which $hA$ is cofinite equals $5+m$.
2. For every $k$, the set $k\times A$ is cofinite if and only if it has bounded gaps, and both conditions are equivalent to $k\ge K_m$.
3. The union of all ordinary sums of smaller orders misses arbitrarily late intervals of arbitrary length. The same holds for the union of all distinct sums of fewer than $K_m$ terms.

Thus the two minima also hold if one allows fewer summands. For the Hegyvári–Hennecart–Plagne maximum $k(h)$ over all bases of order $h$, this proves

$$
k(5+m)\ge K_m\ge 2\cdot13^{2^m}>2^{2^m+m}+1.
$$

The final expression is the earlier explicit lower bound. The inequality follows by squaring $b_m/2$ at each step and using $m<2^m$. The [formal proof](lean/Threshold.lean) establishes the witness statements directly, without an upper bound on $k(h)$.

## From a finite set to an infinite basis

Let $D$ have $n$ different positive denominations, including 1, of total weight $S$. Fix $b\ge2$ and put $L=S+b$, $T=b+n$. Require that every integer in $[0,L)$ can be paid with at most $t$ coins from $D$, allowing repetition, and that $L-1$ needs all $t$. Order the denominations so each $d$ is strictly below $b$ plus the sum of those preceding it. Lean stores the reverse order.

The initial choice is $D=\{1,2,3,4,5,7,14,38,46\}$, $S=120$, $L=146$ and $t=4$. Each row of the [interval certificate](evidence/tiles.txt) fixes a list of $j$ large coins totalling $v$. The small coins fill $[v,v+5(4-j)]$. These rows cover 0 through 145, and three coins give at most 138.

Start at $x_0=2+b+n+t+bn+2b^2+n^2+T(T-1)/2$. Include all positive integers below $x_0$. At each successive start $x$ set $X=(T+t+2)x$, include

$$
[x,x+X)\cap\mathbb Z\quad\text{and}\quad \{x+dX:d\in D\},
$$

and take the next start to be $LX$. The starts grow without bound. All preceding blocks end below $x$, since $d\le S\le L-2$ and $x<X$. After any finite change, all sufficiently late blocks remain intact.

### Ordinary sums

Fix one retained element $u$. The intervals $[x+tu,LX+tu)$ abut. Below $(t+1)x$, subtract $tu$ and use one term of the dense interval. Above or at that boundary, write the target as $(t+1)x+qX+s$ with $0\le s<X$. For late blocks $u<x$, so $q<L$. Pay $q$ with at most $t$ coins, use the corresponding $x+dX$, pad with copies of $x$ and add $x+s$.

Conversely, consider a sum in $((L-1)X+tx,LX)$ with at most $t$ terms. Let $z$ be the sum of the coefficients of its current exceptional terms and let $j$ count the remaining terms. Each remaining term is at most $x+X$. The endpoints imply $z\le L-1<z+j$. Adding at most $j-1$ ones to the selected coefficients pays $L-1$ in fewer than $t$ coins. This contradiction leaves gaps of growing length.

### Distinct sums

Each exceptional term can occur at most once. Relative to the ceiling $x+X$, a term $x+dX$ adds only $(d-1)X$. Therefore a sum below $LX$ with $j<T$ distinct terms is at most

$$
j(x+X)+(S-n)X\le (T-1)x+(L-1)X.
$$

The distance to $LX$ grows with $x$. A single missed interval works for every smaller number of terms.

For the converse, work with offsets from $x$. Choose $b$ distinct offsets in $[n,X)$. These realise every integer $y$ with $bn+b^2\le y<bX-b^2$. Divide $y-b(b-1)/2$ by $b$ to obtain quotient $q$ and remainder $r$. Use $q,q+1,\ldots,q+b$ with $q+b-r$ omitted. The margins ensure that all chosen offsets lie in the desired interval.

Process the denominations in the specified order. After $j$ choices of total denomination weight $s$, the offsets cover the integer interval

$$
[bn+b^2+j(j-1)/2,\ (b+s)X-b^2).
$$

For the next denomination $d$, append either offset $j$ or $dX$. Both are unused. The two translated intervals overlap because $d<b+s$ and $X>bn+2b^2+n^2$. This gives the displayed interval with $j+1$ and $s+d$. At the end, add $Tx$ to convert the offsets into a sum of $T$ distinct terms.

Fix $T-1$ distinct retained elements with sum $P$. In every late interval $[x+P,LX+P)$, the initial portion below $x+X+P$ is filled by those elements and one dense term. The interval from the preceding paragraph overlaps that portion and extends past the upper endpoint for large $x$, since $X=(T+t+2)x$ and $Tx>P+b^2$.

For any fixed extra number of terms, reserve that many distinct members and delete them temporarily. The same argument applies after the deletion. Adding back their fixed sum gives cofiniteness at the larger order.

## Increasing the order

Choose a radix $r\ge2$. Multiply each old denomination by $r$ and add $1,\ldots,r-1$. The width becomes $rL$, the coin budget becomes $t+1$, and the new surplus is

$$
a=rb-r(r-1)/2.
$$

For $a\ge2$, the small digits satisfy the required ordering. Their sum plus $a$ is $rb$, so the old strict inequalities scale by $r$. Quotient and remainder give coverage. A payment of $rL-1$ with at most $t$ coins would have old coefficient sum $z\le L-1$ and $j$ small digits with $z+j>L-1$. The same argument using ones contradicts the cost of $L-1$.

Write $Q(b)=b(b+1)/2$. Completing the square over integers gives $2(Q(b)-a)=(r-b)(r-b-1)\ge0$. Applying the inequality at $b+1$ also gives $a+r\le Q(b+1)$. Hence the new threshold $T+a+r-1-b$ is at most $T+Q(b)$. The choice $r=b+1$ attains both bounds, and both bounds increase with $b$.

Induction therefore proves optimality for every number of these digit extensions from the chosen seed. The lemmas `path_bound` and `attained` establish this comparison. Other seed classes and other ways of forming bases could yield larger thresholds.
