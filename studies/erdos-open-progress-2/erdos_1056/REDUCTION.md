# Reduction to equal factorials and two gcd criteria

Throughout $p$ is prime and all congruences are modulo $p$ unless stated.

## Reading of the question

The intervals $I_1,\dots,I_k$ are nonempty sets of consecutive integers and each is adjacent to the next, $\max I_i+1=\min I_{i+1}$. Without adjacency the question is trivial: for $p\ge5$ the disjoint intervals $[2+jp,\,p-2+jp]$, $0\le j<k$, all have product $\equiv(p-2)!\equiv1$ by Wilson's theorem.

## Lemma 1 (equal factorials)

For $k\ge1$ the following are equivalent.

1. There are $k$ adjacent nonempty intervals, each with product $\equiv1$.
2. There are $0\le a_0<a_1<\dots<a_k\le p-1$ with $a_0!\equiv a_1!\equiv\dots\equiv a_k!$. These residues are automatically nonzero.
3. $M_0(p)\ge k+1$, where $M_0(p)=\max_c\#\{0\le n\le p-1:n!\equiv c\}$.

*Proof.* No block product is $0$, so the union $U$ of the blocks is a run of consecutive integers without a multiple of $p$. It lies in $(mp,(m+1)p)$ for one integer $m$ (zero counts as a multiple of $p$), and translating by $-mp$ changes no residue, so $U\subseteq[1,p-1]$ and $I_i=(a_{i-1},a_i]$. Then $a_i!=a_{i-1}!\prod_{n\in I_i}n\equiv a_{i-1}!$, and each $a_i!$ is a unit because $a_i<p$. Conversely, given the $a_i$, cancel the unit $a_{i-1}!$ from $a_i!\equiv a_{i-1}!$. $\square$

Hence the answer is yes exactly when $\sup_pM_0(p)=\infty$. This is the Noll–Simmons formulation. Both directions of the block/factorial transfer are in [lean/ThreeBlocks.lean](lean/ThreeBlocks.lean) (`block_prod_one_of_factorial_eq`, `factorial_eq_of_block_prod_one`).

Two counting conventions occur below. The positive-index maximum
$$
M(p)=\max_{r\ne0}\#\{1\le n<p:n!\equiv r\}
$$
differs from $M_0(p)$ by at most one, since $0!=1!$. OEIS [A060427](https://oeis.org/A060427) has $a(2)=11$ and so appears not to count the singleton block $\{1\}$. Inside one window only $\{mp+1\}$ can be a singleton with product 1, so conventions shift $k$ by at most one, which is irrelevant to unboundedness.

## Wilson reflection

**Lemma 2.** For odd $p$ and $0\le n\le p-1$, $n!\,(p-1-n)!\equiv(-1)^{n+1}$.

*Proof.* $-1\equiv(p-1)!=n!\prod_{j=1}^{p-1-n}(p-j)\equiv n!(-1)^{p-1-n}(p-1-n)!$, and $(-1)^{p-1-n}=(-1)^n$. $\square$

Thus $0!\equiv1!\equiv(p-2)!\equiv1$ for every $p\ge5$ (`factorial_pred_pred` in Lean), so $k=2$ holds at every such prime. Reflection also maps a fibre to itself on odd indices: if $n$ is odd and $n!\equiv r$ then $(p-1-n)!\equiv r^{-1}$.

## Four equal factorials at infinitely many primes

**Proposition 3.** Let $q\ge3$ be odd and let $p$ be a prime divisor of $q!-1$ with $p\notin\{q+2,2q+1\}$. Then $0,1,q,p-1-q,p-2$ are distinct indices in $[0,p-1]$ whose factorials are all $\equiv1$. Hence $M_0(p)\ge5$.

*Proof.* $p>q$ because $p\nmid q!$, and $p\ne q+1$ because $q+1$ is even. Lemma 2 at the odd index $q$ gives $(p-1-q)!\equiv1$. Now $p-1-q=1$ iff $p=q+2$, $p-1-q=q$ iff $p=2q+1$, $p-2=q$ iff $p=q+2$, $p-1-q\ne p-2$ since $q\ne1$, and $p-2>1$. $\square$

For $q\equiv1\pmod6$, $q\ge7$, both $q+2$ and $2q+1$ are multiples of 3 exceeding 3, so every prime factor of $q!-1$ qualifies. These factors exceed $q$, giving infinitely many primes. This is the tetrad construction of Hernández Santiago and the forum user octavioalberto ([note and Lean formalisation](https://github.com/octavioalberto/tetrads)), related to Hardy and Subbarao's work on a modified Pillai problem. The criterion $p\notin\{q+2,2q+1\}$ is the exact distinctness condition. Makowski's $p=17$ example is the instance $(q,p)=(5,17)$. With positive indices only, the family gives four hits $1,q,p-1-q,p-2$ and three blocks.

## Removing the size condition from a gcd problem

**Lemma 4.** For given $k$, $M(p)\ge k+1$ at some prime if and only if there are positive integers $a_1<\dots<a_{k+1}$ with every gap at least two and
$$
\gcd_{1\le i\le k}\Big(\prod_{a_i<j\le a_{i+1}}j-1\Big)>1 .
$$

*Proof.* Necessity: a singleton factor in $[2,p-1]$ is not $\equiv1$, so gaps between equal positive-index factorials below $p$ are at least two, except for the pair $0,1$ which is excluded here. For sufficiency take a prime $p$ dividing the gcd. The contiguous union of the blocks contains no multiple of $p$, so subtracting $p\lfloor a_1/p\rfloor$ from every cut puts the last cut below $p$. If the first cut becomes $0$, replace it by $1$; this removes a factor $1$ and leaves the first block nonempty. $\square$

The prime is then automatically large enough for the translated tuple. For the original tuple the condition $a_{k+1}<p$ still has to be checked separately.

## An exact reformulation with odd products

Write $B_d=(2d-1)!!=\prod_{i=1}^d(2i-1)$ for $d\ge1$.

**Proposition 5.** The answer is yes if and only if there are finite sets $E\subset\mathbb Z_{>0}$ of arbitrarily large size such that, with $D=\max E$, some integer $0\le t<B_D$ satisfies
$$
\gcd_{d\in E}\big|B_d-2^d\big(1+t\,(2D)!\big)\big|>1. \tag{$*$}
$$

*Proof.* Sufficiency. Put $c=1+t(2D)!$ and let $p$ be a common prime divisor. Any odd prime at most $2D$ divides $B_D$ and is prime to $2c$, and $p\ne2$ since $B_d$ is odd and the other term is even; so $p>2D$. Put $m=(p-1)/2$. Since $2m\equiv-1$,
$$
\prod_{j=m+1}^{m+d}j\equiv2^{-d}\prod_{i=1}^{d}(2i-1)=2^{-d}B_d\equiv c ,
$$
so $(m+d)!\equiv c\,m!$ for every $d\in E$, at distinct indices $m+d\le m+D<p$.

Necessity. Take an odd prime with many hits of one residue. Discard the midpoint and split the remaining hits into those above $m$, those below with even index and those below with odd index. The largest part has at least $(M(p)-1)/3$ hits. Reflection (Lemma 2) maps a lower part of fixed parity into a single fibre above $m$. Write these indices as $m+d$, $d\in E$, so $2D<p$ and all $B_d2^{-d}$ have one common residue $\equiv c$. Represent $c$ as $1+t(2D)!$ with $0\le t<p$. For $e<D$ in $E$, $p\mid B_D/B_e-2^{D-e}$ and $0<B_D/B_e-2^{D-e}<B_D$, because the uncancelled odd factors are at least $3$. Thus $p<B_D$ and $t<B_D$. $\square$

The parameter $t$ depends on the whole set $E$, and nothing proved here lets it be fixed. The special case $t=0$ with even distances is the symmetric construction in [CENTRAL.md](CENTRAL.md).
