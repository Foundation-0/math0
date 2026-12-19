# How much can one prime force?

Consider a proposed support $S\subseteq[a,b]$ with $a,b\in S$, $a>1$,
$\sum_{m\in S}1/m=1$ and gaps at most two. Omitting a term forces its
neighbours inside the interval. In particular two consecutive forbidden
terms rule out the interval.

## The highest selected valuation

Fix a prime $p$. A rational is $p$-integral if its reduced denominator is
coprime to $p$. If $h=\max_{m\in S}v_p(m)>0$, multiply the sum by $p^h$
and reduce modulo $p$. All terms disappear except those with $m=p^h j$
and $p\nmid j$. Thus

$$
\sum_{p^h j\in S} j^{-1}=0\pmod p .
\tag{1}
$$

There must be at least two top terms. For instance if $q=p^e$ with
$e\ge1$ and $K=\lfloor b/q\rfloor$, any selected multiple of $q$
would give $h\ge e$ and a nonempty zero sum among the inverses of
$1\le j\le K$ coprime to $p$. This is a general exclusion rule for
**every** $K$, including $p\le K$. Using the highest *selected*
valuation is essential when the available cofactors include $p$.

Let $F=L_K$. One conservative test excludes $p$ from the prime factors
of every nonempty sum of $F/j$. For a putative zero sum its denominators
are units, so multiplying by $F$ still gives a multiple of $p$. One can
instead use prime factors of the reduced numerators. At $K=2$ the
cleared list is $\{2,3\}$, whereas cancellation leaves just $\{3\}$.
Indeed $p=2$ has only cofactor one in its top layer. At $p=3$ the
two terms can cancel, as $1/3+1/6=1/2$ illustrates. At $K=5$ the
largest factor in the cleared list is $137$, also the sum of **all**
the cleared summands $60,30,20,15,12$.

### A sharp test for membership of one term

Temporarily leave the endpoints free, still requiring no two consecutive
omissions anywhere in $[a,b]$. A particular $m$ with $v_p(m)=e>0$
can belong to some such support with $p$-integral sum **if and only if**
there is a subset of the exact valuation-$e$ terms containing $m$ that
satisfies (1) at $h=e$.

If the highest selected valuation exceeds $e$, two terms of that higher
valuation are at least $p^{e+1}$ apart. Strictly between them there are
at least $p-1$ terms of valuation $e$ representing a full set of nonzero
cofactor classes. For odd $p$, take the opposite class to that of $m$.
For $p=2$ the higher terms have odd cofactors and are at least $2^{e+2}$
apart, supplying at least two odd cofactor choices at level $e$. If the
highest selected valuation is $e$ itself, necessity follows directly.

Conversely choose the indicated subset, no higher terms and all
$p$-units. Two selected terms of valuation $e$ leave at least $p-1$
terms of each exact valuation $j=1,\ldots,e-1$ strictly between them.
At each successive digit, descending in $j$, the nonzero contributions
from $p-1$ free terms have subset sums covering the field. In fact
adjoining a nonzero summand replaces a nonempty set $A$ by
$A\cup(A+c)$, which grows until full since translation by $c$ has one
orbit. This cancels all negative powers of $p$. Including all units
ensures that any omissions are isolated.

## Arbitrary prescribed terms and omissions

The same argument yields a decision procedure when the endpoints and
any number of interior choices are fixed. The following is exact for
one prime. The code implements it in `gaps.layer`.

1. Put $H=\max(\{0\}\cup\{j\ge1:p^j\le b-a\})$. Omit multiples
   of $p^{H+1}$, since at most one occurs and it would be alone at
   the top. Force neighbours of all omissions. Reject any conflict.
2. Include all undecided $p$-units. This preserves $p$-integrality and
   cannot violate any gap. Now every remaining free term is a multiple
   of $p$ and can be decided independently as far as gaps are concerned.
3. Let $\ell$ be the largest initial run of levels $1,\ldots,\ell\le H$
   each having at least $p-1$ free terms of that exact valuation. Choose
   among the higher levels subject to the assignments. Require their sum
   after multiplication by $p^H$ to vanish modulo $p^{H-\ell}$. For
   $m=p^j t$ its contribution is $p^{H-j}t^{-1}$ in this ring.
   The empty run and modulus one are allowed.

The last test is necessary because the lower terms vanish at this
modulus. It suffices because the available free terms cancel each
remaining digit as above, after including the fixed terms at that digit.
The code computes the higher residues by subset addition, omitting the
skip option for each required term.

For a bound independent of the length of the interval, let $f$ count
assigned multiples of $p$ after step 1. If $j=\ell+1<H$, a block of
$p^H$ consecutive integers contains exactly
$(p-1)p^{H-j-1}$ terms of valuation $j$. There are at most $f+p-2$
such terms in the interval by the stopping rule. Thus the modulus
is at most $p^2(f+p-2)/(p-1)$. For $j=H$ it is just $p$.

To propagate across primes, reject a choice if any one prime rejects it
and force the other choice. Also compare one with the masses of all
required and all still available terms, testing both decisions for each
free term. These are sound implications. Different primes could still
require different completions. For a fixed interval an exact residual
problem is to find **one common assignment** satisfying these
integrality conditions for every $p\le b$ and with mass strictly between
zero and two. Its reduced denominator has no prime factor, so that mass
must be one. The propagation routine only reports necessary choices
or a contradiction.

## A finite chain with no prime-pair assumption

First, $a\le\lfloor(b+1)/2\rfloor$, since otherwise
$(b-a+1)/a<1$. For $2\le b\le5$ direct propagation rejects every
interval, including singletons. For $6\le b\le20000$ mark multiples
forbidden at depths one and two using the conservative test. A prime
power $q$ itself is forbidden through $2q-1$. For base prime above
three both $q$ and $2q$ are forbidden through $3q-1$ when present.
For a pair $m,m+1$ use the earlier expiry and cap it at $2m$ to
keep the pair in the common suffix. Starting at $b=m+1$ this covers
every integer through that endpoint. The running maximum detects the
union exactly. Depth one alone leaves 11,369 cutoffs uncovered, depth
two leaves none.

Next each triple $(p,q,3p-1)$ in the first list has both entries prime,
$p>3$ and $|2p-q|=1$. It covers $[\max(2p,q),3p-1]$ by the same two
rules. The list ends at $145235941862$.

The second list uses the prime-power construction of
[Wankang Chen, Section 10](https://github.com/Usernames686/erdos-287-asymptotic-preprint/tree/46a0a033aaa06c6cfdde90d54b02e5c3a2d116e2/effective_main).
Each row $(q,e)$ supplies $h=q^e$ with $q>137$ prime and $P=2h+1$
prime. It covers

$$
P\le b\le \left\lfloor 27h/5\right\rfloor .
$$

Indeed if $a>2h$, even the full sum is bounded above by
$\int_{2h}^b dt/t\le\log(27/10)<1$ since
$\exp(1)>1+1+1/2+1/6+1/24>27/10$. Hence the consecutive terms
$2h,P$ are in the interval. The former is forbidden at depth at most
five by $q>137$, the latter at depth at most two by $P>3$.
This deliberately uses a rational endpoint so that each comparison
is a single integer inequality.

The verifier proves primality of each base by trial division. For $P$
it checks, with $w=2^{(P-1)/q}\bmod P$,

$$
w^q\equiv1\pmod P,\quad \gcd(w-1,P)=1,\quad h^2>P.
$$

For every prime factor $r$ of $P$, the order of $2$ modulo $r$ divides
$2q^e$ and does not divide $2q^{e-1}$. Hence $q^e\mid r-1$ and
$r>\sqrt P$, proving primality. The independent calculation starts with
$2^{q^{e-1}}$ and tests the two possible signs after raising to $q$.

There are 39 triples and 2,727 power pairs. The last pair gives the endpoint
$\lfloor27\cdot425535101^{127}/5\rfloor>4\cdot10^{1096}$.
Every link begins at or before the next uncovered integer. This proves
the entire stated finite exclusion directly, without assuming a prior
initial segment or any hypothesis on the frequency of prime pairs.
The argument gives no uniform supply of further links.

As a corollary the number $k$ of terms of a counterexample must exceed
$(1-\exp(-2))(b+1)/2$. This is immediate if $b\le2k-1$. Otherwise
the last $k$ denominators in reverse order dominate $b-2j$ for
$0\le j<k$. Strict convexity of $1/t$ on each interval of radius
one centred at $b-2j$ gives
$1\le\sum_{j=0}^{k-1}1/(b-2j)<\tfrac12\log((b+1)/(b-2k+1))$,
which rearranges to the claim.
