# Arithmetic in the full ordinary Laver inverse limit

**29 December 2026. Exact CPU computation and mathematical reconstruction.**

The prose proposes that the full coherent limit interprets standard second-order arithmetic without parameters. Lean formalizes only the subset of results identified below, not multiplication. The unchecked prose reconstruction uses the finite recursion, a two-colour partition of bit positions and the availability of all coherent threads. It needs no growth assumption on the period of the generator. It gives **partial graphs** at finite width. For example, in $A_{12}$ the numeral domain is $0,\ldots,11$. The graph contains $3\cdot3=9$ and has no value for $3\cdot4$.

* The archived C-engine run reports **78,536,544,840** left-distributivity triples, including all $4096^3$ at width 12. It checked all 22,369,620 ordered pairs of masks through that width. The independent decoder verified every number tuple and every membership bit through width 16. The Python LD checker covers only widths 1–10.
* The period of ordinary row 1 is $1,2,4,4,8,8,8,8$ through width 8 and **16 from width 9 through 32**. This is a finite result. [Data and run receipts](#computation-and-certificates) specify the coverage of each check.
* There is a quantifier-free test for numbers and order. The proposed **minimum numbers of variable names** for number, order, addition, multiplication and membership, uniformly, are respectively **1, 2, 4, 4, 3**. The [complexity results](#how-much-first-order-logic-is-needed) include exact fixed-width ranks. **The uniform minimum ranks of addition and multiplication remain unresolved here.** The proposed intervals over all widths together are $[2,3]$ and $[2,5]$.
* The [Lean certificate](LaverInverseLimitCert.lean) is **compiled_verified**. It compiles under Lean 4.37.1 with `lake build` exit 0 (0 warnings) and `leanchecker --fresh` exit 0 (0 warnings). Independent review checked 119 theorem axiom dependencies and reported only standard axioms; a full 159-theorem audit transcript is not shipped.

### Provenance and scope

The input attributes Theorem 1.1 to the working draft *Full Second-Order Arithmetic in the Ordinary Laver Inverse Limit*, 26 December 2026. The formulas and arguments here reconstruct the claim from its quoted statement. Two earlier local developments mattered:

* An earlier aligned-block development gives the complement conventions and the first formal treatment of the finite tables. The Lean file here adapts those arguments and adds finite statements, bounded certificates and the braid identities.
* An earlier interval-mask reconstruction gives another route via a least-solution product. The product below includes a strict-inequality variant that handles squares. The executable decoders use negated digits and the direct partition.

## The bare operation and its rows

Represent $N=2^m$ by ordinary residue 0. The **ordinary generator** is residue 1. For proofs write $p=-a\bmod N$, $q=-b\bmod N$ and
$$
p\star q=-(a*b)\bmod N .
$$
The map $a\mapsto p$ is an isomorphism of presentations. Every formula below written with $\star$ runs with the original $*$ on ordinary elements. There are no sign operations in the formulas. In the negated presentation the left identity is 0, the generator is $F=-1$, and $p\star F=p-1$. The set coded by $a$ consists of the 1-digits of $-a$. A **row mask** is instead $z=p-1=-1-a\bmod N$, the complement of the ordinary residue.

### Construction, compatibility and periods

Use $D_z(b)=p\star(-b)$, so the input index $b$ is ordinary and the output negated. Set $D_z(0)=0$, $D_z(1)=z$. After a nonzero entry $v$ the next entry is $D_{v-1}(-z)$. After 0 restart at $z$. This is just the successor recursion. Induct on $z$ from the zero row. The next value is at most $v-1$, so the segment from $z$ to zero is strictly decreasing. Its length $P(z)$ is the least period and equality of entries is precisely congruence modulo $P(z)$.

The dyadic assertions verify simultaneously. The base row has period 1. Suppose the rows below $h=2^l$ have periods dividing $h$ and the row $h-1$ is $-b\bmod h$. For $z=h+r$, $0\le r<h$, reduction of $D_z$ modulo $h$ is $D_r$. Induct in increasing $z$ and then along the row. If the preceding value is nonzero modulo $h$, use the reduced row indexed by its residue minus one. A positive multiple of $h$ selects the identity row modulo $h$, yielding the restart value $r$, as does 0. Inputs $-z$ and $-r$ agree modulo $h$. Thus the new period is a multiple of $d=P(r)$. Each projected value has just two possible lifts and entries within one period are distinct. Consequently $P(z)\in\{d,2d\}$. In particular it divides $2h$. For $z=2h-1$, input $-z$ is 1 modulo $2h$, so the row walks down by one each step. This closes the induction, including the identity row. These arguments give reduction homomorphisms, strict order on a cycle and the stability of each finite negated row.

In ordinary coordinates $a*b>a$ for $a\ne0$ when the output 0 is read as $N$. To verify LD, process $a,b$ in descending order with 0 first, then increase $c$ starting at 1. Identity cases are immediate and $c=1$ is the recurrence. In the successor step expand $b*(c+1)=(b*c)*(b+1)$. Distribute $a$ using the already treated middle argument $b*c$, apply the inductive assertion at $c$ and the recurrence at $b$. This gives
$$
 ((a*b)*(a*c))*((a*b)*(a+1))=(a*b)*((a*c)*(a+1)).
$$
The last step uses the already treated first argument $a*b$. This proves LD. Conversely the successor axiom and LD force the identity row by induction on the right argument, then force the descending construction. This is the ordinary construction of [Dougherty and Jech, §3](https://arxiv.org/pdf/math/9209202).

Put $T_z(q)=D_z(-q)$. On $0\le q<P(z)$ its values increase strictly from 0 to $z$. Every value is a submask of $z$. Indeed if bit $j$ of $z$ is missing, reduction modulo $2^{j+1}$ bounds the reduced value by $z\bmod 2^{j+1}<2^j$. Consequently $o(z)=\log_2P(z)\le |z|$, where $|z|$ is the population count. Adding one higher 1-bit can increase $o$ by at most one. The unique ordinary row with period 1 is $a=N-1$, since $D_z(1)=z$. This elementary fact is distinct from maximality.

### Composition and cuts

Use the following parameter-free graph.
$$
\operatorname{Comp}(x,y,c)\ \equiv\ \forall t\quad c*t=x*(y*t).
$$
In ordinary residues $c=x*(y+1)-1$. Indeed equality at 1 forces this candidate. Both sides are endomorphisms by LD and agree on the generator, so they agree everywhere. The candidates commute with projection, proving existence in the inverse limit. Faithfulness follows by testing at the generator. Thus composition is associative with identity 0, and $(x*y)\circ x=x\circ y$. In the negated presentation $p\circ q=p\star(q-1)+1$. In row masks the composition is $(z,w)\mapsto T_z(w)$, whence
$$
T_{T_z(w)}(u)=T_z(T_w(u)).
$$

Write $e_i=2^i$ in negated coordinates, or $-2^i$ in ordinary coordinates. The finite endpoint $e_m=0$ acts as the top cut. For $i<m$, $e_i\star s=s\bmod 2^i$ by reduction and the output bound. This also holds at $i=m$. In the limit each $e_i$ is a genuine thread, zero at the widths $\le i$, and truncation still holds. The identity gives a separate infinite top.

**Quantifier-free cut lemma.** Write $Z(t)$ for $t*t=t$, $C(t)$ for $Z(t*t)$ and $N(t)$ for $C(t)\land\neg Z(t)$. Only 0 satisfies $Z$ by strict descent. In a finite table, for $p\ne0$ the equations $p\star p=0$ and $L_p^2=L_p$ are equivalent to $P(p-1)\mid p$. For the second, evaluate at $F$ and use injectivity modulo the period, then equality on the generator. The element $p=0$ gives the identity and satisfies both equations. We apply the divisibility test only to finite projections.

For an elementary exclusion of extra cuts, reduce a mask with at least two ones to its lowest two, $p=2^j+2^i$ with $i<j$. Starting with $z=2^j+2^i-1$, the first $2^i$ outputs at positive ordinary indices are $z,z-1,\ldots,2^j$. At each necessary step $v-1$ has at most $i$ ones, so $P(v-1)\mid2^i$ and $-z\equiv1\bmod 2^i$. The projection modulo $2^j$ has period $2^i$, yet the value at $2^i$ is nonzero. The lifted period is $2^{i+1}$, which does not divide $p$. This contradicts the square test. Conversely every cut passes by truncation. This proof applies to any infinite mask with two ones by the same reduction.

On cuts define $x\le y$ by $Z(x*y)$, and $x<y$ by adjoining $x\ne y$. Use $C$ guards for cuts and $N$ guards for number order. This is the usual index order since truncating $2^j$ to $i$ places gives zero precisely for $i\le j$. Let $\operatorname{Succ}(x,y)$ mean that $x<y$ are cuts with no cut strictly between them. The least number is arithmetic zero. Arithmetic one is its successor, guarded as a number. It does not exist in $A_1$. Equality on both sorts is actual equality.

### Set sort, membership and rigidity

Every element is a set code. With $x$ a number define
$$
M(x,s)\ \equiv\ N(x)\land
 \forall t\,((C(t)\land x<t)\ \longrightarrow\ t*s\ne x*s).
$$
At the very next cut this tests one digit. If that digit differs, every higher truncation differs. Including the identity is essential for the final finite digit. The implementation also uses the equivalent next-cut comparison. For example $A_1$ has one number but two sets. Dropping the endpoint makes these sets indistinguishable by the next-number test.

Coherent residues are exactly the compatible low-bit prefixes of a unique 2-adic integer. Every subset $S$ of $\mathbb N$ occurs by taking ordinary coordinates $-\sum_{i<m,\ i\in S}2^i\bmod 2^m$. This is full powerset semantics, including noncomputable sets. The generator $F$ is now definable by every number being a member. In a finite table the cuts form a definable finite chain. Automorphisms fix each one and then every mask by membership. In the limit each standard number has a parameter-free definition by finitely many successors, so even an **elementary self-embedding** fixes all elements by the same digit argument. This asserts nothing about arbitrary endomorphisms. For example, the endomorphism $L_{e_0}$ is constant.

## The finite maximal-mask partition

A width-$k$ mask $w$ is **maximal** or **full** when the image of $T_w$ contains all its submasks. Equivalently $P(w)=2^{|w|}$. In that case its increasing cycle simply deposits the successive input digits in the 1-positions of $w$, low to high. The complete word classification is [Biane, Theorem 9.2 and Corollary 9.3](https://arxiv.org/pdf/1810.00548). Besides the empty word, discard leading zeros and use
$$
 1\,0^{b_0}\,1^{2^{a_1}}0^{b_1 2^{a_1}}\cdots
 1^{2^{a_r}}0^{b_r 2^{a_r}},\qquad
 0\le a_1<\cdots<a_r,\quad b_l\ge0.
$$
Here $1^d$ denotes a run of $d$ digits. The primary C and Python verifiers test this criterion in different directions. Only sufficiency for particular aligned blocks is needed below.

**Partition theorem.** Given $i,j,k\ge0$, there are $w,v<2^k$ with
$$
  w+v=2^k-1,\quad w,v\text{ full},\quad P(w)=2^i,\quad P(v)=2^j
$$
if and only if $i+j=k$. The sum condition is equivalent to bitwise complement at this width by subtraction from the all-ones word. It involves no carries.

Necessity follows by counting. For existence use the empty and complete masks when one part is zero. Otherwise start at the most significant end with the two positions coloured red then blue. For $a=0,1,\ldots$ append a red block of length $2^a$ if digit $a$ of $i-1$ is set, followed by a blue block of that length if digit $a$ of $j-1$ is set. The counts are exactly $i,j$. All positions below any appended block have total length divisible by its length. At most $1+(2^a-1)=2^a$ earlier positions have its colour. Thus each colour satisfies the block condition proved below. Equivalently each word has the displayed Biane form. For instance at $(i,j)=(3,4)$ the words are $1001100$ and $0110011$ with periods 8 and 16. The tempting strategy of just cutting at $i$ fails already with the high run $1110$ in width 4. Its period is 4 although its weight is 3.

### Algebraic proof of the sufficient block condition

The following details are independent of assuming the classification. They also explain the dependencies in the Lean certificate. Use $u\preceq w$ for submask and $o(w)$ for the period exponent. The recurrence in increasing input notation reads
$$
 T_z(t-1)=
 \begin{cases}z&T_z(t)=0,\\
 T_{T_z(t)-1}(z)&T_z(t)>0.
 \end{cases}
$$
Arguments may always be reduced modulo a sufficiently large power of two. In particular $T_z(-1)=z$.

**Shift.** Put $B=2^c$. Suppose $o(BY+\rho)\le c$ whenever $Y\preceq X$ and $0\le\rho<B-1$. Then
$$
 T_{BX+B-1}(Bi+s)=T_{BX}(i)+s,\qquad 0\le s<B.
$$
To see this descend from a sufficiently large all-ones argument. Inside a block starting at $BY+B-1$, the next value is one less, since the row of the decremented entry sees $BX+B-1$ as $-1$. At a boundary with value $BY=0$, both recursions restart. Otherwise put $G=BY-1$, $U=BX+B-1$. The next value $T_G(U)$ has form $BH+B-1$ by reduction, with $H\preceq X$ by the submask bound on the row of $U$. The first block already gives $T_U(-B)=BX$ and $T_{BH+B-1}(-B)=BH$. Associativity gives $BH=T_G(BX)$, just the required boundary. This proves the formula for all blocks.

**Absorption.** For $n$ a power of two dividing $c$, $|X|\le n$ and $\rho<2^c-1$,
$$
 o(2^c X+\rho)\le c. \tag{1}
$$
Prove this by strong induction on $c$, then on the displayed mask $y$. The case $c=0$ is vacuous. Let $r=o(\rho)<c$. If $n\mid r$, the higher bits add at most $n$ to $r$, which suffices. Otherwise put $l=2^{v_2(r)}<n$. Then $r+l\le c$ and $2l\mid r-l$. A multiplier is
$$
 W=2^r(2^{l+1}-1)+2^{r-l}-1,\qquad
 T_W(2^r)=2^{r+l},\qquad 2^r\nmid W+1 .
$$
For the middle identity let $H=2^r(2^{l+1}-1)$. Descend from $t=2^{l+1}-1$ to show $T_H(t)=2^r t$. At the top use the weight bound. In the step to $t$ use the shift at $r$ on $2^r t+2^r-1$ evaluated at $H$. The shift applies by induction since $|t|\le l$ below the top. The result is $T_{2^r t}(2^{l+1}-1)=2^r t$. A second shift at $r-l$ now gives $T_W(2^r)=T_H(2^l)$. Its high part has weight $l+1\le2l$, as required. The nondivisibility follows directly.

More generally, if $r=o(y\bmod 2^h)>0$ and $l=2^{v_2(r)}$, this multiplier makes $T_y(W+1)$ nonzero modulo $2^h$. Thus $a=T_y(W+1)-1$ is smaller than $y$, with high part a submask of the old high part and low part strictly below $2^h-1$. By recurrence and associativity,
$$
 T_y(2^{r+l})=T_{T_y(W)}(2^r)=T_a(T_y(2^r)).
$$
The inner value is divisible by $2^h$. Hence $o(a)\le h$ implies $o(y)\le r+l$. Taking $h=c$ and applying the inner induction proves (1).

For $E<2^n-1$ let $V=2^c(2^n X+E)$ with the same hypotheses on $n,c,X$. Two consequences are
$$
 o(V+\rho)\le c\ \ (\rho<2^c-1),\qquad o(V)\le n. \tag{2}
$$
For the first repeat the smaller-mask induction. If $n\nmid r$ use the multiplier at $h=c$, since a submask of $E$ still omits a bit. Otherwise the combined low part $2^c E+\rho$ has exponent $r'\le r+n-1<c$. If $n\mid r'$ add at most $n$. If not, apply the multiplier to $r'$ with $h=c+n$. Now (1) ensures $o(a)\le h$ and $r'+2^{v_2(r')}\le c$. For the second start directly at $h=c+n$ with low part $2^cE$ of exponent $r'<n$. If $r'=0$ add at most $n$. Otherwise the same argument bounds the result by $r'+2^{v_2(r')}\le n$. This proves both estimates.

**Aligned blocks.** Suppose each set position of $z$ belongs to a solid block $[c,c+n)$ of ones with $n$ a power of two dividing $c$ and at most $n$ ones of $z$ above it. For any nonzero submask $v$ take the block containing its least one. Then $v-1=V+2^c-1$ as in (2), because decrementing the nonzero block leaves a nonfull $E$. The shift applies by the first part of (2) for all submasks. The second part sees $\lfloor z/2^c\rfloor$ as $-1$ modulo the period of $V$. Hence
$$
 T_{v-1}(z)=V+(z\bmod 2^c).
$$
This is exactly the immediately preceding submask of $z$ in numerical order. Starting at $z$, the row therefore visits every submask. This finishes the algebraic proof, including the two initial singleton blocks of the colouring.

## Parameter-free arithmetic

Variables below denote elements, never integer labels. Put $\pi_k(t)=k*t$ as a term, including for the finite top. Let $F$ denote the unique full set specified by $\forall n\,(N(n)\to M(n,F))$. Bind it existentially in any formula that uses it. Abbreviate
$$
\begin{aligned}
 s\subseteq_k w &\iff \forall n<k\ (M(n,s)\to M(n,w)),\\
 \operatorname{FullRow}(k,p)&\iff
 \forall s\, [s\subseteq_k(p*F)\to \exists u\ \pi_k(p*u)=\pi_k(s)],\\
 \operatorname{Per}(k,p,i)&\iff
 \forall u\,\forall v\,[\pi_k(p*u)=\pi_k(p*v)\ \leftrightarrow\ i*u=i*v],\\
 \operatorname{Pair}(k,p,q)&\iff
 \forall n<k\ [M(n,p*F)\ \mathbin{\mathrm{xor}}\ M(n,q*F)] .
\end{aligned}
$$
Restricted $n$ quantifiers include the number guard. The exact addition graph on numbers is
$$
 \exists p\,\exists q\ [\operatorname{Pair}(k,p,q)\land
 \operatorname{FullRow}(k,p)\land\operatorname{FullRow}(k,q)\land
 \operatorname{Per}(k,p,i)\land\operatorname{Per}(k,q,j)] .
$$
Guard $i,j,k$ by $N$. The same body extends to finite cut sums with the endpoint admitted. Projection is surjective to width $k$. The row mask there is $\pi_k(p*F)$ and its kernel equals that of the exponent cut exactly by periodic injectivity. Thus the partition theorem proves both directions. The search need only use rows fixed by $\pi_k$, since projection is an idempotent endomorphism. These facts also justify compiling quantified relations as comparisons of sets of fibers in [the independent verifier](verify_laver_limit.py).

For the second decoder it suffices to find the least cut $i$ with $Z(\pi_k(p*i))$. The nonzero values on cut inputs are singletons since homomorphisms preserve the square-zero identity. They are strictly increasing as negated values until they vanish. The image contains all required singletons at cut inputs precisely for a full row. In one direction use the increasing enumeration of submasks. In the other, each required singleton forces the period to double at its bit because it agrees with 0 below that bit and differs there. Thus the period reaches the weight bound. [The extended verifier](verify_extended.py) implements this variant.

### Product with no out-of-range intermediates

In the following abbreviations restrict arithmetic variables to numbers. Let $D(x,z)$ say that every set containing arithmetic zero and closed under $s\mapsto s+x$ wherever the sum exists contains $z$. In full syntax the closure condition on $S$ is
$$
 \forall s,t\,((M(s,S)\land\operatorname{Add}(s,x,t))\to M(t,S)).
$$
This is divisibility, including $D(0,z)$ iff $z=0$, by induction and by taking the set of multiples itself. For $0<x\le y$, $y>1$, take the **least** $z>x$ satisfying
$$
 D(y,z)\ \land\ \exists w,h\,(\operatorname{Add}(w,x,z)\land
 \operatorname{Succ}(h,y)\land D(h,w)).
$$
Least means exclude a smaller number satisfying the same condition. Write $z=dy$. The congruence is $d\equiv x\bmod(y-1)$. For $x<y$ the first positive $d$ is $x$. For $x=y$ the first is 1, excluded by $z>x$, and the next is $y$. This works also for $y=2$. Reverse the inputs when necessary, set a zero factor's product to zero and use the other factor when one factor is 1. Every auxiliary numerical witness is at most $z$. The main verifier instead treats equality with $(x-1)x+x$, also within this bound.

There are exactly $m$ arithmetic elements in $A_m$ and all $2^m$ subsets. Thus $i+j=m$ has a cut witness but no numeral witness. At $m=1$ even the constant one has an empty defining graph. Total standard arithmetic in a finite table is impossible. These are exact truncations, without saturation or wraparound.

### Converse and density

Translate second-order number and set variables into element variables with the respective guards. In the other direction a set represents a coherent thread by its low bits. The assertion $x*y=z$ becomes a universal numerical quantification over widths comparing prefixes using the uniformly computable finite recursion. Finite computation histories are arithmetically codable. Recursive translation of syntax in each direction therefore gives many-one reductions of the two sets of true sentences. This concerns standard full semantics, independently of recursive axiomatizability.

A countable dense subalgebra cannot be isomorphic to the full limit. For example finite negated masks form a dense subalgebra by the submask bound and omit the definable all-ones set. The formula for that set still has the same digit test there, since all finite cuts are present. Some countable dense subalgebras **are** elementary by downward Löwenheim–Skolem, taking a countable dense set as parameters to include. Density alone decides neither fullness nor elementary equivalence.

## How much first-order logic is needed

Count nesting of individual quantifiers after expanding macros, with unbounded term depth, equality and Boolean operations free. Count distinct variable names including the displayed free variables and allow shadowing. Fix the codes and negated set convention above. Prenex $\Sigma_l,\Pi_l$ count **blocks** starting with the indicated polarity, and $\mathrm B\Sigma_l$ means their Boolean closure. These are different optimizations. Width-specific formulas, one formula for a bounded list, a uniform formula over all finite widths and a formula for the limit alone need separate statements.

| Graph | Minimum rank in a fixed $A_m$ | Minimum rank uniform on all finite tables, also jointly with the limit | Minimum names uniformly, also in the limit alone | Uniform prenex result |
|---|---:|---:|---:|---|
| $N$ | 0 | 0 | 1 | quantifier-free |
| $<$ | 0 | 0 | 2 | quantifier-free |
| $+$ | 0 if $m=1$, else 1 | 2 to 3 | 4 | $\mathrm B\Sigma_2$ and outside $\mathrm B\Sigma_1$ |
| $\times$ | 0 if $m\le2$, else 1 | 2 to 5 | 4 | in $\Sigma_4\cap\Pi_4$, outside $\mathrm B\Sigma_1$ |
| $M$ | 0 if $m\le4$, else 1 | 1 | 3 | $\Pi_1$, not quantifier-free |

The uniform upper bounds hold in the limit. For the limit alone the rank lower bounds here for $+,\times$ are 1, and pure existential definitions are impossible by the projection-and-shift argument below. No matching lower bounds for the remaining arithmetic rank intervals or exact single-prefix classes are claimed. Defining one relation by more than one alternative graph does not establish optimality. The name and rank optima need not be attained by the same formulas.

### Exact finite obstruction and fixed-width minimization

In a fixed table of size $N$ write $t_1(u)=u$, $t_{r+1}(u)=t_r(u)*u$. Exactly one element makes the first $N$ terms pairwise distinct. The ordinary generator does so, and any other candidate in negated coordinates generates a subalgebra bounded by its own value $<N-1$. Every relation therefore has an existential rank-one lookup formula and also a universal one by complementation. A disjunction over allowed tuples of conjunctions of unary label tests uses at most $\max(2,\text{arity})$ names. For the five displayed graph signatures the fixed-width name minima are just their arities. This is an existence proof with a very long formula, not how the arithmetic runs.

On a tuple of number codes the generated algebra consists of the tuple and 0. Its multiplication depends only on the weak order of the indices. Hence all diagonal triples have the same atomic type. Addition separates $(0,0,0)$ from $(1,1,1)$ and multiplication separates it from $(2,2,2)$ whenever available. In the smaller cases addition on a singleton is trivial and multiplication through the two-element domain is minimum.

For membership, [the term-closure audit](receipts/verify_logic.IB.txt) enumerates the complete pointed types of $(x,s)$ with $x$ a number. It starts with the two distinguished terms, identifies any equal generators, and visits products in deterministic first-occurrence order until closure. Equal records give a pointed isomorphism. Conversely a different record exhibits a term equality on which the pairs disagree. Since the tables are finite, any union of whole types is definable by a finite Boolean combination of such equalities.

| $m$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| types | 2 | 6 | 12 | 20 | 31 |
| types of mixed membership | 0 | 0 | 0 | 0 | 1 |

A uniform witness exists from width 5 on. For $3\le i<j<m$ take $s=2^j+5$ and $x=2^i$ or $2^j$ in negated coordinates. Both pointed closures have the same diagram on $x,s,0,5,4,1$. In fact $x$ truncates $s$ to 5, kills itself, and fixes the four small values. The row of $s$ on inputs $0,1,2,3$ is $0,4,2^j,2^j+4$ repeated, by the two-bit full mask $s-1$. None of the six arguments is 2 modulo 4. The rows of 5, 4, 1 and 0 are respectively parity times 4, truncation modulo 4, constant 0 and identity. Membership changes. This also works in the limit.

For **any bounded list** $A_1,\ldots,A_b$ choose the correct width using the Boolean tests that some element produces $2^m$ distinct terms and none produces $2^{m+1}$. Combine with the fixed-width lookups. The minimum rank is the maximum of the fixed-width minima since the small quantifier-free types nest under the canonical embeddings of negated initial segments. In particular it is 1 for both arithmetic graphs on the requested list. An $\exists u\forall v$ version chooses a longest word orbit $u$ by comparison with every $v$ using finitely many distinctness tests, then looks up the tuple. Negating the lookup gives the opposite prefix. On a list through at least width 3 neither single-block prefix suffices for the arithmetic graphs. The embedding from width 2 to 3 shifting all indices up by one changes addition on $(0,0,0)$ and $(0,0,1)$ in opposite directions. For multiplication it takes false $(0,1,1)$ to true $(1,2,2)$, and shifting the single digit of $A_1$ to position 2 takes a true diagonal product to false. Thus the minimum prenex length for these two graphs on this bounded list is exactly two quantifiers, with two blocks.

### Variable lower and upper bounds

Any formula using only two names on $(x,s)$ is a Boolean combination of quantifier-free atoms, unary formulas and sentences, since an outermost quantifier shadows a name. Colour the number codes by the finitely many unary tests on $x$. Choose two indices $3\le i<j$ of the same colour in a sufficiently large width or in the limit, then use the common $s$ above. This rules out two names for $M$. Its displayed formula uses three.

Similarly an $\mathrm{FO}^3$ formula on triples is a Boolean combination of atoms and formulas on at most two coordinates. Encode all these tests on ordered pairs of number codes, including reversals, unary tests and order, in a finite colour $C$. On positive integer pairs colour $(a,b)$ by
$$
 (C(a,a+b),C(b,a+b),\operatorname{cmp}(a,b)).
$$
The finite [Gallai–Witt theorem](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/CanGallaiWittElementary.pdf) gives a monochromatic corner $(a,b),(a+d,b),(a,b+d)$ with $d>0$. Choose the table large enough for all sums in the finite grid. The triples $(a,b,a+b)$ and $(a,b,a+b+d)$ have the same pair tests by the two arms and the same atomic type, yet addition differs. For multiplication apply the argument replacing each index $t$ by $2^t$ and allow that larger finite width. The bound on the grid depends only on the number of colours, so both arguments apply to a uniform formula and to the limit alone.

Four names suffice. In the partition formula replace $M(n,p*F)$ by
$$
 M(n,p)\ \mathbin{\mathrm{xor}}\ Z(n*p).
$$
This is the borrow rule for subtracting one from the negated value of $p$. Replace the two-variable kernel test by $\forall u\,(Z(k*(p*u))\leftrightarrow Z(i*u))$. Evaluate the first row's fullness and period under $\exists p$, then bind $q$ in a separate conjunct using the now unused name $i$. Each fullness test needs only $k,p,s,n$ or $k,p,s,u$, reusing absent names in membership tests. The pair comparison needs $k,p,q,n$. Equivalently use the singleton criterion for fullness. Divisibility uses $x,z,S$ and the closure subformula with $S,s,x,t$, reusing $z$. In the candidate formula bind $w$ with $x,y,z$, then the predecessor of $y$ in a separate conjunct where $x$ is free to reuse. Minimality needs one further candidate alongside $x,y,z$, and its inner tests can shadow $z$. This gives $\mathrm{FO}^4$ for multiplication as well.

### Short formulas and uniform bounds

**One quantifier can test ordered pairs of numbers.** For arbitrary $r$ take $v=r*r$ and $u=v*r$. If both are numbers, test the desired implication on $(u,v)$ and $(v,u)$. Also test $(r,r)$ if $r$ is a number. Every distinct pair $2^a<2^b$ occurs by taking $r=2^a+2^b$. The square is nonzero by the cut lemma, zero modulo $2^b$ by reduction, and below $r$, hence $2^b$. Truncation gives $2^a$. This is a semantic proof of coverage. The formula itself contains just terms and guards.

Define $B(i,j,k)$ by $\exists p,q$ such that
* $k*(p*t)$ is a number for every number $t<i$, and $k*(q*u)$ is a number for every $u<j$,
* these values are unequal for every such pair $t,u$.

All tests after the existentials can share one universal variable by the preceding paragraph. Each list is injective because powers before the row kernel threshold have distinct residues, and powers at or beyond it give zero. Every output is below cut $k$. Thus $B$ implies $i+j\le k$. Conversely take a partition at width $i+j$ and choose actual rows whose masks are those finite words with higher bits zero. Their singleton lists are disjoint below $k$. Replacing $t<i$ by $t\le i$ defines $B^+$ for $i+j<k$. Thus $B\land\neg B^+$ defines addition in rank 3 and $\mathrm B\Sigma_2$.

**Rank-five product.** The following alternative avoids nesting two separate reachability computations. Assume $0<x\le y$, $y>1$, $z>x$, $z\ge y$. Existentially choose a set $S$. A start is a 1 at $t$ preceded by 0, an end a 0 at $t$ preceded by 1. These tests refer to the arithmetic predecessor and have rank at most 2. For $0\le t\le z$ let
$$
 A(t)=(t=0\lor t=z\lor(y\le t<z\land\operatorname{Start}_S(t))),\quad
 B'(t)=(t=x\lor t=z\lor(y\le t<z\land\operatorname{End}_S(t))).
$$
For all number pairs with $s+y=t\le z$ require $A(t)\leftrightarrow A(s)$ and, if $t\ne x$, require $B'(t)\leftrightarrow B'(s+1)$. These force $A$ to mark the multiples of $y$ and $B'$ the progression $x+q(y-1)$ for $q\ge0$ up to $z$, by induction. For the second progression the term at $y$ uses 1 or the explicit seed $x=y$. They meet at $z$ and cannot meet strictly between $x$ and $z$ because a start and end are incompatible. Hence $z$ is the least common point above $x$, namely $xy$.

Conversely for $z=xy$ take $S$ to be the union of the half-open intervals $[qy,x+q(y-1))$, $0\le q<x$, omitting $q=0$ if $x=y$. Their lengths are $x-q$ and the gaps to the next start are $y-x+q$. The omitted case uses the explicit seeds, resolving the only zero gap. Thus all recurrences hold without a witness beyond $z$. Symmetry, zero and one cases complete the definition.

The pair test uses one universal variable. Inside it addition and the successor substitution in $B'$ each cost at most rank 3, giving $1+1+3=5$. For a block bound the inner tests can be put in $\Pi_3$ since they are Boolean combinations of $\Sigma_2$ tests, or admit both three-block forms using uniqueness of the successor. Concretely for $B'(s+1)$ the predecessor is already $s$, so only one next cut is needed. Use least-number and one tests of rank at most 2 in the guards. This gives $\Sigma_4$. For the complement either a smaller true product exists, or the progressions have no meeting above $x$ through $z$. For the latter test impose the same recurrences with actual starts and ends also at $z$ and no forced terminal marks. They prohibit a meeting, and if $z<xy$ simply truncate the witness intervals. These cases, with the elementary guard failures, give a $\Sigma_4$ complement too. [The low-rank audit](verify_logic.py) evaluates the positive tests by joins of singleton images and bit vectors of truth over every possible set assignment.

**Obstruction to rank one over unbounded widths.** An injection depositing bits into a full word of weight $m$ is an embedding of $A_m$ into the larger table. Indeed it is the factored row endomorphism with kernel reduction to $m$ and increasing submask enumeration. Two such embeddings suffice. One shifts every bit up by a power of two $d\ge m$, using the aligned interval $[d,d+m)$ (split the length as in the word classification). Another leaves positions below $m-1$ fixed and sends just the highest position to any prescribed higher one, using the word with those lower ones and a new leading singleton.

Start with positive $a,b$ and $c=a+b$ at width $c+1$. Shift all positions by $d$. The shifted output is too small. Move just that highest position to $(a+d)+(b+d)$, using the minimal new width. Truth has returned. Iterate, using $a,b\ge2$ and products in the multiplicative version. Along either chain every existential formula, of any finite prefix length, is preserved forward. A fixed finite Boolean combination must stabilize. This excludes $\mathrm B\Sigma_1$ and in particular rank one. It yields the exact Boolean block level 2 for addition. For the limit alone, an existential witness on a true finite-mask tuple projects into a sufficiently large finite table preserving all finitely many atomic equalities and inequalities. Shift that finite algebra and embed it back into the limit on finite masks. The tuple becomes false while the existential formula stays true. This last argument alone does not exclude Boolean combinations in the limit.

## Computation and certificates

The [C11 engine](laver_engine.c) uses one CPU thread. For $m\le16$ it stores one period per row in a pool of 16-bit values with 32-bit offsets and lengths. At $m\le12$ only, it also materializes a 32-bit work square for direct indexing. The largest is 64 MiB. It checks the successor, zero, full recursion, row repeats, first return and reduction on every pair. For LD it fixes the outer row, works in groups of 16 middle rows and compares all third arguments in vector lanes. Rows of period at most 16 permit an in-register shuffle against the repeated right side. Other rows use AVX-512 gathers. Composition is checked as a function over the common period for every pair. All mask images and all ordered pairs are tested at these widths. For 13 through 16, full-period reduction, descent, support and cardinality, all complementary pairs and explicit witnesses replace the quadratic and cubic loops. The projection $A_{13}\to A_{12}$ is thereby checked on a complete periodic representation.

At each width, the critical index recorded for an ordinary residue $a$ is $v_2(a)$ with $v_2(0)=m$. This is the highest cut through which $L_a$ is the identity on every input. Reduction gives sufficiency and testing at ordinary 1 gives necessity. Its histogram is $2^{m-i-1}$ for $i<m$, followed by a single identity at $m$. It differs from the period exponent. For example $a=1$ has critical index 0 at every width. There is one row of period 1 and there are $m+1$ composition idempotents including the identity.

### Packing the lifted rows

For $z=h+r$ the new bit of $D_z(b)$ is set on an initial segment $1\ldots t$ of its cycle by strict descent. With $d=P(r)$, $1\le t\le d$. Doubling is equivalent to $t=d$, because the value at $d$ projects to zero and can only be $h$ or 0. Store $t-1$ and the exponent $e$. For any input the new bit is set iff $1\le b\bmod 2^e\le t$. Peel the highest bit of the row index and repeat. To compute a descriptor start at $v=z$ and test the high bit of the next entry using the completed descriptor of $v-1$ evaluated at $-z$. While it stays set, recover the lower part from row $r$. There is no guess about doubling.

The primary pass packs 27+5 bits through $m=28$. It compares every descriptor through 16 with explicit rows. [The extension](tower_extension.c) independently starts at the one-element algebra, uses 64-bit words with six exponent bits and interns blocks of 512 descriptors. Hash collisions are resolved by exact comparison. When a consulted period divides $z+1$, the next input is congruent to 1 and the value decreases by exactly one. An aligned block can be skipped when the largest period in it divides $z+1$. The loop stops at the projected period, so the shortcut never passes the point at which a drop could first occur. At width 32 just 107 distinct blocks suffice. This run computed all row descriptors through **$A_{32}$**, with $2^{32}$ rows and **no dense square** above $A_{12}$.

[The tower checker](verify_tower.py) tallies full histograms and split counts by block multiplicity. For an index $z=512j+x$, fullness means $o(z)-|x|=|j|$. Complementary rows are both full iff their exponents sum to $m$, by the weight bound. The checker compares all overlapping statistics with the primary pass, all first-row entries and the descriptor prefix through width 20. This is a consistency check at high width. Independent Python reconstruction of complete ordinary tables stops at 12, and independent periodic reconstruction at 16.

### Exact measurements

Here $P_1$ is the period of ordinary row 1. Mass is $\sum_z P(z)$, also the linearized braid operator's rank. $F$ counts maximal masks including zero. $D$ counts ordered complementary full pairs. The last column gives counts by the first exponent $i=0,\ldots,m$ through width 16. [Full counts through 32](receipts/verify_tower.IB.txt) include one-cycle SHA-256 digests for widths 9 through 32. [All explicit split witnesses through 16](cert/parts.csv) are in decimal row-mask coordinates.

| $m$ | $P_1$ | Mass | $F$ | $D$ | Counts by $i$ |
|---:|---:|---:|---:|---:|---|
| 1 | 1 | 3 | 2 | 2 | 1 1 |
| 2 | 2 | 9 | 4 | 4 | 1 2 1 |
| 3 | 4 | 27 | 8 | 8 | 1 3 3 1 |
| 4 | 4 | 73 | 14 | 12 | 1 2 6 2 1 |
| 5 | 8 | 203 | 24 | 16 | 1 3 4 4 3 1 |
| 6 | 8 | 513 | 38 | 24 | 1 2 7 4 7 2 1 |
| 7 | 8 | 1,259 | 58 | 28 | 1 3 3 7 7 3 3 1 |
| 8 | 8 | 2,937 | 84 | 36 | 1 2 6 2 14 2 6 2 1 |
| 9 | 16 | 6,991 | 120 | 32 | 1 3 4 4 4 4 4 4 3 1 |
| 10 | 16 | 15,965 | 166 | 48 | 1 2 7 4 8 4 8 4 7 2 1 |
| 11 | 16 | 36,079 | 226 | 56 | 1 3 3 7 8 6 6 8 7 3 3 1 |
| 12 | 16 | 79,485 | 300 | 72 | 1 2 6 2 15 4 12 4 15 2 6 2 1 |
| 13 | 16 | 177,495 | 394 | 60 | 1 3 4 4 3 7 8 8 7 3 4 4 3 1 |
| 14 | 16 | 387,229 | 508 | 84 | 1 2 7 4 7 2 15 8 15 2 7 4 7 2 1 |
| 15 | 16 | 840,471 | 648 | 84 | 1 3 3 7 7 3 3 15 15 3 3 7 7 3 3 1 |
| 16 | 16 | 1,795,877 | 814 | 100 | 1 2 6 2 14 2 6 2 30 2 6 2 14 2 6 2 1 |
| 17 | 16 | 3,890,071 | 1016 | 64 | · |
| 18 | 16 | 8,303,421 | 1254 | 96 | · |
| 19 | 16 | 17,692,015 | 1538 | 112 | · |
| 20 | 16 | 37,292,701 | 1868 | 144 | · |
| 21 | 16 | 79,387,503 | 2258 | 120 | · |
| 22 | 16 | 167,112,709 | 2708 | 168 | · |
| 23 | 16 | 351,261,327 | 3232 | 168 | · |
| 24 | 16 | 732,146,973 | 3830 | 200 | · |
| 25 | 16 | 1,540,770,731 | 4522 | 124 | · |
| 26 | 16 | 3,215,336,169 | 5308 | 180 | · |
| 27 | 16 | 6,707,353,787 | 6208 | 196 | · |
| 28 | 16 | 13,900,466,569 | 7222 | 244 | · |
| 29 | 16 | 29,022,573,491 | 8376 | 180 | · |
| 30 | 16 | 60,166,617,177 | 9670 | 244 | · |
| 31 | 16 | 124,669,848,179 | 11130 | 228 | · |
| 32 | 16 | 256,883,870,337 | 12756 | 260 | · |

The first-row values at $m=32$ for ordinary columns 1 through 16 are

```text
2 12 4294901774 4294902000 4294902002 4294902012 4294902014 4294967040
4294967042 4294967052 4294967054 4294967280 4294967282 4294967292 4294967294 0
```

As 16 little-endian unsigned 32-bit values these have SHA-256 `5a613319de2107495831a60c1bb20b99274ca9cc60ed44bdc6ed17dd7daadde4`. Notice that row entries can change while the period stays fixed. Already the third entry changes from 14 to 65550 at width 17.

### Yang–Baxter spectrum and dynamics

Use the braid convention $R(x,y)=(x*y,x)$, as in the discussion of LD and positive braids in Dehornoy (see references). On triples the two words $R_{12}R_{23}R_{12}$ and $R_{23}R_{12}R_{23}$ have the same last two components $(x*y,x)$ and first components $(x*y)*(x*z)$ and $x*(y*z)$. The exhaustive LD test is therefore also a braid equality test. Composition $x\circ y$ is constant along each orbit.

Linearize over $\mathbb C$ by sending each basis vector to the basis vector of its image. As long as both coordinates are nonzero the first strictly decreases in negated coordinates. The pair then reaches an axis. There is a fixed point $(0,0)$ and exactly $N-1$ two-cycles $(0,a)\leftrightarrow(a,0)$. All other states are transient, so the characteristic polynomial is
$$
  X^{(N-1)^2}(X-1)^N(X+1)^{N-1}.
$$
In particular the trace is 1, the rank is the sum of the row periods (the second output identifies the row), and the nullity is $N^2-\sum_z P(z)$. The nonzero eigenvalues are semisimple. The minimal polynomial is $X^H(X^2-1)$ where $H$ is maximum transient depth. For odd positive powers the trace is 1 and for even positive powers it is $2N-1$. These solutions give positive braid monoid actions. The period-one row rules out invertibility, the rack condition and a unitary gate on this basis.

To compute the full zero-eigenvalue block sizes, group positive second arguments by their row residue for each nonzero first argument. Each class with nonzero output corresponds to exactly one off-axis image point by injectivity on a period. Its outgoing edge in the compressed graph goes to a smaller negated first coordinate. In descending order propagate the greatest length of an incoming path. The number of off-axis points in the image of $R^q$, $q\ge1$, is the number of nonzero-output classes with incoming height at least $q-1$. Add $2N-1$ axis points to obtain $r_q$, and set $r_0=N^2$. The number of size-$q$ nilpotent blocks is $r_{q-1}-2r_q+r_{q+1}$. The C pass also computes forward depths with residue multiplicities. [Raw histograms and spectra](cert/yb.csv) give all widths 1 through 16. Direct Python iteration of image sets checked the block counts independently through width 9.

| $m$ | $+1$ | $-1$ | 0 multiplicity | $H$ | Nilpotent blocks in size order |
|---:|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | 1 | 1 |
| 2 | 4 | 3 | 9 | 3 | 6 0 1 |
| 3 | 8 | 7 | 49 | 3 | 30 2 5 |
| 4 | 16 | 15 | 225 | 5 | 155 16 11 0 1 |
| 5 | 32 | 31 | 961 | 5 | 720 70 27 0 4 |
| 6 | 64 | 63 | 3969 | 5 | 3285 232 54 2 10 |
| 7 | 128 | 127 | 16129 | 5 | 14308 683 102 11 21 |
| 8 | 256 | 255 | 65025 | 5 | 60552 1782 190 36 39 |
| 9 | 512 | 511 | 261121 | 5 | 249960 4660 365 94 74 |
| 10 | 1024 | 1023 | 1046529 | 5 | 1020242 11309 702 227 131 |
| 11 | 2048 | 2047 | 4190209 | 5 | 4129324 26794 1361 516 230 |
| 12 | 4096 | 4095 | 16769025 | 5 | 16632555 60991 2658 1121 406 |
| 13 | 8192 | 8191 | 67092481 | 5 | 66782434 140602 5228 2366 739 |
| 14 | 16384 | 16383 | 268402689 | 5 | 267717996 313634 10330 4900 1367 |
| 15 | 32768 | 32767 | 1073676289 | 5 | 1072174696 693563 20491 10021 2582 |
| 16 | 65536 | 65535 | 4294836225 | 5 | 4291602889 1502496 40752 20322 4960 |

### Exact verifier receipts

On the recorded little-endian x86-64 host, GCC 16.2.1 built both programs with `-std=c11 -O3 -march=native -Wall -Wextra -Werror -Wpedantic`. The [controls](receipts/controls.txt) record AVX-512 instructions in the binary, a scalar UBSan pass through $A_{10}$, Python 3.14.8 and a separate file corruption test. Measurements are sequential runs, each under a 1,280 MiB address-space ceiling. Times are wall times from this host.

| Job | Time | Peak RSS in KiB | Evidence |
|---|---:|---:|---|
| Full checks then 28-bit primary tower | 73.212 s | 1,057,744 | [engine](receipts/engine.txt) |
| Interned tower through 32 bits | 119.349 s | 17,996 | [extension](receipts/tower32.txt) |
| Three modes each for primary, logic and extended Python | 91.126 s | 110,676 | [R4](receipts/r4.txt) |
| Three modes for dictionary audit | 12.542 s | 38,424 | [R4 tower](receipts/r4tower.txt) |

The main verifier independently builds dense squares in negated coordinates without stopping at a period. It compares bytes and SHA-256 with the C data before evaluating the algebra on shuffled opaque tokens. Only the oracle, audit and serialization know the coordinate map. Over $A_1$ through $A_{10}$ it checked 1,398,100 composition pairs and the same number of partition pairs. Composition equality on the common period certifies 1,227,133,512 LD triples in Python. The [extended pass](receipts/verify_extended.IB.txt) separately reconstructs ordinary periodic rows, compares the two extra dense widths and exercises 1,048,576 membership instances, 153 cut sums and 76 true product triples at width 16. Comparing entire graph sets also checks every false tuple.

Each verifier exited successfully in all of `-I -B`, `-I -O -B`, `-I -B -W error`. Pairwise `cmp` verified byte identity of stdout for each three-way run. Output hashes are independent of wall time.

| Verifier and output link | Modes | SHA-256 of one stdout |
|---|---|---|
| [verify_laver_limit.py](receipts/verify_door_laver.IB.txt) | 3/3 | `3dd2ef1410f8dc9ee36789a14d4ea659cd838379354f8068e9c0f3ce6c64c377` |
| [verify_extended.py](receipts/verify_extended.IB.txt) | 3/3 | `9cbd1673bbb7bb83df1df58cf4c616aa519900720f4511f844f2c4fabcd12201` |
| [verify_logic.py](receipts/verify_logic.IB.txt) | 3/3 | `b338179599a8eb7e0991b29d3066577c4bdcd76bab40aff096b94072af2f77a6` |
| [verify_tower.py](receipts/verify_tower.IB.txt) | 3/3 | `f5c027d40af34b03e73ed01ff5fe450f74f56ab6d4e24d1b9cbd01c6a5743e85` |

**Adversarial scope.** The primary verifier injected 1,402,100 wrong cells and 155,369 altered mask claims. It tried every wrong value at every site through width 4, then a bit flip at every site through 10. Any other single-cell replacement is detected for the same reason. In the identity row or first column the value is prescribed directly. Else the preceding column and the distinct row selected by it force the old entry and are untouched by the mutation. The verifier explicitly checks this independence. It toggles every projected maximality flag, every possible submask's presence in its row image, and every set-membership bit against an independent test. Full image comparison detects even a spurious nonsubmask. A separate corrupted byte was refused at $(6,48)$ in $A_8$. These guarantees concern changed data or truth values. A syntactic formula mutation can preserve semantics, and a defect restricted to an untested width need not be detected by finite mutation testing.

**Wire formats.** All integer fields are unsigned little endian. Files `cert/A01.bin` through `A12.bin` hold $N^2$ ordinary 16-bit residues with row and column zero first. In `rowsMM.bin` the four bytes at row-mask index $z$ are exponent, critical index, maximal flag and composition-idempotent flag. `prefix.u32` has one primary descriptor per $z<2^{20}$, with entry 0 a special seed. `tower.blocks` has three 32-bit header fields (last width, log block length, dictionary size), then dictionary blocks of 512 unsigned 64-bit descriptors, then 16-bit block indices in order. It occupies 17,215,500 bytes. Index zero again gives the all-zero row without consulting a threshold. [Primary statistics](cert/stats.csv), [first cycles](cert/first.csv), [extended cycles](cert/tower.csv) and [coverage](cert/audit.csv) are text. In the cycle files the final column heading describes a variable-length sequence extending to the end of each record.

The dense $A_{12}$ SHA-256 is `da68fcba50ed8b4b82bcccb89492b556f82e4d6e76c6e97546f9b6c4be3790d8`. The complete through-$A_{32}$ dictionary SHA-256 is `c486300a4e5e330c2f656724ebaf2611940489e95a6a4fa898096c3f2be3a725`. The [manifest](SHA256SUMS) covers sources, the report, certificates and receipts. It excludes itself and the pre-existing live job log.

To check the sealed results, run the following from this directory. The replay creates its own temporary child directory, compiles CPU sources there, regenerates all data, compares them byte for byte and repeats the four three-mode checks. No Lean command is part of the replay. A [clean second run](receipts/replay.txt) regenerated every certificate and all 12 Python outputs byte for byte.

```bash
sha256sum --check SHA256SUMS
./reproduce.sh
```

For a quicker independent test using the recorded dense tables, run `./run_r4.sh verify_laver_limit.py`. This refreshes that verifier's three deterministic stdout files.

## Why the proof works

1. **Stage A, the labelled recursion.** Translation by the particular right input 1 runs through the successor cycle. LD therefore transports one column to all columns. Descent makes every dependency a previously determined one. LD by itself does not enforce this behaviour, as the shelf $x*y=y$ illustrates.
2. **Stage B, forget all labels.** What remains is a profinite left shelf. Its endomorphisms $L_a$ form a faithful representation of a definable monoid. The square-zero test picks out the retractions and their chain. For each cut, equality after retraction is a definable prefix equivalence. Each finite prefix has two children. In the full limit all infinite branches are present.
3. **Why rigidity follows.** No left/right choices at tree nodes need to be postulated. The value at the next retraction either agrees with the previous one or changes. This defines the digit, distinguishing the children. The order fixes each level and membership fixes each branch.
4. **Why order and masks are insufficient evidence for arithmetic.** Their presence gives a monadic structure. The extra content used here is that certain row images are Boolean cubes with known exponents. Their disjoint complementary supports convert independent period lengths into a sum of dimensions. The exponent comes from the actual row kernel. A bare count of mask positions would already presume a counting operation.
5. **Where fullness enters.** The arithmetic existence witnesses for addition are finite. Divisibility uses a quantified set of multiples. Arbitrary subsets in the resulting standard structure come from the whole inverse limit. Neither a free monogenic subalgebra nor unbounded periods for the generator are premises.

### Finite precision and binary clocks

Projection compatibility makes $*$ jointly nonexpanding in the maximum of the two 2-adic metrics. The prefix partitions really are the standard dyadic balls. Ordinary successor uses carries, for example $0111+1=1000$ in four bits. The complementary partition uses disjoint supports, where OR, XOR and ordinary addition agree. Confusing the latter with general XOR arithmetic fails even at $1+1=2$. The shelf itself fails the identity test for XOR, since $p\star0=0$ for every $p$. Critical index and exponent of the period observe different features of this binary clock.

A transferable test for filtration interfaces is the inverse-system square $\pi L_a=L_{\pi a}\pi$ and the dimension sum for complementary supports. The size of a row image is multiplicative on such a partition, $2^i2^j=2^k$. For a failed maximal mask like $1110$ the corresponding equality fails. These give positive and negative test fixtures for a filtration interface.

## Lean certificate

[The single-file certificate](LaverInverseLimitCert.lean) targets Lean v4.37.1, imports only `Init` and is labelled `compiled_verified`. `lake build` exits 0 with 0 warnings. `leanchecker --fresh` exits 0 with 0 warnings. Independent review of the original head checked 119 of the 159 theorem axiom dependencies and reported only standard `propext`, `Classical.choice` and `Quot.sound`. The full axiom transcript is absent; no claim of complete replayable axiom evidence is made. No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `partial` is used.

| Portion | Main declarations |
|---|---|
| Finite construction | `laverMul_one`, `laverMul_zero_left`, `laverMul_leftDistrib`, `laverMul_reduce` |
| Block proof | `shift_formula`, `absorb`, `absorb_two`, `absorb_shift`, `Blk.full` |
| All-width partition | `partition_lemma`, `partition_sound`, `partition_iff` with `FullAt` and `PeriodAt` |
| Short formulas | `finite_num`, `finite_le`, `Lim.qfNum_iff`, `Lim.qfLe_iff` |
| Limit | `Lim.isComp_iff`, `Lim.mem_iff`, `Lim.comprehension`, `Lim.add_iff`, `Lim.rigid` |
| Braid relation | `finite_braid`, `limit_braid` |

The Lean limit section interprets ordinary digits via composition, while the run uses digits of the negation. Both parametrizations range bijectively over all sets. The row masks $-1-a$ agree. The Lean membership formula is for the infinite limit. The endpoint repair, multiplication, logical optimality, general elementary self-embedding result and spectrum calculation are proposed prose arguments or finite executable results here, not Lean-certified. Multiplication decoding through width 16 does not establish an infinite interpretation.

## Scope and references

* Richard Laver, [The left distributive law and the freeness of an algebra of elementary embeddings](https://doi.org/10.1016/0001-8708%2892%2990016-E), *Advances in Mathematics* 91 (1992), 209–231, and [On the algebra of elementary embeddings of a rank into itself](https://arxiv.org/abs/math/9204204), *Advances in Mathematics* 110 (1995), 334–346. These supply the embedding-algebra background.
* Randall Dougherty and Thomas Jech, [Finite Left-Distributive Algebras and Embedding Algebras](https://doi.org/10.1006/aima.1997.1655), *Advances in Mathematics* 130 (1997), 201–241. Their monogenic limit and freeness question must be distinguished from the full coherent structure used here.
* Aleš Drápal, [On the semigroup structure of cyclic left distributive algebras](https://geodesic.mathdoc.fr/item/SF_1995__51_1_135397/), *Semigroup Forum* 51 (1995), 23–30. See also the bibliography and account of homomorphisms in [Biane](https://arxiv.org/abs/1810.00548).
* Philippe Biane, [Laver tables and combinatorics](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf), *Séminaire Lotharingien de Combinatoire* 80 (2019), B80c, especially §9. The proof of the sufficient block condition here uses the elementary absorption route described above.
* Patrick Dehornoy, [Laver's results and low-dimensional topology](https://arxiv.org/abs/1401.3302), especially §1.4 on Yang–Baxter conventions. The numerical Jordan data here were computed from the ordinary finite tables.
* W. Hugh Woodin, [Strong Axioms of Infinity and the Search for V](https://www.theicm2010.org/wp-content/icmfiles/abstracts/Invited-Abstracts.pdf#page=19), ICM 2010, invited abstract. This is background on large-cardinal foundations. No step of the finite proof or the interpretation is attributed to Woodin.
* *Full Second-Order Arithmetic in the Ordinary Laver Inverse Limit*, working draft dated 26 December 2026, Theorem 1.1 as supplied in the brief. No public identifier or full text was verified.
