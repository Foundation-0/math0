# Weak combinators, first jets over a length-two ring, and Witt carry

## 1. Scope and conventions

This study has two halves joined by one question: what a rule preserves when it copies, erases or reorders its arguments. The first half classifies finite trees built from the weak combinators $I,B,C,W,K,S$ under one-step contraction.

The second half counts the maps between finite powers of the ring $R=\mathbb Z/p^2\mathbb Z$ that admit a first-order derivative, and identifies which derivative descends to the residue field.

Application associates to the left. The size of a tree counts all leaves, including operator leaves, so a tree with $n$ leaves has $n-1$ applications and $2n-1$ nodes. A step replaces an exact instance of one left side anywhere in a tree, and extra arguments stay in the surrounding context. Operators are consumed when fired. No extensionality or implicit expansion is used.

Throughout, $p$ is prime, $k=\mathbb F_p$, $R=\mathbb Z/p^2\mathbb Z$, $J=pR$ and $m=p^n$ for an arity $n\ge1$. A bar denotes reduction modulo $p$. Every element of $R$ has a unique form $\tilde a+pb$ with $a,b\in k$, where $\tilde a\in\{0,\dots,p-1\}$ is the ordinary representative. The map $u\mapsto p\tilde u$ identifies $k$ additively and $R$-linearly with $J$, independently of the lift.

Finite claims are checked by exhaustive computation in the accompanying programs. General statements are proved in the text. The programs are certificate checkers, not proof assistants: no finite run can by itself certify a statement over all sizes or all primes.

## 2. Rules and the conservation cube

The six primitives and their contractions are below. The output word lists the argument indices in order of appearance, and $|u|$ counts all leaves of the indicated argument.

| Redex | Result | Output word | Size change |
|---|---|---|---:|
| $I\,x$ | $x$ | 1 | $-1$ |
| $B\,x\,y\,z$ | $x(yz)$ | 123 | $-1$ |
| $C\,x\,y\,z$ | $x\,z\,y$ | 132 | $-1$ |
| $W\,x\,y$ | $x\,y\,y$ | 122 | $\lvert y\rvert-1$ |
| $K\,x\,y$ | $x$ | 1 | $-1-\lvert y\rvert$ |
| $S\,x\,y\,z$ | $x\,z\,(y\,z)$ | 1323 | $\lvert z\rvert-1$ |

A planar duplicator with rule $W_p f x\to f x x$ counts as the same operator as $W$. The census uses the six distinct labels above, so $SK$ is erasing.

For a subset $A$ of the primitives, three bits record what every available rule preserves. Put $e=1$ iff $K$ is absent (each argument occurs at least once), $d=1$ iff both $W$ and $S$ are absent (each occurs at most once), and $r=1$ iff both $C$ and $S$ are absent (the index word is weakly increasing). Each test is imposed on every rule in $A$.

| $edr$ | Largest basis | Subsets | Payload multiplicities | Frontier guarantee | Worst case | Full type strength |
|---|---|---:|---|---|---|---:|
| 111 | $IB$ | 4 | equal | identical | $n-1$ | 1 |
| 110 | $IBC$ | 4 | equal | permutation | $n-1$ | 1 |
| 101 | $IBW$ | 4 | nondecreasing | block copies | divergent | 1 |
| 100 | $IBCWS$ | 20 | nondecreasing | copies and exchanges | divergent | 3 |
| 011 | $IBK$ | 4 | nonincreasing | subsequence | $n-1$ | 1 |
| 010 | $IBCK$ | 4 | nonincreasing | selection and permutation | $n-1$ | 2 |
| 001 | $IBWK$ | 4 | unrestricted | block copies and deletions | divergent | 2 |
| 000 | $IBCWKS$ | 20 | unrestricted | copies, exchanges and deletions | divergent | 18 |

The empty basis counts in row 111 and has no closed trees. The subset counts sum to 64, and the last column is proved in section 5.

The invariants follow by substituting the payload frontier of argument $i$ for each occurrence of $i$ in the output word. Prefix and suffix outside the redex are unchanged, which gives an exact recursive description even when labels coincide. Counting marked occurrences proves the multiset inequalities componentwise, and iteration gives the frontier guarantees and the net size change.

Under $r=1$ the only word operations are deletion and adjacent repetition of a contiguous block; under $e=r=1$ the original word is a subsequence of every descendant. Distinct fresh variables in one redex witness the necessity of each bit.

Literal leaf order is not preserved under copying. The step $W f(a\,b)\to f(a\,b)(a\,b)$ has frontier $f\,a\,b\,a\,b$, where the first $b$ precedes the second $a$. A copied block of length two is minimal for this defect.

So a demand that every descendant of an earlier occurrence precede every descendant of a later one excludes $W$ as well, and the proposed independent eight-vertex cube does not exist under that reading. Block order is a property of each rule and is weaker than such a global order.

## 3. Termination and sharp affine bounds

A basis is strongly normalising on all finite trees iff $d=1$. If $d=1$ then $W$ and $S$ are absent and every rule strictly decreases size, so every reduction ends. If $W$ is present then $WWW\to WWW$ returns in one step, and if $S$ is present then the pure-$S$ family of section 4 gives an infinite path. This argument covers open terms as well.

For the affine subbases (nonempty subsets of $\{I,B,C,K\}$) the maximum reduction length $H_A(n)$ at each size $n\ge1$ is sharp, with $u_+=\max(u,0)$:

| Basis condition, in order | $H_A(n)$ |
|---|---|
| $I\in A$ | $n-1$ |
| $I\notin A$, $C,K\in A$ | $(n-2)_+$ |
| $I,K\notin A$, $C\in A$ | $(n-3)_+$ |
| $K$ alone | $\lfloor(n-1)/2\rfloor$ |
| $BK$ | $1$ at $n=3$, otherwise $(n-3)_+$ |
| $B$ alone | $1$ at $n=4$, otherwise $(n-4)_+$ |

Left-associated strings of $I$ attain the first bound. Without $I$, a $B$ or $C$ step needs at least four leaves and leaves at least three, and each $K$ step costs at least two, which gives the upper bounds. Sharpness uses backwards paths, each line contracting in one step to the previous one:

```text
B(B(BB))   B(BBBB)   BB(BBB)B   B(BB)(BB)BB   B(B(BB))BBBB
KB(KBB)   B(KB)(KB)B   BBKB(KB)B   B(BBKB)KBB
BB(BBK)BKBB   B(BB)(BB)KBKBB   B(B(BB))BBKBKBB
```

The last tree of each path extends the first by extra arguments, so the pattern repeats inside the left prefix and realises every intermediate length. The verifier exhausts all fifteen subbases through size six for alphabets of at least three symbols and through size seven for smaller alphabets, and checks both backwards paths step by step.

The smallest direct loops need three leaves. Below three leaves no redex exists in $W$, $BW$ or $BCW$, and among three-leaf trees only $W a b$ can fire; equality of $a b b$ with $W a b$ forces $a=b=W$, so $WWW$ is the unique loop and exchange is unnecessary.

## 4. The two SK thresholds

Here $I$ is not a primitive. Divergence means some infinite path exists, and a return means $t\to^+t$ with the original tree as endpoint. Reaching a cycle is not itself a return. All $n$-leaf trees over $\{S,K\}$ are generated by splitting the two child sizes, which gives $2^n\mathrm{Cat}_{n-1}$ trees with $\mathrm{Cat}_j=\binom{2j}{j}/(j+1)$, exhaustively and without repetition.

| Leaves | Trees | Strongly normalising | Largest finite height | Divergent |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 | 0 |
| 2 | 4 | 4 | 0 | 0 |
| 3 | 16 | 16 | 1 | 0 |
| 4 | 80 | 80 | 2 | 0 |
| 5 | 448 | 448 | 4 | 0 |
| 6 | 2,688 | 2,688 | 7 | 0 |
| 7 | 16,896 | 16,894 | 42 | 2 |

For every seven-leaf tree except two, the verifier computes the maximum of zero and $1+H(u)$ over every immediate reduct $u$, including steps inside arguments that may later be erased. The completed table holds 78,654 distinct trees, and induction in completion order proves both the rank decrease and the attainability of each height. Exhausted recursion fuel raises an error rather than supplying a verdict.

### 4.1 The divergent pair at seven leaves

The two exceptions are $t=\mathrm{SSS(SS)SS}$ and $u=\mathrm{S(SS)SSSS}$. Define $A=S(SS)S$, $D=SAS$ and $E=S(SS)D$. Head reduction contracts the saturated prefix of the left spine and leaves extra arguments in place. Direct expansion gives $u\to t$ and eight head steps from $t$:

$$
\begin{aligned}
t&\to S(SS)(S(SS))SS\to SSSAS\to SA(SA)S\\
&\to ASD\to SSS(SS)D\to S(SS)(S(SS))D\\
&\to SSDE\to SE(DE).
\end{aligned}
$$

Let $\mathcal L$ be generated by $E$, by $Sx$ for $x\in\mathcal L$, and by $xy$ for $x,y\in\mathcal L$. For any $x,y,z\in\mathcal L$ the tree $xyz$ reaches a tree containing $Dw$ for some $w\in\mathcal L$, by induction on the construction of $x$: the case $Eyz$ takes three head steps, the case $(Sa)yz$ reduces to $az(yz)$, and the case $(ab)yz$ applies the hypothesis to the prefix $aby$.

For $x\in\mathcal L$ set $V=x(Sx)(Sx)$ and $U=SxV$; five head steps give $Dx\to Ax(Sx)\to\cdots\to xVU$, and the induction restores a subterm $Dw$. Starting from $DE$ this yields infinitely many positive-length segments, which proves divergence without extrapolating a long trace. The verifier checks every displayed head identity with inert symbols.

### 4.2 No pure-S tree returns

A pure-$S$ step $S\,x\,y\,z\to x\,z\,(y\,z)$ changes size by $|z|-1$, which is never negative. A return therefore uses only size-preserving steps, and these have $|z|=1$: the redex is $S\,x\,y\,S\to x\,S\,(y\,S)$.

The sum of right-edge counts over all leaves is not monotone under such a step. Its exact change is $2-|x|$: each leaf of $x$ loses one right edge, the leaves of $y$ keep theirs, the leading atom at right depth zero disappears, and the final atom at right depth one is replaced by two atoms at right depths one and two. Two counterexamples sit inside the census range.

The step $S(SS)SS\to SSS(SS)$ changes the right-edge sum by $0$, and the unique size-preserving step of $S(S(SS)S)SS$ changes it by $-2$, where the value $|y|+2$ would predict $3$ in both cases. Any proof that relies on a right-edge potential increasing by $|y|+2$ is therefore invalid.

The monotone potential is the sum of the total leaf depths. In $S\,x\,y\,S\to x\,S\,(y\,S)$ the leaves of $x$ drop from depth $3$ to depth $2$ inside the redex, a change of $-|x|$; the leaves of $y$ stay at depth $2$; the head at depth $3$ and the final atom at depth $1$ are removed, a change of $-4$; and two new atoms appear at depth $2$, a change of $+4$. The net change is $-|x|\le-1$.

Leaves outside the redex are unchanged and the redex holds the same number of leaves on both sides, so the context contributes equally. Every size-preserving step strictly decreases the depth sum, so no pure-$S$ tree returns at any size.

The verifier also closes this case without the lemma. It enumerates every size-preserving step of all $626$ pure-$S$ trees of sizes $1$ to $8$, checks that each reduct stays inside the same size level, checks both deltas exactly ($2-|x|$ for right edges and $-|x|$ for total depths), and checks the resulting directed graph acyclic.

Since pure-$S$ steps never decrease size, any return path would stay inside one level, so acyclicity excludes return directly. At size eight this covers all $429$ pure-$S$ trees and their $210$ size-preserving steps, and the two counterexamples above are checked by name.

### 4.3 Why a short head computation excludes return

If a term has finite head length $h$, an arbitrary step never increases that length and a head step lowers it by one. At length zero the unsaturated spine stays unsaturated under every step.

At positive length a non-head step occurs in an argument of the spine, and doing it before the head step gives the same result as doing the head step first and then reducing its zero, one or two surviving copies. Induct on $h$. A return from such a term cannot include a head step, so all steps stay confined to the original arguments, and at least one smaller argument would return.

Under a smaller-size exclusion, finite head length therefore suffices even when an argument diverges.

### 4.4 Eight leaves: the full exclusion

Smaller returns are excluded by the census and by section 4.2. The 109,824 eight-leaf trees partition as follows.

| Test | Count |
|---|---:|
| Pure $S$, checked directly as in section 4.2 | 429 |
| Contains $K$, head computation ends within 30 steps | 109,374 |
| Remaining, excluded by the grammar certificate | 21 |
| Total | 109,824 |

The head test checks for an unsaturated spine at each distance from $0$ through $30$ inclusive; the residual group is defined by this finite test, and no claim of infinite head length is needed. For each residual tree the listed forced prefix has exactly one redex at every step and no intermediate tree equals the original.

Introduce one state per distinct subtree of the prefix endpoint plus one auxiliary state, with productions for atoms and ordered pairs. Saturate two implications: a $K$ head passes the productions of its surviving argument to the whole, and an $S$ head inserts the pair of its two distributed copies.

At the fixed point each state's language of finite derivations is closed under a root step, and closure under a step in a child follows by induction on depth. Sharing the auxiliary state can only enlarge the language, which is safe for exclusion. In all 21 checks the endpoint state accepts the endpoint and rejects the original tree, and the forced prefix excludes every possible return.

The 21 trees group by forced prefix length as 18, 2 and 1.

### 4.5 Nine leaves: a sharp return

With $Z=SSK$ the following three-step cycle has a nine-leaf starting tree:

$$
ZZZ\to SZ(KZ)Z\to ZZ(KZZ)\to ZZZ.
$$

The last contraction sits inside the right argument. A one-step literal fixed tree in $SK$ is impossible at any size: a $K$ step shrinks, and the left child of an exact $S$ redex has $1+|x|+|y|$ leaves whereas that of its reduct has $|x|+|z|$, so size equality of the whole redex forces $|z|=1$ and makes the left child strictly smaller.

The verifier recomputes the cycle and exhausts all trees to eight leaves for one-step fixed points.

## 5. Principal types and the limits of expressive completeness

Use simple finite arrow types, right association, fresh instantiation at each primitive occurrence, and application by modus ponens. The principal schemes, with a test formula $T$ on the last line, are:

$$
\begin{array}{rl}
I &: a\to a\\
B &: (b\to c)\to(a\to b)\to a\to c\\
C &: (a\to b\to c)\to b\to a\to c\\
W &: (a\to a\to b)\to a\to b\\
K &: a\to b\to a\\
S &: (a\to b\to c)\to(a\to b)\to a\to c\\
T &: ((a\to a)\to b)\to b.
\end{array}
$$

For a fixed tree, place independent instances at the leaves and impose $U=V\to X$ at each application with a fresh $X$. Decompose equal arrows and substitute a variable by its equated term unless it occurs properly in that term. Each substitution removes a variable and decomposition decreases the equation size, which proves principality on success and impossibility on failure.

Typing the right sides with the same argument types proves subject reduction.

For every subset the closed types are exactly the substitution and modus ponens closure of its listed schemes: induction on a tree gives a derivation, and reading a derivation as applications gives a tree.

The exact subbasis test starts from the given primitives, adds all six when $S$ and $K$ are both available, and closes under $CK\Rightarrow I$, $WK\Rightarrow I$, $CSI\Rightarrow W$ and $IBCW\Rightarrow S$. The subset has the type strength of its largest row iff this process supplies the whole row; the witnesses are $CKK$, $WK$, $CSI$ and a single-use abstraction of $W([x][y](f x(g y)))$.

For the converse, six finite matrices with designated values separate all 64 subsets. A formula is valid if every valuation is designated, and every entry with row below the designated bound and column above it is undesignated, so modus ponens preserves validity.

| $q$ | $k$ | Rows | Exactly valid among $I,B,C,W,K,S,T$ |
|---:|---:|---|---|
| 3 | 1 | 011 / 002 / 000 | $IBWK$ |
| 3 | 1 | 011 / 000 / 011 | $BCWS$ |
| 3 | 1 | 011 / 001 / 001 | $BK$ |
| 4 | 2 | 0123 / 0123 / 0303 / 0220 | $ICWST$ |
| 4 | 1 | 0323 / 0020 / 0303 / 0000 | $ICWKT$ |
| 4 | 3 | 0113 / 3133 / 3123 / 1111 | $IBWS$ |

For every one of the 64 subsets where the closure construction fails, one matrix validates the subset and misses at least one required primitive. The verifier recomputes validity over all $q^3$ assignments and checks this covering condition, which proves the final column of section 2. In the first matrix $a=1,b=2$ gives $a\to a=0$, $0\to2=1$ and $1\to2=2$, refuting $T$.

Ordered completeness fails under the empty-context convention. The ordered linear term $\lambda f.f(\lambda x.x)$ has type $T$ and uses no exchange, weakening or contraction, yet the first matrix validates even $IBWK$ and invalidates $T$, so none of the four ordered rows is complete for that natural deduction system. The obstruction is present already with four atomic occurrences.

At smaller sizes the only inhabited forms are $a\to a$ with two atoms and the projections $a\to b\to a$ or $a\to b\to b$ with three, up to identification of atoms.

Typed terms terminate even with duplication. Translate each operator to its closed typed lambda definition; each combinator step simulates a positive number of beta steps. Interpret an atom by the strongly beta-normalising terms and $A\to B$ by the terms taking every member of $A$ to a member of $B$.

At each type the interpretation consists of strongly normalising terms, is closed under reduction, and contains every non-abstraction whose immediate reducts are all members. Testing on a fresh variable gives normalisation at arrows, and induction on typing plus on the sum of maximum reduction lengths handles abstraction and application.

Substituting members for free assumptions then gives a member, so every typed tree normalises.

## 6. Four function spaces over a length-two ring

Fix $p$, $R=\mathbb Z/p^2\mathbb Z$, $k=\mathbb F_p$, $J=pR$ and $m=p^n$. There are $m^2$ inputs and hence $p^{2m^2}$ maps $R^n\to R$. Congruence preservation requires a common output residue on each of the $m$ fibres and allows $m$ arbitrary high digits per fibre, giving $p^{m(m+1)}$ congruent maps. A Taylor map has exactly the form

$$
f(\tilde a+pb)=v_a+pL_a b,\qquad v_a\in R,\quad L_a\in k^{1\times n}.
$$

Subtracting two such formulae in one fibre shows the increment depends linearly on the difference and the slope depends only on $a$, and the value at the centre plus differences along the $n$ unit directions recover all parameters uniquely. There are therefore $p^{(n+2)m}$ Taylor maps. In the order all, congruent, Taylor, the additive module decompositions are $R^{m^2}$, $R^m\oplus k^{m(m-1)}$ and $R^m\oplus k^{nm}$.

Polynomial maps are Taylor: formal expansion of any monomial at $x+ph$ kills every term with at least two increments because $J^2=0$, so $L_{\bar x}=\overline{\nabla P(x)}$. For the converse put

$$
H_a(X)=\prod_i\bigl(1-(X_i-\tilde a_i)^{p-1}\bigr)^2,\qquad E_a=H_a(2-H_a).
$$

By Fermat's identity $H_a$ has residue one on its own fibre and zero elsewhere, with actual value zero off that fibre since one squared factor vanishes, and $E_a=1-(1-H_a)^2=1$ on its fibre. The polynomial $\sum_a E_a(X)\bigl(v_a+\sum_i\widetilde{L_{a,i}}(X_i-\tilde a_i)\bigr)$ represents the prescribed function. This works at $p=2$ as well, where a residue indicator alone need not equal one in $R$.

The independent factorial count puts $q=p^2$ and $X^{\underline j}=\prod_{i=0}^{j-1}(X-i)$. The monic degree-$q$ product vanishes everywhere, division in each variable bounds degrees by $q-1$, and changing to falling factorials is unit triangular. The evaluation matrix on the representative grid has columns $\bigl(\prod_i\binom{x_i}{\alpha_i}\bigr)\prod_i\alpha_i!$ for $0\le\alpha_i<q$.

The binomial part is lower triangular with diagonal one in lexicographic order, hence invertible over $R$ even when the factorials are nonunits.

The diagonal valuation follows from Legendre's formula exactly. For $0\le\alpha<p^2$ the higher Legendre terms vanish, so $v_p(\alpha!)=\lfloor\alpha/p\rfloor$, and the diagonal entry $\prod_i\alpha_i!$ has valuation $\sum_i\lfloor\alpha_i/p\rfloor$.

An entry of valuation $v$ contributes $\max(0,2-v)$ to the base-$p$ logarithm of the image: entries with $v\ge2$ are divisible by $p^2$, vanish in $R$ and contribute nothing, and among the contributing entries (those with $v\le1$) no factorial product is divisible by $p^2$.

There are $m$ indices of valuation zero and $nm$ of valuation one, since exactly one coordinate then lies in $[p,2p-1]$ and all others lie below $p$. The image logarithm is $2m+nm$, agreeing with interpolation.

The verifier recomputes $v_p(\alpha!)$ by repeated division and by Legendre's formula for every $\alpha<p^2$, and checks the product valuation, the vanishing equivalence, the counts $m$ and $nm$, and the total $2m+nm$.

The exact gaps are

$$
\mathcal F_{\rm poly}=\mathcal F_{\rm diff}\ \subseteq\ \mathcal F_{\rm cong}\ \subsetneq\ \mathcal F_{\rm all},
$$

with the first inclusion strict except at $(p,n)=(2,1)$. The logarithmic gaps from right to left are $m(m-1)$ and $m(m-n-1)$, since $p^n\ge2^n\ge n+1$ with equality throughout only at $p=2,n=1$. A map supported at one input with value one violates congruence.

For a congruent non-Taylor example, on the zero fibre take $p b_1^2$ for odd $p$, or $2b_1b_n$ at $p=2,n\ge2$, and put zero elsewhere; these vanish at zero but violate linearity at $2e_1$ or $e_1+e_n$.

| $p$ | $n$ | All | Congruent | Taylor | Polynomial | Factors |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 1 | $2^8$ | $2^6$ | $2^6$ | $2^6$ | 2, 2 |
| 2 | 2 | $2^{32}$ | $2^{20}$ | $2^{16}$ | $2^{16}$ | 4, 8 |
| 3 | 1 | $3^{18}$ | $3^{12}$ | $3^9$ | $3^9$ | 3, 3 |
| 3 | 2 | $3^{162}$ | $3^{90}$ | $3^{36}$ | $3^{36}$ | 9, 18 |
| 5 | 1 | $5^{50}$ | $5^{30}$ | $5^{15}$ | $5^{15}$ | 5, 5 |
| 5 | 2 | $5^{1250}$ | $5^{650}$ | $5^{100}$ | $5^{100}$ | 25, 50 |

The numerical check builds a second matrix directly from monomials of separate degrees below $2p$, which suffice since $X^{\underline{2p}}$ is monic and vanishes on every representative.

Extracting a unit pivot and clearing its column splits off one free output coordinate; once all remaining entries are multiples of $p$, dividing by $p$ as integers and counting pivots over $k$ gives the valuation-one factors. These ranks agree with the factorial count.

For $R=\mathbb Z/4\mathbb Z$ the verifier compares all 256 unary maps with all 256 coefficient lists of degree below four: exactly $256-64=192$ maps fail congruence, and the congruent, Taylor and polynomial classes coincide at 64 maps.

## 7. Which derivative descends?

At $x\in R^n$ take tangent space $J^n$. The tangent map of $f:R^n\to R^s$ is

$$
df_x(ph)=pL_{\bar x}h=f(x+ph)-f(x).
$$

It is $R$-linear exactly when the fibre differences furnish linear maps into $J^s$, and the slope matrix over $k$ is unique even though lifts over $R$ are not. Composition is closed because the output residue of the inner map is constant throughout the input fibre, giving $d(g\circ f)_x=dg_{f(x)}\circ df_x$.

For scalar maps the product difference is $d(fg)_x=f(x)\,dg_x+g(x)\,df_x$, since the product of the two increments vanishes. Addition is componentwise and constants have zero derivative. The verifier tests all 4,096 ordered pairs of unary Taylor functions modulo four.

Formal differentiation into $R$ fails to descend. On $R[X_1,\dots,X_n]$ ordinary partial differentiation obeys the Leibniz rule, but

$$
P(X)=p(X^p-X),\qquad P'(X)=p(pX^{p-1}-1)=-p\ \text{in }R
$$

give a zero function and a nowhere-zero derivative; even at $p=2$ the polynomial $2(X^2-X)$ suffices. In contrast, if two polynomials agree everywhere then their gradients agree modulo $p$ on every input, by the unit-direction difference formula. That quotient information is exactly what the tangent space retains.

No affine polynomial gives such a counterexample, since evaluation at zero and at the unit vectors determines all affine coefficients. Bare identities are also insufficient on their own: assigning the zero linear map everywhere satisfies the chain and product identities taken alone, but does not give the identity derivative on coordinates.

The Taylor maps form the largest class with an extensional calculus. Consider a class of maps between finite powers of $R$ containing all polynomial maps and closed under tuples and composition.

Assume equal functions have equal derivatives, derivatives are linear on $J$-directions, respect tuples and projections, satisfy the chain rule, and have the usual derivatives of constants, addition and multiplication. Every map in this class is Taylor with the derivative above.

The proof uses the polynomial retraction $\rho(t)=t(1-t^{p-1})^2$, which is zero off $J$ and equals $t$ on $J$ with identity tangent derivative there, so maps agreeing on $J^d$ have identical derivatives at points of $J^d$. Restricting to $J$ gives a calculus on field sets containing all affine maps.

Every induced unary map $g:k\to k$ is affine. Otherwise, interpolating its values by a polynomial of degree $d$ with $2\le d\le p-1$ and taking successive differences lowers the degree by one each time, and after $d-2$ differences a quadratic with nonzero leading coefficient $c$ remains.

The map $(u,v)\mapsto(h(u+v)-h(u)-h(v)+h(0))/(2c)=uv$ is then available by affine operations with forced derivative $(v,u)$. Iterating by the chain rule gives derivative zero for $t^p$ in characteristic $p$, contradicting the identity derivative of the same function.

Finally, for a scalar component $f$, a point $x$ and a direction $h$, the map $t\mapsto pf(x+th)$ sends $J$ into $J$ with zero derivative, so its induced unary function is constant and $f(x+ph)\equiv f(x)\pmod p$.

Then $t\mapsto f(x+th)-f(x)$ sends $J$ into $J$, is affine with slope forced at zero by the chain rule, and evaluation at $t=p$ gives $f(x+ph)-f(x)=df_x(ph)$. The verifier runs the difference and polarisation test on every unary field table for $p=2,3,5$.

## 8. Single use and Witt carry

Give each named input $x_i$ a central marker $t_i$. In the free module on application trees over $\mathbb Z[t_1,\dots,t_n]$, extend grafting bilinearly and substitute $t_i x_i$ for each occurrence of $x_i$. For an individual tree $M$ the result is $t_1^{m_1}\cdots t_n^{m_n}M$ with $m_i=\#_M(x_i)$, by adding the exponents of the two children.

The coefficient of $t$ sums the trees obtained by replacing exactly one occurrence, and the coefficient of $t^{m_i}$ replaces all of them and is nonzero. Exact single use of each specified input is therefore equivalent to separate homogeneous degree one in each marker.

For a primitive rule the multiplicities are the counts in section 2: $I,B,C$ preserve every marker exponent, $K$ loses one argument, and $W,S$ repeat one.

First-order preservation does not recover occurrence counts. In a bilinear interpretation a single occurrence makes the expression linear in that slot, but the cross term of $(x+pu)(y+pv)$ vanishes for the same reason the quadratic remainder of $(x+pu)^2$ vanishes, and even the repeated-use polynomial $x^2$ is Taylor at every prime.

In characteristic two $x^2=x$ as a function on the residue field despite different formal degrees. Cancellation or evaluation in a nonfree model can destroy the converse, and an ordinary next digit of a sum is a different operation from taking a derivative.

Write $\tau(a)=\tilde a^{\,p}\bmod p^2$ for $a\in k$. Changing a lift by a multiple of $p$ does not change its $p$-th power modulo $p^2$, by the binomial theorem, so $\tau$ is multiplicative, has residue $a$, satisfies $\tau(a)^p=\tau(a)$, and is the unique fixed lift with that residue.

Every ring element is uniquely $\tau(a)+pb$, and $b$ is the high Witt digit, which can differ from the high ordinary base-$p$ digit. The length-two Witt identification follows from the ghost polynomials $X_0$ and $X_0^p+pX_1$:

$$
\begin{aligned}
(a,b)+(c,d)&=(a+c,\ b+d+\kappa(a,c)),\\
(a,b)(c,d)&=(ac,\ ad+bc),\\
\kappa(a,c)&=\frac{\tilde a^p+\tilde c^p-(\tilde a+\tilde c)^p}{p}\pmod p.
\end{aligned}
$$

The mixed binomial coefficients are divisible by $p$, and the same formulae follow directly from $\tau(a)+pb$ in $R$, which proves the ring identification and the carry formula without dividing by $p$ inside $k$.

For $c_i\in R$ and independent $a_i\in k$, the linear combination $\sum_{i=1}^s c_i\tau(a_i)$ has zero high Witt digit identically iff all coefficients are zero, or precisely one is nonzero and is a Teichmüller lift. There are $1+s(p-1)$ such tuples.

Setting one input to one and the others to zero shows each coefficient is Teichmüller; a nonzero such coefficient permutes the Teichmüller set by multiplication, and with two nonzero coefficients arbitrary sums $\tau(u)+\tau(v)$ would be Teichmüller, forcing $\tau$ additive modulo $p$, which fails because $p\tau(1)=p\ne0=\tau(0)$ in $R$. Multiplicativity proves sufficiency.

The verifier ranges over all coefficients in $R$ with every residue tuple as input.

| $p$ | Binary good / total | Ternary good / total |
|---:|---:|---:|
| 2 | 3 / 16 | 4 / 64 |
| 3 | 5 / 81 | 7 / 729 |
| 5 | 9 / 625 | 13 / 15,625 |

Input restrictions matter. If the $x_i$ range over all of $R$, only zero works: a unit-vector input forces each coefficient to be Teichmüller, a nonzero such coefficient is a unit, and input $p$ in that position gives a nonzero element of $J$, which cannot be Teichmüller. Already $c_1=1,x_1=p$ refutes the unrestricted formulation.

Duplication and addition are different operations. Bare duplication is the diagonal $x\mapsto(x,x)$, which is linear into a product and preserves Teichmüller coordinates separately.

The consumer $(u,v)\mapsto uv$ gives $\tau(a)^2=\tau(a^2)$, always free of high digit on these inputs, while the consumer $(u,v)\mapsto u+v$ at $p=2,a=1$ gives $1+1=2=(0,1)$ in Witt coordinates although $1+1=0$ in the residue field. The sum of two distinct, individually single-use inputs has exactly the same carry at $(1,1)$, and even the separately linear map $px$ has nonzero high digit at $x=1$.

These examples separate copying, formal multilinearity, tangent linearity and preservation of the Teichmüller section.

## 9. Reproduction and scope

The bundle ships two independent checkers and a mutation suite. `verify_ski_diff_rings.py` holds terms as nested pairs and enumerates trees by root splits.

`independent_oracle.py` shares no code with it: terms are held in spine form, trees are enumerated by compositions of the leaf budget, no-return is checked by explicit reachability, affine heights use size-ordered dynamic programming, and the ring counts use direct enumeration.

`mutate_ski_diff_rings.py` applies thirteen semantic mutations to the verifier source and requires every one to be killed under two interpreter modes, with control runs of the pristine verifier paired against each mutant.

```sh
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_ski_diff_rings.py
python3 -I -O -B verify_ski_diff_rings.py
python3 -I -B -W error verify_ski_diff_rings.py
python3 -I -B independent_oracle.py
python3 -I -B mutate_ski_diff_rings.py
```

Each program exits nonzero on the first failed check and prints `OK` only after every check passes. Every check raises `RuntimeError` instead of using `assert`, so all checks stay active under `-O`. Output is deterministic across the three interpreter modes and independent of the hash seed, and stderr stays empty.

Every census claim in the programs is a finite, exhaustive computation over closed trees or finite rings. The unbounded statements (all sizes, all primes, all arities) are proved in the text above, including the induction on the infinite family and on the grammar derivations. The programs check finite certificates; they are not proof assistants for the universal statements.

Status: the finite parts are machine-checked by two independent programs and a mutation suite; the general proofs are written but not formally verified; the study has not been peer reviewed.
