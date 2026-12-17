# How many characters have to be fixed in advance?

Let $A,B$ be finite abelian groups, $\varphi:A\to B$, $n\ge2$, and
$K=\varphi^{-1}(nB)$. Write characters additively with values in $\mathbb Q/\mathbb Z$
and identify $C_s$ with its subgroup of order $s$. Fix a target family $T$ in the
dual of $A$ and put $H=\bigcap_{\chi\in T}\ker\chi$. Taking the span of $T$ changes
nothing. For all targets killed by $d\ge1$, $H=dA$ by cyclic decomposition.
The main specialisation is $d=m\mid n$ and $r=n/m$. The proofs allow any
positive $d,r$, including $r=p$ prime.

An observation is one homomorphism to $C_r$. A bank $q=(q_1,\ldots,q_k)$
is fixed *before* the target is chosen. We require, for every $\chi\in T$,
an upper character $\psi:B\to C_n$ and integers $c_i$ with
$$
\chi=\psi\circ\varphi+\sum_i c_i q_i .
$$
The readout may depend on $\chi$. We count only the extra observations.

## 1. Feasibility and minimum width

Write $J=K\cap H$, $D=K/J$, and $g(G)$ for the minimum number of generators
of a finite abelian group. For positive $t$ define
$$
E_t=((K\cap tA)+J)/J\le D .
$$
In particular $E_1=D$.

**Theorem 1.** A fixed bank exists iff $K\cap rA\subseteq H$. When feasible,
its minimum width is $g(D)$, the number of nonunit Smith factors of $D$,
equivalently $\max_p\dim_{\mathbb F_p} D/pD$.

**Proof.** Put $f=(\varphi\bmod nB,q)$. A character factors through the observations
exactly when it kills $\ker f$. Indeed, it then descends to the image. To extend
a character from a subgroup of a finite abelian group, adjoin $x$ of order $s$
modulo the subgroup. Choose a value on $x$ whose $s$-fold multiple is the
prescribed value on $sx$. This respects every relation since any return to
the subgroup occurs at a multiple of $s$. Iterate and split the character on
the product. The two factors have exponents dividing $n$ and $r$, giving
precisely the readout above. Thus the bank works iff $K\cap\ker q\subseteq H$.
Even an arbitrary decoder cannot resolve a collision violating this inclusion.

Every bank kills $rA$. Conversely if $E_r=0$, the map $K\to D$ descends to
the image of $K$ in $A/rA$, and $rD=0$. Embed $D$ into $C_r^{g(D)}$ using
its cyclic factors. Extend each component from the image to $A/rA$ as above.
Its values automatically lie in $C_r$. For the lower bound $q(K)$ surjects
onto $D$ by $q(x)\mapsto x+J$. A subgroup of $C_r^k$ has at most $k$
generators, since for each prime its subgroup killed by $p$ has dimension at
most $k$. Quotients cannot increase generator count. The invariant factor
formula follows since a prime dividing the smallest nonunit factor divides
all larger ones. The trivial group costs zero. $\square$

For the dyadic setting $n=2^a\ge4$, $m=n/2$, $r=2$, this gives precisely
$K\cap2A\subseteq mA$ and $\log_2[K:K\cap mA]$ bits when feasible.
For $r=p$ the cost is $\log_p |D|$ symbols. For composite $r$ the primary
widths combine by maximum, since one cyclic channel carries coprime components
simultaneously. For $r=1$ the condition is $K\subseteq H$.

## 2. The sharp cost of observing the ambient group

Counting rows leaves a question open. On $A=C_4$, $K=2A$, $H=0$, a single
row suffices at cap four. Its value on $2$ must be nonzero, so it takes four
values on $A$ although $|D|=2$. How much of this discrepancy is forced?

For each prime $p$ and index $i\ge1$ put
$$
h_{p,i}=\min\{h\ge0:g_p(E_{p^h})<i\},\qquad
g_p(G)=\dim_{\mathbb F_p}G/pG,\qquad b_i=\prod_p p^{h_{p,i}}.
$$
The minima exist by finiteness, since large $p$-powers kill the $p$-part.
Only primes of $D$ contribute. The sequence decreases by divisibility
and has $k=g(D)$ nonunit terms. Feasibility is equivalent to $b_1\mid r$
(with $b_1=1$ for $D=0$), since the $p$-part of $E_t$ only depends on $v_p(t)$.

**Theorem 2.** In descending divisibility order, factor $i$ of every working
image $q(A)$ is divisible by $b_i$ (pad by ones). A single bank attains all
$b_i$ simultaneously, with $k$ rows of respective orders $b_i$.

**Lower bound.** The image $q(K\cap p^h A)$ lies in $p^h q(A)$ and maps onto
$E_{p^h}$. Hence $g_p(E_{p^h})$ is at most the number of invariant factors of
$q(A)$ divisible by $p^{h+1}$. Apply this at $h=h_{p,i}-1$ for each positive
height. The same bound applies to the product of the individual row alphabets.

**Construction.** Use $X=\widehat D$ and $X_t=E_t^\perp\le X$. A character of
$D$, pulled back to $K$, extends to an observation of order dividing $t$ on
$A$ iff it belongs to $X_t$. This is the descent to $A/tA$ from Theorem 1.
By restriction and extension $X/X_t\simeq\widehat{E_t}$.

Fill slots $i=k,k - 1,\ldots,1$, smallest order first. Let $Z$ be generated
by the characters already chosen and $Q=X/Z$. Inductively $g(Q)=i$,
initially because $X$ and $D$ have the same invariant factors.
For $t=b_i$ we have $Z\subseteq X_t$ by divisibility and $g(E_t)<i$.
For every prime with $g_p(Q)=i$, the image of $X_t$ in $Q/pQ$ is therefore
nonzero. Choose a **single** element of $X_t$ nonzero in every such reduction.
One can combine the choices by the Chinese remainder theorem. An integer
matrix construction without prime factorisation follows below. Quotienting
by this element reduces every maximal primary dimension by one. It decreases
no dimension by more than one, so the new generator count is exactly $i-1$.
At the end the selected characters generate $X$, hence separate $D$.
Extend them at their assigned caps. The lower bound and
$|q(A)|\le\prod_i |\operatorname{im}q_i|\le\prod_i b_i$
force equality throughout, including all the claimed factors. $\square$

Consequently, for a homomorphic bank, the minimum fixed-length binary
encoding of **the extra output alone**, jointly packed and valid on all of
$A$, uses $\lceil\log_2\prod_i b_i\rceil$ bits. The product of the $b_i$ is
the cost of a homomorphic bank's output. An arbitrary encoder sees $x$,
which already fixes the coset $x+K$ once the upper observation is known, so
it may send $x$ minus a fixed coset representative, taken modulo $J$. That
costs $\lceil\log_2|D|\rceil$ bits with no conditioning. The gap between
the two figures, 32 against 4 in L4, is therefore a cost of linearity.
If the decoder and encoder both know the upper observation, the possible
extra values in its fibre are a coset of $q(K)$. The homomorphic construction
has kernel exactly $J$ on $K$, giving the sharp conditional cost
$\lceil\log_2|D|\rceil$ among such banks. These are lossless coding costs.
A fixed bank of actual parity homomorphisms requires the cap-two criterion.

## 3. Integer algorithm

Use column presentations $A=\mathbb Z^a/R_A\mathbb Z^u$ and
$B=\mathbb Z^b/R_B\mathbb Z^v$ of full row rank, with lift $F$ carrying source
relations to target relations. Smith-reduce both presentations first. If the
left multipliers are $U_A,U_B$, replace $F$ by $U_B F U_A^{-1}$, retaining
unit factors. Write the resulting cyclic orders as $\alpha_j,\beta_j$.
Check $\beta_i\mid F_{ij}\alpha_j$. In these coordinates $nB$ has preimage
$\operatorname{diag}(\gcd(n,\beta_j))\mathbb Z^b$. A specified target
family can be put in the same coordinates by composing with $U_A^{-1}$.
Write membership in $H$ as $Cx=0\bmod M$ for a positive diagonal matrix $M$.
For all $d$-killed characters use $C=I$, $M_{jj}=\gcd(d,\alpha_j)$.
For listed characters use their integer numerator rows and denominators.

1. Let $L(G,N)$ denote a basis matrix for the solutions of $Gx\in N\mathbb Z^s$
   with $N$ square diagonal positive. Compute the integral kernel of
   $[G\mid -N]$ from the zero columns in a Smith reduction, taking the
   corresponding columns of the right multiplier. Project to the $x$ rows.
   This is a basis since the auxiliary variable is unique. Using a rational
   nullspace and clearing individual denominators can lose saturation.
2. Put $T_t=\operatorname{diag}(\gcd(t,\alpha_j))$ and
   $N=\operatorname{diag}(\gcd(n,\beta_j))$. Then
   $P_t=T_t L(FT_t,N)$ is a basis for the full preimage of $K\cap tA$.
   The map $z\mapsto P_tz+J$ into $D$ has kernel
   $L(CP_t,M)\mathbb Z^a$ and image $E_t$. Thus the Smith factors of
   **$L(CP_t,M)$** are exactly the factors of $E_t$. At $t=r$ a column of
   $P_r$ failing the target congruence, reduced in $A$, is a collision with
   zero. For $P=P_1$ and $U L(CP,M)V=S=\operatorname{diag}(s_j)$,
   $Uz\bmod S$ gives the coordinates of $Pz$ in $D$. Columns of $PU^{-1}$
   lift its cyclic generators.
3. To compute $b_i$ without factoring, start at $t=1$ and repeatedly multiply
   $t$ by the $i$-th **largest** Smith factor $e$ of $E_t$ until $e=1$.
   For $p\mid e$, let $h=v_p(t)$ and $c=v_p(e)$. At least $i$ primary
   factors of $E_t$ have length at least $c$. Since
   $p^{c-1} E_t\subseteq E_{tp^{c-1}}$, the $p$-rank is still at least
   $i$ at height $h+c-1$. Thus the step cannot overshoot any threshold.
   At termination all thresholds have been reached, proving $t=b_i$.
4. In the Smith coordinates of $D$, generators of $E_t$ are the columns of
   $G=UP^{-1}P_t$, integral since $P_t\mathbb Z^a\subseteq P\mathbb Z^a$.
   Coordinates $y$ of a dual element act by $\sum_j y_j x_j/s_j$ modulo one.
   For $s=\max_j s_j$, a basis for the full lattice of $X_t$ is
   $W=L(G^T\operatorname{diag}(s/s_j),sI)$.
   Present $Q$ by adjoining the previously chosen columns to $S$. Take the
   last $i$ rows $R$ of its left Smith multiplier. At any prime of maximal
   rank $i$, these rows modulo $p$ identify $Q/pQ$ with $\mathbb F_p^i$.
   Hence $RW$ has some entry nonzero modulo every such prime. If
   $L' RW V'$ is Smith diagonal, its first entry is the gcd of all entries,
   nonzero modulo each of those primes. Thus the first column of $WV'$
   supplies the simultaneous choice in Theorem 2. Reduce it modulo $S$.
5. To lift the selected $y$, solve
   $xP\equiv w=(t y_j/s_j)_j^T U\pmod t$ with $w$ a row (the parenthesised
   vector is a column before transposition). Integrality follows from
   $tD\subseteq E_t$. For $L_P P R_P=\operatorname{diag}(u_j)$ solve
   $z_j u_j\equiv (wR_P)_j\pmod t$ by gcd and modular inversion and take
   $x=zL_P$. Existence follows from the extension argument. Since the
   prescription on $K$ kills the source relations, the row descends to $A$.
   Multiply by $r/t$ to express it modulo $r$ and undo the source coordinate
   change. For an individual target one can similarly solve for $\psi,c_i$
   by clearing denominators and adjoining diagonal modulus columns.

**Bit complexity (sketch, not a proof).** One expects polynomial bit time
using a polynomial-bit Smith algorithm with multipliers, as in
[Kannan and Bachem](https://doi.org/10.1137/0208040). There are at most
$1+\lfloor\log_2 r\rfloor$ layer evaluations per index after feasibility,
since every strict update at least doubles a divisor of $r$. Each layer
starts again from the input and $t$. Each slot takes a Smith form of a
relation matrix that gains a column per slot, so the construction would
need exact linear solves on polynomial-size matrices at each step.
Reducing previously selected columns modulo $S$ is intended to stop
multiplier growth from accumulating between slots, but this study gives no
size estimate for it. The polynomial bit bound for the whole construction is
therefore not established here. The small Euclidean routine and exhaustive
comparison in the verifier are reference implementations for finite tests
and do not test this claim.

## 4. Sharp examples

* For any prime $p$, $A=C_{p^2}$, $B=C_p$, $n=p^3$, $m=p^2$, $r=p$,
  both the zero map and reduction hide $p$ from every allowed observation.
  The target $x/p^2$ detects it. This includes $C_4\to C_2$ at eight.
  A smaller abelian $p$-group has $pA=0$. With $n=p^a$ and $m=n/p$,
  $a=3$ is the first failing exponent since $m=1,p$ always work.
  Under reduction $D=C_p$, so testing only $rD=0$ would already fail.
* In $C_p^2$ let $\varphi(x,y)=x-y$ in $C_p$ at $n=p^2$, $m=r=p$.
  The diagonal kernel needs one row. Intersecting it with the axes gives
  zero and taking the product of its projections gives the whole plane.
  These predict zero and two. No smaller abelian $p$-group admits a
  non-coordinate subgroup in an elementary-divisor basis.
* On $C_{p^2}^2$ take $(x-y,x\bmod p)$ into $C_{p^2}\times C_p$ at
  $n=p^3$, $m=p^2$. The kernel is generated by $(p,p)$ and is invisible
  at cap $p$. Compare the graph generated by $(-p,1)$ in
  $C_{p^2}\times C_p$, the kernel of $x+py$ into $C_{p^2}$. The latter
  is abstractly the same group and one order-$p$ row suffices.
* A smallest mixed-prime example in elementary-divisor coordinates is
  $C_2^2\times C_3\to C_2$ by $x+y$ with $n=36$, $m=r=6$.
  The kernel is $C_2$ diagonally times $C_3$. Every single coordinate
  misses a component, whereas $3x+2z\bmod6$ is injective on the kernel.
  A smaller mixed-prime order is squarefree and every subgroup then
  splits along the prime coordinates.
* On $C_{12}\times C_6$ take $x+y\bmod6$ with $n=24$, $m=6$, $r=4$.
  The element $(4,2)$ lies in $K\cap4A$ outside $6A$. Even a complete
  set of order-four observations misses this order-three obstruction.

## 5. Walsh translation and the two ranks

Let $V=\mathbb F_2^\ell$ and $f:V\to\mathbb Q$. Write
$f(x)=\sum_{u\in S} a_u(-1)^{u\cdot x}$ after collecting equal labels and
discarding zero coefficients. Let $K\le V$ be the kernel of linear side
information. The translation matrix has rows $f(x+y)$ indexed by $x$.

**Theorem 3.** The rational translation rank is $|S|$. The minimum extra
parity width for recovering $f$ with arbitrary decoding is
$\dim_{\mathbb F_2}\langle S|_K\rangle$. The number of distinct translates
by $K$ is two to this width.

**Proof.** The Walsh sign matrix $W$ satisfies $W^TW=|V|I$ by cancellation
in pairs. The translation matrix is $W\operatorname{diag}(a)W^T$, filling
absent weights with zero. A translation by $h$ preserves $f$ iff every
active sign is unchanged, by uniqueness of the expansion. Hence
$\operatorname{Per}(f)=\langle S\rangle^\perp$. A decoder exists iff
$K\cap\ker q$ lies in this period subgroup, since equality must hold on
every observation fibre. Apply Theorem 1 to the active characters on $V$,
or take the rank of the restriction map on their span. Orbit-stabiliser
gives the translate count. $\square$

For $K=V$ the two quantities are support size and span dimension. In
three bits, labels $\{1,2,3\}$ and $\{1,2,4\}$ in binary have rank three
over the rationals in the translation problem and require two and three
parities respectively. Full support gives rank eight and width three.
The domain is binary. Reducing the sign matrix itself modulo two gives
the all-ones matrix of rank one and destroys the diagonalisation.

## 6. What the binary jets share

In the [binary certificate calculation](https://github.com/Foundation-0/math0/blob/786f5881e83159d312d633764c6350be2750c538/studies/rational_abc_operator_peel/README.md)
the matrix $T_L$ multiplies by a polynomial $H(z)$ modulo $z^L$ with
$H(0)\ne0$. Its cokernel identifies, by the coefficient vector map, with
$\mathbb Z[z]/(z^L,H(z))$. When the degree test passes, the chart denominator
is the order of the unit $(1+z)^g$ in the additive group. Multiplication by
the unit is invertible, and an integer killing $1$ kills the ring. Hence
this reads the **largest** Smith factor.

Both calculations take the integral cokernel of a full-rank relation
matrix. For a literal common instance take $A=\operatorname{coker}T_L$,
$B=0$, $m=r=\exp A>1$, $n=mr$. Then $D=A$ canonically. The same diagonal
answers two different questions. At $L=2$ the matrices for $2+z$ and
$4+z^2$ have factors $(1,4)$ and $(4,4)$ respectively. Both give denominator
four for the unit $1+z$, but their widths are one and two. Conversely
$(2,8)$ for $4+2z+z^2$ preserves width two and doubles that denominator.
The example compares the quotient rings and their unit orders. No
polynomial degree test or prime-adic precision formula is inferred for
a general subgroup presentation.
