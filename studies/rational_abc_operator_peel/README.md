# The height before rounding, and the denominator of a binary form

Ahraz Arifuddin

[abu-aska’s reading in #147](https://github.com/Foundation-0/math0/pull/147)
suggests checking the degree budget of the two binary identities and asking
which primes cause a rank drop. There is a single matrix that answers both
questions. A slightly surprising consequence is that one can lose the
rational witness at 2 and still solve the same identity afresh modulo 8.

I also went back to the height defining the cutoff. [The previous calculation](https://github.com/Foundation-0/math0/pull/151)
stops at $12j+62$ because it treats the output of `HeightBound` as its
input. Keeping the factors inside the height until the last comparison
gives **$12j+59$**, and this time $j=10$ rules out the next integer even
for the defining expression itself.

These are written arguments with exact arithmetic checks. The verifier does
not read the
[reading edition](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/tree/047631f8f9d7279aa479579e60ac30e918137ed5).
It checks a hand transcription of the definitions it cites from that edition,
so the cutoff results below are only as good as that transcription. The
definitions are linked by line where they are used.
The radical estimates below assume the same threshold implication as that
edition. No compilation or kernel verification is claimed. Novelty here
is relative to the two linked studies.

## Two questions for the same jet

Write $F=(Y(X+Y))^g$, take a nonzero integral binary form $h$ of degree
$\delta\le g$ and suppose $g<G\le 2g$. The application has
$\delta\le\kappa$, $g=2\kappa+1$, $G=3\kappa+2$.
In the chart $X=1$ put $z=Y$, $h(1,z)=z^t H(z)$ with $H(0)\ne0$.
Set $J=G-t$, $d=g-t$, $L=J-d=G-g$.
For $r\ge1$ let $T_r$ be multiplication by $H$ on
$\mathbb Z[z]/(z^r)$ in ascending powers. Its determinant is $H(0)^r$.

**Degree and denominator.** Over the rationals the first cofactor in
$F=hq+Y^G u$ has prescribed residue
$$
q(1,z)\equiv z^d ((1+z)^g/H\bmod z^L)\pmod {z^J}.
$$
A solution exists precisely when every coefficient above $2g-\delta$
in this residue vanishes. Necessity follows by division by the unit $H$.
For sufficiency homogenise the residue to degree $2g-\delta$ and divide
the difference by $Y^G$, obtaining degree $2g-G$. The test is automatic
when $\delta+G-t\le2g+1$. Beyond that range it depends on the form.
For instance $g=3,\delta=2,G=6$ separates $X^2$ from $(X+Y)^2$
by the coefficient of $z^2$ in the quotient series, respectively 3 and 0.

Whenever the test passes, the least positive integer clearing both
cofactors, minimised over all solutions, is **the largest Smith factor
of $T_L$**. Indeed it is the order of $(1+z)^g$ in
$\mathbb Z[z]/(z^L,H)$. Its inverse modulo $z^L$ has integer
coefficients, so this is the additive order of 1. An integer killing 1
kills the whole ring, hence this order is the exponent of the cokernel.
The remaining cofactor adds no denominator because the division is by a
monomial. The integral involution $(X,Y)\mapsto(-X,X+Y)$ fixes $F$,
so repeating the test on the transformed $h$ gives the other chart.
The joint denominator is their least common multiple.

**Solving again at a prime.** Suppose $J-1\le2g-\delta$. Work over
$\mathbb Z_{(p)}$. Let $v=v_p(H(0))>0$ and let $f\ge1$ be the first
index with unit coefficient. Assume $p^v$ divides every earlier coefficient.
The positive Smith valuations of $T_r$, in decreasing order, are
$$
v\left(1+\left\lfloor\frac{r-1-i}{f}\right\rfloor\right),
\quad 0\le i<\min(f,r).
$$
Thus the denominator has order $v\lceil L/f\rceil$ at $p$.
In contrast, the largest precision $e\ge0$ at which **some** solution
exists modulo $p^e$ is $v\lfloor d/f\rfloor$.

To see both conclusions, put $A=\mathbb Z_{(p)}[z]/(z^r,H)$.
Write $H=p^v U+z^f V$ where both constants are units. Since $z$ is
nilpotent, $(p^v)=(z^f)$ in $A$. For $b\ge0$ the layer
$p^{vb}A/p^{v(b+1)}A$ is generated over $\mathbb Z/p^v$ by the
$\min(f,(r-fb)_+)$ consecutive powers starting at $fb$.
These upper bounds on the sizes multiply to $p^{vr}$, the exact order
by the triangular determinant. Every layer is therefore free of the indicated
rank over $\mathbb Z/p^v$. Counting the $v$ successive ordinary $p$-layers
in each block gives the displayed list. For $r=J$ the target is
$z^d$ times a unit, a basis element up to a unit in block
$\lfloor d/f\rfloor$. It lies in the initial power of $p$ of that block
and cannot lie one step deeper. Membership in $p^e A$ is exactly solvability
modulo $p^e$, since the degree budget admits every residue modulo $z^J$.

For $h=2X+Y$, $g=3,G=5$, the two denominators are 4 and 1. In the
first chart $d=3$, $f=v=1$, so solvability ends at 8. The checker compares
the integer column lattices before and after adjoining the target, including
the columns of $2^e I$. The divisibility assumption matters.
$H=4+2z+z^2$ gives Smith factors $(2,8)$ at length two, where the
formula without the assumption would give $(4,4)$.

## The cutoff itself

Write $T_0(x)=x$, $T_{i+1}(x)=2^{T_i(x)}$ and
$B_j=\mathtt{cutoffAt}\ (\mathtt{heightEnvelope}\ \mathtt{explicitGrowth})\ j$.
For every integer $j\ge2$,
$$
2B_j\le T_2(F(j)),\quad
F(j)=\min\{12j+59,\ 47j/4+67,\ 129j/11+3\log_2 j+53\}.
$$
Each integer intercept is least for its own profile, even if the factor 2
on the left is dropped. The lower witnesses in that order are $10,142,2$.

Here are the arithmetic details for reproducing the finite part.
All costs below are bounds on binary logarithms. Put $[u]=1+\lfloor
\log_2 u\rfloor$ for positive integers. From `RationalAbc/Size.lean`,
$h=4j-\lfloor j/11\rfloor-2$, $m=2^h$, $n=m+1$,
$N=40(40h+177)n^2$. The size is
$$
k=(600j+2)^3(N+1)+2+4(2n+2)N(2m)!(N+1)^{2m}.
$$
Bound its cost below by $2m(h-1+[N+1]-1)$, since summing the floors of
the binary logs through $2m$ gives $2m(h-1)+h+3$. Above, take
$$
1+\max\{[(600j+2)^3(N+1)+2],\ 2+[(2n+2)N]+2m(h+1+[N+1])\}.
$$

For either bound $b$, let $u=1$ for upper and $u=0$ for lower.
The following substitution works for any positive $a,n,k$ and natural $s$.
Use $a=1800j+5,s=2$ here. In `RationalAbc/Height.lean` and
`Growth.lean` set
$$
c=(2s+3)(4s+2)a,\quad R=2\lfloor\sqrt{[6cn]}\rfloor+3,
\quad K=530(84n+94+\max(n,2000)).
$$
The successive costs are
$$
\begin{aligned}
X &=8b+10+2u,\\
A &=X((4s+14)cn+10(s+2)),\\
D &=c([n]+1)n^2 R^2+4cn(4s+12)X
 +u(2+cn(7+3[n]+2[R]+4[cn])),\\
I &=600(A+2D)+u(2000+200n^2),\\
E &=2(8b+KI+A+16u).
\end{aligned}
$$
Indeed $2^{10}k^8\le2000k^8+2\le2^{12}k^8$.
$A$ bounds the amplification cost and $D$ the auxiliary height cost.
The argument of growth is the successor of the amplification times
the squared auxiliary height. The upper cost of the base of growth
therefore adds $600+200\cdot7+200n^2$.

The constants $600$, $200\cdot7$ and $200n^2$ come from the growth function
in [`Growth.lean`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Growth.lean#L15-L21).
There `growthParameter n` is $84n+94+\max(n,10,2000)$ and
`explicitGrowth n m` is
$\big((100m^3)^{200}3^{100n^2}\big)^{530\,\mathtt{growthParameter}(n)}$.
So its binary logarithm is $530\,\mathtt{growthParameter}(n)\,
(200\log_2(100m^3)+100n^2\log_2 3)$. This is at most the growth coefficient
times $600\log_2m+1400+200n^2$ and at least that coefficient times
$600\log_2m$. The coefficient is `growth` in `verify.py`, since
$\max(n,10,2000)=\max(n,2000)$. The envelope pieces `amplificationFactor`,
`squareEnvelope`, `auxiliaryHeight`, `scaledGrowth`, `inputScale`,
`amplifiedGrowth` and `heightEnvelope` are on
[lines 21 to 36 of `Height.lean`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Height.lean#L21-L36),
and `cutoffAt` is on
[line 33 of `Size.lean`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Size.lean#L33).
The two outer successors and $10^4$ cost at most $1+1+14$ bits.
The final square doubles everything. The cutoff adds 2 to this height (which already exceeds 2),
so $E+u$ bounds $\log_2 B_j$ in the chosen direction.

For $2\le j<704$ the verifier raises the upper cost plus one extra bit
to powers $1,4,11$ and compares with integers. At each lower witness
twice the lower cost raised to the corresponding power, i.e.
$(2E)^b$ with $b\in\{1,4,11\}$, exceeds the original budget.
The finite certificate uses the formulas above without constructing a tower.

For $j\ge704$ the edition’s `height_bound` with the choice of exponent
in `cutoff_of_height` gives $\log_2 B_j\le 2^{54}j^2(j+300)n^3$.
Here $(1+300/j)(65/64)^3<7/4$ and $3h\le129j/11-36/11$.
Even doubling this upper cost fits $2^{53+129j/11}j^3$ since $7^{11}<2^{36}$.
The curved profile lies below the second line because
$j^3\le 2^{14+j/44}$ at 704 and $(705/704)^{132}<2$.
The second line lies below the first throughout this tail.

The logarithmic correction has the smallest possible coefficient.
Indeed $c\ge j$, $[n]+1\ge h\ge j$, $R^2\ge h$, $K\ge n$,
and $3h\ge129j/11-6$. The lower cost alone gives
$\log_2 B_j\ge j^3 2^{129j/11-6}$. No fixed intercept works at
slope $129/11$. This obstruction concerns this particular cutoff.

### Reading either way

Assume $\log c\ge B_j$ implies $(1-1/j)\log c<\log\operatorname{rad}(abc)$
for the positive coprime sums of the reading. For any of the three profiles
$f$, putting $j=n+2$ gives
$$
c\le T_3(f(n+2))\operatorname{rad}(abc)^{1+1/(n+1)}.
$$
Below threshold use $e^{B_j}\le 2^{2B_j}$. Above threshold rearrange
the implication. Thus the integer line gives $12n+83$ in the tower.
In reverse put $x=\log_2\log_2\log_2 c$, $c\ge4$.
If $f(j)\le x$, then $\log c\ge(\log 2)2B_j\ge B_j$.
For a line $Aj+C$ and $x>A+C$, choose $j=\lfloor(x-C)/A\rfloor$.
Then $0<x-A-C<Aj$. For $j=1$ use the trivial gap at most $\log c$,
otherwise the gap is less than $(\log c)/j$.
This gives **LogGap $(12,71)$ and $(47/4,315/4)$** in the convention
of `LogGap.lean`. The increasing curved profile admits exactly the same
integer search for the largest feasible $j$, with the trivial bound when
none qualifies.

### Two other inputs to the same function

These improvements concern the intermediate height lemmas only.
Let $W$ be as below. If $A\le rW$, $D\le dW$, $K\le kn$ and the
cost of the eighth power of the size is at most $oW$ (here $k$ is
a coefficient), then $n^2\le W$ gives the following upper cost per $Wn$,
$$
2\big((600(r+1+2d)+1600)k+r+o+16\big).
$$

* In `EffectiveRoth/ExplicitCutoff.lean`, $P\ge3$, $26\le n\le 2^{5P}$,
  size at most $2^{45Pn}$, $a=3,s=2,W=P^2n^2$. Use the intermediate
  amplification and auxiliary estimates of `uniformCutoff_le_two_pow`,
  $r=1668542/3$, $d=2130000$, $k=530(84+2094/26)$, $o=360$.
  The cost is below $2^{49}$ in place of $2^{51}$.
  The lower substitution at $P=3,n=26$ with maximal size exceeds $2^{48}$.
* In `EffectiveSubspace/BranchA1Helpers.lean`, $P\ge2$, $s\le P$,
  $a\le2^{15}P^3$, $1\le n$, $4n\le2^{800P}$, size at most
  $2^{2^{17}Pn}$, $W=P^7n^2$. Put $C=35\cdot2^{14}$,
  $x=2^{20}+6$. Then $c\le CP^5$, $X\le xPn$,
  $4s+14\le11P$, $4s+12\le10P$. Take
  $r=x(11C+20)$, $d=C(8192\cdot1024+40x+8500)$,
  $k=530\cdot2178$, $o=2^{20}$.
  Indeed $R^2\le8192P$, $[n]+1\le1024P$ by the radius and size
  bounds there. The auxiliary polynomial factor apart from the input
  power costs at most $8500P$ per copy using
  $7+3\log_2 n+\log_2 R^2+4\log_2(cn)\le(7+2400+14+4(20+805))P$.
  The spare $8500(P^2n-P)$ per copy covers the initial 2 bits.
  The cost is below $2^{77}$ in place of $2^{85}$. At $P=s=2,n=1$,
  maximal $a$ and maximal size, the lower substitution exceeds $2^{76}$.

Zero size gives zero height. Zero $a$ in the second case is bounded by
substituting maximal $a$ by monotonicity. The growth coefficient divided
by $n$ decreases on both sides of 2000. Hence both improved powers of two
are least on the stated domains.

## The exact constant in the geometric tail

In `Weights/Tail.lean` give $\alpha\in\mathbb N^m$ mass proportional
to $y^{\sum k p^k\alpha_k}$ for $k=1,\ldots,m$, $0<y<1$, $p\ge2$.
Put $S=\sum p^k\alpha_k$, $b=p(\lfloor g/p\rfloor+1)$, $g\ge0$.
Then
$$
\Pr(S>g)\le y^b C,\qquad
C=\prod_{k=2}^m\frac{1-y^{k p^k}}{1-y^{(k-1)p^k}}\le m.
$$
For fixed $m,p,y$, $C$ is the least uniform constant. Condition on
$U=S-p\alpha_1$. The conditional probability is $y^{(b-U)_+}$
because both $b$ and $U$ are multiples of $p$. Dividing by $y^b$ gives
the expectation of $y^{-\min(U,b)}$, increasing to $\mathbb E y^{-U}=C$
by the geometric series. Each ratio is at most $k/(k-1)$ by comparing
averages of successive powers. Letting $y$ tend to 1 shows why $m$
survives if uniformity in $y$ is required.

## The scale in the dyadic balance

The hypothesis $t\ge1000$ in `RationalAbc/Harmonic.lean` can be
replaced by **$t\ge10$** in the balance itself. At $t=9,h=10$ it
fails. This says nothing about other uses of $t$ in the construction.

Take $m=2^h$, $T=20t/\log 2$, $D=10t(2h+5)$, $i=5t$ and
$N=2D+bt$. Write $w=2^{-1/4}$, $L=\log 2$, $H_m=\sum_{k=1}^m1/k$.
Since $m e^{-D/T}=w^{10}$ and $e^{-i/T}=w$, moving the terms in the
three-frame balance to one side and dividing by $t>0$ gives exactly
$$
 b\ge 65-20(H_m-\log m)/L+2/t+
 (60w^{10}/L)(-\log(1-w)+1/(5t)).
$$
The right side increases with $m$ and decreases with $t$. By integrating
$1/x$ between consecutive integers, $H_m-\log m$ decreases and
$H_m-\log(m+1)$ increases to the same limit. Thus a lower bound
at every $m$ is $H_{1024}-10L-1/1024$. For a failure witness
at $m=1024$ use $H_{1024}-10L$ itself.

The verifier brackets $w$ by fourth powers. For $x\ge1$ set
$u=(x-1)/(x+1)$ and sum $2u^{2i+1}/(2i+1)$ for $0\le i<42$.
The remainder of $\log x$ lies between zero and
$2u^{85}/(85(1-u^2))$ by a geometric bound. This gives an upper
bound $76.993512$ at $t=10$ for every $h$, and a lower bound
$77.021560$ at $t=9,h=10$. Even as $t$ tends to infinity the
lower bound at $h=10$ exceeds 76. So 77 is the least uniform integer
coefficient in this balance even with the original restriction on $t$.

## Replay

Run from this directory with Python 3.11 or newer.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py | cmp - CERT.json
```

The script uses integers and rational numbers throughout. `valid` checks
the homogeneous identity for supplied coefficients in either chart, with
ascending powers of $Y$ and explicit zero padding. The tests use 1,772
chart instances, independent minors, 186 modular lattice comparisons
and 588 tail thresholds. They also reject corrupted certificates.
Each claimed intercept, threshold and tail step is also run against a
perturbed version that the computation refutes.
The finite comparisons are executable. The arguments extending them to
arbitrary parameters are given above.
