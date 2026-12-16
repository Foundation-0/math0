# Bala supercongruence classification

The useful object is not one congruence but the wall around it. For the central-binomial family below, the cubic tower survives exactly at the trivial base and at the two reflected square-root cases; step three has no nonzero rational or 5-adic rescue.

Use $\binom{x}{k}=x(x-1)\cdots(x-k+1)/k!$, including at negative integers, and write $C_j=\binom{2j}{j}$. Separate the two upper arguments before specialising $M=mN$:

$$
 B_s(N,M;c)=\sum_{k=0}^{N}c^{N-k}\binom Nk\binom{M+sk}{sk}\binom{2k}{k},
 \qquad v_{m,s}(N;c)=B_s(N,mN;c).
$$

Thus

$$
u_m(N)=\sum_k(-4)^{N-k}\binom Nk\binom{mN+k}{k}\binom{2k}{k},
$$

$$
v_m(N)=\sum_k(-4)^{N-k}\binom Nk\binom{mN+2k}{2k}\binom{2k}{k}.
$$

**Theorem.** For fixed integer $s\ge1$ and rational $c$, the congruence

$$
 \Delta=v_{m,s}(np^r;c)-v_{m,s}(np^{r-1};c)\equiv0\pmod {p^{3r}}
$$

holds for all $m\in\mathbb Z$, primes $p\ge5$ and $n,r\ge1$ if and only if

$$
c=0\qquad\text{or}\qquad (c=-4\text{ and }s\in\{1,2\}).
$$

Congruence means $\nu_p(\Delta)\ge3r$. Take $0^0=1$. At $s=2$ this includes the families indexed by OEIS [A363986](https://oeis.org/A363986), [A363988](https://oeis.org/A363988) and [A363990](https://oeis.org/A363990). Sufficiency actually holds for independent positive multiples $N,M$ of $p^r$ compared with $N/p,M/p$; the classification requires uniformity in all $m,n,p,r$.

## Elementary proof

### 1. The square root

Put $S=1+4z$. Sum first over $N\ge k$, then over $M\ge0$, using $\sum_j C_jt^j=(1-4t)^{-1/2}$:

$$
 \sum_{N,M\ge0} B_s(N,M;-4)z^Ny^M
 =\frac{1}{S(1-y)}\left(1-\frac{4z}{S(1-y)^s}\right)^{-1/2}.
$$

For $s=1$ this is $[S(1-y)(1-yS)]^{-1/2}$. For $s=2$ it is $[S\{S(1-y)^2-4z\}]^{-1/2}$, and the decisive identity is

$$
 S(1-y)^2-4z=(1-yS)^2-4zSy^2.
$$

Expand about $1-yS$ on the right. The $j$th term is

$$
C_jS^{-1/2}(zS)^jy^{2j}(1-yS)^{-2j-1}.
$$

Extracting $y^M$ gives $C_j\binom M{2j}z^jS^{M-j-1/2}$. With $l=N-j$, the two reflected summands are

$$
 U_j=(-1)^l\binom Mj C_jC_l,\qquad
 T_j=\binom M{2j}C_j\,4^l\binom{M-j-1/2}{l}.
$$

Their sums over $0\le j\le N$ are respectively $B_1$ and $B_2$ at $c=-4$. For the first, summing the proposed expression over $M$ with $\sum_{M\ge0}\binom Mj y^M=y^j/(1-y)^{j+1}$ recovers the generating function. Fixed-$N$ polynomiality in $M$ extends both identities to all integer $M$. The half-integer factor, including $4^l$, is integral because it is a convolution of coefficients of $S^{M-j}$ and $S^{-1/2}$. Equivalently, Euler's transformation applies to the inner hypergeometric series with parameters $((M+1)/2,(M+2)/2;1)$ at $4z/S$.

### 2. One binomial already supplies two powers

It suffices to take $M=-L$, with $L$ a positive multiple of $p^r$. For fixed $N$, the difference at $M=p^r b$ is a rational polynomial in $b$. Approximate any integer $b$ by negative integers $b-p^d$ as $d\to\infty$, then use continuity and the closedness of $p^{3r}\mathbb Z_p$.

Let $A_j$ stand for either $U_j$ or $T_j$, and put $t=\min(r,\nu_p(j))$ with $\nu_p(0)=\infty$. Then

$$
 \nu_p(A_j)\ge2(r-t),\qquad W_j=j^2A_j\in p^{2r}\mathbb Z_p.
$$

The single factor $\binom M{sj}$ supplies $r-t$ by pulling out $M/(sj)$ for $j>0$. For each $q=p^a$, $t<a\le r$, the residue $b=j\bmod q$ is nonzero. $C_j$ supplies a carry if $b>q/2$. If $b<q/2$, the carry comes from $C_l$ in $U_j$. In $T_j$ use

$$
 4^l\binom{-L-j-1/2}{l}
 =(-1)^l\frac{2^l}{l!}\prod_{i=j+1}^{N}(2i-1+2L).
$$

Each level $q$ supplies at least $\lfloor l/q\rfloor$ factors. For $a\le r$ the marked residue is $(q+1)/2$, and the partial block of indices $b+1,\ldots,q$ supplies an extra factor precisely when $0<b<q/2$.

The corrected weights matter. For $U_j$, successive factors before multiplication by $j^2/(j-1)^2$ are

$$
 -\frac{L+j-1}{j},\qquad \frac{2(2j-1)}j,\qquad
 -\frac{N-j+1}{2(2N-2j+1)}.
$$

For $T_j$ they are

$$
 \frac{(L+2j-2)(L+2j-1)}{2j(2j-1)},\qquad
 \frac{2(2j-1)}j,\qquad
 -\frac{N-j+1}{2(2j-1+2L)}.
$$

In particular the numerator $L+2j-1$ stays. No factor vanishes on the negative-$M$ branch.

### 3. Unit indices supply the third power

For $j\ge2$, direct division gives

$$
 \frac{W_j}{W_{j-1}}=
 \left(1+\frac{L/s}{j-1}\right)
 \left(1-\frac{N}{j-1}\right)
 \begin{cases}
 (2j-1)/(2j-1-2N),&s=1,\\
 (2j-1+L)/(2j-1+2L),&s=2.
 \end{cases}
$$

At level $1\le a\le r$, split each block modulo $q=p^a$ into the open halves $(bq,bq+q/2)$ and $(bq+q/2,(b+1)q)$. For consecutive integers in one half neither $j-1$ nor $2j-1$ is divisible by $q$. The ratio is $1\bmod p^{r-a+1}$, so $W_j$ is constant modulo $p^{3r-a+1}$ there. This comparison includes intervening nonunits; at $j=1$ no division by $W_0$ occurs.

On the units of each half, the sum of $j^{-2}$ is zero modulo $q$. For all units, multiplication of indices by $2$ is a permutation and cancels $3$. Negation identifies the two halves, and $2$ is invertible. The partitions on unit indices nest because $p$ is odd. Replace $W_j$ by a representative value on each level-$r$ half. Each coarse sum vanishes modulo $p^{2r+r}$. In refining from level $a+1$ to level $a$, the change of representative lies in $p^{3r-a}$ and multiplies a sum in $p^a$. At level one the pointwise error already lies in $p^{3r}$. Therefore

$$
 \sum_{p\nmid j}A_j=\sum_{p\nmid j}W_jj^{-2}\equiv0\pmod{p^{3r}}.
$$

### 4. Scaled terms match even at low valuation

Use the relative Jacobsthal ratio congruence: for nonnegative multiples $a,b$ of $p$,

$$
 J(a,b)=\binom{a+b}{a}\bigg/\binom{(a+b)/p}{a/p}
 \equiv1\pmod{p^{\nu_p(ab(a+b))}},
$$

with $J=1$ when an argument is zero. A finite proof follows by pairing $i,b-i$:

$$
 J(a,b)=\prod_{\substack{0<i<b\\p\nmid i}}\left(1+\frac ai\right)
 =\prod_{\substack{0<i<b/2\\p\nmid i}}
 \left(1+\frac{a(a+b)}{i(b-i)}\right).
$$

The reciprocal-denominator sum vanishes in complete blocks, the linear term has the required valuation, and higher terms are at least twice as divisible.

Put $R(x)=J(x,x)$. For $p\mid j$ use the exact rearrangements

$$
 U_j=(-1)^N\frac{L}{L+j}\binom{L+j}{j}C_jC_{N-j},
$$

$$
 T_j=(-1)^{N-j}\frac{L}{L+2j}\binom{L+2j}{2j}
 \frac{C_jC_{N+L}}{C_{j+L}}\binom{N+L}{N-j}.
$$

The second follows by splitting the odd product into factorials. Signs and rational prefactors agree under division by $p$. In the ratio of large to small summands, the noncentral binomials give $J(L,sj)$ and, for $T_j$, $J(N-j,j+L)$. Each has precision at least $r+2t$ because one of the three arguments, including their sum, is divisible by $p^r$ and all are divisible by $p^t$.

The central factors need joint cancellation. The factorial identity

$$
 R(x+y)=R(x)R(y)\frac{J(2x,2y)}{J(x,y)^2}
$$

makes $R(j)R(N-j)\equiv R(N)\equiv1$ for $U_j$ and $R(j)R(N+L)/R(j+L)\equiv R(N+L)/R(L)\equiv1$ for $T_j$, all modulo $p^{r+2t}$. The lower bound $2(r-t)$ on the summand now puts the termwise difference in $p^{3r}$. Combining this with the unit-index cancellation proves the tower, including $j=0,N$.

For $c=0$ only the endpoint survives. First use $M\ge0$, so

$$
B_s(N,M;0)=C_N\binom{M+sN}{sN}
$$

has scaling ratio $R(N)J(M,sN)$ of precision at least $3r$ for every $s$. Extend to negative $M=p^r b$ by replacing $b$ with $b+p^d$ and passing to the limit. This also proves the endpoint comparison used in the necessity argument for signed $m$.

### 5. No nontrivial rational deformation survives

Take $n=r=1$ and subtract the $m=0$ difference, writing the result as $E_m(c)$. For $c\in\mathbb Z_p$, the exact first possible digit is

$$
 \frac{E_m(c)}p\equiv
 \sum_{k=1}^{h}\frac{(-1)^{k-1}}k c^{p-k}C_k
 \left[\binom{m+q_k}{q_k}-1\right]\pmod p,
$$

where $h=(p-1)/2$ and $q_k=\lfloor sk/p\rfloor$. The endpoint $k=p$ cancels modulo $p^3$ by Jacobsthal, $\binom pk/p\equiv(-1)^{k-1}/k$, and $C_k$ kills the upper half. For the remaining binomial, extract the coefficient of $X^{sk}$ from $(1+X)^{mp+sk}$ modulo $p$ using $(1+X)^p=1+X^p$ in the residue ring. Formal expansion covers negative $m$.

For $s=1,2$ all floors vanish. At $p=5$ and $s=3,4$, the digit is $2c^3m$, hence $2m$ at $c=-4$. For $s\ge5$, choose a prime $s/2<p\le s$ by Bertrand's postulate, using $p=5$ for $5\le s\le9$. The $q_k$ strictly increase and $q_h<p$. For unit $c$, the polynomial has nonzero leading coefficient

$$
(-1)^{h-1}c^{p-h}C_h/(h\,q_h!)
$$

and degree $q_h$, so some $m$ breaks the tower.

Nonunits still need exclusion. For $m=0$ put

$$
A_N(c)=\sum_k\binom NkC_kc^{N-k}.
$$

If $\nu_p(c)<0$, the monic term in $A_p(c)-A_1(c)$ alone has least valuation. Around either $b=0$ or $b=-4$,

$$
 A_N(b+d)=\sum_{j=0}^N\binom Nj d^jA_{N-j}(b),\qquad A_i(b)=(\pm1)^iC_i.
$$

If $0<e=\nu_p(d)<\infty$ and $N=p^a$, the term $j=1$ has valuation $2a+e$ by the $a$ carries in doubling $p^a-1$. For $j\ge2$, the valuation is at least

$$
2a+je-\nu_p(j)-\lfloor\log_p(2j)\rfloor,
$$

which strictly exceeds $2a+e$. Thus at $r=e$ the difference of the two perturbations has valuation $2(r-1)+e<3r$, whereas the unperturbed difference vanishes modulo $p^{3r}$. Any nonzero admissible $c$ is therefore a unit at the chosen prime.

Finally, for $s=1,2$ take $p=5,m=1$. Direct expansion gives respectively

$$
E_1(c)/25\equiv2c^4+3c^3\pmod5,
$$

$$
E_1(c)/25\equiv3c^4+3c^2+4c\pmod5.
$$

Both have only the unit root $1$, namely $-4\bmod5$. Apply the perturbation argument around $-4$ to force exact equality. This proves the classification. In particular there is no nonzero 5-adic rescue for step three. The proposed value $-27/4$ gives

$$
158102485/1024\equiv15\pmod{125}
$$

at $m=n=r=1$; replacing $C_k$ by $\binom{3k}{k}$ gives $223801845/1024\equiv30$ there. The classification applies only to the fixed central factor.

## Prior art and scope

| Source | What it already supplies | Relationship to this study |
|---|---|---|
| Bala, OEIS [A363985](https://oeis.org/A363985), [A363986](https://oeis.org/A363986), [A363988](https://oeis.org/A363988), [A363990](https://oeis.org/A363990) | The recorded binomial families and congruence statements. | This study separates the two step families and classifies every rational base for the fixed central-binomial factor. |
| Matthijs Coster, [“Generalisation of a congruence of Gauss”](https://doi.org/10.1016/0022-314x(88)90108-4) and the cited supercongruence work | Classical two-term cubic congruences and Jacobsthal-type methods for Apéry-like sequences. | The relative ratio estimate is used as a classical ingredient, not as a new claim. |
| Osburn–Sahu–Straub, [supercongruences for sporadic sequences](https://arminstraub.com/downloads/pub/supercongruences-sporadic.pdf); Osburn–Sahu, [arXiv:1201.6195](https://arxiv.org/abs/1201.6195) | Proved two-term supercongruences in related sporadic families. | Those results do not by themselves classify the present deformed family or its step wall. |
| Wentao Li's [pinned challenge and account](https://github.com/VictorLiwentao/fc-palomar-proofs/blob/2329f9d4bebb30be1bb59e40476a89b44d6e034c/FCPalomar/OeisA363985/README.md) | The reflected-sum and half-block method for the first family, crediting Coster and Osburn–Sahu–Straub. | The present proof extends the mechanism to both steps, signed $m$, independent upper multiples and the necessity half of the classification. |
| DiscoCharlie's [A363986 formal solution](https://lefttosolve.com/p/oeis-a363986), with [public proof](https://github.com/lefttosolve2/open-math-agents/pull/34346) dated 28 November 2026 | A Lean solution for the case $m=2$, using a different sum with factors $\binom nj\binom{2n}{n+j}\binom{2n+2j}{2j}$. | This is important prior art for that special case. It does not settle the uniform classification here; the source was inspected without rerunning that project. |
| [Bala's separate A357508 repository](https://github.com/Govindest/bala-supercongruence) | A different OEIS problem. | Not evidence for or against this classification. |

Absence from a registry does not establish priority. The written classification above is a written argument, not machine-checked, and the universal theorem is **not yet formalised in Lean**. No novelty priority claim is made beyond the exact scope documented here.

## What the Lean file proves

`BalaSupercongruence.lean` is a Pure-Init Lean 4.36.0 module. It kernel-checks the algebraic radicand identity, conditional branch uniqueness for the two inverse square roots, block-correction arithmetic, merging of congruence witnesses, finite expansion divisibility, signed falling-binomial definitions, concrete reflected identities and sharp numerical controls. It does **not** prove the universal quantified classification theorem.

The numerical kernel controls include:

```text
signedExample:    original (-10) 5 2 (-4) = reflected (-10) 5
positiveExample:  original 10 5 2 (-4) = reflected 10 5
firstTower:       delta 2 5 2 (-4) mod 125 = 0
sharpExponent:    delta 1 5 2 (-4) = 125 * 18
wall:             delta 1 5 3 (-4) mod 125 = 85
```

Every theorem declaration in `axioms.txt` has a literal `[]` axiom list; there are no added axioms, no `sorry`, and no external Lean dependency.

## Reproduction

From this directory:

```bash
python3 -I -B verify_bala_s_wall.py
python3 -I -O -B verify_bala_s_wall.py
python3 -I -B -W error verify_bala_s_wall.py
LAKE_SERIAL=1 flock /tmp/lean_build.lock lean BalaSupercongruence.lean
LAKE_SERIAL=1 flock /tmp/lean_build.lock lake build
LEAN_PATH="$PWD/.lake/build/lib/lean" LAKE_SERIAL=1 flock /tmp/lean_build.lock lean CheckAxioms.lean
LAKE_SERIAL=1 flock /tmp/lean_build.lock lake env leanchecker --fresh BalaSupercongruence
```

The verifier uses only the Python standard library and unbounded integers. It checks reflection and splitting identities, half-block cancellations, direct small-grid evaluations, first-digit obstructions, rational deformation controls and the step wall. Expected final output ends in:

```text
grid 2430 direct matches 1296 PASS
```

The three isolated Python modes should produce byte-identical stdout. The large grid is a finite control and is not itself the proof; the proof is the elementary argument above.
