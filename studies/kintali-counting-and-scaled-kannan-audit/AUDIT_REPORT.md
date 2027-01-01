# Audit of the counting algorithm and its two transfers

In the original prose reading, no error was reported in the four selected passages. This is not a complete proof validation. The list recursion charges one publication per completed call. The indicator expansion costs local computation. Neither cost consumes the saving from the private block length. The second transfer needs a computable threshold valid on a whole tail, and a slow clock can use that threshold without computing it anew at each length.

The verdicts concern the supplied arguments. A finite test can refute a universal claim. Passing these tests cannot certify either separation. This is a mathematical audit with executable checks, without a formal verification of the separations or a timed implementation of the SAT machine.

| Seam | Source in NEXP.tex | Verdict | Decisive check |
|:--|:--|:--|:--|
| 1 | 382–836 | Prose reading; finite checks pass | Section products have independent residues. The determinant is visible before column operations. |
| 2 | 838–1062, 3054–3089 | Prose reading; finite checks pass | Zero constraints on every miss, including absent monomials, survive all merges. |
| 3 | 1064–1413, 1987–2167, 3025–3179 | Prose reading; finite checks pass | A bad field element spoils at most one projected index at a fixed point. Expanded terms need no board space. |
| 4 | 1677–1983, 2002–2167, 2618–2729, 2955–3447 | Prose reading; finite checks pass | Sorted batches preserve the output exponent. Both cutoffs can be used uniformly. |
| Supporting algebra | 1422–1665 | Prose reading; finite checks pass | The two missing colours contribute equal lower marginals. |
| Scaled Kannan | PDF pp. 1–3 | Local proposed repairs; not proof verification | The general encoding estimate and the rounding in Remark 6 need qualifications. Their effect on the stated implication is discussed in the prose, not formally verified. |

The table means only that no error was reported in the reading of the selected line ranges and finite tests passed. It does not certify the deductions at arbitrary sizes. Proposed repairs are prose arguments. Negative controls target specific weakened variants.

## Evidence and notation

- Shiva Kintali, [NEXP not contained in nonuniform TC⁰; NSUBEXP not contained in nonuniform NC¹](https://shivakintali.github.io/papers/NEXP.pdf), 25 December 2026, 44 pages (the audited source is identified in the original notes as hexagon:2612.08020v1).
- [If P = NP then SUBEXP is not contained in P/poly: A scaled-down Kannan argument (proof sketch)](https://math.hawaii.edu/~bjoern/scaled-kannan.pdf), December 2026, 3 pages; hosted on Bjørn Kjos-Hanssen’s university site. The PDF names no author, so authorship is not asserted.

Both PDFs were downloaded during the review correction and matched their originally recorded SHA-256 hashes exactly. The TeX digest and line ranges are historical records; the source TeX was not reacquired or verified in this correction. The three recorded hashes below are for the TeX, its PDF and the scaled Kannan PDF.

~~~
70fc7bdab87e4edd83dd318e198966c9aa8d964d63152f72c6586536d5688f33
d6938d963b8db01d96a4d746e9017d664ff852ce16d5da427641d7b8ef931bdc
9a722a44bda9e2394ebf8bad954cd6225e8523a9f6eb03890f66505246250c97
~~~

All numbered ranges below refer to NEXP.tex unless marked PDF. Write $m$ for the SAT input count in §9.1, called $n$ in §§2–6. Write $f$ for the fan-in cap called $m$ in §3. Write $k_r$ for the referee arity and $k$ for the circuit exponent. In §9.4 the outer length is $n$, while the SAT input count is $m=a(n)+O(\log n)$.

Hatted or masked tuples are formal variables until substitution. All logarithms are binary. Word arithmetic is exact. The circuit size in NEXP.tex:256–276 counts repeated wires. The scaled note counts gates. No unbounded fan-in circuit is being counted by the note's encoding.

## 1. Exposing products

### NEXP.tex:369–454, 594–633

The Boolean coefficient ring has independent bits $x,y,w$. Reduce powers of these bits only. The polynomial variables $Y,Z$ remain formal. A decomposition at $d$ lifts to $d+t$ by multiplying the visible part by the $t$ extra visible bits and increasing the error degree by at most $t$. Fixed linear maps in the formal coefficients preserve it.

For input bound $N_*$ padded to at least 16, $bq\ge\log N_*$ and $bq<\log N_*+b$ by the ceiling in $q$. Individual product degrees are at most $2^{b+1}-2$. There are at most $(q+1)^{bh_0}$ derivative choices. Thus the log overhead is bounded by $b+q+bh_0\log(q+1)$. The initial visible term is the masked output and its error is the mask.

On $Y^\nu$, $E_{j,S}$ vanishes unless bit $j$ is set in every selected exponent. Otherwise it subtracts $2^j$ there. With $P$ containing the later operators, the section of $E_{j,S}P$ at residue $\rho$ is $\partial^S P_\rho$. Fix all later sets, then vary $S$. The hypothesis includes **every pair** of residues of $Y_0$ and $E_{j,S}P$.

For $v=P_\rho$, the next residue is $\rho+2^j e$ with $e\in\{0,1\}^q$. On $v$, apply $\partial_i$ for $e_i=1$, and $1+Y_i\partial_i$ otherwise. This gives the new section at $Y^2$. Apply the independently chosen operators on the other factor. Expand the product before halving even exponents. No section of a product is factored.

At the next step the old $P$ is precisely $E_{j+1,S_{j+1}}P_{\rm next}$. At $j=b$ only coefficients remain. The factor $1+1/128$ follows from $\lfloor h/64\rfloor\ge h/128$. Its 128th power exceeds two. Thus at most $128b\lceil\log q\rceil$ extensions suffice, including zero for $q=1$.

Since $d'+1=2Nd+2\le2N(d+1)$, $\gamma=(2N)^{128b\lceil\log q\rceil}$ works. Both log bounds have the orders at 446 and 629, since $b,b',h_0=O((\log\log N_*)^2)$. Specialising padding bits to zero preserves the decompositions. The brief's strict $2^b<N$ is unnecessary. At $N_*=16$, $q=1$ and $2^b=N=16$.

### NEXP.tex:456–514

Read “linear in $y$” as a fixed linear form in the $y$-bits with polynomial scalars, as instantiated at 558. If coefficients were allowed to contain hidden $x,w$, first-column visibility would need its own hypothesis. No such dependence occurs here.

If $2Nd+1$ distinct bits exist, take one $\xi$ and $2N$ disjoint groups of size $d$. Choose the row-zero section containing $\xi$ at exponent $\nu$. All $m_a u_a$ are visible. In each other column the error chosen for that row makes the constant coefficient visible. The coefficient of $Z$ is either zero or $m_a$.

Taking the determinant preserves visibility. Subtracting a hidden multiple of column zero preserves its **value** by alternation over the commutative coefficient ring. The transformed entries need no visibility guarantee. Replacing $Z+\mu$ by an independent variable defines $P$. Only the first column permits degree $d+1$ in $y$, giving $2Nd+1$ overall. The unique top choice leaves row zero.

The binary expansion of $i$ shows that $[Z^{N-1}](1+Z)^i$ is one only at $N-1,2N-1$ in the stated range. Hence the visible coefficient equals

$$
[Z^{N-1}]P+\mu^N u_0\prod_{a=0}^{2N-1}m_a .
$$

Frobenius fixes each Boolean coefficient. Every exponent of $u_0$ is below $2^b\le N$ in each coordinate. Filtering residue $\nu\bmod N$ and dividing shifted exponents by $N$ leaves $\mu\xi\prod m_a$ plus an error of degree at most $2Nd+1$. This proves goodness even for $d=0$. If there are too few bits the universal test is empty.

### NEXP.tex:516–592

For $\kappa=\lfloor h/64\rfloor$, $2N=2^{b'+1}\le2^\kappa$. A pair of distinct nonzero inputs to one map is independent over $\mathbb F_2$, and different maps are independent. A directed difference therefore has Bernoulli parameter $1/4$ per coordinate. Its lower tail is at most $2^{4\kappa}(7/8)^{64\kappa}<2^{-4\kappa}$. There are fewer than $2^{4\kappa}$ ordered pairs.

Every support thus omits enough of every other support in each direction. Each family has odd size. For $0<|R|<\kappa$, the restriction equations have zero or $2^{\kappa-\mathrm{rank}}$ solutions, all nonzero. This even count is essential only on the diagonal.

In the product rule at 567, a derivative on $u$ with support $B\subseteq c$ is counted $2^{|c\setminus B|}$ times. Off diagonal, the inner derivative either repeats a coordinate and vanishes or misses $c'\setminus c$, giving order at most $h$. On diagonal, the small nonempty $R$'s cancel. The empty one leaves $\mu$ and larger $R$'s have inner order at most $h$.

The row-zero hypothesis holds for **all** sections because $|T\setminus c|\le h$. The determinant step therefore extends the order. Once all orders are available, the same product rule gives every derivative product used at 609–624. Randomness proves existence only.

### NEXP.tex:635–698

If $I\ne\varnothing$, $\mu=\lfloor|S|/\gamma\rfloor\ge32|I|$, $e=\lfloor\mu/32\rfloor$. The bad-map probability is bounded by

$$
2^{|I|+4e}(5/8)^\mu\le(2^{5/32}5/8)^\mu<1 .
$$

This follows by applying Markov to $4^{-V_0}$, then a union bound. Distance $>2e$ gives disjoint decoding balls. No efficient decoder is invoked by the compiler.

Each $a_j c_j+\epsilon_j$ is visible by a linear combination of goodness decompositions. Choose error positions $R$ in the expansion at 680. The coefficient sums the decoder on the full subcube agreeing off $R$. For $R=\varnothing$ it gives $x^I$. For $1\le |R|\le e$ it is an even number of copies of the same bit. These cancellations precede any evaluation of dependent error terms.

Every other term loses at least $e+1$ degrees, even after restoring the remainder. Indeed $32(e+1)\ge\mu+1>|S|/\gamma$. Overlapping error supports only reduce degree. For empty $I$ the term is visible. Increasing $g$ narrows the domain and relaxes the conclusion.

### NEXP.tex:702–836, 878–911

The bounds are uniform in $1\le\lambda\le m^{1/8}$. With $\ell=\lceil\log m\rceil$, $V=2^{\lceil\ell/s_0\rceil}$, $U=V^8$, the exhibited $k_r=18V^2(2\ell)^2\le V^3$ works for all lengths. The successive output bounds are $\lambda V^4$ and $\lambda V^6$. Both input maxima are below $m^2$ on the tail proved below. Padding $A$ requires $A'$ to ignore the added mask bits.

For $G=3V$, the large-$S$ case restores at most $2|T|$ degrees beyond $(1-1/V)|S|$. The small-$S$ case has an unused $i$ with $|S_i|\le |S|/G^2<|T|/G$. Substituting $\zeta_i$ as the new independent mask gives visible tuple $(v,w_i)$. Keep the error coefficients in $\psi$ to count only the explicit $v$-degree.

An unused player sees $\psi$ since its factors involve used indices only. At $S=\varnothing$ use such a player, and at $T=\varnothing$ use the referee. There are at most $B_0=2G\ell$ first steps. If all occur the last ends the branch. Hence at most $B_0$ runs of second steps of length at most $B_0$ occur, leaving $k_r-B_0^2=B_0^2\ge G^2$ on every partial branch.

The effective search takes arity as outer loop and solves each length separately. The two arrays require $\lambda^3(k_r U+U(1+U))\le3\lambda^3U^2$ bits, within 902. The independent tuple length is $(1+k_r)(1+U)\lambda$. Testing indicator columns spans exactly the required function space. Storing preimages defines a linear section. No simultaneous cartesian product over lengths is necessary.

## 2. The complete list schedule

### NEXP.tex:840–877, 913–1012

A team sees only the intersection of its members' designated views. Visibility is relative to the board already supplied. In one batch and at one subdivision path the parent teams are disjoint. A degree-$d$ monomial has a miss in at most $\Delta d$ teams. Independence of that many rows solves the coefficient constraints for **all** affected teams, even when the target coefficient is zero.

The vectors may be reused across coordinates. Greedily avoid spans of up to $s-1$ earlier rows. At most $\sum_{i<s}\binom qi2^i\le(2q+2)^s$ choices are forbidden. The difference $P_\tau+v_\tau C$ has no term missed in the parent. The common part $v_\tau C$ itself may have unseen terms. It need never be sent by that parent.

At depth $a$ write $s_a=\lfloor\Delta D_i/2^a\rfloor$. On a parent miss, the coefficients of all $y_j$ equal those in the selected $Z_j$. A term absent from the entering list is then absent in every $y_j$. A present term with more than $s_a/2$ misses in child $i'$ is selected there alone, disappears from $x$ and is excluded from $y_{-i'}$.

If selected elsewhere, the child has at most $\lfloor s_a/2\rfloor$ misses. An unselected term also meets the bound. Free interpolation coefficients can only change terms seen throughout that parent. As a negative control, with $s_a=1$ and one miss in the first child, allowing a spurious coefficient in $y_2$ for an absent term would put it in both $x$ and $y_{-1}$. Line 943 forbids this.

Compute $x,y$ formally, interpolate $A$, form its visible remainder $w$, then interpolate $A'$ and take its remainder $w_i$. The masks are entirely visible in the parent. Their degrees are at most $(2+2a)D_i,(3+2a)D_i$. The new terms above degree $D_i$ lie only in the masks. The referee sees exactly the common projections for $y,\zeta,\zeta_i$. No masks are assumed independent after substitution.

The invariant starts anew at each merge because all polynomials remain in the original formal bits with the same visibility sets. A replacement list may contain invisible high-degree terms from the preceding interpolation. Its increased degree is used in the new miss bound. There is no requirement that every intermediate list be publicly known.

### NEXP.tex:1013–1062, 3054–3089. Exact length for one padded schedule

The paper permits choices of dimensions, padding and skipped zero lists. Hence there is no canonical bit count depending on length alone. Use all $L_*$ merges, fill every array cell, keep even zero coordinates and use the following common dimension for degree $d$ on $q$ players.

$$
R_q(d)=
\begin{cases}
0&\Delta d=0,\\
1+\lceil\log((2q+2)^{\Delta d})\rceil&\Delta d>0 .
\end{cases}
$$

Use the common $\Delta\ge1$ from 3052 even when actual misses are fewer. Start with $\lambda_0=f,D_0=1$. For $0\le i<L_*$, put

$$
\begin{aligned}
j_i&=\max(1,\lfloor\log(\Delta D_i)\rfloor+1),&
D_{i+1}&=(1+2j_i)D_i,\\
Q&=k_r+(k_r+1)U,\\
I_{ia}&=k_r R_q(D_i)+U R_q((2+2a)D_i)
      +k_r U R_q((3+2a)D_i),\\
P_i&=\sum_{a=0}^{j_i-1}(k_r Q)^a I_{ia},&
\lambda_{i+1}&=\lambda_i P_i.
\end{aligned}
$$

Each child receives $x$, one $w$, all $k_r$ further masks and $k_r-1$ other selected lists. At depth $a$ there are $k_r^a$ paths of width $\lambda_i Q^a$. For each path a single common interpolation list serves the whole batch. There is no multiplier $\lfloor\sqrt q\rfloor$ in $P_i$.

The deepest child has length $\lambda_i Q^{j_i}$. The maximum needed referee input at that merge is $\lambda_i Q^{j_i-1}$. Partial concatenations have length at most $\lambda_{i+1}$. At depth $j_i$ the miss count is zero. Only the last surviving list needs publication. The exact number of bits in this call is

$$
\mathcal B(q)=q f\prod_{i=0}^{L_*-1}P_i .
$$

Every entry has one partial XOR per player. For $b_0=\lfloor\sqrt q\rfloor$, the $b_0^{L_*-1-i}$ batches at stage $i$ contribute to construction work. Their local functions remain local. Summing the referee functions gives one function of the common list for each request. There is no separate transcript for each requested truth table.

The toy run with $q=2^{32},k_r=2,U=4,\Delta=1,f=3$ checks the recurrence by expanding each position. The first three degrees are 3, 15 and 135. The replacement lengths are 3,450, 569,091,300 and 674,431,311,794,469,000. These are examples of growth, outside the asserted asymptotic application. The cutoff analysis gives an upper bound on the full product.

## 3. Gate recursion, transcript and exact counting

### NEXP.tex:1064–1172

Increase the vertex exponent for identity padding, leaving $f\le m^{1/10}$. Blank argument positions require zero shares. At nonbottom calls write $d=\lceil8B\log m/\log q\rceil$, $\kappa=rD+D-1$, $J_0=D(M-1)+1$, $a=\lfloor\log q/(2\kappa vM)\rfloor$, $|K|=2^a, |E|=2^{ar}, u=2^{\lfloor a/J_0\rfloor}$.

A nonzero polynomial of degree $d'$ has at most $d'$ roots. For the field search at 297–365 the derivative of $X^{q^r}-X$ is $-1$. Its roots form a field of degree $r$. Proper subdegrees account for at most $\sum_{i=1}^{\lfloor r/2\rfloor}q^i<q^r$ elements when $r\ge2$. At $r=1$ use a linear polynomial. Trial division costs $q^{O(r)}$ field operations.

With $a\ge\log q/(4\kappa vM)$, row capacity is $|K|^{\kappa dvM}\ge q^{d/4}\ge m^{2B}$. Player labels number $|K|^{1+\kappa vM}\le q$. Assign every such label once. The packing map uses a basis over $K$. It commutes with specialisation at $c,\beta\in K$. Evaluating at $b\in E$ can destroy injectivity, which is why polynomial equality is tested explicitly at 1181–1185.

Each player belongs to at most $J_0(v-1)$ teams for a **fixed** $S,s$. Nonzero differences only are counted. The witness to nonemptiness unpacks $H_S(s)(c,Y,Z)+(Y-b)$, valid even for $b\notin K$ because $v\ge2$. The new players may overlap. An original miss propagates to at most that many teams in one child call, independently of other calls.

### NEXP.tex:1174–1301

For equal restrictions all roots contribute, hence $z_S=a_{\zeta'}$ and $z'_S=0$. For unequal restrictions $z'_S=z_S$. Lemma 4.1 leaves just the equality indicator of whole rows times the source value. Summing gives the target. Root tuples and matching terms are counted with multiplicity throughout.

For the first sum, a common viewer of each product exists by unpacking $Y-b_S$ separately on disjoint slots at a single $c$. The viewer may depend on the source row. Sending partial XORs per key avoids requiring a common viewer of an entire key. The complement part of the key enforces the leftover $\alpha$'s, and the evaluated slots enforce all root tests.

For the second sum each retained slot difference is nonzero before evaluating $Z$. A single nonzero coefficient rules out at most $M-1$ points per slot. Since $J_0>D(M-1)$, the first simultaneous good $\beta$ exists. Now a nonzero coefficient in $Y$ excludes at most $d-1$ choices of $c$ per slot. The root condition in $E[X,Z]$ guarantees $P_S(c,b_S,\beta)=0$ for **every** $c$.

Take a surjection $K\to[u]^{J_0}$ by reading disjoint blocks of $\lfloor a/J_0\rfloor$ bits. For fixed $\beta$ a bad $c$ hits just one index $l$. Discarding a whole team if even one member is bad costs at most $D(d-1)$ teams per occurrence. For every other team the equation $f_j(Y,\beta)=s_j(c,Y)$ puts every member in every required source team.

Thus each source team's intersection view is contained in that projected team's intersection view for the share in question. Recursing down to the original viewer uses the same already supplied prefixes. Grouping targets by the specialised row is enough at this stage.

For the product of indicators for a **single** row, prescribe the full tuple of projected indices, choose the simultaneous preimage $c$ and put $f_j(Y,Z)=\zeta_j(c,Y,Z)$. This choice realises all the point conditions together with degree $<M$. Arbitrary interpolation of $J_0$ unrelated prescriptions in $Z$ would fail the degree bound. The argument requires no such operation.

### NEXP.tex:1303–1413, 3091–3165

Let $\delta=1/64,\theta=1/(1000(h+1)), A_0=8B+1$. Since $d\log q\le A_0\log m$, the three counts before fixed slot, matching and point factors satisfy

$$
\begin{array}{ll}
|K|^{rdvM}&\le m^{A_0/(2D)},\\
|K|^{(D-1)dvM}|E|^{D+DdM}&\le m^{\delta+A_0/(2r)+A_0/(2v)},\\
|K|^{\kappa dv}&\le m^{A_0/(2M)} .
\end{array}
$$

Use $(D-1)/\kappa\le1/r$, $rD/\kappa\le1$ and $|E|^D\le q$. All four fractions are at most $\theta$. The gate-call count is bounded by a computable constant times $m^{h\theta}$. Bottom calls in the same forest share one list protocol.

For an exact schedule write $\mathcal A$ for all nonbottom calls, $\mathcal D$ for bottom calls, $N_c$ for the number of occupied keys including matching and root tuple at call $c$, and $\mathcal P_c$ for the occupied point and projected-row groups. Choose a full $q_c$-sender partial sum for each key and argument and pad every list as in §2 of this report. Then

$$
 p=T+\sum_{c\in\mathcal D}\mathcal B(q_c)
    +\sum_{c\in\mathcal A}\left(q_c f N_c+
      \sum_{g\in\mathcal P_c}\mathcal B(u_c)\right).
$$

A team sender is represented by one original player. The protocol is deterministic on every prefix. Every other transcript fails at its first disagreement. Checking the final XOR selects the unique consistent transcript exactly on output one. This proves the integer identity, including the case of zero satisfying transcripts.

There are $2^{J_0 f}u^{J_0}$ possible local products per row before zero removal. Since $u^{J_0}\le |K|\le q$, the log cost is at most $J_0m^{1/10}+\delta\log m$. The looser $q^{J_0}$ in 3141 is harmless for fixed parameters. This work never multiplies the bulk table pass. The referee arrays give the largest local exponent of $3/8$.

### NEXP.tex:1987–2167

The identity $a+b+c=(a\oplus b\oplus c)+2\mathrm{Maj}(a,b,c)$ holds for all four sums. In each round the total remains at most $d<2^{\lceil\log(d+1)\rceil}$, so a shifted carry cannot overflow. For $k'=k-\lfloor k/3\rfloor$, $3(k'-2)-2(k-2)=k\bmod3-2\le0$. Final ripple addition and comparison take logarithmic depth, including fan-ins one and two.

Balanced binary AND and OR, explicit constants for nullary gates and bounded-depth majority replacements give logarithmic depth for fixed $A,H$. Expansion of depth $D_0$ has at most $2^{D_0+1}-1$ vertices.

Grouping $g=\lfloor\log m/10\rfloor$ levels gives fan-in $\le2^g$, height $\le\lceil D_0/g\rceil$ and construction cost $2^{O(m^{1/10})}\mathrm{poly}(m)$. Repeated variables cause no independence assumption on evaluation.

Put $s=\lfloor\sqrt m\rfloor,T=2^{\lfloor\log m/64\rfloor},L=\lfloor(m-s)/T\rfloor,e=m-s-TL$. Then $0\le e<T$, $m^\delta/2\le T\le m^\delta$, $L\ge m^{63/64}/2-1$. For $b=s+p\le2\sqrt m$, $T^{11}b\le2m^{43/64}$. At $m\ge2^{64}$ the exponent gap $20/64$ gives a factor at least $2^{20}$, enough for $L\ge2^{16}T^{11}b$.

For fixed $u$ of length $e$, the index includes both $z$ and the proposed transcript. Each local table omits a full block. The count at each $x,u$ is at most $2^s\le2^b<M_0=2^{b+2}$. Take least residues before summing over $x,u$. A global modular accumulation could wrap. An integer accumulator of $m+1$ bits suffices.

Across all $u$, the number of entries is $T2^{m-L+p}$. Even after copying the schedule and evaluating each check, $L\ge s+p+\sqrt m+\log T$ on this tail, so tabulation fits $2^{m-s}\mathrm{poly}(m)$.

The batch algorithm runs $2^e$ times at cost $2^{TL}\mathrm{poly}(m)$ each. The input conversion and one compilation also fit. No general polynomial simulation of the entire exponential computation is being charged.

## 4. Table passes, witnesses and uniform cutoffs

### NEXP.tex:1677–1871. Algebra and admissibility

The detailed finite identities and independent proofs are in THEOREM_AND_LEAN_BLUEPRINT.md. At $K=1$, invert each visible cube, embed coefficients at their original position sets and aggregate equal keys before completing the cube once. There are at most $2^{a+l-s}\le2^l$ input coefficients. Filling every cube separately to $2^l$ would lose the bound.

For internal nodes $D=64(a+1),d=2D,r=d-1$. The Hamming estimate is $2^{m/4}(3/4)^m\le2^{-m/8}$ since $8\cdot3^8<4^8$. Greedy code search excludes a fraction at most $2^{a-D/8}<1$. One choice per pair gives directed differences of size at least $D/4$. The failed selector fraction is at most $2^{2a-D/4}<1/2$, leaving $2^r$ choices.

For suffix codes, $r=128a+127\le256a$ and $(s-r)/8\ge2016a>r+a$. A union bound over $2^{r+a}$ tests works simultaneously for variable $E_\lambda$. The search exponents $D+2a,d+2a,l+r+a$ are all at most $Kl$, since $l\ge s\ge2^{14}a,\ K\ge2$. The last exponent includes rescanning earlier strings and all omission sets.

Fix the other $K-1$ prefixes. For every selector, the suffix decoding is a permutation. The left and right calls preserve at least $s-r$ omissions. The correction call retains at least $(s-r)/4$ common positions because the code bits differ there. The rejected indices, including nonzero padding in the shorter calls, use zero factors with the whole word omitted.

### NEXP.tex:1873–1983. Branch and tape costs

From $a'=a+2r$ obtain $a'+1\le257(a+1)$. Unrolling $s'=(s-r)/4$ gives

$$
4^is_i\ge L-128(b+1)(1028^i-1)/1027
\ge L-b\,1028^i\ge L/2.
$$

Here $b+1\le2b,\ i\le t,\ 1028<2^{11}$. Dividing by $a_i\le 2b\,257^i$ gives $s_i/a_i\ge L/(4b\,1028^i)\ge2^{14}$. Lower bounds may be rational since actual masks have integral size. This proves the premise for each next step without circularity. For $t=0$ use the leaf directly.

For $Q_0=2^{Kl}$, the ratio of child output volume to parent volume is

$$
2^{(K-1)r}(2\cdot2^d+2^r)2^{K(l-r)-Kl}
=2^{-r}(2\cdot2^{r+1}+2^r)=5 .
$$

The convolution multiplier before polynomial costs is only $2^{d-r}=2$. Also $K'l'=K(l-r)\le Kl$. The total output volume is at most $(5^{t+1}-1)2^{TL}/4$, a polynomial factor in $T$ times $2^{TL}$.

At each node the factors have at most $K2^{a+Kl-s}\le KQ_0$ entries. A node key can retain the full ancestor path in $O((t+1)TL)$ bits. Local addresses, selector codes, masks, destinations, ranks and multiplicities have polynomial width in $TL+\log M_0$.

Two parent requests suffice per valid child entry. Complete omitted child coordinates by zeros before decoding and erase omitted parent positions in the lookup keys.

The join order is by source, duplicating one buffered value for repeated requests, then by destination. Duplicate keys in a sum are reduced by addition.

Run doubling on two input and two output tapes takes $O(1+\log V_{\rm rec})$ passes, including rewinds linear in tape volume per pass. Width, counter length and $\log V_{\rm rec}$ are polynomially bounded. Tapes may be reused across levels with a further $O(t+1)$ scan factor.

Generate child descriptions once. Join each index with its omission and permutation data before expanding visible assignments. In reverse, do each coordinate transform in batches using the previous array as source. A common pass can skip omitted bits per record.

The $2d+1$ ranks, polynomial multiplications and all transforms add polynomial factors. Binary modular arithmetic has polynomial cost even for a composite modulus. This accounts for a fixed tape count without constant-time indexing.

### NEXP.tex:2175–2612. Dependencies of the easy witness steps

* Lines 2188–2216 use one copy of previous reachability. Choosing a midpoint before the universal selector forces the same midpoint on both halves. Equality pads shorter paths. With $s$ configuration bits a halting deterministic computation cannot repeat a configuration.

* Lines 2218–2261 use degree at most matrix length initially. Multilinearising other variables does not increase it. Each elimination at most doubles degree from one. With $D_0\ge2$, $q>3D_0J+1$ gives $JD_0/q<1/3$ for the first repair of a false claim. Each sample follows the message. The verifier reveals only previous coins to the strategy.

* Lines 2263–2290 need only depth-first evaluation with polynomial stack, then $D_0+1$ interpolation points when there is a round. The common query length includes the instance. Time to halt in polynomial space is at most exponential in a polynomial, so the conditional strategy circuit can be fixed before the coins.

* Lines 2295–2346 take exhaustive search when $m_0\le\ell_0+1$. Otherwise set $\epsilon=1/(100(m_0+1))$ and $Q$ the next power of two at least $10^6(\ell_0+1)\epsilon^{-4}$. Here $m_0$ counts random bits. Squared character correlations sum to one. Thus each list has at most $\epsilon^{-2}$ entries and the fraction containing the truth is at least $\epsilon/(1-\epsilon)\ge\epsilon$.

* Lines 2348–2379 use pairwise independent nonzero curve samples since the determinant is $t_1t_2(t_2-t_1)$. Variance is at most $Q$, and the failure probability is at most $16/(\epsilon^2Q)$. For $D=2\ell_0,W=\lfloor\epsilon Q/4\rfloor$, $W\ge\epsilon Q/8$. The rectangle of monomials contains more than $W^2/(4D)\ge\epsilon^2 Q^2/(256D)>Q\epsilon^{-2}$ unknowns.

* Lines 2381–2404 divide out the maximal common power of $t$. For multiplicity $e$ at the chosen root, substitution gives the $Z^e$ coefficient order $e$ and higher coefficients order $>e$.

  Normalisation cannot increase special-fibre degree past $e$. The total degree across a level bounds the next number of children. Even constant nonzero specialisations cause no branching. Test the original identity after $D+1$ choices.

* Lines 2406–2444 use the bijection at fixed nonzero $t_0$ to make the curve independent of $t_0$. The list uses only the curve and predictor. Collision costs at most $W/(Q-1)\le\epsilon/2$. With the variance term the sum is below $1/10$. At $h=4(\ell_0+1)$ the all-input failure bound is $2^{\ell_0}(16/100)^{\ell_0+1}<1$. This yields one fixing for all inputs.

* Lines 2446–2500 give $\ell_1=(\ell_0+1)\log Q$, $q_0\in[\ell_1,2\ell_1]$, $d_0\le\lceil\log(m_0+1)\rceil<\ell_1$. Each earlier bit needs a table of length at most $2(m_0+1)$. Fixing the outside seed and suffix preserves a signed hybrid gap $>1/(3m_0)>\epsilon$. A fixed tie bit attains at least the fair-tie average. Reconstruction contradicts hardness.

* The seed universe has at most $2\ell_1^2$ bits. Scans of $2^{\ell_0}$ entries fit the exponent in (6). A seed acceptance fraction at most $2/3$ suffices because the test demands acceptance on every seed.

* Lines 2515–2548 normalise lengths with padding and offsets. Take $c>\max(2a+4,d)$ before the universal language's circuit exponent $e$. A fixed machine and advice leave $N=O(n)$ for all data. At $n=0$ the formula $(n+1)^a=1$ cannot pad arbitrarily long fixed witnesses. Treat that length separately, as allowed by the finite exception argument at 2529.

* Lines 2550–2574 compare $O(K_n\log(n+K_n))$ with $2^n$. The first missing table is zero or follows a represented predecessor. Keeping the predecessor and the rightmost zero suffices to enumerate and compare candidates in polynomial space.

* Lines 2576–2612 choose the hard language, protocol, polynomial reconstruction threshold and finally the bad-length exponent $k$, in that order. One advice instance must have **every** accepted witness hard.

  An accepting witness and the honest strategy suffice on yes-inputs. Every strategy fails on no-inputs. The seed exponent $O((n+1)^{2a}\log^2(n+2))$ fits the earlier cap irrespective of the fixed polynomial degrees.

### NEXP.tex:2618–2942. Local traces and exponential transfer

Accepting halts can stutter. Rejecting halts cannot continue. Legal chronological records fix the starting state, head positions, transitions, adjacency and final acceptance. A tape record includes its immutable time stamp and the old and new symbols. Use one shared array per wire layer, so the output records of one stage are the next stage's input records.

The $2m$ stages run up and down the bit positions, including the repeated middle bit. Pair input and output labels on bit zero. The degree-two bipartite multigraph decomposes into even cycles including parallel-edge pairs. Alternating colours route one edge per pair through each half, reducing to $m-1$. At one wire there are no stages. Extra switches can pass straight through.

Every switch checks both whole records with the same settings bit. Thus the sorted list is a permutation. Times are fixed and unique, and a read is the initial symbol or the write immediately preceding it at that address. This gives chronological soundness by induction. No future write or omitted address can help. A true trace routes its sorted order, proving completeness.

At horizon $2^m$, witness size is $2^m\mathrm{poly}(m+n+2)$. Each test uses one $m$-bit wire or time field plus $O(\log(m+n+2))$ tag and layer bits. Address computation, neighbour checks and record comparisons are polynomial. Unused test indices pass. The sequential verifier may scan the whole witness per query and still costs $2^{O(n)}$ for $m=n+c_M$.

At 2756–2821 the guessed witness supplies a circuit for bits. The gate-value language is fixed in P. Its assumed circuits provide a helper for every legal guess without increasing the number of index inputs. Testing all local gate identities forces the helper by topological induction. Unsatisfiability of the OR of violations and the output is therefore the required universal test.

The index width $\mu=n+O(\log n)\ge n$ gives time $2^{n-\sqrt n+O(\log n)}\le2^{n-\lfloor n^{1/3}\rfloor}$. Interpreter overhead is allowed for setup and local work. The exponential batch procedure uses the fixed tapes directly. The description constants depend on the simulated machine. The tape count and alphabet need not.

At 2861–2931 the schedule $\nu_2(i)$ repeats every code arbitrarily late. Saturation at $n+1$ preserves endpoint equality. Interior simulation costs a polynomial times $2^{n+1-\lfloor(n+1)^{1/3}\rfloor}=O(2^n)$ even with that factor. At the right endpoint the histories number at most $2^{2^{a_i+1}}\le n$. Agreement propagates along the interval and contradicts complementation at its end.

### NEXP.tex:2955–3052. Constructing a tail

Computability here means a terminating algorithm on $k$ giving a bound for **all** larger $m$. An observed successful length would be insufficient. The following is one conservative implementation of the estimates. It gives a compact descriptor. The first useful length may be far smaller. The function descriptor in audit_seams_3_4.py returns the integers up to $z$.

For $m\ge2^{20}$, group size is at least $\log m/20$. Since $\ell\le2\log m$, $h=40(k+1)$ suffices. The expansion has at most $2^{k+1}m^k$ vertices. Require $m^{B-k}\ge2^{k+1}(h+2)$ for $B=4(k+1)$. The following definitions round only where indicated.

$$
\begin{aligned}
 A_0&=8B+1,\quad r=v=M=1000(h+1)A_0,\quad D=2^{\lceil\log r\rceil},\\
 \kappa&=rD+D-1,\quad J_0=D(M-1)+1,\quad \beta=8\kappa vM J_0,\\
 E_0&=128\beta^{h+1}=1/\eta,\quad d_*=1+8BE_0,\\
 \Delta&=\max(1,(J_0v)^h,Dd_*),\quad L_*=1+4(B+1)E_0 .
\end{aligned}
$$

Define $\mathrm{bits}(x)=1+\lfloor\log x\rfloor$ for positive integers. Use the following extra slack in the descriptor.

$$
\begin{aligned}
 A_d&=\mathrm{bits}(\Delta)+4,\\
 R&=2^{16}+L_*+A_d+h+B+\kappa+J_0+d_*+E_0,\\
 C&=R^{16},\quad e_0=\max(64,4E_0),\quad\varepsilon=1/e_0,\\
 z&=\max(2^{40},(128Ce_0)^2),\qquad H_0(k)=2^{2^z}.
\end{aligned}
$$

I chose these extra constants to make the estimates in Lemma 9.1 explicit. Below, $X=2+U+\ell$ and $w=\log\ell$. If $m\ge H_0$, then $w\ge z$. This also implies $X>R$. All comparisons use increasing lower bounds on this tail.

For $4\le x=\log\max(16,N_*)\le2\ell$, put $t=1+\log x$. Then $b\le t^2,\ q+1\le x,\ b'+1\le 2t^2$. The overheads at 2985, including four bits for small inputs, are both at most $2^{16}(1+\ell/w+(1+w)^5)$. Indeed $q\le1+x/\log x,\ x/\log x\le2\ell/w,\ t\le2(1+w)$. The larger derivative term costs at most $256t^5$.

Dividing by $\ell/\sqrt w$, the $\ell/w$ term contributes at most $1/16$. The other terms together are bounded by $2^{18}(1+w)^6/2^w<1/16$ for $w\ge2^{40}$. For instance $6\log(1+w)\le w/2$ there and its right side increases faster. Both overheads fit $\log V\ge\ell/\sqrt w$. Also $72\ell^2\le V$.

Since $s_0=\lfloor\sqrt{\lfloor w\rfloor}\rfloor\ge\sqrt w/2$, $\log X\le64\ell/\sqrt w$. Thus $C\log X\le\ell/(2e_0)\le\varepsilon\log m$. This gives $X^C\le m^\varepsilon$ and $V\le m^{1/16}$. In particular $m^{1/8}V^3$ and $m^{1/8}(1+V^4)$ are below $m^2$.

At the root $T\ge m^{1/128}$. If $\log q\ge4\kappa vM(J_0+1)$, the floors lose at most half of either real exponent at 3037–3041, using $\lfloor\lfloor y\rfloor/J_0\rfloor=\lfloor y/J_0\rfloor$. Thus $|K|\ge J_0$ and both child populations are at least $q^{1/\beta}$, at most $q$.

Now $\eta\log m\ge4\kappa vM(J_0+1)$ holds since $2^z$ exceeds $4E_0\kappa vM(J_0+1)$. Induct through at most $h+1$ transitions, giving $m^\eta\le q\le m^\delta$. Then $d\le d_*$, child misses grow by at most $J_0v$ per level and projection misses are at most $Dd_*$. These justify $\Delta$ and the interpolation calls.

### NEXP.tex:3054–3181. Bounding the entire recursion

The merge side is at least $m^{\eta/4}$ because $\lfloor\sqrt q\rfloor\ge\sqrt q/2$ and $m^{\eta/4}\ge2$. Hence $L_*$ coordinates accommodate $m^B$ lists. No list count scales with the number of possible truth tables.

For every $i\le L_*$,

$$
 D_i\le2^{(A_d+i)^2},\qquad j_i\le2(A_d+i)^2\quad(i<L_*).
$$

Indeed $j_i=\mathrm{bits}(\Delta D_i)$, and $1+4t^2\le2^{2t+1}$ for $t=A_d+i\ge5$, proving the induction. Consequently every interpolation uses $s\le2^{2R^2}$ and at most $2+s(\ell+2)$ coordinates. The degree used for the last mask at $a=j_i-1$ is $D_{i+1}$, included in this estimate.

In the exact recurrence $Q\le (1+U)^2\le X^2$, $k_rQ\le X^3$, $I_{ia}\le X^{3R^2}$. Thus $P_i$ and $Q^{j_i}$ are each at most $X^{16R^2}$. Even the largest intermediate length is at most $f X^{16R^3}$. Teams of size $k_r^{j_i}\le X^{2R^2}\le m^{\eta/4}$ fit beside $b_0\le\sqrt q$ lists. Also $m^\eta>\Delta D_{L_*}$, ensuring a final viewer.

There are at most $2^\kappa$ slots and $2^{\kappa D}$ matchings, even counting order. The constants from the $h$-level call count and all public group counts together are bounded by $2^{10R^3}$. With $(h+2)\theta<1/100$, the exact publication sum therefore gives

$$
 p\le m^{1/10+2/64+1/100}X^C .
$$

Using $\varepsilon\le1/64$ gives exponent at most $0.156875<1/3$. Intermediate lists have exponent at most $1/10+1/64<1/8$. For fixed $k$ the entire multiplier $X^C=m^{o(1)}$. When $k$ varies along the slow clock the explicit inequalities still suffice without assuming uniform little-oh in all $k$.

For clarity, the following work accounting specifies how much slack the descriptor allows. Use counter loops over tuples, lists of nonzero monomials with bit-set labels, dense truth tables for the referee and point indicators, and elimination by ordinary row updates. Sort or scan for lookups. The bounds are operation bounds for these implementations, independent of machine instruction numbering.

1. A structural enumeration, including a list of all monomials or a vector search, fits $P=m^{2^{R^5}}$ records. There are at most $m^{L_*}$ padded lists and $2^{\kappa D}m^{2B+2}$ product occurrences per call up to a point factor $J_0$.

   Taking the latter count plus $m+1$ to power $2^{R^2}$ still fits $P$. Spans can be enumerated as ordered lists of at most $s$ earlier rows with coefficients, within $(2q+2)^{s+1}$.

2. The field searches use a pair of monic coefficient loops and polynomial division. Enumerate matching tuples, then solve the incidence system by elimination, avoiding a search over all subsets of the unknowns. Dimensions are below $P$. Each mask multiplication needs pairs of monomials, and collecting equal labels needs only scans. No powerset of the set of monomials is used.

3. Put $W=2^{m^{3/8}X^6}$. The bounds $3\lambda^3U^2,\ (1+k_r)(1+U)\lambda+\log(k_r+1)$ on log sizes and $J_0m^{1/10}+\log q$ for local products each fit $\log W$. Also $P\le W$ because $R^5\ll w$ and $2^{R^5}\ell\le\ell^2$. Enumeration of all arrays is a loop over candidates, with a separate elimination per candidate.

4. One can bound a local stage and its requests by $W^{R^2}$. For example, separate the loops for calls, rows, slot or root tuples, paths, coordinates, monomials, row candidates, matrix entries and truth assignments. Each ranges over a list just bounded by $W$, including whole tuples. A row update uses pivot, row and column scans. Linear composition uses assignment, summand and coefficient scans.

5. More explicitly, allow 32 such indices for a structural pass, 16 for a table pass and 16 more for scans and joins over either array. Even 64 nested indices, data of width $W^{64}$, and a fourth power for copying and fixed-tape arithmetic fit $W^{R^2}$. The variable-length enumerations already have tuple bounds in steps 1–3. Use serial iteration and store the completed structural data before evaluation.

6. Along a request path there are at most $h(2+\sum_i(j_i+1))+2<8R^4$ stages. Supplied prefixes prevent a recursive replay of earlier broadcasts. Raising the per-stage bound to this depth plus two covers all nested requests and message positions. Its log is below $m^{3/8}X^C$ since $X\ge2$ and $C=R^{16}$. This exponent has power at most $3/8+1/64=25/64<1/2$.

For a literal tape-step cutoff one can retain the overhead constants instead of absorbing them silently. For the bulk procedure at 1930–1982 count polynomial loops on record widths, rank counts, run counters, levels and tape passes, multiplying bounds under nesting and adding under concatenation.

A level has volume at most $5^t2^{TL}$. Charge **linear** volume per pass. This yields a computable coefficient and degree, say $c(k)(m+2)^{d(k)}$, in front of $2^{m-s}$.

A constructive way to obtain a whole-tail guard for any such coefficient and degree is to find $v\ge64$ with

$$
 \lceil\log(1+c)\rceil+d(v+2)+3\le2^{\lfloor v/2\rfloor-2}
$$

for both $v,v+1$. At increments of two the right side doubles while the left grows by at most that factor. For $2^v\le m<2^{v+1}$ the right side fits $\lfloor\sqrt m\rfloor-\lfloor m^{1/3}\rfloor$. This proves the required tail by a terminating integer search. The same guard absorbs any fixed initialisation and tape encoding factors by increasing the coefficient.

### NEXP.tex:3183–3233. Avoiding self-reference

Use a preliminary program computing $H_{\rm pre}$, the maximum of $H_0$, the bulk guard and the elementary length guards. Encode powers compactly if desired. Set the SAT routine to time out this program after $m$ simulated steps, and use exhaustive search on timeout, below the returned threshold or outside the size and depth bounds. This spells out the small-length branch implicit at 3185–3186.

Run that preliminary program to completion separately in the threshold generator and count its steps $\tau(k)$. Return $H(k)=\max(H_{\rm pre}(k),\tau(k),H_{\rm overhead}(k))$, with the last guard from the preceding dyadic test for the augmented costs. Only the preliminary program runs inside SAT. It never asks for its own runtime. There is no need to search for the last failure of an algorithm.

For the displayed descriptor, $z$ is computed with integer powers and products in time polynomial in $k+\mathrm{bits}(z)$ by school arithmetic. Writing $H_0$ in binary takes at least $2^z+1$ symbols and polynomial time in that output length.

Comparing $m$ with a compact threshold uses the binary length and exact power comparisons. The paper supplies no small practical bound on $\tau$. The Python suite computes only the compact descriptors.

In the slow clock, simulate just $n$ steps of the generator and count only fully printed pairs. Testing eligibility with saturated powers and binary search costs polynomial time in $n$. For each fixed $j$ printing eventually completes, and both eligibility tests then hold permanently. Hence $J(n)\uparrow\infty$. The default $J=1$ covers a finite initial segment without a SAT guarantee.

For all large $n$, $2^{\sqrt{\log n}}-1\le a(n)=\lfloor n^{1/J(n)}\rfloor\le n$, $a=n^{o(1)}$, and $\log n<J\log(a+1)$. The root may fall at a jump of $J$, but $a(n+1)\le a(n)+1$. Any fixed power of $\log n$ is $o(a^\epsilon)$ for every fixed $\epsilon>0$, by comparing logarithms.

### NEXP.tex:3240–3447. The second transfer

Fix the universal machine language before choosing the hard language. On total length $N$ the simulated cap is $2^{a(n)^6}$ with $n\le N$. For every fixed $\epsilon>0$, polynomial simulation costs exponent $O(N^{\epsilon/2}+\log(N+2))$ eventually, including bounded data lengths. The conditional circuit exponent $e$ therefore applies after fixing any one machine and advice in an $O(n)$-length encoding.

The honest strategy uses the unconditional polynomial-space part of Lemma 7.1. In the wrapper at 3282–3297, reject a malformed length, nonzero suffix or uncovered query.

Unary $n$ permits computing $J(n)$ before trusting the declared length. For fixed $d,\epsilon$, $P_n^{\epsilon/2}=n^{\lceil\sqrt J\rceil\epsilon/2}$ eventually exceeds $n^d$ by an unbounded factor. This places the padded language in NSUBEXP.

For any fixed circuit constant $c\ge1$, once $J\ge(4c)^6$, $c\lceil\sqrt J\rceil+1\le \lceil J^{2/3}\rceil$. The added unit absorbs a fixed multiplicative constant at large $n$. Thus fixing the headers and suffix gives the bound $B_n=n^{\lceil J^{2/3}\rceil}$. Compute its exponent as the least $b$ with $b^3\ge J^2$. No real approximation or strategy advice is required to enforce this bound.

Writing $B_n$ in binary costs $O(1+J^{2/3}\log n)$ bits and polynomial time in that length. Guessing and parsing a circuit costs $\mathrm{poly}(n,B_n)$. Its acceptance circuit has size $S=n^{O(J^{2/3})}$, and the number $m_0$ of random bits stays polynomial in $n$. The unpadded protocol determines the randomness before the strategy is evaluated.

The fixed reconstruction polynomial at $(2a,m_0,S)$ is bounded by $n^{c'\lceil J^{2/3}\rceil+O(1)}<n^J$ eventually. This second absorption uses $J^{1/3}\to\infty$. At bad lengths every accepted table suffices. Witness checks cost $2^{O(a)}$, and the log of seed-test time is $O(a^2\log^2(n+2)+J^{2/3}\log(n+2))=o(a^6)$. This fits the earlier universal cap including the guesses.

Honest proofs accept all coins on yes-inputs. Every guessed proof fails the seed test on no-inputs. Fixing the bad instance as advice yields $O(n^e)$ circuits on infinitely many lengths against a lower bound $(n+1)^{e+2}$ at every large length. This proves the eventual small-witness conclusion without a uniform algorithm for finding the honest circuits.

At 3349–3398 the trace verifier fits $2^{O(a)}$, with room to pad to $2^{2a}$. The SAT arity $m\ge a$ includes only $O(\log n)$ extra test bits. Guessing bounded helpers and balancing the OR gives size $n^{O(J)}$ and depth $O(J\log n)$. Since $\log n\le 2J\log m$, these become $m^{O(J^2)}$ and $O(J^2\log m)$. Eventually $J^3$ covers both and $m\ge a\ge H(J^3)$.

Setup has exponent $O(J\log n)=o(a^{1/4})$. SAT costs exponent at most $a-a^{1/3}+O(\log n)$. Their sum fits $2^{a-\lfloor a^{1/4}\rfloor}$. The integer function $x-\lfloor x^{1/4}\rfloor$ increases by zero or one per step, so $t(n+1)\le2t(n)$ even when $a$ falls. The delayed diagonal interior and endpoint still fit $O(2^a)$. Repeated late intervals give the same contradiction.

## Scaled Kannan cross-check

The proof and corrected bounds appear in THEOREM_AND_LEAN_BLUEPRINT.md, §C. On page 2, Lemma 4, the number of inputs can grow independently of the unary size budget. With $m=2^{s^2}$, even naming all projections requires worst-case length at least $s^2$. Adding the input-address width keeps verification polynomial in the explicit table length.

On page 3, Remark 6, the first integer example satisfying $n\le s\le2^{n/2}$ with nonintegral $2\log s$ is $n=s=5$. The ceiling gives five input bits and 32 table entries. Both issues are local. They do not affect the threshold in Theorem 1, where $s$ is a power of two. The script checks both controls.

## Reproduction and limits

Run the following from the deliverable directory. The three Python files use the standard library. The runner executes serially with the active interpreter flags and rejects removable checks in the syntax tree.

~~~
python3 -I -B run_all.py
python3 -I -O -B run_all.py
python3 -I -B -W error run_all.py
sha256sum -c SHA256SUMS
~~~

* The first file tests all small monomial basis pairs, actual visible-column spans, all $y$ assignments for five determinant families with $N=2,4$, directed differences of fixed sampled linear maps, and all low-order error masks for five codes up to permutations of equal columns.

  Its examples of interpolation vary the solutions on two teams. A second example uses four teams and explicitly forms both masks, testing all child monomials.

* The second tests projected differences over eight elements, packing over four, exact parameter inequalities, the pairing volume on 10,400 internal nodes along parameter paths, repeated sort keys, switch reachability through eight wires, and all $2^{12}$ four-step tape histories on two cells. Its mock printing thresholds test clock jumps only. The scaled check covers 4,089 dyadic intervals.

* The third tests entire finite vector spaces by ranks and basis coefficients as well as explicit assignments. Its pairing examples reduce prefix and code lengths to exercise the algebra. The large asymptotic selector constants are checked separately. None of the programs instantiates the full referee compiler at the guaranteed cutoff.

On Python 3.14.8 the final serial run took 5.49 seconds with isolation, 3.31 seconds with optimisation and 3.13 seconds with warnings as errors. These are measurements on the audit host. The checks ran on CPU. The mode-independent totals include 4,240 determinant evaluations, 98,440 Boolean matching assignments and 24,832 recursive table entries over the common modulus.
