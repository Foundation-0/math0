# Exact tests for digit rectangles, line parity and spectral lifting

## Conclusions and scope

The binary classification is rigid for ordinary zero-padded digit languages. At the first width that departs from free binary or the golden-mean language there is a cutoff where count and peak differ. Later isolated equalities remain possible. A separate argument classifies infinite Ostrowski charts. The eight numerical hit counts extend to exact classifications over all cutoffs.

For line parity, every noncentral affine involution in every dimension at least two occurs. Central inversion fails even with arbitrary changes on a hyperplane through its center, provided some point remains outside. The 34-point construction and size bound $16d-14$ for all $d\ge3$ are reused from [#375](https://github.com/Foundation-0/math0/pull/375). Arbitrary groups have an exact realization criterion at each cardinality, with extra exclusions for large rotation groups. A size-independent list of all admissible higher-dimensional representations and the unrestricted three-dimensional minimum remain open here.

The triangle uses vertex gauges. Independent edge phases can change the answer. The sign obstruction is an actual coboundary. A signed triangle realizes each of its coordinates. The same calculation gives a nearest integral Walsh image formula. The arithmetic generators still require a separate congruence.

### Evidence ledger

I read the four `FINDINGS.md` files and the following five full primary texts directly. The labels below locate input results and are used throughout.

| Input | Direct location and use |
|---|---|
| Rectangles | Zeckendorf maximal-count bijection study, Theorems 1 and 2, chart definitions and reflected rows. Problem 5.1 central-symmetry and anti-prior chart study, especially `frontier`, `deficit`, `prefix_optimum`, `diagram`, `common_break` and `maximal_duality`. The path result is an input. |
| Lines | Problem 5.1 central-symmetry and anti-prior chart study, off-plane proposition, slope equation and cube reductions. The point list and adapted enumeration sources are in [census](census/). |
| Spectra | Walsh/Reed-Muller sign-lifting and Holonomy twist seams study, sections 1-3 for the analytic inputs and sections 4-5 for the branch and sign results. The quotient identification already appears explicitly in section 5.2 of that study. |
| Gold | Golden-ratio keystone continuum study, polynomial, two-state operator, propagation, return grid and chord certificate. |

For each table below, T1 asks what new inference was made, T2 names the map and its type or a counterexample, T3 attacks the scope and T4 identifies what is still missing or what proves sharpness. The tables and proofs belong together. Each stopping criterion is relative to the hypotheses shown.

## 1. Cutoffs and first departures

| Layer | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| 0, observed hits | Compute two different functions of a graph | Intersections count closed neighborhoods, areas multiply two sizes | Include one-sided closures, exclude them from the peak | Frequencies alone stop nowhere |
| 1, path | Charge adjacent sites and derive a Gram minor | A matching maps to occupied sites | Cropping preserves a top singleton peak | Still need necessity outside paths |
| 2, binary necessity | Force disjoint support partitions or cyclic colorings | Restrict to singleton subrectangles, or decorate the two endpoints | Allow nonhereditary restrictions on the interior | First missing width gives a finite witness |
| 3, other digits | Split closures by top maxima, or duplicate the zero row | Restrict common neighborhoods to old labels | Arbitrarily late changes of continued fraction, all metallic parameters | Exact iff and full cutoff exceptions below |
| 4, transfer | Detect a discarded bit by one row | Projection to a low residue ring and inclusion of representatives | All table widths, and a separate fractional carry test | One product witnesses every failed mask |

### 1.1 Conventions

Write $C(N)$ for the number of ordered inclusion-maximal rectangles and $P(N)$ for the largest area with both side sizes at least two, zero when absent. Inputs are the first $N$ words in increasing order, including zero. The digitwise sum must be legal, with no overflow of a digit. The output need not be among those $N$. All labels of an integer chart are zero based. In an abstract language, use high-digit-first lexicographic rank at a long enough padded width. Existence of an additive integer place valuation is unnecessary. In a greedy fractional base, use the **finite words in the closed language** in this order, not a test on the ordinary integer labels expanded in a noninteger base.

For a symmetric compatibility relation $E$, set $A^\perp=\bigcap_{a\in A}E(a,-)$. The closed pairs are exactly $(B^\perp,B)$ for all distinct intersections $B$. This follows from extensivity of double polarity and $A^{\perp\perp\perp}=A^\perp$. Restricting both sides of a graph cannot increase this count. Every restricted intersection is a restriction of an old one. Adding copies of a universal row and column preserves the count because every intersection contains all universal columns. In binary, supports on opposite sides are disjoint. Restricting their union to either support recovers each word, so the cells inject into legal words of that width. With nonbinary digits this last inference can fail.

### 1.2 The positive cases and the exact deficit

Let $F_0=0,F_1=1,F_{i+2}=F_{i+1}+F_i$. For free binary, $2^{n-1}<N\le2^n$ exposes all $n$ singletons. Each digit is assigned to one side, and both sides contain all available words on their respective digits. Hence $C=2^n$. Separating the high singleton from all lower words gives $P=2^n$ for $N\ge4$.

For no `11`, a digit is a domino on an $(n+1)$-site path. Opposite sides cannot share a site. Compressing the used sites of either side preserves every matching injectively. A hole loses the edge across the hole. In the full window, filling disjoint consecutive blocks attains the corresponding two capacities. Thus for a complete window all feasible size pairs lie under corners $(F_{a+1},F_{b+1})$, $a+b=n+1$, realized by contiguous blocks. Nontrivial corners require $a,b\ge2$.

The factorization follows from a two-dimensional identity. Set $D=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$, $u=(1,1)^t$, $X=D^{a-2}u$, $Y=D^{b-2}u$. The two-dimensional identity
$$
(u^tu)(X^tY)-(u^tX)(u^tY)=\det[u,X]\det[u,Y]
$$
follows by expansion. The rank-one matrix on the left as a bilinear form is $(u^tu)I-uu^t$. Symmetry of $D$ gives $X^tY=F_n$. The minors are $-F_{a-2},-F_{b-2}$. Thus
$$
2F_n-F_{a+1}F_{b+1}=F_{a-2}F_{b-2}.
$$
More generally for any symmetric two-state transfer matrix the same bilinear defect separates. Its sign and maximizing split still depend on the two minors.

At $F_{n+1}<N\le F_{n+2}$ the two words zero and the high singleton against all words on the lowest $n-2$ digits attain $2F_n$. Equality forces two intervals and one end block of two sites. Maximal colorings have no adjacent opposite colors, and every blank must touch both colors. Reading from one end allows a unit repeat or a length-two jump with a switch. The initial color and an independent subset of the $n-2$ interior digits give $2F_n$ patterns. All singletons remain, so the pattern determines the saturated rectangle even after cropping. This proves the coincidence for $n\ge3$.

### 1.3 Binary classification

**Theorem.** Take a factorial binary language (closed under contiguous factors) containing `1`, stable under adjoining zeros at either end. Equality $P(N)=C(N)$ for every $N\ge4$ holds iff the language is free binary or exactly the words without `11`. This covers zero-padded binary shifts of finite type, with no assumption that every submask of a legal word is legal. The statement concerns digit charts. Shifts that forbid zero padding and codes without singleton digits are outside this theorem.

**Proof.** Compare with free binary if `11` is legal and with the path otherwise. At the first different width $n\ge3$ all omissions have both endpoints occupied, by factoriality and padding. All shorter windows agree, so the proof works even for infinitely many forbidden words.

*Free comparison.* If all words containing both endpoints disappear, this width consists of one conflicting pair and $n-2$ free digits. The full count is $2^{n-1}$, since the two conflicting digits have to be on the same side. The full peak is $3\cdot2^{n-2}$ by assigning that block to one side and all free digits to the other. Otherwise fix one legal word $w$ with both endpoints. **Every** ordered partition of the $n$ digits occurs as the joint supports of some maximal pair. If the endpoints are on the same side, use just the designated singletons on each side, including zero on both. If they are separated, put the restriction of $w$ to each part on that side, and add all designated interior singletons. Every cross sum now either misses an endpoint or equals $w$. Extending cannot alter the partition. Thus $C\ge2^n$ while cell injection gives $P<2^n$. Decorating the endpoints is essential when `101` is forbidden but `111` is legal.

*Path comparison.* If the bare endpoint pair survives, all the path's saturated singleton colorings extend to distinct maximal pairs. To see this, even if arbitrary longer words can be inserted, an assigned singleton cannot move to the other side, and neither copy of a blank singleton can be inserted. Thus the **singleton** traces distinguish the extensions. If the endpoint pair disappears use saturated singleton colorings of the cycle instead. A cyclic blank set is independent and of even cardinality, with two initial colors. If $I_n(t)$ counts independent sets of the cycle with weight $t$, the count is
$$
 I_n(1)+I_n(-1)=2F_n+F_{n-3}+2\cos(n\pi/3).
$$
Indeed $I_n(t)=\operatorname{tr}\left[\left(\begin{smallmatrix}1&t\\1&0\end{smallmatrix}\right)^n\right]$, by summing the transition products on closed walks. At $t=1$ this gives $F_{n-1}+F_{n+1}$ and at $-1$ the two roots are sixth roots of unity. This count is at least $2F_n$ for $n\ge4$ (check 4 and 5 directly, then $F_{n-3}\ge2$).

Every path peak at this width loses at least one cell. Indeed it has one end singleton digit against **all** path words at distance at least two from it. Removing that endpoint from any missing word produces precisely such a word on the opposite side, legal by its shorter span. A peak of unchanged area after deletion would have been an old peak. This also applies at the first cutoff $F_{n+1}+1$, since all the singleton traces exist there and every cropped peak would be a full path peak. At $n=3$ deleting `101` leaves the three mutually conflicting singletons and zero, with $(C,P)=(2,0)$. This proves necessity.

The executable tests all 316 nonempty omission choices at the indicated first widths, free widths 3 through 5 and path widths 3 through 7. These are witnesses for the proof, with all shorter restrictions held fixed.

**Run exclusions.** For $k$-bonacci with $k\ge3$ the forbidden word is $1^k$. Grouping by the initial run of 0 through $k-1$ ones followed by zero gives the $k$-step recurrence, with initial sizes $2^j$ at widths $0\le j<k$. For $n\ge k$ all singleton partitions still extend since no pair is forbidden. Consequently $C\ge2^n>P$. All and only $4\le N\le2^{k-1}$ pass. At the first failure let $m=k-1$, $M=2^m$. The domain is the low Boolean cube plus one top word. Orient that word to the left. At least one side contains it in a maximal pair, since if it cannot be added to either side both would contain the full low word. For a left low support $S$ the left has every subset of $S$ and the top word. The right has every proper subset of the **whole** low universe contained in $S^c$. These sides are mutual polars since all low singletons are proper. There are exactly $2M$ choices including orientation. For $S=\varnothing$ the area is $2(M-1)$. Otherwise it is at most $3M/2\le2(M-1)$. Thus
$$
(C,P)(2^{k-1}+1)=(2^k,2^k-2).
$$
For example Tetranacci passes through 8 and fails at 9 with $(16,14)$.

### 1.4 Ostrowski and radix systems

Use effective maximal digits $d_0,d_1,\ldots$ from $(a_1-1,a_2,a_3,\ldots)$, dropping a forced initial zero place. Higher positions attaining $d_i$ force the digit immediately below to vanish. Integer block lengths are $W_0=1$, $W_1=d_0+1$, $W_{i+1}=d_iW_i+W_{i-1}$ for $i\ge1$, by splitting on the leading digit.

**Theorem.** All cutoffs pass iff every effective $d_i=1$. This gives exactly $[0;1,1,\ldots]$ and $[0;2,1,1,\ldots]$ in the stated convention. They induce the same digit language. If $i$ is the first larger cap the first failure is
$$
 N_*=\max(4,F_{i+2}+1).
$$

For $i\ge2$ all earlier words are golden. The new top singleton at $W_i+1$ is universal, including against itself, since $d_i\ge2$. Hence $C=2F_i$ stays fixed and $P\ge2(W_i+1)$ using both universal labels against everything. For the small exceptions, the following are the exact $(C,P)$ at four. Each entry follows by adding the first four words (high digit first) and intersecting rows.

| First caps | Four words | $(C,P)$ |
|---|---|---|
| $1,2$ | 00,01,10,11 | $(4,6)$ |
| $1,\ge3$ | 00,01,10,11 | $(2,8)$ |
| $2,1$ | 00,01,02,10 | $(3,4)$ |
| $2,\ge2$ | 00,01,02,10 | $(3,9)$ |
| $3,4,5,\ge6$ respectively in the first place | 0,1,2,3 | $(4,6),(3,9),(2,12),(1,16)$ |

The $1,\ge3$ row has only the units conflict, so the table also covers a late change in an infinite continued fraction without constraining its tail. For the metallic greedy language $\beta^2=m\beta+1$, a leading $m$ forces a zero since the remainder is below $1/\beta$. Conversely a finite legal suffix has value below one by induction using $m/\beta+\beta^{-2}=1$. Thus take all effective caps $m$. The constant continued fraction instead starts at $m-1$ before dropping any forced zero. Only $m=1$ passes in either convention. All 729 six-place lists over $1,2,3$ and first changes after up to 13 ones were tested.

For integer radix $b\ge3$ at width $n\ge2$ let the exposed top digit be $r$. Closed neighborhoods are cut out by coordinate upper bounds obtained by subtracting digit maxima from $b-1$. On the top digit there are at most $\max(1,2r-b+2)$ distinct effective thresholds after cropping to $r$. Thus $C\le b^{n-1}\max(1,2r-b+2)$. When $r<b-1$, taking $0,\ldots,r$ in the top digit only against all lows gives $(r+1)b^{n-1}>C$. At $r=b-1$, split each digit budget $b-1$ as evenly as possible. Both top maxima are below $r$, so the full product area $\lfloor(b+1)^2/4\rfloor^n>b^n$ survives. For one digit $r=N-1\ge3$, split $\min(2r,b-1)$ evenly. Its product of side lengths exceeds $r+1\ge C$. This proves failure at every cutoff.

### 1.5 Why the other controls miss

**Lucas.** The source convention adds the conflict between positions 0 and 2 to the path. At $n\ge3$ the first two digits are adjacent twins having the same closed conflict neighborhood. Every saturated coloring gives them the same color or leaves both blank, by the identical singleton tests. Contracting them gives the path on $n-1$ vertices, hence $C=2F_{n-1}$. At width three there is no peak. For $n\ge4$ put the top singleton with zero against all $n-2$ low digits. Their count is the Lucas number $L_{n-2}=F_{n-1}+F_{n-3}$ by the top split with initial counts 3 and 4 on two and three digits. Thus $P>C$.

**Spacing.** For minimum separation $d\ge3$, let $T_s$ count tilings of $s$ sites by units and length-$d$ rods. Then $T_s=1$ below $d$ and $T_s=T_{s-1}+T_{s-d}$ thereafter. Each digit uses $d$ successive sites, so $n$ digits use $n+d-1$ sites. Compression of the union of used sites works as for dominoes. Maximal patterns start and end with a color. A blank needs both colors within distance $d-1$. Their nearest occurrences must lie on opposite sides, since opposite colors need separation at least $d$. Hence consecutive colored digits are either adjacent and equal, or exactly $d$ apart and opposite. Indeed any wider gap leaves its first blank unable to see the other color. Therefore $C=2T_{n-1}$.

There is no nontrivial rectangle for $n\le d$. For $n=d+1,d+2$ the compressed budgets $a,b\ge d$, $a+b=n+d-1$ give $P=4,6$ respectively, matching the count. Separating the high singleton attains both in every crop. For $n\ge d+3$ give one side zero and the two highest singleton digits and the other the first $n-d-1$ digits in full. This yields $P\ge3T_{n-2}$. It exceeds $C$ precisely when the **bound** satisfies $T_r>2T_{r-d+1}$ with $r=n-2$.

For $r=d+1,\ldots,2d-2$ the difference is $r-d$. At $2d-1,2d$ it is $d-3$ in both cases. These $d$ initial values propagate by the same positive recurrence. For $d=3$ the next three differences are positive. The two zero cases in that sequence, $n=7,8$, do give equality, since the maximal compressed products on 9 and 10 sites are 12 and 18 respectively, attained by separating the high singleton. Thus the plastic chart ($d=5$) passes only at widths 6 and 7. The full word counts at widths 5, 6 and 7 are 6, 8 and 11, so the successful range is exactly $7\le N\le11$.

**Pell.** A digit 2 forces the next lower digit to vanish and the units digit is binary. Write $C_n$ for the full count with $n$ digits of effective maxima $1,2,\ldots,2$. Write $R_n$ for the count with the right side restricted to top digit zero. Call a side active if some word uses the coordinate in question. The full counts begin $2,4,12$. For $n\ge3$,
$$
 C_n=C_{n-1}+2R_{n-1}+2C_{n-2},\qquad
 R_n=R_{n-1}+(C_{n-1}+C_{n-2})/2.
$$

To verify the state split, deleting a top digit keeps compatibility of the lower words. All compatible copies with a zero top are forced by saturation. Where the lower families are unrestricted, an additional compatible low word can always be inserted with zero top unless the opposite side uses 2. In that case the restriction on the lower digit is explicit.

1. If both sides use 1 on top, neither uses 2. Start with any maximal lower pair. Add the copies with 1 exactly over words with preceding zero. Both sides have such a copy of zero. This gives $C_{n-1}$.
2. If the left uses 2, the right has both top positions zero. Choose a maximal lower pair with the right restricted accordingly, then add all legal left extensions. The copy of 2 over zero enforces the right restriction. This gives $R_{n-1}$.
3. If only the left uses 1 and neither uses 2, all left extensions by 1 are forced. The right must be active just below to forbid a left 2. The left must also be active just below to prevent a right 1 over zero. Both being active gives exactly $C_{n-2}$ by case 1 one level lower. Both inactive on top is impossible.
4. For $R_n$ the left 2 case is unchanged. Without 2 only right activity one level down is needed. The number of lower pairs with active right is half the total plus half the number with both active, giving the stated recurrence. At the first two widths direct inspection gives $R_1=1,R_2=2,C_2=4$.

Eliminating $R$ gives $C_{n+3}+C_n=2C_{n+2}+2C_{n+1}$ for $n\ge1$. The feasible product $P'_n=F_{n+1}F_{n+2}$ comes from two no-`11` families of binary words, forbidding units on one side. It obeys the same recurrence by expansion. The difference starts $0,2,3$ and stays strictly increasing, since $E_{n+3}=2E_{n+2}+2E_{n+1}-E_n$. Hence $P'_n>C_n$ from width two.

Before any top-1 word with positive preceding digit arrives, the graph is a duplication of lower rows and columns. Every new word has the same neighbors as its lower part since both top-1 copies have preceding zero. The full lower peak remains. At width two this early phase ends before $N=4$. By the first top-1 word with positive preceding digit every required no-`11` word has arrived, and restriction gives $C(N)\le C_n$. This proves $P>C$ for every Pell cutoff under study.

| Chart | $(C,P)$ at 32 | Hits, 4 through 128 | All successful $N\ge4$ |
|---|---|---:|---|
| Zeckendorf | (26,26) | 125 | all |
| Lucas | (26,36) | 0 | none |
| Binary | (32,32) | 125 | all |
| Ternary | (27,144) | 0 | none |
| Decimal | (10,340) | 0 | none |
| Pell | (30,77) | 0 | none |
| Tribonacci | (66,40) | 1 | 4 |
| Plastic | (16,20) | 5 | 7 through 11 |

### 1.6 Two transfer failures and all mask widths

For $B(x)=\lfloor\varphi x\rfloor$ the discrepancy is exactly $\mathbf1_{\{\varphi x\}+\{\varphi y\}\ge1}$. The first permitted positive pair uses positions 0 and 2. Repetition and adjacency exclude all smaller sums. At $1+3=4$, $B(1)+B(3)=1+4\ne6=B(4)$ since $4\varphi-5>1$. In the reflected eight-element table the relevant rows $2,4,5$ are $q\bmod2,q\bmod4,4(q\bmod2)$. Thus $R_3(1)+R_3(3)=1+2\ne1=R_3(4)$. This discrepancy equals $-2$ in the output-minus-input convention while the floor discrepancy is $+1$. The common first input comes from the domain. The two defects are not proportional as functions even over the reals. For the legal pair $1+5=6$ the floor discrepancy is zero ($1+8=9$), while rows $2,6,7$ have exponents $1,2,2$, giving a period discrepancy of $-1$.

**Mask theorem.** In reflected coordinates let $M_w(x)=x\mathbin{\&}w$, $0\le w<2^m$. The standard reflected table on natural representatives has $0\star y=y$, $p\star y<p$ for $p>0$ and projection modulo $2^i$ respects products. These are the reflected forms of the row and projection properties in [Biane, sections 3-4](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=7). Descent and projection imply stability on the initial segment and $2^i\star y=y\bmod2^i$.

For $w=2^i-1$ masking is projection followed by inclusion, so it is an endomorphism. Conversely let $i$ be the lowest omitted position of a nonprefix mask. Then $w\ge2^i$. At $(2^i,w)$ the masked-input product is $0\star w=w$ while the masked output is below $2^i$. This proves the iff for every $m\ge1$, including the zero and identity masks. There are exactly $m+1$. The output-submask coverage predicate in the input study is a different predicate. The finite replay constructs the tables by $p\star(q-1)=(p\star q)\star(p-1)$ descending cyclically from column zero, then checks all passing masks and every rejected mask's witness.

## 2. Occupied lines and symmetry

| Layer | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| 0, direction parity | Replace pair counts by losses | Projection to $V/\mathbb Ru$ counts fibers once | A triple contributes two losses | Only secants and total parity remain |
| 1, involutions | Contract two-element orbits | Fixed quotient of the permutation module on occupied lines | Handle both eigenvalues and all dimensions | A single central occupied coset is fatal |
| 2, necessity and existence | Expose a defect by a linear functional, then build examples | Spherical placement of copies of equal caps | All possible negative eigenspace dimensions | Exact involution iff |
| 3, groups | Use intertwiners and stabilizers | Direction colors specify a quotient of the permutation module | All group actions at fixed size, large rotation groups without grids | Rank iff at each size, no claim of termination over unbounded sizes |
| 4, grids | Compute minima of actual final tests | Affine incidence equations followed by Boolean supports | Re-enumerate both full boxes, then minimize coordinate tests | Exact conditional transversal numbers |

### 2.1 The fixed-line quotient

Let $S\subset V=\mathbb R^d$ be finite and affinely spanning, $d\ge2$. Write $X_u$ for the occupied cosets modulo $\mathbb Ru$. Line-all-even means $|X_u|$ even for all nonzero $u$. A generic direction gives $|S|$ even. For secants the loss $|S|-|X_u|$ is $\sum_{L\in X_u}(|L\cap S|-1)$. It increases by one at a new point precisely for each **distinct** old direction seen. Counting pairs fails on triples. Two parallel layers alone are impossible since a generic functional on the layer exposes a unique extreme cross displacement.

Average an orbit of a finite affine group to obtain a fixed origin, then average an inner product to make the group orthogonal. For an involution $J$, put $F=\ker(J-I)$ and $M=\ker(J+I)$, $S_f=\{v\in M:f+v\in S\}$, $B=S\cap F$. At an invariant direction, $J$ acts on $X_u$. On the permutation space $W=\mathbb F_2[X_u]$, set $D=1+J$. Then $D^2=0$ and
$$
 \widehat H^0(C_2,W)=\ker D/\operatorname{im}D
 \simeq \mathbb F_2[X_u^J],\qquad
 |X_u|\equiv\dim\widehat H^0(C_2,W)\pmod2.
$$
Each swapped pair has identical one-dimensional kernel and image. Each fixed line gives one surviving basis vector. For a 2-subgroup $H$ stabilizing a direction, the parity is likewise the number of $H$-fixed occupied lines, by the orbit sizes. A stable line contains the average of a point on it. For any finite group one need check one direction per secant orbit, using a Sylow 2-subgroup of its stabilizer, together with total parity. This is an exact test, including directions with trivial stabilizer.

For $J$ the explicit fixed-line counts are
$$
 \begin{array}{ll}
 u\in F\setminus0 & |\pi_u B|,\\
 u\in M\setminus0 & |B|+\#\{f\notin B:S_f\cap\mathbb Ru\ne\varnothing\}.
 \end{array}
$$
Indeed in the first case a stable line lies in $F$, in the second it crosses $F$ in a unique $f$. Thus when $\dim F=1$ the fixed axis must be empty of points of $S$. When $\dim F\ge2$ the fixed slice, if nonempty, must itself be line-all-even in $F$. When $\dim M=1$, the normal direction requires an even number of different projected bases. These tests alone omit moving directions. For $J=-I$ take $u$ along any nonzero point. The sole fixed occupied line is central, an immediate contradiction.

### 2.2 Defects must span at every center

**Theorem.** For every $o\in V$, the unpaired vectors
$$
 \{s-o:s\in S,\ 2o-s\notin S\}
$$
span $V$ linearly. In particular there are at least $d$ such points, and their number has the parity of $\mathbf1_{o\in S}$.

Translate $o$ to zero. Failure of span puts all defects in a hyperplane $H$ through zero. There is an outside point by spanning. The outside points pair, so $B=S\cap H$ has even size. If $B=-B$ use the central argument. Otherwise choose a generic functional $\ell$ on $H$ maximizing uniquely at $e$ on $E=B\triangle(-B)$. Then $\ell(e)>0$. Write vectors as $(p,z)$ along $H$ and a transverse coordinate. Among $z>0$ minimize $(\ell(p)-\ell(e))/z$ and put $w=(p-e)/z$ at the minimizer. Under projection $(p',z')\mapsto p'-z'w$ the upper image lies at functional value at least $\ell(e)$ and contains $e$. The lower image is its negative. Their union is even and intersects $E$ just at $\{e,-e\}$. Its intersection with $B$ therefore has odd size, contradicting evenness of the whole projected set. The last parity assertion follows by removing pairs and possibly the center. This argument includes arbitrary changes on $H$ and uses no lattice.

### 2.3 Realizing all other involutions

Take the [34 points](census/control34.txt) from [#374](https://github.com/Foundation-0/math0/pull/374) and [#375](https://github.com/Foundation-0/math0/pull/375), translate $x$ by $-3$ and $z$ by $-1$. Their form is
$$
 (B\times\{0\})\ \cup\ (A\times\{-1,1\}),\qquad |B|=18,\quad |A|=8
$$
where both planar sets are invariant under changing the sign of $x$. The middle is line-all-even since horizontal losses of the two other layers cancel. The oracle also checks it directly.

**Sphere construction.** For any finite antipodal spanning set $D$ on the unit sphere of $\mathbb R^r$, $r\ge1$, put
$$
 S(D)=(B\times\{0\})\cup(A\times D).
$$
This spans $\mathbb R^{r+2}$, has $18+8|D|$ points and is line-all-even. For horizontal directions use the middle and even multiplicity of the other layers. Otherwise project a candidate line onto the last $r$ coordinates. If its projected line passes through zero, the possible occupied levels are zero and at most one antipodal pair. Their contribution to loss is the 34-point test, or zero. Every other projected line meets the sphere at most twice. A secant with levels $v,w$ is paired with the one on levels $-w,-v$, assigning the same two planar points in the same order. This gives the same full displacement and a different projected line. Each such line has exactly two points. All remaining singletons contribute zero.

Choose the coordinate cross $D=\{\pm e_i\}$. This reproduces the bound **$16d-14$ points in every $d\ge3$** already reported by #375. Since affine span already requires at least $d+1$ points, the unrestricted minimum grows as $\Theta(d)$. The construction allows independent sign changes in $d-1$ coordinates and arbitrary permutations of the $d-2$ new axes. In particular any number from 1 to $d-1$ of negative eigenvalues occurs. The verifier tests dimensions 3 through 8 and two further spherical sets. More generally any finite representation splitting as a fixed line plus a real character plus an arbitrary orthogonal summand is admitted. For the summand take the union of orbits of an orthonormal basis and their negatives. This includes Platonic groups acting on the transverse three-space in dimension five.

**Dimension two.** For $n\equiv3\bmod4$, delete the regular $n$-gon from the regular $5n$-gon (remove multiples of 5). Chords are parallel exactly at equal sums of vertex indices modulo $5n$, by the angle addition formulas. There are $(5n-1)/2$ pairs for each sum before deletion. Multiples of 5 lose $(n-1)/2$ pairs and other sums lose $n$. The remaining counts $2n,(3n-1)/2$ are even and no three points are collinear. This extends the triangular deletion example in [Kalmanovich and Nivasch, Theorem 1.5 proof](https://arxiv.org/pdf/2612.11566#page=7). Any odd integer divides some $n\equiv3\bmod4$, admitting every odd-order rotation group and its dihedral extension. A finite subgroup of $O(2)$ is cyclic or dihedral by taking the smallest positive rotation and, if present, one reflection. Even rotation order includes central inversion.

Consequently a nonidentity affine involution in **any** $d\ge2$ occurs on some finite spanning example **iff its fixed affine space has positive dimension**. Translation and a basis adapted to the two eigenspaces give the required affine conjugacy. In the plane a finite group occurs iff its rotation subgroup has odd order. Here “occurs” means as a subgroup, with no demand that it be the full automorphism group.

### 2.4 Arbitrary finite groups, and exclusions in three-space

A rank criterion separates the group representation from the geometric realization. It applies to any given finite real representation $V$ and any $n$. It does not require guessing coordinates of the points.

1. Require $n$ even. Run over $G$-sets $\Omega$ of $n$ labels and $G$-invariant partitions of the unordered pairs into colors (the group may permute colors). In each color the corresponding graph must be a disjoint union of cliques with **even** component count including isolated vertices.
2. In the real augmentation subspace $U=\{\sum t_i e_i:\sum t_i=0\}$ orient each edge and write $d_e=e_i-e_j$. Select one reference edge $b(c)$ per color. For each edge choose a nonzero real ratio $r_e$, with the reference ratio 1. Form
$$
 Q=U/\operatorname{span}\{g(d_e-r_e d_{b(c)}):e\in c,\ g\in G\}.
$$
3. Take a basis of $\operatorname{Hom}_G(Q,V)$ by linear equations. In a generic linear combination $T$ of this basis demand these polynomial nonvanishings. At least one maximal minor of size $\dim V$ is nonzero, each $T d_{b(c)}$ is nonzero, and for every two different colors $T d_{b(c)}\wedge T d_{b(c')}$ is nonzero. For each test one may use a sum of squares of coordinates. Test whether each polynomial is nonzero **as a polynomial** in the combination coefficients.

**Iff.** The representation is admitted at $n$ iff some partition and ratios pass. Necessity follows by centering the points and mapping differences to differences. For sufficiency finitely many nonzero polynomials have a simultaneously nonzero evaluation over the reals by multiplying them. Map $e_i-n^{-1}\sum e_j$ through the quotient and $T$. The resulting configuration is distinct, spanning and equivariant. Its exact parallelism classes are the colors by the wedge tests. Their connected components are the occupied lines. This proves sufficiency. The combinatorial search is finite at each $n$, with a real algebraic feasibility problem for the ratios (one can stratify the ranks by minors). This yields a classification by realizable quotients for arbitrary $G$, not a bounded search for the existence of some unspecified $n$.

**Applications in the actual three-dimensional rotation representations.**

* A rotation of even order $h$ forces its axis empty by its half-turn. Thus $h$ divides the cardinality. For the order-$2h$ rotational dihedral group with even $h$, the entire action is free, as every stabilizer axis is empty. For odd $h\ge3$ the axial orbits have size two and are paired. All defects must come from free orbits of size $2h$, giving $|S|\ge2h$.
* For tetrahedral rotations in the even-sign, cyclic-permutation model, coordinate axes are empty. Remaining nonfree orbits have size four on body diagonals. All other orbits have size 12. Thus the size is divisible by four. A union of size-four orbits alone cannot work. It is $\bigcup_{i=1}^4 K v_i$ with the same nonzero scalar set $K$ on the four tetrahedral vectors $v_i$ summing to zero. Any three vectors are independent. The direction $v_1$ forces $|K|$ odd by its single radial loss. In direction $v_1-v_2$ there are exactly $|K|$ two-point lines from equal scalars, with no parallels from any other pair of rays by the unique linear relation. This is impossible. Hence at least one orbit of size 12 is required.
* For octahedral rotations the only possible nonfree orbits consist of the eight points on four body diagonals at a fixed radius. All are paired. Thus there must be a free orbit of size 24. In fact **$|S|\ge48$**. Otherwise there is just one free orbit and all other points are of body-diagonal type. If the orbit has a zero or two equal absolute coordinates, an improper signed permutation fixes a representative. Composing it with $-I$ pairs the orbit, impossible by the defect theorem. Otherwise write its absolute coordinates $0<a<b<c$. Under the half-turn fixing the first axis, take the negative-eigenspace direction of a point with second and third coordinates of absolute values $a,c$ respectively, projected to that plane. The ratio $c/a$ forces this ordered pair. Within that projected line negating both entries preserves the sign of the first coordinate, fixed by the determinant-one condition on the signed permutation. Exactly one first-coordinate value occurs. Body diagonals cannot contribute. This violates the fixed-line test.
* The icosahedral rotation group has order 60. A nonzero point stabilizer is cyclic around a vertex, face or edge axis, of order 5, 3 or 2, respectively, or trivial. Each special orbit contains antipodes, as the corresponding vertices, face centers and edge centers occur in opposite pairs and rotations are transitive on each kind. The origin would violate the empty-axis test. Hence the defect theorem forces **at least 60 points**. The full octahedral and icosahedral groups contain $-I$ and are excluded at any size.

In particular the last two rotation groups cannot occur below 34, at any real coordinates. The bounds are necessary. They do not construct a 48- or 60-point example. The 12 optimal golden directions themselves are centrally symmetric, which immediately rules them out.

**The actual automorphisms.** With original coordinates the full affine group of the control consists of independent $x\mapsto6-x$ and $z\mapsto2-z$. In particular it contains two reflections and their half-turn, with group $C_2\times C_2$. The proof in `control_group` centers and multiplies by 34. Every automorphism is a permutation and is determined by the images of a linear basis. It has finite order, so preserves absolute determinants, hence the label $\sum_{b<c}|\det(a,b,c)|$ of each vector $a$. Enumerating all label-compatible images and testing the whole set by Cramer's rule leaves exactly the four displayed maps.

**Projective boundary.** Parallelism means meeting on a marked hyperplane at infinity. Its projective stabilizer acts affinely, so the theorems apply in any marked chart. They cannot be projective invariants of the point set alone. The projectivity $p\mapsto p/(10+p_x)$ of the control is finite and injective there, yet gives 380 odd directions, including $(1,-4,-1)$. For a prescribed projective group that moves infinity one can still test existence at fixed $n$ by the color construction: use homogeneous vectors $v_i=(p_i,1)$, impose $g v_i=\lambda_{g,i}v_{gi}$ with nonzero scalars for chosen matrix representatives, and impose the ratios, full affine span and wedges on $p_i-p_j$ directly. This is necessary and sufficient by the same incidence proof. The affine fixed-line calculation requires a preserved chart.

### 2.5 A minimum incidence test for the two grids

Fix a proposed free slice $H$, a set of candidate sites $p_i\in H$ and the outside set $O$. For each transverse direction $u$ let $X_u(O)$ be the intercepts on $H$ of occupied lines through $O$. For membership bits $b_i$, define
$$
 M_{ui}=\mathbf1_{p_i\in X_u(O)},\qquad l_u=|O|-|X_u(O)|\pmod2.
$$
The entire transverse loss test is $Mb=l$ over $\mathbb F_2$. A selected point hits either one existing line or none, and distinct selected points lie on distinct transverse lines. Include total parity by one all-ones row with right side $|O|\bmod2$. Only finitely many secants of the candidate sites and outside set need be listed. This is the exact linear stage. Consistency is $\operatorname{rank}M=\operatorname{rank}[M\ l]$, or equivalently $\alpha^t l=0$ for every $\alpha\in\ker M^t$. A basis of that left kernel gives the minimum number of linear compatibility bits for unrestricted right sides by rank-nullity. Feasible masks form a coset of $\ker M$. Horizontal fibers can contain multiple variable points and their occupancy is an OR. Linear consistency is insufficient.

For the residual finite problem, give each failed candidate the nonempty set $D$ of remaining directions it fails. Discard duplicates and supersets. The exact minimum number of individual direction tests preserving all successes is
$$
 h(\varnothing)=0,\qquad h(\mathcal D)=1+\min_{j\in D_0} h(\{D\in\mathcal D:j\notin D\})
$$
for any $D_0\in\mathcal D$. Every solution must hit $D_0$, and each such choice covers precisely the deleted rows. Dominated columns can be replaced by covering ones. This proves both bounds in the branch calculation. Rank of the candidate-by-direction matrix instead measures the number of independent columns needed to reconstruct the full error vector linearly.

| Surviving domain entering the last test | Candidates | Distinct nonzero rows | Rank | Minimal supports | Minimum individual tests | Pass |
|---|---:|---:|---:|---:|---:|---:|
| Cube, span 3, after horizontal | 18,756 | 11,786 | 57 | 77 | 22 | 0 |
| Cube, span 4, after center equations | 8 | 4 | 4 | 3 | 3 | 0 |
| Original box, after transverse and total | 110,824 | 6,859 | 18 | 5 | 5 | 2 |

For span 4 the three directions $(0,1),(1,0),(1,1)$ in the horizontal plane each have a singleton failure witness. For the original box one minimum list is $(0,1),(1,-1),(1,0),(1,1),(2,-1)$. The first four have singleton witnesses. The full span-3 list, with implicit vertical component one, is in [the receipt](receipt.json). These minima depend on the specified earlier filters and representatives. They are not minima for testing all subsets of a grid from scratch.

**Why the candidate domains are exhaustive.** The [cube source](census/box.cpp) and [box source](census/layers.cpp) are instrumented copies of #374's `studies/problem51-anti-prior-obstructions/box.cpp` and `layers.cpp` at commit `9b5fa6fe327cac76ad271c146eab0a3f9ab074a3`; `control34.txt` matches the pinned file byte for byte. I reran the enumeration, including the billions of shell visits. The following reductions give the proof boundary for the enumeration.

* In the box the two nonempty cap masks at heights 0 and 2 each range over the $4\times3$ array with spacing two. The middle is all 63 integer sites of $[-1,7]\times[-1,5]$. For slope $t$ the outer intercepts are $(A+t)\cup(C-t)$, so the constant loss is the parity of their overlap. All $4095^2=16,769,025$ ordered pairs give 382 consistent different pairs and 78 equal pairs. The resulting 100,832 and 9,992 masks were independently reconstructed in Python. The two final solutions have equal-cap masks 2415 and 3945 in row-major order from zero. Both have nullity four before the horizontal test. The two sets are related by $y\mapsto4-y$.
* A second complete cap screen uses widths. A generic functional has extreme adjacent slopes $B_+-A_-$ and $C_+-B_-$. If they differ, the larger is unique and greater than every through-cap slope, their extreme being the average. Its loss is one. Reversing the functional gives $w_A=w_C$, extended by continuity. An empty middle fails by two layers. Grouping by widths along normals of cap segments gives 221 classes and 236,405 ordered pairs remaining. Packed integer elimination reproduces exactly the same 460 systems without using the supplied list to select the pairs.
* In the cube normalize any vertical span to $0,\ldots,g$. Span zero cannot span space and one fails by two layers. At $g=2,3,4$ a primitive displacement with vertical component $g$ can occur only across the two extremes. With the bottom fixed these are linear equations on the top. At $g=3,4$, component $g-1$ similarly gives linear equations in the two neighboring layers with extremes fixed. No line can contain two successive gaps this large. The enumeration uses square symmetries and reversal of heights. For even $g$ solve the free-slice system above for the center. For $g=3$ use total parity and unique hits at integral shifts with maximum component three before horizontal tests. At both larger spans, discard centrally paired outer layers by the defect theorem.
* For $g=4$, any shorter coordinate span was already tested. If a face pair is not exchanged by reflection in the cube center, take that axis vertical. Otherwise the boundary is centrally paired. Write the inner outer layers as $B,RB\triangle E$, with $R$ planar reversal. The error $E$ is strictly interior and nonempty by the hyperplane result. The gap-three equations reduce to the first face against $E$ by pairing the other terms. For the 56 primitive denominator-two slopes the center coefficients depend only on the extreme faces. Eliminate them first. In the reflected case the $B,RB$ terms vanish because one shift component is odd and swapping the two preimages in $B$ has no fixed point. The remaining dependencies are linear on $B$ for fixed $E$. The full center system is still checked.
* Span two leaves no consistent center after 4,262,073 representatives. At span three the search visits 9,053,671,116 combinations, passes 8,550,983 to horizontal tests and exports the 18,756 survivors. At span four 881,581,528 visits give six consistent center systems and eight masks. The final Python checks start from the exported lists for those two spans. The earlier exhaustion is provided by C++, not by hashing those lists.

Thus no spanning subset of the cube exists. An integer spanning solution must have a coordinate span of at least five in every unimodular basis, meaning the **maximum** of the coordinate spans. Two parallel layers are excluded without coordinates. The three-layer control shows why no universal requirement of four layers follows. The symmetry exclusions above apply even away from grids.

## 3. The triangle and the sign cube

| Layer | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| 0, missing term | Separate pole differences from seam changes | Kernel of differences on a connected pole cube is constants | A forest-vanishing term evades all such deletions | The coefficient still needs analytic input |
| 1, triangle | Classify trilinear contractions | Vertex actions on three Hom spaces | Rephase one edge, or delete any edge | A unique conjugation-even oriented contraction up to scale per packet |
| 2, energy | Use multiplicity to bound the operator norm | Real packet to Hilbert-Schmidt norm | A lone unpaired scalar violates the constant | Sharp range conditional on the stated analytic inputs |
| 3, signs | Construct independent syndrome coordinates | Normalized group coboundary into actual cochains | All dimensions via the last-bit split | Surjectivity, kernel and rank |
| 4, arithmetic | Compute the whole residual test | Branch difference into the mod-two series ring | Delay failure past any fixed degree | Criterion exact, equality of actual generators open |

### 3.1 Which gauge, and what is unique?

For each packet let $A:H_1\to H_2$, $B:H_1\to H_3$, $C:H_2\to H_3$. Let $U_i$ be vertex unitaries. Then
$$
 A'=U_2AU_1^*,\quad B'=U_3BU_1^*,\quad C'=U_3CU_2^*,
 \qquad C'^*B'A'^*=U_2(C^*BA^*)U_2^*.
$$
Cyclicity gives invariance of the complex trace, hence of
$$
 T=\sum_\xi\operatorname{Re}\operatorname{tr}(C_\xi^* B_\xi A_\xi^*).
$$
This is a trace around a closed walk. For scalar overlaps it is the real part of the [Bargmann triple product](https://arxiv.org/abs/2506.17132). With general matrices it is the corresponding cycle contraction. The matrices need not be parallel transports or even invertible.

**Trilinear uniqueness at one packet.** Expand a real trilinear invariant in entries and their complex conjugates. Independent phases of every coordinate at every vertex force the two occurrences of each vertex to have the same coordinate index and opposite phase signs. Only a cyclic orientation and its conjugate remain. Basis permutations force every surviving index triple within one orientation to have the same coefficient. This leaves the real and imaginary parts of the trace. Invariance under simultaneous complex conjugation removes the imaginary part. This elementary argument agrees with the broader [quiver trace framework](https://arxiv.org/abs/2312.08527). It does not fix separate packet weights or the sign of the Euler correction.

Under arbitrary edge phases $(\alpha,\beta,\gamma)$ the trace instead acquires $\bar\gamma\beta\bar\alpha$. The scalar triples $(1,1,1)$ and $(1,-1,1)$ have identical gauge orbits upon restriction to **every** proper subgraph, since vertex phases on a forest can be assigned successively from a root. Their full traces are opposite. Thus even the collection of separately gauged two-edge views cannot reconstruct the invariant. Raw matrices in a shared basis would of course suffice. Unary pole differences also kill any pole-independent term vanishing at a missing edge.

**Analytic input and sign.** Use the specific real packets and multiplicities of [#373's P2/P8 report](https://github.com/Foundation-0/math0/pull/373). Its balanced correlation between the first two edges has packet $BA^*$. Polarization against $C$ gives the stated order and factor. Its pin and interpolation proof fixes $\chi=\lambda(\mathfrak m-T)$, with $\mathfrak m=xyz-a^2z-b^2y-c^2x$. In outline, the separated pin estimate bounds the mixed third difference of $\Psi=\chi-\lambda\mathfrak m+\lambda T$ above by zero at every signed base. Approximating a negative third packet on the separated half-line and using decay at a zero packet gives $\Delta_A\Delta_B\Psi\ge0$. Cancelling the first two packets with approximations of $(-p,-q)$ gives $\Psi\ge0$. Starting at $(p-U,q)$ with $U$ approximating $p$ and a second increment approximating $-q$ gives $\Psi\le0$. These are input analytic results. Gauge symmetry alone does not compute $\chi$.

With $a^2=\tfrac12\sum\|A_\xi\|_{\rm HS}^2$ and similarly for $b,c$, each $\|A_\xi\|_{\rm op}\le a$. The factor of two is essential. Conjugate coordinates come in equal-norm pairs. At a self-dual central orthogonal coordinate the input root-number and functional equation give even multiplicity. At a symplectic coordinate an antiunitary squaring to $-1$ pairs orthogonal top singular vectors. Either case supplies at least twice the squared operator norm to the sum. A single unrestricted scalar packet with three unit entries would have $|T|=1>2abc=1/\sqrt2$.

Therefore
$$
 |T|\le\sup_\xi\|A_\xi\|_{\rm op}\sum_\xi\|B_\xi\|_{\rm HS}\|C_\xi\|_{\rm HS}
 \le2abc,\qquad
 \chi-\lambda\det M=-\lambda(2abc+T).
$$
For $\lambda abc>0$ the sharp compact range is $(-4\lambda abc,0)$. Equality in the positive supremum would concentrate all energy on a single conjugation orbit. A polynomial in a time translation killing those finitely many phases would give a compact function with zero packet, impossible by the input compact injectivity and linear independence of distinct translates of a nonzero compact function. The input realization of a simple conjugate pair gives $T=2abc\cos\theta$ by translations for smooth noncompact seams. Compact approximants can be renormalized near either endpoint. Interpolate the two effective triples componentwise while keeping roots positive by compact injectivity, then rescale. Continuity gives every interior value. If $\lambda abc=0$ the gap vanishes. The separate triple slot equals $\lambda(L-T)$ with $L=\mu A\,\mu C\,\nu B+\mu B\,\nu A\,\nu C$. Subtracting a variable unary determinant from that slot has no such bound.

### 3.2 The quotient, the actual cochain and its rank

Let $V=\mathbb F_2^k$, $N=2^k$, $H_{x,s}=(-1)^{x\cdot s}$ and $y_x=(-1)^{f(x)}$. Columns are orthogonal by pairing at the first differing bit. Hence $H^2=NI$. If $Ha=y$ over the integers, then $\sum a_s^2=1$, so the lift is a signed unit vector. Conversely every signed column lifts. The rational inverse has only powers of two in its denominators, so the same criterion holds over the 2-adic integers. Exactly $2N$ **input sign words** lift, each uniquely.

For the trivial module action put
$$
 \sigma_f(x,y)=f(0)+f(x)+f(y)+f(x+y)=\delta(f+f(0))(x,y).
$$
Expanding shows $\sigma(x,y)+\sigma(x+y,z)=\sigma(y,z)+\sigma(x,y+z)$. The map $f\mapsto\sigma_f$ is linear. Its kernel is exactly $\mathrm{RM}(1,k)$, since $f+f(0)$ must be additive. Every normalized one-cochain occurs after subtracting a constant, giving the canonical isomorphism
$$
 \mathbb F_2^{V}/\mathrm{RM}(1,k)\ \simeq\ B_{\rm norm}^2(V,\mathbb F_2).
$$
The target means **image** of the differential. In $\ker\delta_2/\operatorname{im}\delta_1$ every such class is zero, including the failing square $f=x_1x_2$. Ordinary cohomology of a filled cube cannot be substituted either. Coordinate second differences have the same kernel because every first derivative then depends on no other coordinate and is constant along its own coordinate. Their image gives another isomorphic realization.

A basis-dependent minimal test uses every $0\ne x\in\mathbb F_2^i$ on the first $i$ bits, for $0\le i<k$, paired with $e_{i+1}$. At each extension the lower table $g$ and an arbitrary prescribed function $r_i$ with $r_i(0)=0$ extend by
$$
 f(x,0)=g(x),\quad f(x,1)=g(x)+b_i+r_i(x).
$$
Here $b_i$ is one free bit. The prescribed functions are exactly the selected coboundary rows. Thus they vary independently and zero rows reconstruct precisely the affine tables. There are $\sum_{i<k}(2^i-1)=2^k-k-1$ bits and $2^{k+1}$ tables per syndrome. This is a minimum for labeling the cosets, not a storage lower bound for one yes/no answer. A coordinate choice enters the decoder, while the full coboundary is natural for linear pullbacks.

### 3.3 Gowers uniformity and exact integer quantization

Write $r=Hy/N$ in this subsection and $\rho=\max|r_s|$. The character expansion and orthogonality leave exactly the terms with four equal frequencies in
$$
 U^4=\|y\|_{U^2}^4
 =\mathbb E_{x,h,t} y_xy_{x+h}y_{x+t}y_{x+h+t}
 =\sum_s r_s^4.
$$
This is the standard [Fourier formula for the second Gowers norm](https://people.csail.mit.edu/victor/files/testing.pdf#page=138). Parseval gives $\rho^4\le U^4\le\rho^2\le1$. Equality $U=1$ characterizes lifting. The square rejection probability is $(1-U^4)/2$. The relative distance to the closest affine exponent is $(1-\rho)/2$, lying between $(1-U)/2$ and $(1-U^2)/2$. The norm detects vanishing of the obstruction but does not specify its coset. For example on three bits $x_1x_2$ and $x_1x_3$ have equal norm by permutation and different syndromes.

**Nearest integral image.** With the unscaled integer butterfly and common unit step, the exact squared distance is
$$
 \min_{a\in\mathbb Z^N}\|y-Ha\|_2^2=N\min(1,2-2\rho).
$$
Indeed this is $N$ times the squared distance from $r$ to $\mathbb Z^N$, optimized by separate rounding. For two distinct indices $s,t$, choose the two signs agreeing with their correlations. The mean absolute value of the sum of the two signed characters is one, so $|r_s|+|r_t|\le1$. If $\rho>1/2$ there is a unique nearest signed column. If $\rho<1/2$ zero is the unique nearest word. At equality each of the $q$ ties rounds either to zero or its sign, giving $2^q$ nearest words, $q\le4$ by Parseval. The four-point failing square attains $q=4$. Thus decoding to a sign column and decoding to the whole integral image differ. Among all 65,536 signs on 16 channels the counts for 1, 4 and 16 nearest words are 37,536, 26,880 and 1,120. These are exact statements about unscaled transforms. Any application to a normalized transform requires undoing its known scale first.

### 3.4 The arithmetic boundary

For general entries in $R=\mathbb Z_2[[U]]$ use all subset differences
$$
 d_S(y)=\sum_{J\subseteq S}(-1)^{|S|-|J|}y_J,\qquad
 y\in HR^N\ \Longleftrightarrow\ d_S(y)\in2^{|S|}R\quad\text{for every }S.
$$
Expand a character as $\prod_{i\in s}(1-2x_i)$. Subset difference and the remaining subset incidence matrix are unimodular, leaving diagonal factors $(-2)^{|S|}$. The word with seven ones and a five passes the two-face tests but fails at order three. Sign-only obstructions have no such independent higher divisibilities.

For the actual two branches the common basis is essential. Put $A=R[c]/(c^2-1)$. Then
$$
 0\longrightarrow A\xrightarrow{a+bc\mapsto(a+b,a-b)}
 R^2\xrightarrow{(x,y)\mapsto\bar x-\bar y}\mathbb F_2[[U]]\longrightarrow0
$$
is exact by the half-sum and half-difference inverse. For units the obstruction is $\bar f_+/\bar f_-=1$ as the **required equality**. Compatible inverses also lift. Simultaneous change of basis by an $A$-unit cancels in this ratio. Independent changes need not. At $(\mathbb Z/4)[U]/U^2$ there are 32 compatible ordered pairs of units out of 64, each with four preimages. A coefficientwise solution of $2b=x-y$ gives two choices at each of the two coefficients.

At $k=1$ the sign quotient has dimension zero. Every sign adjustment reduces to one modulo two. Yet $(1,1+U^d)$ fails the comparison for every $d\ge1$ while passing all lower jets. The obstruction lives in the full residual series. In contrast to the sign coboundary, for the sign module $R_-$ the group $H^1(C_2,R_-)=R/2R$ is genuine, since the norm is zero and coboundaries are multiples of two. Neither calculation proves an equality or failure for the paper's actual generators. The branch results, the nonsplit lattice comparison and any remaining length argument have separate hypotheses.

## 4. Exact connections and separations

| Layer | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| 0, shared values | Compare a claimed cause with matched alternatives | Hold the polynomial fixed and change boundary rules | Lucas and binary separate both implications | A repeated number is insufficient |
| 1, operator | Identify the action on a specified space | Multiplication on the order, transition on words, Gram defect | Test different initial vectors and graph laws | The matrix identity survives, the extremum needs additional data |
| 2, parity | Evaluate the same differential on three functions | Explicit maps from selectors, fibers and sign exponents | A gap mask, a two-point fiber and a triple | Exact restrictions to degree two and sharp counterexamples |
| 3, cycle | Realize each normalized check as a holonomy | Map a Boolean square to three scalar edge signs | Continuous phases and distinct group actions | A signed evaluation identity, no equivalence of all the problems |

### 4.1 What the golden identity actually does

Clearing denominators gives $\beta^3-2\beta^2+1=(\beta-1)(\beta^2-\beta-1)$. For $\beta>1$ this singles out $\varphi$. In the basis $(\varphi,1)$ of $\mathbb Z[\varphi]$, multiplication by $\varphi$ is exactly $D$. In state order (previous zero, previous one), the no-`11` transition on column counts is also $D$. Sending the two standard basis vectors to $\varphi,1$ intertwines the integral linear maps. The Gram computation in section 1 uses this very matrix. For $m=1$ the greedy-language implication in section 1.4 therefore gives a genuine conditional link.

There is no inference from the duplicate trade alone to the peak. Lucas uses the same characteristic polynomial and fails at four. Free binary passes without the trade. The one-bit memory tests adjacency, whereas the normalization `011 -> 100` can propagate through an arbitrarily long alternating prefix. The duplicate $1+1$ in positional gold can require two fractional places. The integer Zeckendorf values and the powers-of-gold values are different maps even on `100`.

Two controls delineate the other roles of the matrix. For $D_m=\left(\begin{smallmatrix}m&1\\1&0\end{smallmatrix}\right)$, $U_0=0,U_1=1,U_{j+2}=mU_{j+1}+U_j$, the gcd of entries of $D_m^{24}-I$ is $\gcd(U_{24},U_{23}-1)$ by induction. It is 144 and 27,720 at $m=1,2$. The identification with a rational return grid uses the separate bounded-conjugate theorem in the gold input. The 12 cyclic sign placements of $(0,1,\varphi)$ have squared norm $2+\varphi$. Their 66 dot products comprise 30 each of $\pm\varphi$ and six of $-(2+\varphi)$. Thus the minimum normalized squared chord is $2-2/\sqrt5$. Global optimality is an input spherical-code result. In the family the active bounds $4/(1+\beta^2)$ and $2-2\beta/(1+\beta^2)$ cross at the same quadratic root. These calculations involve a content and a metric, respectively. The chord set's failure of line parity rules out a transfer of that optimality to occupied lines.

### 4.2 A common differential with different inputs

For every bit function $f$ on a labeled cube define $K_f(i,j)=\sigma_f(e_i,e_j)$ for distinct coordinates. This linear map on truth tables factors through the affine quotient. It extracts the squarefree degree-two coefficients by subset inversion. It does not determine higher terms, as $x_1x_2x_3$ shows. The following maps specify exactly what can be compared.

1. **Mask.** The linear map $x\mapsto x\mathbin{\&}w$ preserves addition in $\mathbb F_2^m$ for every $w$. Pullback through it sends affine functions to affine functions and $\sigma$ to the pulled-back cochain. This cannot detect Laver validity. The set of valid selectors is not linear since $01\oplus11=10$ at width two. Instead define the explicit polynomial
$$
 q_w(x)=\sum_{i<j}(1+w_i)w_j x_i x_j .
$$
Then $K_{q_w}(i,j)=(1+w_i)w_j$ for $i<j$, the exact single-bit failure on $(2^i,2^j)$ when a lower bit is missing. More precisely this coefficient records the case of a zero masked first input and a retained second input. With both retained the product remains zero. Thus $M_w$ is a table endomorphism iff $[q_w]=0$ in the affine quotient. This is a nonlinear encoding of selectors. It is not the mask acting on the truth table.
2. **Line occupancy.** For fixed sites and a direction, let $\mathcal L$ be the partition into fibers. The count modulo two on a membership vector $x$ is
$$
 o(x)=\sum_{L\in\mathcal L}\left(1+\prod_{i\in L}(1+x_i)\right).
$$
Hence $K_o(i,j)=1$ iff $i,j$ share a line, and every nonempty higher monomial occurs iff its indices lie in one fiber. Therefore $[o]=0$ iff every fiber is a singleton. This tests **linearity of the counting rule on all subsets**. A solution of the geometric problem only asks for its value at the chosen subset to be zero in every direction. With one fiber of two points, the two singleton counts XOR to zero but the pair count is one. Restricting to a slice with one variable per transverse fiber removes all higher terms and gives exactly $M$ after taking losses.
3. **Gold language.** For the illegal-word indicator $f(x)=\mathbf1_{\exists i:x_i=x_{i+1}=1}$, $K_f$ is the path adjacency. At three sites its two edges and absent endpoint edge violate transitivity of the fiber relation. Thus no relabeling of sites identifies it with a line-occupancy function even modulo affine terms. At `111` the XOR of the two quadratic conflicts is zero but $f=1$, exhibiting a higher coefficient. A hole graph also cannot equal this ordered path on three vertices, since consecutive holes would require the central bit both zero and one.
4. **Signed cycle.** For each $x,y$ use the three one-dimensional edges $(-1)^{f(x)},(-1)^{f(y)},(-1)^{f(x+y)+f(0)}$. Their oriented trace is exactly $(-1)^{\sigma_f(x,y)}$. This gives a typed evaluation for every function just described. The phase gauge cancels at the vertices. Arbitrary complex phase triples have a continuum of traces and cannot be recovered from a finite set of binary checks. Even a real trace of a scalar cycle loses orientation by conjugation.

These constructions identify a common test and its kernel. They give no linear isomorphism from the valid Laver masks or the set of geometric solutions to the vector space of Walsh syndromes. The first domain fails XOR closure. The second has a nonlinear counting rule and can also fail XOR closure on a fixed universe. For instance take a copy of the control and a translate by a generic vector. They are disjoint and individually line-all-even. In their union a generic extreme difference from the first to the second yields a unique cross secant direction. Indeed the extreme displacement is unique by a generic linear functional on the two copies. For the chosen displacement, a generic translation avoids the finitely many affine conditions making distinct displacements parallel or making one parallel to an internal secant. The chosen direction therefore has loss one.

### 4.3 Reasoning back from a solved statement

These are proof dependencies and failed defaults, not conjectures about what earlier researchers believed.

| Desired conclusion | Default that would hide it | Invert the question | Decisive evidence |
|---|---|---|---|
| Equality at every cutoff | Treat growth rate as a chart invariant sufficient for the optimum | At the first missing width, how many supports can still be forced? | Decorated partitions, cyclic blanks, universal labels |
| Which symmetries can occur? | Treat every involution as central on the quotient | Which occupied cosets are fixed and which examples realize their parity? | Two eigenspaces and the copied caps |
| Recover the triangle term | Assume pole changes can observe an additive constant | What survives every proper restriction? | The cyclic contraction, with coefficient supplied by the analytic estimate |
| Decide sign lifting | Use the cohomology class of an exact differential | How much data is needed to specify the actual differential? | Independent last-bit rows and a constructive decoder |
| Explain the golden coincidences | Use the common eigenvalue as a full operator description | Which maps are intertwined, and what changes at the boundary? | Same integral matrix, distinct colors, metrics and valuations |

### 4.4 Five follow-up lenses

| Lens | Concrete result now | Next test and rejection rule |
|---|---|---|
| U-1, composition | Selected square checks can be evaluated as signed triangles and composed by multiplication | For a block transform, undo scale and signed permutation, then compare the decoded syndrome against exact integer butterflies. Reject at the first mismatch. |
| U-2, parameter-free invariant | The fixed-line quotient and all-center defect span need no grid parameter | Add the empty-axis and one-hit-shadow tests before solving tetrahedral residual systems. Reject the filter if it discards the reflected control under one of its own symmetries. |
| U-3, crossover | $\rho=1/2$ is the exact nearest-image transition | For weighted distortion, determine when the transformed metric stays diagonal. A nondiagonal term coupling two rounding decisions falsifies independent rounding in that basis. |
| U-4, dual constraint | Left-kernel relations eliminate the center before horizontal tests | For a larger cap grid group the equal-width pairs, compute row dependencies and minimize residual tests. A smaller covering set refutes any proposed minimum. |
| U-5, second step | A transverse sphere raises dimension by $r$ while keeping the same middle | Seek a three-layer seed with smaller cap cardinality. First require the exact transverse system and all horizontal tests, then verify copied non-diametral pairs. A seed with $\lvert A\rvert<8$ would lower the asymptotic coefficient $2|A|$. |

## 5. Novelty and verification limits

**N0, established or already supplied.** Source PRs: [#373](https://github.com/Foundation-0/math0/pull/373) (`studies/openai-dec25-p2-p8-seams/`) for signed trace, twist range, affine quotient and sign count; [#374](https://github.com/Foundation-0/math0/pull/374) (`studies/problem51-anti-prior-obstructions/`) for census and central inversion; [#375](https://github.com/Foundation-0/math0/pull/375) (`studies/line-all-even-r3-34/`) for control and copied-cap size bound. These are provenance dependencies, not new solves. The original positive rectangle results, first transfer failure, 34 points, original two grid exclusions, three-dimensional central proposition, signed trace formula and its range, affine quotient, sign count, Smith factors, gluing criterion and gold grid and chord results are inputs. The [carry-free background](https://msp.org/involve/2019/12-7/involve-v12-n7-p12-p.pdf), [Laver table properties](https://arxiv.org/abs/1810.00548), [line problem and lifting construction](https://arxiv.org/abs/2612.11566) and invariant-theory and Fourier sources linked above are prior work. In particular a second derivation of the affine quotient gets no novelty credit.

**N1, refinements.** The Gram derivation, all-width mask proof from standard table laws (also sketched in the source), independent-row Lean decoder, trilinear uniqueness specialization, signed evaluation map, nearest integer image specialization, group rank criterion, stabilizer bounds and the exact automorphism computation are refinements or comparisons. The geometric statements depend on the real representation, not just the group name.

**N2 candidates.** The first-departure binary and Ostrowski classifications, infinite hit sets with the Pell and spacing proofs, the equal-cap sphere construction refinement and involution classification (the linear size bound itself is already in #375), and minimum final direction tests for the stated enumerations are candidates relative to the input corpus. A focused public search on carry-free maximal rectangles, line-all-even symmetries, Laver tables and cycle invariants located related work but no matching complete statements for these candidates. This is not a worldwide priority determination.

**Machine boundary.** The [Lean source](NewMathBedrock.lean) has 42 named theorems. It proves intersection transport, cell injectivity, the first run-exclusion mutual polar classification and uniqueness, the numerical comparison and recurrence step for Pell, Gram and golden identities, the mask iff for any tower with the three stated laws, orbit and chord parity, the central quotient obstruction given its unique fixed coset, trace-gauge cancellation from the displayed algebraic laws, the ordered interval implication, and the cube checks, kernel, independence, rank and triangle identity. `quotient_rank` counts the independent checks established by `checks_onto`, `checks_unique` and `kernel_affine`. The code does not invoke a library definition of vector-space dimension. `triangle_gauge` works in a traced associative endomorphism algebra, into which the three rectangular maps embed by blocks on a direct sum with a block diagonal vertex unitary. The written proofs supply the geometric and analytic hypotheses. The full binary-language and continued-fraction necessity proofs, the Pell state split, the construction in real space and exhaustive searches are outside the kernel.

[The oracle](verify_bedrock.py) checks exact finite instances and the traces, including all sign tables through 16 channels, the direct fourth moment through eight, and all ternary eight-channel inputs for subset divisibility. The numerical receipt records 22 rejected controls. No finite test settles an infinite statement, supplies the external analytic realization, verifies the arithmetic generators or establishes the unrestricted geometric minimum. Reproduction and the division between quick checks and the full enumeration are in the [README](README.md).

