# Pulse timing on a binary register

The wire has two levels. The queue feeding it has many possible histories. This report gives separate counts for what a receiver sees, what a sender must add to reconstruct a history and what remains recoverable after a pulse moves.

## 1. Observation and cost

Time is slotted. A dot writes 1 and silence writes 0. A word of length $n$ and Hamming weight $w$ costs $ns+wp$ with $s,p\ge0$. Most rate comparisons assume $s>0$. This is a cost for asserted slots. A high run of length three costs three highs. In sparse modes a high occupies one slot and every pulse has a distinct timestamp.

For $N$ distinguishable words the information at uniform use is $\log_2 N$. A fixed binary payload has at most $K=\lfloor\log_2 N\rfloor$ bits. Using the first $2^K$ words attains it. At constant weight the cost per such bit is $(ns+wp)/K$ for $K>0$. At variable weight use the mean over the actual codebook for mean cost, the largest weight for worst case.

A count polynomial $D(u)=\sum_w N_wu^w$ gives mean weight $D'(1)/D(1)$ under uniform use of all words. To minimise mean or peak at a fixed message count $m$, take the lowest weights first. If $r$ is the first weight with cumulative count at least $m$, total weight is

$$
\sum_{w<r}wN_w+r\left(m-\sum_{w<r}N_w\right).
$$

Exchanging a heavier word for an unused lighter one proves optimality in a noiseless dictionary. Additional distance constraints can forbid that exchange. Free binary has $D=(1+u)^n$. Every binary signalling scheme here is a subset of its words. No extra clock phase or unseen state counts as a transmitted bit.

The noiseless capacity per slot is $\limsup_n n^{-1}\log_2 N_n$ over allowed lengths. For a fixed block repeated independently the capacity of that dictionary is $\log_2 N/n$. We give both the dictionary and the implemented payload where they differ. Noise bounds below are worst case, without a stochastic noise law.

The local inputs are the queue, clock, bronze dial and Lear sections of *Beyond the Corpus*, the cyclic digits section of *Which periodic points have the same readings?* and the archived descriptions of the fetch and write diagram and wheel. The timing and parity assumptions below define proposed digital links. The images supply no electrical measurements.

## 2. How many histories give one wire word?

Let $a\in\{0,\ldots,B\}$ arrive at backlog $q$, put $v=q+a-1$ and update to $\max(v,0)$. Observe $D=[v\ge0]$ or $T=[|v|>0]$. Both endpoints have zero backlog. A source burst means one positive arrival slot. Its count $k$ is distinct from a wire pulse count and from an interval of noise.

For either binary observation alone every length $n$ word is attainable. From backlog zero use arrivals 0 and 1 for the two possible outputs. The capacity is one and the count at weight $w$ is $\binom nw$. No observation can distinguish the drained inputs $11$ and $20$ from their dots alone.

For $B\ge2$ the joint record has idle $(0,1)$, reset $(1,0)$ and positive backlog $(1,1)$. A positive state forbids an immediate idle and the final state must be zero. These rules suffice by using backlog one for every positive state. Counting a dot by $u$, the polynomial is the upper left entry of

$$
\begin{pmatrix}1+u&u\\u&u\end{pmatrix}^{n}.
$$

Thus two observed bits per clock can carry $\log_2((3+\sqrt5)/2)$ bits per clock, by the two eigenvalues at $u=1$. Serialising both bits without compression doubles the required slots. The rate presumes both outputs are available each clock.

### A finite count and a prefix code

An uninterrupted drained dot run has nonnegative partial sums of $a-1$ ending at zero. Let $N_B(L,k)$ count such length $L$ runs. Append a final zero. Starting with one waiting node, consume a node and insert $a$ ordered children. Exactly at the last step the waiting list empties. The inverse reads the tree in preorder and drops its final leaf.

With $c_j$ occurrences of $j$ children, including the added leaf, the count is

$$
N_B(L,k)=
\sum_{\substack{c_0=L+1-k,\ \sum_{j>0}c_j=k\\ \sum_{j>0}jc_j=L}}
\frac{L!}{\prod_{j=0}^B c_j!}.
$$

Among the $L+1$ rotations of a step list totalling $-1$, precisely the cut after the first minimum of the partial sums gives nonnegative sums before the last step. The descent at a wrap accounts for the first occurrence convention. A shorter period would divide the total by a repetition count greater than one. This proves the factor $1/(L+1)$.

For $B=2$ and $L=k+t$ the answer is $(k+t)!/((k-t)!t!(t+1)!)$ for $0\le t\le k$. Equivalently, choose the $2t$ nonflat positions and reflect paths that first go below zero. This subtracts $\binom{2t}{t-1}$ from $\binom{2t}t$ before inserting the flat steps.

For an arbitrary log use continuation counts. At a slot try each $a$ in increasing order, keep the matching observations and move to the updated backlog. Reduce the remaining burst budget by $[a>0]$. At the horizon count one precisely for zero backlog and exhausted budget. Summing over $k$ gives an unconditioned count. At most $n(B-1)$ backlog is needed.

At known $k$, a fiber of size $N>0$ needs $\lceil\log_2 N\rceil$ fixed label bits to cover all histories. In the opposite direction it stores $\lfloor\log_2 N\rfloor$ arbitrary bits by selecting a subset of histories. Those bits disappear on a constant dot trace unless the label is also sent.

### Why the burst price is sharp

Put $g(x)=x+\cdots+x^B$. For $B\ge2$ let $x_*>1$ solve
$$
H(x)=(x-1)g'(x)-g(x)=(B-1)x^B-2\sum_{i=1}^{B-1}x^i-1=0.
$$
Since $H(1)=-B$ and $H'=(x-1)g''>0$ above one, $\lambda=g'(x_*)$ is the minimum of $g(x)/(x-1)$. For $B=1$ there is no hidden backlog and no label cost.

Choose independent arrivals with probabilities $p_a=\lambda^{-[a>0]}x_*^{a-1}$. They sum to one by $1+g(x_*)/\lambda=x_*$. The exponents of $x_*$ telescope on every drained run, giving probability $\lambda^{-k}$. Idle zeros between dot runs are forced. Hence the weights $\lambda^{-k}$ sum to at most one for a fixed dot log.

For a timestamp log, cut immediately after each $T=0$. Each piece is an idle prefix followed by a busy run returning to zero for the first time at its end. This includes a single arrival 1. The busy suffix determines the idle length. All such suffixes are prefix-free because the first return ends the word. A trailing string of $T=1$ after the last reset can only be idle.

The same mass bound follows by multiplying the sums for those suffixes. It also holds for joint logs by inclusion. Sort histories by length $\ell_k=\lceil k\log_2\lambda\rceil$, breaking ties lexicographically. Assign consecutive dyadic intervals of widths $2^{-\ell_k}$ from zero. Each starts at a multiple of its width, so its binary prefix is the label. Read until a leaf.

For an eight-slot drained trace at $B=2$, the numbers of distinct dot, timestamp and joint logs are 256, 256 and 1,597. Their largest sets of indistinguishable histories have 323, 90 and 51 members respectively. Enumerating all inputs and, independently, summing over the backlog recurrence gives the same counts.

At $B=2$, powers of $3+2\sqrt2$ are integer pairs $(a,b)$ for $a+b\sqrt2$. Update to $(3a+4b,2a+3b)$. Test $2^l\ge a$ and $(2^l-a)^2\ge2b^2$ to find the first admissible $l$. The fixed-horizon label table needs no runtime logarithm.

For the converse put $c_k=\sum_L N_B(L,k)$. Tree decomposition gives $F(y)=\sum c_ky^k=1+y g(F(y))$. For $k>0$, $k\le L\le Bk$. The mass bound gives $c_k\le Bk\lambda^k$. If $F$ were finite at any $y>1/\lambda$, then $y=(F-1)/g(F)\le1/\lambda$. Thus $\limsup c_k^{1/k}=\lambda$.

Concatenation at fixed burst counts is injective. The next nonempty run begins at the next positive arrival. Therefore $c_{k+l}\ge c_kc_l$. Repeating a fixed block with a bounded remainder promotes the upper limit to a limit. Some length has at least $c_k/(Bk)$ histories. Surround them with arrival 2 and final 0. The interior backlog rises by one.

These $k+1$ burst inputs agree on both logs. No smaller slope, even with sublinear overhead, can identify them. The rate $R_B=\log_2\lambda$ measures side information per source burst. The finite matrix below gives this growth without treating the unbounded queue as a finite register.

### Matrix certificate

Take the $B$ by $B$ upper shift $A$ with last row $(1,2,\ldots,2)/(B-1)$. Its characteristic polynomial is $H/(B-1)$ by expansion along the companion rows. Set $M=g'(A)$. The vector $(1,x_*,\ldots,x_*^{B-1})$ is positive and has eigenvalue $\lambda$ for $M$.

Conjugation by the diagonal matrix of that vector makes each row sum $\lambda$. Nonnegativity bounds all eigenvalue moduli by the largest row sum. Thus the spectral radius is $\lambda$. For $F_z=g-z(x-1)$, the scaled characteristic polynomial is

$$
(B-1)^{B-1}\det(zI-M)=-\operatorname{Res}(F_z,F'_z).
$$

Indeed $H=(x-1)F'_z-F_z$. Evaluate at the $B-1$ roots of $F'_z$ to replace $H$ by $-F_z$ in the resultant. The degree product $B(B-1)$ is even. Evaluating instead at the roots of $H$ gives $(B-1)^{B-1}\prod_\xi(g'(\xi)-z)$. The two signs give the stated minus.

For $B=2$, $M=A^2$ has rows $(1,2),(2,5)$, trace 6 and determinant 1. Its larger eigenvalue is $3+2\sqrt2$. Directly, $g(x)-(3+2\sqrt2)(x-1)=(x-1-\sqrt2)^2$. The oracles compare the two polynomial calculations for $2\le B\le6$.

## 3. Turning schedules into pulse codes

For a finite set $G$ of positive gaps, start immediately after a reference pulse and terminate on a pulse. Gap $g$ transmits $0^{g-1}1$. The dictionary is prefix-free. The preceding reference belongs to the previous word. A separate starting reference, if needed, costs one more pulse. Write $P(z)=\sum_{g\in G}z^g$.

$$
N(n,w)=[z^n]P(z)^w,\qquad D_n(u)=[z^n]\frac1{1-uP(z)}.
$$

These identities follow by concatenating $w$ independently chosen gaps. An unconstrained tail or an alternative start changes finite counts. For example with free edges and only internal gaps constrained, add the all-zero word and use $[z^{n-1}]P(z)^{w-1}/(1-z)^2$ for $w>0$. A bound on both end runs replaces each geometric series by its truncation.

Standard $(d,k)$ run-length limits on zeros give $G=\{d+1,\ldots,k+1\}$. Throughout this report a one means a high slot. If a recorder instead treats a one as a transition, its level weight must be recomputed. The distinction matters for [run-length and charge constraints](https://cmrr-star.ucsd.edu/static/pubs/cap_rll.pdf).

### Capacity and pulse budget

For at least two gaps let $\rho>1$ solve $P(\rho^{-1})=1$. The count series converges for $0\le z<1/\rho$ and diverges at $1/\rho$, so capacity is $\log_2\rho$. For a singleton the rate is zero. Restrict to feasible lengths when the gaps have a common divisor.

For slot cost $s>0$ and pulse cost $p\ge0$, capacity in bits per cost unit is the unique $C$ satisfying
$$
\sum_{g\in G}2^{-C(sg+p)}=1.
$$

Put $q_g=2^{-C(sg+p)}$ and $\mu=\sum gq_g$. The product probability of each path at fixed $(n,w)$ is $2^{-C(sn+pw)}$, bounding its count. There are at most polynomially many such pairs below a cost ceiling. Rounding $wq_g$ to integer frequencies summing to $w$ gives a multinomial family of log size $wH(q)+o(w)$ by factorial growth.

Since $H(q)=C(s\mu+p)$, these families attain the bound. They use $1/\mu$ pulses per slot and $1/H(q)$ pulses per bit. At imposed mean gap $\mu$ maximise entropy at that mean instead. The law proportional to $x^g$ matches the mean since the derivative of the mean with respect to $\log x$ is the variance. Nonnegative relative entropy proves maximality.

Endpoints give deterministic gaps. For an unbounded upper gap use the convergent geometric series or increase the finite cap to infinity. With $s=0$ and positive $p$, the finite alphabet gives $\log_2|G|/p$ bits per cost. Unbounded waiting then allows unbounded bits per pulse. This calculation is the unequal-duration argument of [Shannon](https://www.cs.yale.edu/homes/yry/readings/general/shannon1948.pdf).

### Bronze dial, sonogram, Hume clock and wheel

A beat may touch each buffer at most once. For round robin on $b$ buffers the allowed lengths are precisely $1,\ldots,b$. A pulse at each beat end gives the preceding gap formula, with capacity root $\sum_{g=1}^b\rho^{-g}=1$. For a fixed irregular order count legal prefixes by trying each next cut up to the first repeat. Reverse this recurrence for suffix counts.

With four tiles visiting alternating buffers twice each, the transfer order is `AABBAABB`. Only the three boundaries between unlike letters permit merging. Their choices are independent. The beat polynomial is $u^5(1+u)^3$. The unique fastest loads $1,2,2,2,1$ give the eight-slot cut mask `10101011`. Reading only occupancy on the five active beats gives `11111`.

This explains what survives serialisation of overlapped fetch and write operations. The fixed fastest schedule has one word, hence zero payload. The full eight schedules carry three bits with mean $13/2$ pulses. A single wire cannot recover the simultaneous port identities merely from the occupied beats.

Encode Hume's durations 1 and 2 by `0` and `10`. Then $D_n(u)=[z^n](1-z-uz^2)^{-1}$ and $N(n,w)=\binom{n-w}w$. The total is $F_{n+1}$ with $F_0=0,F_1=1$. Allowing a final unmatched 1 gives $\binom{n-w+1}w$ and $F_{n+2}$. This is the linear no-adjacent-ones rule of Zeckendorf coding.

The scale is $\varphi=(1+\sqrt5)/2$. The maximum rate is $\log_2\varphi$. The duration probabilities $\varphi^{-1},\varphi^{-2}$ give pulse density $1/(\varphi+2)$ and that density divided by $\log_2\varphi$ pulses per bit. At age $n$ the complete words form a maximum prefix family since appending zeros pads any shorter prefix family injectively.

The wheel suggests a different experiment. Fix $\alpha=1/\varphi^2$ and code the rotation by $\lfloor x+(i+1)\alpha\rfloor-\lfloor x+i\alpha\rfloor$ for $0\le x<1$. A fixed phase gives one word. Variable phase has exactly $n+1$ words, cut at $\{-i\alpha\}$ for $0\le i\le n$. Irrationality separates the cuts. Each interior cut increments a distinct prefix sum.

The weight is $\lfloor x+n\alpha\rfloor$, so under uniform phase its mean is $n\alpha$. Under uniform use of the distinct words, average the values $\lfloor(n-i)\alpha\rfloor+\lceil i\alpha\rceil$ at the left endpoints. The whole-bit payload is $\lfloor\log_2(n+1)\rfloor$ and the asymptotic rate is zero. An arbitrary two-arc cut still has at most $2n$ endpoints.

The phase experiment assumes an ideal rotation and an explicit cut. A finite register may store a chosen finite prefix. A deterministic finite machine without external input eventually repeats, so it cannot generate this infinite irrational-frequency sequence exactly. Neither the wheel fit nor the acoustic picture supplies a new binary alphabet.

## 4. Encoders and comparison points

A branch with $m$ completions occupies the next $m$ integers in rank order. To send a rank, subtract entire preceding branches and descend into the first branch that contains it. The decoder adds the same skipped counts. A leaf has remaining rank zero. Induction gives an inverse. Reject an impossible edge, a partial word, trailing data or a rank outside the chosen payload.

Use the queue recurrence for arrivals, the gap formula after subtracting one gap and pulse for timing, and the state $(\text{zeros left},\text{ones left},\text{last level},\text{run length})$ for the 80-slot encoder. In the latter try 0 before 1, require the first bit low and last high, and forbid length six. The counts fit in 81 bits even without exploiting those constraints.

A fixed horizon gives a finite table, a register for the residual rank, comparators and subtractors. Counts can be saturated at the payload size for encoding. Consecutive blocks need no separators with the stated boundary conditions. A near-capacity sequence of growing tables does not imply one fixed-size machine attaining an irrational rate.

### A three-state Fibonacci stream

Take the no-adjacent-ones transition matrix with rows $(1,1),(1,0)$. Its cube has rows $(3,2),(2,1)$. Split the zero state in two. Duplicating each edge ending at zero gives eight edges from the old zero state and five from the one state. Partition the eight into two groups of four. Drop one of the five. This is classical [state splitting](https://onlinelibrary.wiley.com/doi/abs/10.1002/0471219282.eot341).

| State | Input 00 | Input 01 | Input 10 | Input 11 |
|:--|:--|:--|:--|:--|
| A | 000 A | 000 B | 001 C | 101 C |
| B | 010 A | 010 B | 100 A | 100 B |
| C | 000 A | 000 B | 010 A | 010 B |

Start in A. When the same block appears twice in a row of the table, the next block distinguishes A from B because their output sets are disjoint. Terminate a finite message by sending the entry for 00 once more. That flush costs three slots and either zero or one high. The table guarantees legality across the join. Silence can last forever.

Let $L(u)$ have rows $(1,1,u+u^2),(2u,2u,0),(1+u,1+u,0)$. For $m$ input pairs there are $4^m$ data messages. The flushed weight polynomial is row A of $L(u)^m$ times the column $(1,u,1)^T$. Use its derivative at one for the finite mean. Unflushed prefixes can coincide until the next output arrives.

Under uniform input pairs the stationary state proportions are $(2,2,1)/5$ by multiplying by $L(1)/4$. Every state reaches every other and A has a loop. Conditional mean highs are $3/4,1,1/2$. This gives $4/5$ highs per triple and $2/5$ per bit at rate $2/3$.

### Fixed reference codes

Manchester maps a bit to `01` or `10`. It gives $2^m$ words, polynomial $2^mu^m$, minimum Hamming distance two and maximum level run two. It needs two slots and one high per bit. Its mid-bit edge is guaranteed even when the data never change.

Use 8b/10b data symbols with a known initial running disparity, the signed excess carried between groups. Exclude controls and idle overhead. For the [data mapping tables](https://en.wikipedia.org/wiki/8b/10b_encoding), 13 of 32 six-bit parts reverse the sign and three of eight four-bit parts reverse it. The alternate final seven has the same weight as its primary version at the same entering sign.

Exactly $13\cdot5+19\cdot3=122$ bytes reverse the overall sign. A sign change contributes one extra high from negative or one fewer from positive. Thus the transfer rows, ordered negative then positive, are $(134u^5,122u^6)$ and $(122u^4,134u^5)$. This agrees with the [running disparity rule](https://www.ieee802.org/17/documents/presentations/may2001/gfp.pdf#page=33).

For $m$ bytes, return to the initial sign occurs in $(256^m+12^m)/2$ cases by diagonalising at $u=1$. Those have weight $5m$. The remaining $(256^m-12^m)/2$ have weight $5m+1$ from negative or $5m-1$ from positive. The initial-state decoder inverts each table and updates that state. This gives $256^m$ words and $5/8$ highs per bit in the limit.

The [five-slot run bound](https://www.ti.com/lit/ug/snla187/snla187.pdf#page=26) concerns consecutive equal levels. Balanced running disparity supports a link that blocks a DC component. A constant low pulse fraction may be incompatible with such a link.

### The 80-slot construction

Use the bronze cut rule with lengths one through five for successive alternating runs of voltage. It acts on level changes here. With prescribed first and last levels 0 and 1 there are equally many low and high runs. Put
$$
A_r(t)=[x^t](x+x^2+x^3+x^4+x^5)^r
=\sum_{j=0}^{\lfloor(t-r)/5\rfloor}(-1)^j\binom rj\binom{t-5j-1}{r-1}.
$$

Subtract one per run and expand $(1-x^5)^r/(1-x)^r$ to get the sum for $r>0$. Use $A_0(t)=[t=0]$. The weight layer is $L_w=\sum_{r=1}^{\min(w,80-w)}A_r(w)A_r(80-w)$. Weight zero has no legal word. The entire alternating-run language has capacity root $\sum_{g=1}^5\rho^{-g}=1$ since the starting level and run lengths determine the sequence.

| Layer statistic | Words |
|:--|--:|
| Largest layer below weight 29, at 28 | 27,075,575,000,693,458,275 |
| $2^{65}$ | 36,893,488,147,419,103,232 |
| Weight 29 | 72,132,939,227,850,469,070 |
| $2^{66}$ | 73,786,976,294,838,206,464 |

Use the first $2^{65}$ ranks at weight 29. All lighter single layers fail. A change between distinct equal weights flips at least two slots. Ranks zero and one differ just at zero-based positions 56 and 57. Thus both minimum Hamming distance and minimum substitution span equal two. One high can move by one slot undetected. No jitter immunity is implied by a bound on equal levels.

If weight may vary, layers through 28 together contain 39,812,715,832,157,976,379 words. This invalidates a minimum peak of 29 for unconstrained mixtures. The exchange argument in section 1 gives their exact energy optimum. In particular the single-layer optimum is conditional on the chosen design class.

The proposed block costs $(80s+29p)/65$ per bit. Compare with $2s+p$, $(10s+5p)/8$, $s+p/2$ and $3s/2+2p/5$. Direct cross multiplication proves the regimes in the findings. At a required maximum silence of five slots the three-state stream is inadmissible. The fast block meets that cap, but its 29 highs in 80 slots give a persistent imbalance.

For a run-length code at capacity take $R=\log_2\rho$ and $d_*=1/\mu$ from section 3. The block wins on cost precisely if
$$
(80R-65)s+(29R-65d_*)p<0.
$$
For Hume substitute $R=\log_2\varphi$ and $d_*=1/(\varphi+2)$. For an optimally cost-shaped gap code use $C$ of section 3 instead. The block wins precisely for $C(80s+29p)<65$. Such comparisons require both waveforms to be admissible on the link.

## 5. A finite timing bound with independent jitter

Use ordered pulse positions $0=x_0<x_1<\cdots<x_w=n$. The start is a known nominal reference. Each received timestamp may move by any integer in $[-J,J]$, independently. Observe the pulses in order, including the paid endpoint, with no insertions or deletions. Put $h=2J+1$, require gaps in $[a,a+hq]$ with $a\ge h$, and first suppose $n=aw+hS$.

The maximum number of messages decodable with zero error is
$$
[z^S](1+z+\cdots+z^q)^w.
$$

Map each position to $y_i=\lfloor(x_i-ai)/h\rfloor$. The differences $y_i-y_{i-1}$ lie between 0 and $q$, and $y_w=S$. Within one such class, all possible $x_i$ lie in the same interval of $h$ consecutive slots for each $i$. The centre of each interval gives one common noisy output. At most one member per class is possible.

Conversely take $x_i=ai+hy_i$ for every allowed coarse path. Distinct paths differ by at least $h$ somewhere. Rounding each received residual to the nearest multiple of $h$ recovers every $y_i$. The bound is sharp for the specified endpoints. Sorting is safe since the smallest observed gap is at least one.

Without the congruence the same flooring gives an upper bound at $S=\lfloor(n-aw)/h\rfloor$. The coarse path ends less than $h$ slots earlier. Summing over pulse counts therefore changes the exponential upper bound by at most a polynomial factor. Lattice words at compatible lengths attain the capacity with $G=\{a,a+h,\ldots,a+hq\}$ by section 3.

This proof uses the maximum shift of any pulse, in the setting of [zero-error shift channels](https://arxiv.org/abs/1605.02441). A bound on the [total number of bit shifts](https://arxiv.org/abs/1803.06117) defines a different problem.

Take $J=1,a=3,q=4,w=16,n=144$. A gap is three times a number in $1,\ldots,5$. The exact count is $A_{16}(48)=10,651,488,789$, between $2^{33}$ and $2^{34}$. This proves optimality of 33 fixed bits among all such bounded-gap waveforms. A pair of successive coarse gaps $(2,4)$ versus $(3,3)$ with all others three attains timing distance three in the full dictionary.

Here and below timing distance means the largest absolute discrepancy between corresponding pulse times, minimised over distinct words. A radius $J$ needs distance greater than $2J$ on the locked grid. The full ordinary gap language at the same endpoints contains pairs differing by just one unit of timing, such as $(8,10)$ versus $(9,9)$ with all others nine.

A division-free decoder can store the allowed residual centres and compare to integer thresholds. The sender uses a table of remaining path counts. Include the endpoint pulse in the next interval's timing reference. The per-bit cost is $(144s+16p)/33$, beating unbiased binary only for $p>222s$. With no movement the full ordinary gap alphabet is strictly more capacious by the root equation.

## 6. Why the golden residue alone fails as a check

Index cyclic digits by powers of $X=\varphi^{-1}$. Require no adjacent ones across any join. The number at weight $w>0$ is $n\binom{n-w}{w}/(n-w)$ for $2w\le n$. Mark a pulse, distribute $n-w$ zeros in $w$ positive gaps and divide by $w$ choices of mark. Include the zero word. The total is the trace of the $n$th power of the two-state Fibonacci matrix by closed walks.

Equality modulo $\varphi^n-1$ is equivalent to the difference polynomial lying in the ideal generated by $X^2+X-1$ and $X^n-1$. The quadratic is the monic minimal polynomial and $X$ is a unit. Thus on the cycle the digit differences satisfy
$$
d_i=c_{i-1}+c_i-c_{i+1}
$$
for integral periodic carries, by multiplying the generator by $X^{-1}$. Conversely these equations give equal residues.

Legality gives $|d_i|\le1$ and $|d_i+d_{i+1}|\le1$. To see that all carries have magnitude at most one, choose a largest absolute value and reverse signs if necessary. Name nine consecutive carries $a,b,c,d,e,f,g,h,i$ with that maximum $e$ in the centre. For four successive entries $u,v,w,z$ impose
$$
|u+v-w|\le1,\qquad |u+2v-z|\le1.
$$

Since $c,g\le e$, $c+d-e\ge-1$ gives $d\ge-1$, and $d+2e-g\le1$ gives $d\le1-e$. Hence $e\le2$.

If $e=2$, then $d=-1,c=g=2$. Apply the same reasoning to the peaks $c$ and $g$. The predecessor of each must be $-1$, and the second predecessor must be 2. In particular $f=-1$, contradicting $d+e-f\le1$. This also covers short periods by repetition. The kernel checks the local inequalities and the periodic argument.

Any two adjacent nonzero carries must now be opposite by the adjacent bound. The single-digit bound forces the carry immediately before this pair to equal the second member. Propagate backwards around the cycle. If no such pair occurs, every nonzero carry is preceded by zero. The adjacent bound forces the same carry two places ahead. Periodicity gives $c_{i+2}=c_i$ in all cases.

Thus $d_i=c_i$. Odd lengths admit only zero differences. At even length a nonzero difference alternates opposite signs or alternates zero with one sign. In the latter case adjacency forces both words to be zero at the matching positions. The only nontrivial class consists of the zero word and the two alternating words. The three pair distances are $n/2,n/2,n$.

There are consequently two fewer residues than cyclic words at even lengths. The $n/2$ minimum applies within a collision class. The unrestricted cyclic language at length at least two contains words at distance one. The protocol uses the two weight-two members at length four, `1010` and `0101`. They maximise distance at that weight in this class. A receiver must read the phase because the residue erases it.

## 7. A protected register with a sharp rate step

### From hidden histories to parity symbols

At $B=2$ the length-24, 14-burst drained dot run has 178,474,296 histories. Select the first $2^{27}$ or $2^{26}$ lexicographic ranks for the respective modes. A source can generate these histories and the transmitter can recompute their ranks from arrivals. Both operations use section 2. From dots alone all these histories look identical.

Fourteen is the least burst budget for either payload in a single drained run of fixed length. The maximum over $k\le13$ and $0\le t\le k$ is 35,565,530. For all length-24 histories the label would need 28 bits. A lossless alternative for unrestricted inputs at a different length uses all 106,696,590 histories at $L=22,k=14$ with a 27-bit label. Reject unused ranks there.

The distances below describe the full binary payload modes. Restricting ranks gives lower bounds on the remaining distances. History playback adds no wire slots in this design because the receiver regenerates the history from the label. If the original dots must also be sent, add 24 slots and 24 highs for the selected length-24 run. Its timing is separate from the protected frame.

Assume one bit per Lear site, with even parity along every axis line. Number the $4^3$ sites by $x=16a+4b+c$ with $0\le a,b,c<4$. Write the 27 payload bits least significant first on the inner $3^3$ box in increasing site order. Fill each remaining site by XOR along a line, working in order of increasing number of coordinates equal to three.

For an information bit at $(a,b,c)$ its generator is the indicator of $\{a,3\}\times\{b,3\}\times\{c,3\}$. This proves consistency, linearity and independence by restriction. If $U$ is the length-four even parity space, the code is $U^{\otimes3}$. Its orthogonal space $C^\perp$ is spanned by the 48 line checks since their common kernel is precisely this product.

The rank is $64-27=37$. A nonzero word needs two occupied slices along the first axis. Each is a nonzero parity plane requiring at least two nonzero even rows. Consequently weight is at least eight. Equality requires two equal slices, each two equal rows of weight two. There are $\binom42^3=216$ such boxes. This proves the minimum without enumerating $2^{27}$ words.

### An order for the register

Use zero-based transmission positions $t=0,\ldots,63$. The first eight site numbers are
$$
(0,54,23,45,9,53,3,59).
$$

Advance eight positions by applying $T(a,b,c)=(b,a+1,c-1)$ modulo four. These seeds produce a permutation, tabulated under `order` in the data. The map takes lines to lines. The construction was found by searching small permutations with this symmetry and scoring rank losses. Its proof uses the exhibited order alone.

Write $z_t$ for the bit at the resulting site. The second mode adds
$$
z_6+z_{15}+z_{30}=0\quad\text{over }\mathbb F_2.
$$

The sites are 3, 34 and 24. Set the inner bit at site 0 to the XOR of sites 1, 2, 34 and 24 before filling the array. Use the other 26 bits for payload. This is one independent relation. Of the minimum boxes, 145 survive, including positions $\{0,9,13,22,35,43,50,58\}$.

### Finite independence proof

The check column for a transmitted site has ones at $4a+b,16+4a+c,32+4b+c$. Add row 48 on the three specified positions in the second mode. A set $S$ of erasures is uniquely recoverable precisely when its columns are independent. Otherwise a nonzero kernel word on $S$ agrees with zero outside $S$.

The same test on $S\cup T$ decides whether arbitrary errors on two alternative supports $S,T$ can be confused. A nonzero difference on the union splits into two error patterns, one on each support. Conversely, equal received words force such a difference. Testing full intervals therefore covers every possible subset, including nonconsecutive changes.

For a single interval take every cyclic window. For two checks take all unordered pairs of distinct cyclic windows at the same length, including overlaps. The counts in the table measure failing placements. They count neither error patterns nor distinct unions.

| Interval test | Placements | 27 bits | 26 bits |
|:--|--:|--:|--:|
| One of length 37 | 64 | 0 | 0 |
| One of length 38 | 64 | 64 | 29 |
| Two of length 16 | 2,016 | 0 | 0 |
| Two of length 17 | 2,016 | 8 | 0 |
| Two of length 18 | 2,016 | 432 | 221 |

The forward oracle eliminates check columns on the union. The reverse oracle deletes those positions from every generator row and tests whether the information dimension falls. The following smaller exhaustive certificate proves the zero entries. It also supplies a way to reproduce them without trusting either oracle.

1. For starts 0 through 7 check one 37-window and pairs of 16-windows at forward separations 16 through 32. For pairs of 17-windows use separations 17 through 32. Choose the shorter direction around the ring. Overlaps fit inside 37 positions.

2. For the ordinary matrix, shifting both starts by eight only permutes parity rows. For the augmented test, independence before augmentation suffices. When an ordinary 17-pair fails, test all eight rotations with the added row. This avoids assuming symmetry of the extra check.

3. Arrange the selected check columns as rows. Visit parity components from high to low. If any remaining row has that component set, select the first such pivot, XOR it into every row with that bit and retire the pivot. Independence is equivalent to no rows left at the end. Row additions preserve rank and each retired pivot contributes one.

In `Pulse.lean` each row has a 64-bit lane. The low-bit mask `used` selects qualifying rows, and `used XOR (used AND (used - 1))` isolates the first occupied lane, or zero. Multiplication by $2^{64}-1$ fills that lane. The selected row modulo $2^{64}-1$ recovers its unshifted value since each lane starts at a multiple of 64 bits and rows have at most 49 bits.

Multiplying that value by `used` broadcasts it into disjoint lanes without carries. XOR clears the pivot component. This explains the executable kernel certificate `cyclicWindows`. The reduction from rank to the integer lane algorithm is a mathematical proof here. The checker evaluates the finite integer predicate.

### Sharp failures and a converse for every subset

The following supports give explicit nonzero words. Each list is in transmission order. XOR the columns at the listed positions to verify them.

- $U_1=\{3,7,15,18,19,38,41,42,46,48,53,54\}$ lies in $[3,19]\cup[38,54]$. It satisfies the original checks and fails the additional one.
- $U_2=\{0,1,2,3,7,8,9,10,11,12,13,14,15,16,17,20,21,26,27,28,29,30,31,34,36,37\}$ lies in $[0,17]\cup[20,37]$. It satisfies both sets of checks.

The second word spans 38 positions. Thus the first undetectable symbol span is 38 in either mode. No 27-bit code of length 64 can do better, since deleting 38 positions leaves only 26 bits. Unknown burst correction ends at 16 or 17 respectively. The witnesses use ordinary nonwrapping intervals, so all three thresholds also hold for linear frames.

For the fixed order, translation by $U_1$ partitions the $2^{27}$ codewords into disjoint pairs. Both members of a pair cannot belong to any code correcting a 17-symbol burst. This proves a bound of $2^{26}$ even for nonlinear subsets. The extra check selects one member of every pair and the rank certificate proves that all other conflicts are gone too.

A general upper bound for unknown span $b$ follows by deleting two disjoint length-$b$ intervals. With $K$ bits one needs $2b\le64-K$. At 27 bits this leaves room up to 18. The one-bit converse concerns the exhibited order and parent code. It leaves open what other permutations can achieve.

### Clock and frame

Use a five-slot spacing on the two alternating golden phases. The phase mask for bit 0 has offsets 0 and 10. Bit 1 uses 5 and 15. For each frame, transmit a pilot at slot 2 and data pulses at
$$
7+20t+5z_t,\qquad 17+20t+5z_t,\qquad 0\le t<64.
$$

All other slots from 0 through 1,304 are zero. Repeat every 1,305 slots. The last data pulse is at 1,277 or 1,282. Ordinary separations, including pilot to data, range from 5 to 15. The next pilot follows the final data pulse by 25 or 30. Every frame contains 129 highs. Its nominal pulse density is $129/1305$. The framing overhead is included.

The pilot and long gap support integer phase acquisition with known slot duration, no frequency error, and no lost or added pulses during acquisition. For $J\le1$ an ordinary separation is at most 17 and the marker at least 23. The first pulse after the long gap is the pilot. Relative times differ from nominal by at most two, so rounding to the nearest multiple of five recovers the phases.

This receiver uses one observed marker and a subsequent frame. It can start in the middle of a stream by waiting for the marker. It learns the data grid to the precision needed for decisions. An exact common offset can be indistinguishable from a common timestamp error.

To see the asynchronous obstruction, compare an all-zero array with any nonzero legal array, placing the latter two slots earlier. Corresponding times now differ by $-2$ or 3, including the pilot. Their integer radius-two intervals overlap everywhere. The coordinatewise integer midpoints are strictly ordered and give a common train even on repetition.

With an exact frame origin the minimum timing distance is five. Every changed bit moves two pulses by five and every unchanged pulse stays put. Radius two is correctable by nearest centres. Radius three fails by the same midpoint construction with no origin shift. These bounds assume an ordered train of distinct timestamps. They give no tolerance to accumulated oscillator drift.

### Arbitrary flips and unknown intervals after lock

Fix $0\le J\le2$. Each nominal pulse centre has a disjoint bin of $2J+1$ slots. A valid jittered word has one high in every selected bin and none elsewhere. Compare the sets of all possible jittered outputs of two distinct words. Movement within a selected bin is part of the channel model. Detection below concerns changes to a different payload.

Each differing symbol has four bins whose occupancies differ. The minimum Hamming distance between the two output sets is four times the symbol distance, since agreeing pulses can use identical offsets. The overall minimum is 32 by the box witness. Thus 31 flips cannot turn one payload into another, and 15 are correctable. Splitting a minimum difference in half shows failure at 16.

For distance in slots let the span of a nonempty set be its last index minus its first plus one. For a symbol difference whose first and last indices differ by $r$, the first changed bin is centred at $7+20i$, the last at $22+20(i+r)$. The least span of changed slots is
$$
20r+16-2J.
$$
Choose the two extreme changes inward and match all shared pulses. The lower bound uses the same extreme bins.

Since the first differing symbol span is 38, the first undetectable raw burst has span $756-2J$. It is witnessed by $U_2$. All shorter intervals also permit known erasure correction. For unknown burst correction the relevant distance is the least maximum length of two intervals covering a difference. The first ambiguous length is $336-2J$ for 27 bits and $356-2J$ for 26.

To prove the latter statements put $b=16$ or $17$ respectively and suppose two intervals of lengths at most $20b+15-2J$ cover all the changes. If any changed cell has changes in both intervals, the combined span is at most twice that length plus $15+2J$. Even for $b=17$ this is less than $756-2J$. Overlapping intervals already fail by the same span bound.

Otherwise each changed cell is covered by a single interval. An interval containing every change in its assigned cells spans at most $b$ symbols by the extreme-bin formula. The two-window certificate rules out the resulting cover. For equality take $U_1$ or $U_2$ and push each group's extremes inward independently. Splitting the changes between the two intervals gives a received word with two explanations.

The matching argument also survives on the wire. Every translated pair has the same changed cells and admits these inward choices. For a required correction span from $336-2J$ through $355-2J$ the largest subset of this parent dictionary has precisely $2^{26}$ words. For spans through $335-2J$ all $2^{27}$ work. This is a joint timing, energy and error-control bound at the stated frame length.

### Holding everything except the order fixed

In increasing site order the first nonzero span is 22. A nonzero row spans at least two. The first occupied row of a plane needs a later copy of its last occupied site by column parity. That adds at least four to its span. The same argument with the first occupied plane adds 16. The box with indices 0 and 1 on each axis attains 22.

Two intervals of length five cannot cover an occupied plane individually, since each plane needs span six. Both intervals must therefore meet every occupied plane. Each would have to straddle the same plane boundary. Its intersection on either side lies within one row, so the two intervals together cannot cover a legal nonzero plane. At span six the two faces of the same box give ambiguity.

With the same pulse cells and pilot this gives detection through $435-2J$ and correction through $115-2J$ slots by the span calculation above. The new order adds 320 detectable slots and 220 correctable slots at identical payload, weight, jitter and frame length. This comparison changes only the wiring between the cube and serialiser.

### A finite receiver

After lock replace each data bin by its occupancy bit. A single raw flip affects at most one occupancy. For arbitrary flips, compute each cell's Hamming costs against `1010` and `0101`. Enumerate assignments to the systematic bits with cumulative cost at most 15, fill the checks and test the full cost. The true codeword survives and no other can. The pilot is unnecessary after lock.

For an unknown burst, slide a candidate interval of the guaranteed width through the frame. Ignore every bin intersecting it. Each unaffected bin of a cell fixes the phase. Discard inconsistent assignments. Solve the remaining unknown cells by XOR elimination. In a cell left unknown the candidate interval touches all four bins. This requires the same extreme-bin span used in the proof.

Two successful trials with different answers would cover every differing bin between them. For each such bin choose a changed slot where one trial touches it. This gives the forbidden two-interval cover. The proof applies to partial bin intersections.

Both decoder searches are bounded. For strict validity outside a noise promise, check the original slots against the allowed pulse counts and error budget before accepting.

All transmitted indices, masks and rank tables have fixed widths. The queue rank uses comparisons, additions and subtractions. The parity circuit uses XOR. The phase encoder needs a counter and a selector. Integer division in coordinate descriptions can be wired as bit selection or replaced by fixed lookup, and the receiver can compare against precomputed bin endpoints.

This is a finite-state construction with a bounded search decoder. It makes no throughput, circuit area or measured energy claim. Limits for substitution bursts assume lock throughout. A burst can erase or forge the marker during acquisition. A burst meeting two already aligned frames is handled by applying the bound in each affected frame.

## 8. What is established

| Level | Claim | Scope |
|:--|:--|:--|
| N0 | Unequal duration capacity, run counts, Fibonacci coding, state splitting, product parity, projection and pairing bounds | Classical methods |
| Prior local results | Queue burst price, golden carry collision and the basic Lear cube | Derived here again, with no priority claim |
| N1 | Exact 80-slot layer optimum, bounded-gap timing example, selected queue interface, order and added parity | Concrete results relative to the supplied artifacts |
| N2 candidate | Sharp two-step maximum dictionary size under simultaneous jitter and unknown bursts | Fixed order, parent dictionary, phase cells and locked channel only |

The final row combines the explicit independent-window certificate, the pair obstruction and the physical lift through partial cells. It is a candidate for further comparison with prior constructions. The evidence does not establish worldwide priority, optimality among all permutations or optimality over arbitrary binary signalling formats.
