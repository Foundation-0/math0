# Norm +1 metallic clocks, higher-degree gap laws, and prime-power Witt carry

| Clock | Periodic states at denominator dividing $q$ | Effect on the residue return count |
|---|---:|---|
| Norm $-1$ metallic, supplied theorem | $q^2$ | Exact Smith count |
| Norm $+1$ metallic | **$q^2+1$** | **Add one at every age** |
| Tribonacci | **$q^3+2[2\mid q]+\sum_L L(P_L^++P_L^-)$** | A three-cycle and signed pair corrections |
| Tetranacci at $q=1,2,3,4,5$ | $1,26,89,286,625$ | A residue can already have six representatives |

For the norm $-1$ lift, rank one occurs exactly at odd primes dividing $m^2+4$. For the rational scale $3722/2705$, the orbit of $1/2$ grows in denominator at every subsequent step after step one, while another positive rational has least period five.

All ages count individual greedy digits. We count actual states in the real interval, including zero. Write $[E]$ for the indicator of a condition. The full periodic-states census is regenerated deterministically by the verifier and pinned by SHA-256 in the certificate; no external table file is required.

## 1. What the residue calculation measures

Let $R=\mathbb Z[\beta]$ for a Pisot unit of degree $k$. Use columns in the power basis and denote multiplication by $\beta$ by $C$. A state $x\in q^{-1}R\cap[0,1)$ projects to the coefficients of $qx$ modulo $q$. The quotient is $(\mathbb Z/q)^k$, and $T(x)=\beta x-\lfloor\beta x\rfloor$ induces $C$ there. Since $\det C=\pm1$, the quotient action is a permutation.

Every forward orbit is eventually periodic. The real coordinate stays in the interval. Each other embedding follows $y\mapsto zy-d$ with $|z|<1$ and bounded digits, hence stays bounded. Inverting the embedding matrix bounds the integer coefficients at fixed $q$.

Finitely many states remain. Conversely every residue has a representative in the strip by integer translation. Its eventual cycle projects onto the entire initial residue orbit, proving at least one periodic representative per residue. The periodic set is finite by the same argument with uniform conjugate bounds from infinite past digits.

Its permutation maps one periodic fiber bijectively to the next.

Let $F_q(n)$ count states fixed by $T^n$ and define

$$
K_C(q,n)=\prod_{i=1}^k\gcd(q,\delta_i(C^n-I)).
$$

Here $\delta_i$ are positive Smith factors in divisibility order. The matrix has full rank since none of the roots has modulus one. Unimodular basis changes remain invertible modulo $q$, and $\delta_i w_i=0\bmod q$ has $\gcd(q,\delta_i)$ solutions. Thus $K_C$ counts fixed residues.

Over a residue orbit of length $L$, let $\sigma$ be the permutation of one fiber after $L$ steps. That orbit contributes $L[L\mid n]$ to $K_C$, and when $L\mid n$ it contributes $L|\operatorname{Fix}(\sigma^{n/L})|$ to $F_q(n)$, otherwise zero. This is the source of every correction below.

Counts for least period $n$ follow by subtracting proper divisor counts recursively, then dividing by $n$ for cycles.

## 2. H1: the positive conjugate adds one fixed point

Let $m\ge3$, $\beta^2=m\beta-1$, $c=\beta^{-1}=m-\beta$, and

$$
t=1-c=\beta-(m-1),\qquad \beta t=t+m-2.
$$

The larger root lies in $(m-1,m)$, with irrationality following from $(m-1)^2<m^2-4<m^2$. The continuation of the endpoint $1$ is $t$, followed by the constant digit $m-2$. In particular $t=(m-2)/(\beta-1)$ and $\bar t=1-\beta$.

The identity $1/(\beta-1)=t/(m-2)$ explains the denominator $m-2$. The Parry tail itself has value $t$, never the rational $1/(m-2)$.

**Theorem.** With $x$ real and $y$ its conjugate on the embedded lattice, the exact periodic test is membership in

$$
D_m^{(+)}=([0,t)\times[-\beta,0])\ \cup\ ([t,1)\times[1-\beta,0]).
$$

For independent coordinates this is the region of bounded complete greedy histories. A version with a unique inverse everywhere takes both bottom edges open and restores just $(t,1-\beta)$. These conventions agree on every embedded lattice.

**History and inverse proof.** For a target $(u,v)$ the predecessor of digit $d$ is $(c(u+d),\beta(v+d))$. For $u<t$, the digits $0,\dots,m-2$ start in the left rectangle and $m-1$ starts in the right one. For $u\ge t$, digits $0,\dots,m-3$ start in the left and $m-2$ in the right. This uses $\beta t=m-2+t$ and the exclusion of $x=1$.

For a digit starting in the left rectangle the image heights are $[-d-1,-d]$. For one starting in the right they are $[-d-t,-d]$. Stacking them gives precisely the stated target interval in either case, since $m-1+t=\beta$. Thus the domain maps onto itself, and all its points have bounded backward histories.

Conversely, along any bounded complete history compare the height at time $-j$ to zero at the same real coordinate. The latter starts in the domain and its image stays there. The discrepancy at time zero tends to zero as $c^j$. The vertical section is closed, proving necessity.

With open bottoms adjacent intervals assign each cut to the interval ending there. Before restoring the additional bottom point there is no predecessor for it in the open-bottom region. After restoration it is its own unique predecessor. For lattice pairs $y=-\beta$ would give $x=-c$, and $y=1-\beta$ gives exactly $x=t$. At a cut $y=-j$ we have $x=-j$, leaving only $(0,0)$.

Also $x=0$ forces $y=0$.

The inverse preserves $q^{-1}R$ since $c\in R$. The embedded domain is finite, so the bijection proves pure periodicity in both directions. The only rational state on a cycle is zero, by $y=x\le0$.

**Crossing proof.** For any fixed class take $e\in q^{-1}R$ and enumerate its strip representatives by

$$
x_j=e+j\beta-\lfloor e+j\beta\rfloor,\quad
y_j=\bar e+jc-\lfloor e+j\beta\rfloor,\qquad j\in\mathbb Z.
$$

The floor increases by $m-1$ if $x_j\ge t$, by $m$ if $x_j<t$. Hence $y_j=y_{j-1}-h(x_j)$, where $h=\beta-1$ in the first case and $\beta$ in the second. The open-bottom test is exactly $y_{j-1}>0\ge y_j$. Strict decrease by at least $\beta-1$ gives a unique crossing.

The closed-bottom test additionally permits $y_{j-1}=0$, forcing the previous point to be zero and the next one $t$. Both are fixed, both in the zero class. No other equality occurs.

Consequently for all $m,q,n$ in the question,

$$
\boxed{N_q=q^2+1,\qquad F_q(n)=K_{M_+}(q,n)+1.}
$$

Specifically $U_0=0,U_1=1,U_{j+1}=mU_j-U_{j-1}$ gives $M_+^n=\left(\begin{smallmatrix}-U_{n-1}&-U_n\\ U_n&U_{n+1}\end{smallmatrix}\right)$ by induction.

The entry gcd and absolute determinant of $M_+^n-I$ give $\delta_1=\gcd(U_n,U_{n-1}+1)$ and $\delta_2=(U_{n+1}-U_{n-1}-2)/\delta_1$, since the trace exceeds two. At age one the fixed states are $dt/(m-2)$ for $0\le d\le m-2$ with $(m-2)\mid qd$, giving $1+\gcd(q,m-2)$.

| $m$ | $q$ | $N_q$ | $F_q(1)$ | $F_q(2)$ | $F_q(3)$ | $F_q(6)$ | $F_q(12)$ | $F_q(24)$ | $F_q(48)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3|1|2|2|2|2|2|2|2|2|
|3|2|5|2|2|5|5|5|5|5|
|3|5|26|2|6|2|6|6|6|6|
|4|6|37|3|13|3|37|37|37|37|
|5|9|82|4|4|28|28|28|28|28|
|8|12|145|7|13|19|37|145|145|145|
|18|32|1025|17|65|17|65|129|257|513|

For the graph check $b=q(x-y)/(\beta-c)$ satisfies $|b|<2q$ on the domain since $1+\beta<2(\beta-c)$ for $m\ge3$. Each $b$ allows exactly $q$ consecutive $a$ starting at $-\lfloor b\beta\rfloor$. The verifier also includes $b=\pm2q$, detects cycles directly, tests the inverse, and compares with the residue permutation and Smith factors.

## 3. H2: an exact boundary correction for every cubic modulus

### 3.1 A finite box with a rational certificate

For $k=3,4$ take $P_k(X)=X^k-\sum_{i=0}^{k-1}X^i$. The matrix $C_k$ sends $(a_0,\ldots,a_{k-1})$ to $(a_{k-1},a_0+a_{k-1},\ldots,a_{k-2}+a_{k-1})$. The positive root $\beta$ lies in $(1,2)$ and is unique there by the strictly decreasing reciprocal sum.

For $1<r<\beta$ we have $2r^k>r^{k+1}+1$. Set $f(r)=r^k(2-r)$. Then $f(1)=1$ and $f(\beta)=1$ since $\beta^k=\sum_{i=0}^{k-1}\beta^i$ gives $\beta^k(2-\beta)=1$ by the geometric sum. The derivative $f'(r)=r^{k-1}(2k-(k+1)r)$ vanishes exactly once on $(1,\beta)$ at $r=2k/(k+1)$, which lies in $(1,2)$.

Since $f$ increases then decreases on $(1,\beta)$ and equals $1$ at both endpoints, $f(r)>1$ throughout the interior.

Rouche on $(X-1)P_k=X^{k+1}-2X^k+1$ puts $k$ roots inside $|X|=r$. On the unit circle $|2-X|=1$ forces $X=1$. Thus all remaining roots of $P_k$ have modulus below one. An integral monic factor omitting $\beta$ would have constant term of absolute value strictly between zero and one. This proves irreducibility, and the constant term gives a unit. The argument applies to every $k\ge2$.

In the cubic there is a nonreal pair $z,\bar z$ (both critical values of $P_3$ are negative) with $|z|^2=1/\beta$, $\beta>9/5$. In the quartic the negative root is $-r$ with $3/4<r<4/5$ by substitution. Uniqueness follows from $r^4(2+r)=1$. Here $\beta>19/10$ and the complex pair has squared modulus $1/(r\beta)<40/57$. In both cases all contracting moduli are below $6/7$.

The coefficient bounds used in the finite graphs admit a reproducible proof. Let $a_i$ be real power-basis coefficients of such a point, so on our mesh $a_i$ is an integer divided by $q$. Put

$$
H_{ij}=\operatorname{Tr}(\beta^{i+j}),\quad
r_i(X)=\sum_{\ell=0}^{k-1}(H^{-1})_{i\ell} X^\ell,\quad
b_{ij}=(C_k^j e_0)_i.
$$

Applying $H^{-1}$ to the trace coordinates gives $a_i=\sum_z r_i(z)x_z$, summing over all embeddings. Indeed $H$ is the transpose of the Vandermonde matrix times that matrix. In particular $\sum_z r_i(z)z^j=b_{ij}$.

At a contracting embedding a bounded past gives $x_z=-\sum_{j\ge0}d_j z^j$ with $d_0$ most recent. Hence

$$
a_i=r_i(\beta)x+\sum_{j\ge0}d_j\big(r_i(\beta)\beta^j-b_{ij}\big).
$$

Trace powers start at $k,1,3$ (also $7$ for $k=4$) by Newton identities, then obey the recurrence. The determinants are $-44,-563$ respectively. The absolute row sums of $H^{-1}$ are below two. This bounds the tail from $j=64$ by strictly less than $42(6/7)^{64}$, by summing the contributions of at most three contracting roots.

The finite certificate below encloses $100a_i$ strictly. Bisect $P_k$ to adjacent integers $l,l+1$ at scale $S=2^{200}$. For a power $j>0$ use the interval with endpoints $\lfloor l^j/S^{j-1}\rfloor,\lceil(l+1)^j/S^{j-1}\rceil$ divided by $S$. Apply the coefficients of $r_i$ to shifted powers to enclose $r_i(\beta)\beta^j$.

For each term, including the $x$ term, enlarge its interval to include zero before summing. Add the symmetric tail and round outwards.

| $k$ | $100a_0$ | $100a_1$ | $100a_2$ | $100a_3$ |
|---:|---|---|---|---|
|3|$(-154,102)$|$(-125,122)$|$(-64,110)$| |
|4|$(-172,105)$|$(-179,145)$|$(-129,128)$|$(-76,109)$|

The routine `Bonacci.box` implements these finite sums. For each allowed nonconstant numerator tuple $b$, write $s=\sum_{i>0}b_i\beta^i$. The constant numerator runs from $-\lfloor s\rfloor$ to $q-1-\lfloor s\rfloor$. For nonzero $b$, $s$ is irrational by irreducibility. Refining the integer power enclosure therefore decides the floor, using the strict upper endpoint.

The zero tuple is handled directly. The digit is obtained after multiplication by $C_k$ by taking the floor of the numerator value and dividing with floor by $q$. The finite directed graph retains all cycles, even if other paths exit the box. This proves exhaustiveness without a transient cutoff.

### 3.2 Four gaps and one triple

From here to section 3.5 let $k=3$. Two distinct periodic states in the same class differ by a nonzero $v\in R$ with $|v|<1$. Their iterates stay distinct, since the periodic set is a permutation. Every difference has all coefficients strictly below four in absolute value by section 3.1. The next signed difference is $\beta v-e$, $e\in\{-1,0,1\}$.

Keep only vertices with both incoming and outgoing edges, repeating to stability.

The following small finite proof is included so that the classification can be checked apart from any modulus.

1. Use triples $(a,b,c)$ from $[-3,3]^3\cap\mathbb Z^3$ with $(b,c)\ne(0,0)$ and $a+\lfloor b\beta+c\beta^2\rfloor\in\{-1,0\}$.

2. From each retained triple form $(c-e,a+c,b+c)$ for each $e$. Keep edges with both ends in the current set. Intersect the set of sources with the set of targets.

3. The sizes are $26,16,10,8$, stable at $8$. The last set is the signs of the following four positive elements, as checked by `gap_proof`.

$$
A=2-\beta=\beta^{-3},\quad B=2\beta-\beta^2=\beta A,\quad
C=1-B,\quad D=A+B=1-\beta^{-1}.
$$

Order each pair as $(x,x+g)$, $g>0$. Since $\beta A=B$, $\beta B=1-D$, $\beta C=1+B$, $\beta D=1-A$, the retained edges are exactly the following possibilities before testing the two actual digits. The lower image is $\beta x-h$. A minus sign means that the images exchange order.

| $g$ | New gap | Digits in old order | $h$ | Sign |
|---|---|---|---|---|
|$A$|$B$|$00$ or $11$|$0$ or $1$ respectively|$+$|
|$A$|$C$|$01$|$C$|$-$|
|$B$|$D$|$01$|$D$|$-$|
|$C$|$B$|$01$|$0$|$+$|
|$D$|$A$|$01$|$A$|$-$|

Only $A+B=B+A=D$ is a sum of two listed positive gaps in the list. Consequently fibers have size at most three, with successive triple gaps $(A,B)$ or $(B,A)$. For either triple $x<1-D=1/\beta$.

In the first type the $B$ edge forces digits $001$ and reordered images have minimum $\beta x-A$ with the same type. In the second type the digits are $011$, with minimum $\beta x-D$ and the same type. A bounded forward orbit under $x\mapsto\beta x-h$ for constant $h$ requires $x=h/(\beta-1)$. The second type would give $1/\beta$, excluded.

The first gives the following cycle, written as numerator triples over two in forward order.

$$
(-3,0,1)\longrightarrow(1,-2,1)\longrightarrow(1,2,-1)\longrightarrow(-3,0,1).
$$

Indeed $x=A/(\beta-1)=(\beta^2-3)/2$ lies in $(0,1/\beta)$, the next states are $x+A,x+D$, and $\beta x=x+A$, $\beta(x+A)=x+D$, $\beta(x+D)=1+x$. Thus there is exactly one triple for even $q$, at $(q/2,0,q/2)$, and none for odd $q$. At $q=1$ the box graph gives the single cycle zero. Hence $q=2$ is minimal. It gives ten states.

At age one $K_{C_3}(2,1)=2$ and $F_2(1)=1$, while at age three $K_{C_3}(2,3)=2$ and $F_2(3)=4$.

### 3.3 Why these are actual boundary collisions

Write $\mathcal R=\{\sum_{j\ge0}d_j z^j: d_j\in\{0,1\},\ 111\text{ absent}\}$, using the positive past sum, so the tile coordinate of a periodic $x$ is $-x_z$. A compatible past at a real position $u$ is one that can be prepended indefinitely by the inverse branches $(u+d)/\beta$ in $[0,1)$. Let $\mathcal R(u)$ consist of its past sums.

A run of $j$ initial ones in the reversed past, then zero, contributes

$$
1+z+\cdots+z^{j-1}+z^{j+1}\mathcal R
$$

with empty sum for $j=0$. The allowed $j$ are zero always, one if $u<\beta-1$, and two if $u<\beta^2-\beta-1=1/\beta$. These inequalities follow by one and two successive inverse steps. Three ones are impossible. Each zero resets the inverse real coordinate below $1/\beta$, proving sufficiency. In particular $\mathcal R(u)=\mathcal R$ for $0\le u<1/\beta$.

For an embedded mesh point, $-x_z\in\mathcal R(x)$ is also sufficient for pure periodicity. Pull back along a realizing history. The inverse branches preserve $q^{-1}R$ by the unit property, and the pulled-back conjugates are the negatives of the remaining past sums. They stay bounded, so some two predecessors coincide by lattice finiteness. That cycle maps forward to $x$, hence contains it.

The boundary assertion admits a direct proof. First $\mathcal R$ is compact by the digit description and has nonempty interior. Indeed translates of $[0,1]\times(-\mathcal R)$ by the full Minkowski lattice cover every rational power-basis tuple by section 1. Their union is closed by local finiteness and hence covers the entire space by density. Baire's theorem gives interior.

Every point of $\mathcal R$ is approached by interior points, by taking increasingly long initial cylinders through the next zero, each a shrinking affine copy of $\mathcal R$. The same holds for each $\mathcal R(u)$ by the displayed decomposition.

Fix $g$ among the four gaps, $u,u+g\in[0,1)$. We claim

$$
\mathcal R(u)\cap\big(g_z+\mathcal R(u+g)\big)
$$

has zero planar area. Any member supplies two pasts whose Minkowski difference is precisely the embedded $g$ (the past sums have reversed sign). Pull back both histories. At each step their difference is again embedded from $R$ by the unit property. It is nonzero by determinism forward and the real gap has magnitude below one. The bounds in section 3.1 apply.

These past paths survive pruning because the present $g$ has an infinite continuation in the abstract signed graph. Thus the ordered past pairs use only the listed gap transitions.

From $A$ back to $A$ in forward time the first-return paths have length three with two digit choices, or length four with one. All other gaps lead to $A$ within three steps. Hence the number of length-$j$ paths is $O((3/2)^j)$ by the recurrence for complete blocks, since $2(3/2)+1<(3/2)^4$ and the incomplete ends have bounded length. Ordering a pair initially costs at most a factor of two.

Each path fixes the first $j$ past digits of either chosen endpoint, leaving a disk of radius $|z|^j/(1-|z|)$. The total area bound tends to zero since $|z|^2=1/\beta$ and $\beta>3/2$. This proves the claim. As each set is the closure of its interior, every intersection point is on both boundaries.

All periodic collisions therefore meet the boundaries of the compatible sections. For $g=A,B,D$ take $u=0$ in this geometric argument, independently of the actual real positions. All three gaps are below $1/\beta$. It follows that even $\mathcal R\cap(g_z+\mathcal R)$ lies on the outer boundaries. This puts all three points of the minimal collision on $\partial\mathcal R$ in past coordinates.

For $C$ the section argument suffices, and the next gap is $B$. No inference from almost-everywhere uniqueness to uniqueness on a rational lattice is needed.

### 3.4 Defect formula with finite inputs depending only on $q$

Use the box of section 3.1 to generate the strip candidates $S_q$ before any cycle extraction. Form nodes $(x,g)$ with $g\in\{A,B,C,D\}$ and $x,x+g\in S_q$. Follow the signed table with the actual greedy digits of the two states. Drop a transition if its row or its target node is absent. Count the directed cycles by length $L$ and product of edge signs.

Subtract $[2\mid q]$ from the positive count at $L=3$. Call the resulting counts $P_L^+(q),P_L^-(q)$.

This is a finite formula with $O(q^3)$ nodes and at most one outgoing edge per node. It requires no advance knowledge of the periodic set or of the shape of a fractal. Equivalently the lower position on a proposed closed walk is forced by

$$
(\beta^L-1)x=\sum_{i=0}^{L-1}\beta^{L-1-i}h_i.
$$

The walk must pass the membership and digit tests.

Every pair on a cycle gives two periodic points, since after at most twice the cycle length the ordered endpoints return. Conversely all unordered pairs of distinct periodic points in one residue are retained and periodic. The triple contributes one length-three cycle of its three unordered pairs, of positive sign, explaining the subtraction.

For each remaining pair there are exactly two representatives.

Thus the pair period equals the residue period $L$, and the two endpoints either give two cycles of length $L$ or one of length $2L$. This proves, for $\epsilon=[2\mid q]$,

$$
\boxed{\begin{aligned}
N_q &= q^3+2\epsilon+\sum_L L(P_L^++P_L^-),\\
F_q(n)&=K_{C_3}(q,n)+(3[3\mid n]-1)\epsilon
       +\sum_{L\mid n} L\big(P_L^++(-1)^{n/L}P_L^-\big).
\end{aligned}}
$$

In particular the total excess is nonnegative. The fixed-point correction is signed. This is an algorithmic formula valid for every $q,n$, with a four-gap graph in place of a closed prime-factor expression.

### 3.5 Full census

The notation $L^h$ in the cycle column means $h$ cycles of least period $L$. A bare length occurs once. The pair column gives signed lengths after removing the triple, and a dash means empty. The periodic-states table lists $(k,q,a,b,c,d)$, lift period and successor coefficients. Divide the coefficients by $q$ and use increasing powers of $\beta$. The $d$ slots are blank in degree three.

Numerators are for the indicated mesh, with no coprimality restriction.

The full table is regenerated by the verifier and pinned by SHA-256 $9f01cf227fb0c7dba0f471d32bc3e5234f2c0f0d25bdc9bc0a2efa261c8351a1$ over 19,571 data rows.

| $q$ | $N_q$ | Excess | Pairs | Cubic cycles |
|---:|---:|---:|---|---|
|1|1|0|–|$1$|
|2|10|2|–|$1,2,3,4$|
|3|27|0|–|$1,13^2$|
|4|70|6|$-4$|$1,2,3,4^2,8^7$|
|5|125|0|–|$1,31^4$|
|6|218|2|–|$1,2,3,4,13^4,26^2,52^2$|
|7|343|0|–|$1,6,48^7$|
|8|518|6|$-4$|$1,2,3,4^2,8^{15},16^{24}$|
|9|729|0|–|$1,13^2,39^{18}$|
|10|1002|2|–|$1,2,3,4,31^8,62^4,124^4$|
|11|1341|10|$-10$|$1,5^2,10^{10},20,110^{11}$|
|12|1734|6|$-4$|$1,2,3,4^2,8^7,13^4,26^2,52^6,104^{12}$|
|13|2197|0|–|$1,12,168^{13}$|
|14|2752|8|$+6$|$1,2,3,4,6^5,12^2,48^{56}$|
|15|3375|0|–|$1,13^2,31^4,403^8$|
|16|4102|6|$-4$|$1,2,3,4^2,8^{15},16^{56},32^{96}$|

Thus odd moduli can collide too. The rational failure at $26/27$ concerns which representative is chosen. The verifier separately finds preperiod eight, period $117$ and $T^{117}(26/27)-26/27=\beta^2-\beta-2$. This does not decide the multiplicity of other fibers.

| $q$ | $N_q$ | Fiber size with multiplicity | Quartic cycles |
|---:|---:|---|---|
|1|1|$1^1$|$1$|
|2|26|$1^{11},3^5$|$1,5^2,15$|
|3|89|$1^{79},4,6$|$1,2,4^2,26^3$|
|4|286|$1^{231},2^{20},3^5$|$1,5^2,10^{22},15,20^2$|
|5|625|$1^{625}$|$1,312^2$|

The quartic result is a finite census. The general permutation formula of section 1 still applies, but the cubic bound of three fails. In fact one universal obstruction holds for every $k\ge3$. At $q=k-1$ the residue kernel for $n=1$ has size $k-1$, because $R/(\beta-1)R\simeq\mathbb Z/(k-1)$ by evaluation at one, and $C_k-I$ has cyclic cokernel. Only zero is a real fixed point, since $1<\beta<2$.

Hence some fiber has multiplicity above one, so $N_{k-1}>(k-1)^k$.

## 4. H3: first carry and the entire prime-power filtration

Return to $\beta^2=m\beta+1$, $m\ge1$, and $M=\left(\begin{smallmatrix}0&1\\1&m\end{smallmatrix}\right)$. We use the supplied one-representative theorem here. The reduction from level $p^2$ to $p$ is reduction of numerator columns. As a map of phase classes it is multiplication of the represented phase by $p$ modulo $R$, followed by selection of the periodic representative.

### 4.1 What lifts at a prescribed age

Put $\pi=\operatorname{ord}_p M$, $B=M^\pi=I+pW$, $r=\operatorname{rank}_{\mathbb F_p}\bar W$ and $s_i=v_p(\delta_i(B-I))$. The columns of $W\bmod p$ are the carries of the two basis vectors. More generally

$$
(B-I)(v+pu)\equiv pWv\bmod p^2.
$$

Thus either all $p^2$ lifts of $v$ return at age $\pi$, or none do. Since $s_i\ge1$, the same unimodular reduction after dividing by $p$ gives

$$
r=\#\{i:s_i=1\},\quad
|\ker\bar W|=p^{2-r},\qquad
F_{p^2}(\pi)=p^{4-r}.
$$

The loss in module length relative to all $p^4$ points is $r$. The defect in point count is $p^4-p^{4-r}$. On a failed fiber the $\pi$-step action is a nonzero translation of order $p$. On all fibers together this action has $p^{4-r}$ fixed points and $(p^4-p^{4-r})/p$ cycles of length $p$. In particular the matrix order modulo $p^2$ is $\pi$ for rank zero and $p\pi$ otherwise.

For the least period $l$ of a particular base point $v$, take any integral lift $\tilde v$ and put $b=(M^l-I)\tilde v/p\bmod p$. The actual $l$-step return on its lifts is $\nu\mapsto M^l u+b \pmod p$. A lift retains period $l$ precisely when $(M^l-I)u=-b$ is solvable at that $u$.

The obstruction class is $[b]\in\operatorname{coker}(M^l-I\bmod p)$, independent of the choice of $\tilde v$. If it vanishes, exactly $p^{\dim\ker(M^l-I\bmod p)}$ lifts over this point retain the period. A cycle of length $j$ of the affine return gives one cycle of length $lj$ over the original orbit, since each visit to the chosen fiber is separated by $l$ steps.

This distinction matters even for the zero vector.

### 4.2 Classification at all primes

Use $\Delta=m^2+4$ and let ramification here mean divisibility of this order discriminant, including primes in the conductor. Define $U_0=0,U_1=1,U_{j+1}=mU_j+U_{j-1}$, so $M^j=U_{j-1}I+U_jM$ for $j\ge1$. The order of this matrix is the return period of $(U_0,U_1)$ since $e_0,Me_0$ form a basis.

| Case | $\pi$ or bound | $(s_1,s_2)$ | $r$ |
|---|---|---|---|
| Odd $p\nmid\Delta$, $\chi=(\Delta/p)$ | $\pi\mid 2(p-\chi)$ | $(s,s)$, $s=v_p(U_\pi)$ | $2$ for $s=1$, else $0$ |
| Odd $p\mid\Delta$ | $4p$ | $(1,1+v_p(\Delta))$ | $1$ |
| $p=2$, $m$ odd | $3$ | $(1,1)$ | $2$ |
| $p=2$, $m$ even | $2$ | $(v_2(m),v_2(m))$ | $2$ for $m\equiv2\bmod4$, else $0$ |

**Odd primes.** The determinant forces $\pi$ even. Since $W$ is of the form $aI+bM$ with integral coefficients, $\det B=1$ gives $2a+mb=0\bmod p$. Thus

$$
\bar W=(b/2)(2M-mI)\bmod p,\qquad (2M-mI)^2=\Delta I.
$$

The commutant alone would allow projections at split primes. It is the determinant constraint that restricts the carry to this line.

More strongly, Cayley-Hamilton for $B$ gives $B^{-1}=\operatorname{tr}(B)I-B$ and

$$
(B-I)(I+B^{-1})=B-B^{-1}=U_\pi(2M-mI).
$$

The second factor on the left is invertible locally at odd $p$. The matrix on the right after removing $U_\pi$ has a unit entry $2$ and determinant $-\Delta$. This proves the stated Smith valuations with $s=v_p(U_\pi)$ once $s=1$ is proved in the ramified case.

If $p\nmid\Delta$, the two distinct roots are either split or exchanged by Frobenius. In the split case $M^{p-1}=I\bmod p$, and in the other $M^{p+1}=-I\bmod p$ by the root product. Write $h=p-\chi$. The stated order bound follows. In fact $r=0\iff M^\pi=I\bmod p^2\iff p^2\mid U_h$.

To see the last equivalence, $2h/\pi$ is prime to $p$, so $M^{2h}\equiv I\bmod p^2$ iff $W=0\bmod p$ by binomial expansion. The same factorization as above at $2h$ reduces the condition to $p^2\mid U_{2h}$. Squaring $M^h$ gives $U_{2h}=U_h\operatorname{tr}(M^h)$ with trace $\pm2\bmod p$.

If $p\mid\Delta$, then $p\ge5$ since $-1$ is a square modulo $p$. Write $\lambda=m/2$ and $J=M-\lambda I$ over the localization at $p$. Modulo $p$, $\lambda^2=-1$, $J\ne0$ and $J^2=0$. The scalar part has order four, the unipotent part order $p$, giving $\pi=4p$. Integrally $J^2=(\Delta/4)I$. In $(\lambda I+J)^{4p}$ the coefficient of $J$ is

$$
U_{4p}=\sum_{\substack{1\le j\le4p\\ j\ \mathrm{odd}}}
\binom{4p}{j}\lambda^{4p-j}(\Delta/4)^{(j-1)/2}
\equiv4p\lambda^{4p-1}\pmod{p^2}.
$$

The $j=3$ binomial is divisible by $p$ and all $j\ge5$ have two discriminant factors. Thus $s=1$ even when $p^2\mid\Delta$. The carry has rank one with kernel the eigenline.

In particular a nonzero eigenvector has base period four, and all its lifts return by age $4p$. At age four $M^4-I$ has determinant $-m^2\Delta$ and is nonzero of rank one modulo $p$. Its Smith valuations are $(0,v_p(\Delta))$. The diagonal congruences show each nonzero eigenvector has $p$ lifts of period four if $p^2\mid\Delta$, and none otherwise.

This explains why testing just the matrix period can conceal a shorter-period obstruction.

**The prime two.** For odd $m$, reduction gives order three and $M^3=mI+(m^2+1)M$. The carry is $aI+M\bmod2$ with $a=(m-1)/2\bmod2$. Both choices are invertible, as is $I+\bar W$, by $M^2+M+I=0\bmod2$. For even $m$ reduction is the swap of order two and $M^2-I=mM$. This proves both remaining rows, including a ramified rank-zero case.

### 4.3 Higher powers

For any age $n$ and level $e\ge1$, Smith reduction gives the kernel length

$$
\log_p F_{p^e}(n)=\sum_i\min(e,v_p(\delta_i(M^n-I))).
$$

At age $\pi p^j$ the pair of valuations is $(s_1+j,s_2+j)$ with just one exception. When $p=2$, $m\equiv2\bmod4$, $j\ge1$, it is $(j+1,j+2)$. In every case

$$
\operatorname{ord}_{p^e}(M)=\pi p^{\max(0,e-s_1)}.
$$

Indeed for $X\equiv I\bmod p$, factoring $X^p-I$ gives $(X-I)$ times $\sum_{i=0}^{p-1}X^i$. For odd $p$ the sum divided by $p$ is $I\bmod p$ by expansion in $X-I$, hence locally invertible. For $p=2$ the same holds if $X\equiv I\bmod4$.

At the first doubling with $m$ odd use the invertibility of $I+\bar W$ just proved. With $m\equiv2\bmod4$, $X=M^2$ gives $X+I=2I+mM$, of entry valuation one and determinant $4+m^2$ of valuation three. Thus its pair is $(1,2)$ and multiplying by $mM$ adds one to each. All later doublings start at the identity modulo four.

Raising any such $X\equiv I\bmod p$ to a positive exponent prime to $p$ preserves both valuations by the geometric sum. Any order upstairs is a multiple of $\pi$, proving the formula.

### 4.4 Witnesses and minimality

Entries of the symmetric $\bar W$ are recorded as $(W_{11},W_{12},W_{22})$. The final column counts points fixed at age $\pi$ upstairs.

| $m$ | $p$ | $\pi$ | Carry | Rank | Valuations | $F_{p^2}(\pi)$ |
|---:|---:|---:|---|---:|---|---:|
|1|2|3|$(0,1,1)$|2|$(1,1)$|4|
|2|2|2|$(0,1,0)$|2|$(1,1)$|4|
|4|2|2|$(0,0,0)$|0|$(2,2)$|16|
|1|3|8|$(1,1,2)$|2|$(1,1)$|9|
|4|3|8|$(0,0,0)$|0|$(2,2)$|81|
|9|3|2|$(0,0,0)$|0|$(2,2)$|81|
|1|5|20|$(1,3,4)$|1|$(1,2)$|125|
|11|5|20|$(1,3,4)$|1|$(1,4)$|125|
|5|11|24|$(0,0,0)$|0|$(2,2)$|14641|
|2|13|28|$(0,0,0)$|0|$(2,2)$|28561|
|3|13|52|$(9,7,4)$|1|$(1,2)$|2197|
|2|31|30|$(0,0,0)$|0|$(2,2)$|923521|
|3|241|484|$(0,0,0)$|0|$(2,2)$|3373402561|

In lexicographic order prime first, then $m$, the minimal $(p,m)$ for ranks $0,1,2$ are $(2,4),(5,1),(2,1)$. This follows directly from the classification. Among odd unramified primes the first rank zero is $(3,4)$, by testing $m=1,2,3,4$ at three. The first primes giving rank zero for $m=2,3$ are $13,241$ respectively by exhaustive smaller-prime checks.

These are metallic Wall-Sun-Sun examples in the period-equality sense. The search gives no Fibonacci example for $m=1$ through $251$. No unrestricted existence or nonexistence claim for $m=1$ follows.

## 5. Rational scaling and phase drift

Take coprime $a>b\ge2$, $T(x)=\{ax/b\}$ on the chosen strip. The operation requires a representative, since a shift by one changes the product by the noninteger $a/b$. For $x=h/q$ in lowest terms, including $0/1$, one has

$$
\boxed{\operatorname{den}(Tx)=\frac{bq}{\gcd(a,q)\gcd(b,h)}.}
$$

Subtracting an integer preserves the reduced denominator, and $\gcd(ah,bq)$ factors as displayed by the two coprimalities.

If a prime $\ell\mid b$ divides a reduced denominator at any time, the numerator is a unit at $\ell$ and each subsequent step adds exactly $v_\ell(b)$ to that denominator valuation. Even when $\ell$ has yet to appear, it enters at the next step if $v_\ell(h)<v_\ell(b)$, with the missing exponent.

If no prime of $b$ ever enters, each next denominator divides the current one, giving an eventually periodic orbit by finiteness. This proves a dichotomy.

A denominator already divisible by every prime of $b$ acquires the full factor $b$ on that part at each step. In general the growth can be partial or absent.

There are positive periodic rationals for every such scale. Choose $n$ with $\beta^{n-1}(\beta-1)>1$, $\beta=a/b$. Then $x=1/(\beta^n-1)=b^n/(a^n-b^n)$ has the repeating block $0^{n-1}1$. Indeed $\beta^{n-1}x<1$ and $\beta^n x=1+x$. The intermediate states strictly increase, giving least period $n$. Thus universal denominator blowup is false.

For $\Lambda=3722/2705$ the following reduced fractions follow by the recurrence. Starting at $1/2$, the denominator is exactly $2705^j$ for every $j\ge1$ by the prime-by-prime rule.

| Step $j$ | Numerator | Denominator |
|---:|---:|---:|
|0|1|2|
|1|1861|2705|
|2|6926642|7317025|
|3|5988408899|19792552625|
|4|22288857922078|53538854850625|
|5|82959129185974316|144822602370940625|
|6|308773878830196404152|391745139413394390625|

The period-five counterexample at this very scale is

$$
\frac{144822602370940625}{569479361199149007}
=\frac{2705^5}{3722^5-2705^5}.
$$

**What fails structurally.** Bezout gives $1/b\in\mathbb Z[a/b]$, hence $\mathbb Z[a/b]=\mathbb Z[1/b]$. Its strip at any mesh is infinite and has points tending to zero. It is neither discrete in its sole archimedean embedding nor finitely generated over $\mathbb Z$.

Any nonzero finitely generated subgroup of $\mathbb Q$ has the form $c\mathbb Z$ and cannot be stable under multiplication by $a/b$, since stability would require $a/b\in\mathbb Z$. Finite quotients can still exist.

For example, modulo $q$ coprime to $ab$ the localization reduces to $\mathbb Z/q$ with invertible action, yet there is no compact conjugate bound producing a finite strip of representatives by the Pisot argument.

For a Pisot unit the full strip is also generally infinite. It is the bounded Minkowski region at fixed $q$ that is finite on the lattice, and the exact reversible register is the residue vector. Its transition $v\mapsto Cv\bmod q$ has no rounding drift. Sections 2 and 3 show why a full periodic state can require extra information.

Two conjugate coordinates driven by the same digits have difference $z^n$ times their initial difference. The magnitude factor is $\beta^{-n}$ for quadratic units and $\beta^{-n/2}$ for Tribonacci. In general it is $|z|^n$. Different digits supply an additive forcing term, so contraction does not ensure synchronization after a digit change.

For example $T(1/\beta)=0$ while $T(1/\beta-\eta)=1-\beta\eta$ for $0<\eta<1/\beta$.

A separate modular phase counter can be exact for either scale. It does not turn the greedy interval map into a translation.

## 6. Attribution and scope

- **N0, established background.** Pisot eventual periodicity, quadratic rational classifications, natural extensions and Rauzy tiles predate this calculation. See Schmidt (doi:10.1112/blms/12.4.269), Adamczewski, Frougny, Siegel and Steiner (arXiv:0907.0206), Messaoudi (Instytut Matematyczny PAN), and Minervino and Steiner (Annales de l'Institut Fourier).

The supplied manuscript's broad historical description of pure periodicity should be read with the rational versus field and pure versus eventual distinctions. The proof here uses only its norm $-1$ representative theorem.

Smith reduction, modular order lifting, and the period-equality definition of metallic Wall-Sun-Sun primes are established. See Jones (arXiv:2302.10357) for the latter and earlier equivalences. The examples are computations, with no priority claim.

- **N1, relative to the supplied inputs.** The explicit positive-norm crossing and extra fixed point, carry ranks with ramification and the dyadic Smith refinement, and the exact denominator dichotomy are derived here. The $26/27$ transient was already in the audit.

- **N2, candidate contribution relative to this comparison.** The four-gap classification, unique triple, and signed formula for all cubic meshes give an explicit correction to the Smith count. The proof includes a boundary argument and an independently checked point census. No exhaustive priority search, closed multiplicative law in $q$, or all-degree multiplicity classification is claimed.

## 7. Replay and limits

Run from this directory with `PYTHONDONTWRITEBYTECODE=1`.

```sh
python3 -I -B verify_bundle.py --root . --check
python3 -I -O -B verify_bundle.py --root . --check
python3 -I -B -W error verify_bundle.py --root . --check
```

The program uses explicit checks that survive optimization. The square-root floor in H1 uses integer square roots with the negative irrational correction. Smith factors throughout are ratios of consecutive gcds of minors, since these gcds are invariant under unimodular operations by multilinearity and agree on a Smith diagonal.

The cubic pair graph and direct point cycles share integer arithmetic and the proven box, with separate cycle counts. The graph computes full histograms, including periods above the age sweep.

| Test | Coverage |
|---|---|
| H1 | $3\le m\le18$, $1\le q\le32$, $1\le n\le48$, all 24,576 return tests |
| H2 | $k=3$, $q=1,\ldots,16$ and $k=4$, $q=1,\ldots,5$, all residue cycles and Smith kernels through age 120, cubic corrected returns through 120 |
| H3 | $1\le m\le24$, all 54 primes through 251, ranks $0,1,2$ occurring $40,28,1228$ times. Order tests through $p^4$ and Smith growth through $\pi p^3$, truncated at valuation seven for $p>13$ |
| H3 direct lifts | All $p^4$ vectors for each tested $m$ at $p=2,3,5,7$, plus $(m,p)=(2,13),(3,13),(5,11)$, totaling 146,715 lifts |
| Rational | Five scales, all $h/q$ for $0\le h<q\le20$, 32 transitions each, 33,600 transitions and five periodic witnesses |

For the truncated check take $Q=p^7$, reduce the entries of $M^n-I$ modulo $Q$, and write $g$ for their gcd with $Q$. The index of the image plus $Q\mathbb Z^2$ is the gcd of the two-row minors of the matrix augmented by $QI$, namely $\gcd(\det,Qg,Q^2)$. Together with $g$ this gives both truncated valuations. The finite checks certify the reported grids and the bounded enumerations in the proofs.

The universal statements rely on the proofs.

The periodic-states table is regenerated deterministically by both the primary verifier and the independent oracle. Each produces 19,571 data rows with SHA-256 $9f01cf227fb0c7dba0f471d32bc3e5234f2c0f0d25bdc9bc0a2efa261c8351a1$. No external table file is shipped or required.
