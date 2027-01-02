# Mirror-Prime Structural Theorems: Transformational Steelman of Five Claims

The plus (Fermat) and minus (Mersenne) bowls are the sparse number and its digit complement, each tested together with its reversal. The **relative** counts of signed and unsigned relations decide the winner at every odd-order prime. Simply forbidding all unsigned triples explains only 66 of 983 Fermat wins in the census. A second distinction runs through all five problems. Filling a character face, surviving a finite sieve and proving primality are three different tests.

| Pattern | Verdict | Sharp conclusion |
|---|---|---|
| 1 · Weight and face | N2 | Binary weight four is the only missing weight. Two modular constraints conflict, and the conflict changes with the radix. |
| 2 · Cyclic extinction | N2 | A reflected path trace and a joint transfer law give an exact existence criterion and a limiting fraction of $3/680$ through 17. |
| 3 · Weight and staircase | N2 | At odd order the Fermat bowl wins exactly when $D\ge3T$. Both disputed large staircase terms are certified here. |
| 4 · Mirror divisors | N2 | A square factor of the resultant controls the nonexceptional primes. Weight four is exactly antipodal pairing at odd primes. |
| 5 · Immunity, fields and sieve | N1 | On shifts 1–500, 23 wins the first-divisor test. The minimum totally real conductor is 120. A field-only singular series and a universal fraction inferred from 10/14 are N0. |

**N2** marks a structural theorem recovered from a failed claim. **N1** marks a narrower result that preserves the direction of the claim. **N0** marks an artifact or falsified inference (PURE_ARTIFACT_CONFIRMED). These tags make no claim of publication priority. “All” below means a theorem with the indicated quantifiers. Finite verification checks its algebra, boundary cases and reported searches. The proofs below give the infinite extensions.

**Inputs and scope.** The analysis builds on the raw v2.3 mirror-prime addendum §§2–5, an adversarial audit, a transfer-dynamics audit and a radix/Galois audit, with staircase indexing checked against the published v2.3 implementation. The standalone oracle below imports none of them. The default input has digits zero or one, both endpoints one, degree $a$ and positive gaps. The label $F_2$ for a **face** in §1 is unrelated to the **modulus** $F_2(2)=17$ in §2. For support $0=s_0<\cdots<s_{w-1}=a$, the $k=w-1$ gaps are $g_i=s_i-s_{i-1}$. A floor means the leading exponent $a$. The four operations of the Klein group $V_4$ are identity, reversal, complement and their product.

## 1. Which weights can fill a Frobenius face?

**HIDDEN_DEEP_THEOREM_UNCOVERED (N2).** The weight-four obstruction in Theorem 4.2 (Theorem 12) survives. The inference that weight three alone fills the face is **N0**. Among binary weights $w\ge3$, **only weight four fails to fill the face**. Its maximum is three vertices. For the family of conductors specified in the parity-tail theorem the successful weights form at most two progressions of step two, one per parity.

### The binary obstruction

Take $n=w-2$ interior positions $J$ in $[3,a-3]$. Use
$$
N_+=1+B^a+\sum_{j\in J}B^j,\qquad N_-=B^{a+1}-1-\sum_{j\in J}B^j,
$$
and replace $j$ by $a-j$ for $R_\pm$. This extends the paper's bowls to radix $B$ on 0/1 inputs. The commuting digit involutions are reversal and complement, where complement exchanges endpoint digits $1,B-1$ and sends interior $d$ to $B-1-d$. Weight always refers to the input. Require four units modulo 120, with characters $(\chi_8,\chi_{12},\chi_5)$, where $\chi_D(v)=(D/v)$ is the Kronecker symbol. Target $F_2$ fixes $\chi_8=+1$. Existence allows any sufficiently large floor in a specified residue class. A live quartet consists of four units, all in the target face. Its score counts distinct vertices. On units the positive residue classes for $\chi_8,\chi_{12},\chi_5$ are respectively $\pm1\bmod8,\pm1\bmod12,\pm1\bmod5$. The following table gives the binary maximum scores by $a\bmod4$.

| $w$ | $a=0$ | $a=1$ | $a=2$ | $a=3$ mod 4 |
|---|---:|---:|---:|---:|
| 3 | 0 | 0 | 2 | 4 |
| 4 | 2 | 2 | 2 | 3 |
| 5 | 2 | 3 | 2 | 4 |
| $\ge6$ | 2 | 4 | 2 | 4 |

Zero means no live class. When all four vertices occur, the bijection becomes an isomorphism after translating the image of the identity to the identity, since every permutation of the three nonidentity elements of a Klein group is linear. The particular flips assigned to the two generators need not be universal.

**Proof.** For $B=2$ the bowls are $1,-1$ modulo 8 respectively. Complement negates the residue modulo 3 and flips the mod-4 sign, preserving $\chi_{12}$. Reversal multiplies $\chi_{12}$ by $(-1)^a$. Thus even floors have at most two vertices. On odd floors let $E,O$ count even and odd interior positions. Liveness at 3 requires $E-O\ne0\pmod3$. Four vertices now require both complement pairs to flip $\chi_5$.

Let $c_j$ count positions in residue $j$ modulo 4 and put $X=c_0-c_2$, $Y=c_1-c_3$, $i=2$ modulo 5, $z=i^a=\sigma i$ with $\sigma=\pm1$. The two interior sums are $X+iY$ and $\sigma(Y+iX)$. Complement pairs add to $3z$, so for each plus value $v$ the ratio $u=v/(3z)$ must satisfy $u(1-u)$ nonsquare, precisely $u=2,4$. Inverting the two sums gives exactly

| $a$ mod 4 | Allowed $(X,Y)$ mod 5 |
|---|---|
| 1 | $(-2,-2),(-1,1),(1,-1),(2,2)$ |
| 3 | $(-2,2),(-1,0),(0,1),(1,-1)$ |

At $n=2$, the mod-3 test forces **equal parity** of the two positions. The only possible pairs are then $(0,0),(\pm2,0),(0,\pm2)$, absent in both rows. This is the obstruction. Of the 64 classes, 51 die and 1, 10, 2 attain respectively one, two, three vertices.

For $a\equiv3\pmod4$ start with position residue $2$ for $n=1$. On either odd floor use $(0,0,2,3)$ for $n=4$. For $a\equiv1\pmod4$, $(2,2,2,1,1)$ works at $n=5$ and no $n=1,3$ can realize its row because every odd-length representative needs at least five terms. Append $(0,2)$ or $(1,3)$ to preserve $X,Y$ and choose the change $+2$ or $-2$ keeping $E-O$ nonzero modulo 3. Distinct positions are obtained by lifting residues. For the smaller maxima use the finite sumset computation below. In binary $m=15,g=1,h=3$, so there are 75 states at saturation. The score table is checked up to saturation and for a full period.

Even without the endpoint guard the unique binary miss persists. At $w=4$, having $\chi_8=+1$ forces the two bits next to each endpoint to agree. A guard violation therefore means $J=\{1,2\}$ up to reversal. Direct scores at $a=3,4,5,6,7,8$ are $0,0,0,3,0,0$, with period four from 5. The even-floor bound needs the guard, as $(a,J)=(8,\{1,2,3\})$ hits four.

Trial division verifies four-prime examples $(19,\{9\}),(27,\{3,9,10\}),(17,\{4,6,9,10\})$. At $(27,\{9\})$ the same coverage occurs with four composites, having proper divisors $6079,11,7,7$ in order $N_+,R_+,N_-,R_-$. The all-weight theorem concerns residues. Prime existence at all these weights is open here.

### Arbitrary modulus and radix

A conductor alone does not specify a target. Even at 120, asking for $\chi_5=+1$ as the fixed coordinate leaves at most two vertices in guarded binary because $\chi_8$ is already fixed. For **any specified tests on residues** the following gives a finite decision procedure.

Let $m$ be the largest divisor of $M$ coprime to $B$, and set
$$
g=\gcd(m,B-1),\qquad h=\gcd(m,(B-1)^2(B+1)).
$$
On the unit part let $(x,y)$ sum $n$ columns $u_j=(B^j,B^{-j})$, so the reversed sum is $B^a y$. The exact eventual support is
$$
g\mid x-n,\qquad h\mid x+By-(B+1)n.
$$
Both conditions are necessary always and sufficient once $n\ge m/g+m/h-2$. Indeed $d_j=u_j-u_0$ satisfies both homogeneous conditions since
$$
(B^j-1)+B(B^{-j}-1)=(B^j-1)(B^{j-1}-1)/B^{j-1}
$$
for $j\ge1$. The second linear form maps $d_2$ to $(B-1)^2(B+1)/B$ and $d_1$ to zero. Match it using at most $m/h-1$ copies of $d_2$, then match the first coordinate using at most $m/g-1$ copies of $d_1$. Invertibility of $B$ fixes the remaining coordinate. Pad with $u_0$ after restoring the translation $nu_0$. All columns can use distinct positions since powers repeat. Thus the support has eventual size $m^2/(gh)$ and exact period
$$
q=\operatorname{lcm}(g,h/\gcd(h,B+1)).
$$
Before saturation start at $(0,0)$ and add the finite column set once per term. Equality with the predicted size certifies saturation early, since adding $u_0$ already fills the next coset.

For nonunit factors choose $T\ge3$ with $M/m\mid B^T$. Enumerate floors $a<2T$ directly. Otherwise fix $a$ modulo the power period on $m$ and enumerate the subsets within distances $3,\ldots,T-1$ of either end. Their contributions are fixed modulo $M$ and all remaining interior terms vanish modulo $M/m$. Apply the preceding theorem to the remaining count, increasing $a$ by whole periods as needed. Every sufficiently large weight now has a decision periodic modulo $q$. A unique hole exists exactly when the tail accepts all residues and the finite prefix has one miss.

### Complete classification for the original face

Here $T=3$ works and every power past the boundary repeats after four steps. The oracle adds the four columns directly modulo 120 and independently checks the unit-part description through saturation and a common period. In this table $n=w-2\ge1$.

| $B$ mod 120 unless indicated | Exactly the $n$ admitting four vertices |
|---|---|
| $2$ mod 30 | all except 2 |
| $8$ mod 30 | all |
| 7, 103 | 5 mod 6 |
| 17, 33, 57, 113 | 7 mod 8 |
| 22, 28, 52, 58, 82, 88, 112, 118 | 2 mod 3 |
| 26, 56, 86, 116 | 1 or 2 mod 5 |
| 31 | 11 or 17 mod 30 |
| 41 | 7 or 31 mod 40 |
| 53, 93, 117 | 1 mod 4 from 5 |
| 63, 87 | odd |
| 77 | 1 mod 4 from 9 |
| 111 | 1 or 7 mod 10 |
| remaining 85 classes | none |

Thus $B\equiv2,32,62,92\bmod120$ have the unique hole at $w=4$, four classes have none, 27 have infinitely many hits and misses, and 85 never fill the face.

**Parity-tail theorem.** For $(\chi_8,\chi_{12},(\cdot/p))$ of conductor $24p$, $p\ge5$ prime, $B=2\pmod6$ and $B^t=-1\pmod p$, every hit lifts by two. Append positions $j,j+t$ to cancel in both orientations modulo $p$. Odd $t$ preserves $E-O$ and even $t$ permits either change $\pm2$. The mod-3 and mod-8 proof above still applies. Each parity therefore gives an empty set or a tail, so the only possible singleton misses are 3 and 4. Exhaustion through the first two consecutive hits suffices for $(B,p)=(8,5),(38,17),(128,113),(62,769)$, whose missing weights are respectively $\varnothing,\{3\},\{3,4\},\{3,5\}$. All four have $t=2$.

## 2. Cyclic extinction and simultaneous Fermat levels

**HIDDEN_DEEP_THEOREM_UNCOVERED (N2).** The path graph $P_F$ contributes a reflected trace. Across several levels the same gaps determine every residue. Only words whose total gap is zero modulo the common period contribute to the limiting density for binary input. Throughout, survival means that **each** cyclic rotation avoids zero modulo **each whole** listed Fermat number. This is weaker than coprimality once a modulus is composite. Counts are of ordered words. The number tested is $1+B^{g_1}+B^{g_1+g_2}+\cdots+B^{\sum g_i}$.

**Which part of Theorem 2.2 survives?** At odd $k\ge3$ some permutation always dies at the active level $m=\min_i v_2(g_i)$. Here $v_2$ counts factors of two, so $B^{g_i}$ reduces to the sign $(-1)^{g_i/2^m}$ modulo $B^{2^m}+1$. If $r'$ gaps contribute a minus sign, arrange the $k+1$ prefix signs in $r'+1$ alternating runs starting positive, with equal positive and negative totals. Both signs have at most $(k+1)/2$ runs, so positive run lengths with these totals exist. Place the minus gaps at run changes. The prefix sum vanishes, and the divisor is proper since the number exceeds $1+B^{2^m}$. Thus no orbit survives every permutation. For cyclic shifts alone the printed formula is an integer count. Its unrestricted modular interpretation is **N0**.

### One active level

Let $k\ge2$, $m=\min_i v_2(g_i)$, $F=B^{2^m}+1$, $\epsilon_i=(-1)^{g_i/2^m}$, and $t_0=1,\ t_{i+1}=t_i\epsilon_i$, with indices of gaps starting at zero. Extend by $t_{i+k}=E t_i$, $E=\prod\epsilon_i$. The rotated sum multiplied by $t_i$ is $\sum_{j=i}^{i+k}t_j$ modulo $F$. Exclude the all-positive sign word since it has a higher minimum valuation.

For $E=1$ put $T=\sum_{i<k}t_i$. The windows are $T+t_i$, and both signs occur. Thus
$$
 S_+(k)=\sum_{h=1}^{k-1}\binom{k-1}{h}
 [k-2h\not\equiv\pm1\pmod F].
$$
For $E=-1$ put $W_i=\sum_{j<i}t_j$ and $T=W_k$. The windows are $T-2W_i-t_i$. For odd $F$, zero forbids exactly the undirected edge $\{u,u+1\}$ with $2u+1=T\pmod F$. Recenter the path at $y_i=W_i-u-1\pmod F$. Its endpoints obey $y_k=F-1-y_0$. Conversely every such path determines the forbidden edge by its start and recovers the signs by its steps. Negating all steps reflects the path and halves the count to fix $t_0=1$.

Write $A$ for the adjacency matrix of the path on $F$ vertices and $J$ for reflection. The total count is $S_+(k)+S_-(k)$. For odd $F$ the path calculation gives
$$
 S_-(k)=\tfrac12\operatorname{tr}(JA^k)
 =\tfrac12\sum_{j=1}^F(-1)^{j+1}
 \left(2\cos\frac{\pi j}{F+1}\right)^k.
$$
Indeed the leading determinants of $xI-A$ start at $1,x$ and obey $D_n=xD_{n-1}-D_{n-2}$, giving $U_n(x/2)$. The eigenvectors $\sin((i+1)j\pi/(F+1))$ have reflection sign $(-1)^{j+1}$. This is the Chebyshev spectrum of the $A_F$ path in the ADE classification. It gives zero at odd lengths, and $2^n,3^n-1$ for $F=3,5$ at length $2n$, $n\ge1$. The generating function from length one is $\tfrac12\operatorname{tr}(J((I-zA)^{-1}-I))$. For even $F$, $S_-=2^{k-1}$ at even lengths by parity. In the negative-product sector at odd lengths the integer windows are even, change by at most two and reverse sign after $k$ steps, forcing zero.

Over the integers, all nontrivial words survive for even $k$. For odd $k$ the negative-product sector vanishes by the sign change above. In the positive sector removing $T=\pm1$ costs $\binom{k}{(k-1)/2}$ by Pascal's identity. Thus the integer counts are $2^k-1$ and $2^{k-1}-1-\binom{k}{(k-1)/2}$ respectively.

The integer formula agrees exactly when no nonzero multiple of $F$ of parity $k+1$ occurs up to $k-1$. Indeed nontrivial windows have absolute value at most $k-1$, and every such positive value occurs for $E=1$ by choosing $T$ one less than that value and using both signs. For aliasing take the positive value at least $F$, so the other window is also nonzero. Thus for odd $F$ the criterion is $k\le F$ for even $k$ and $k\le2F$ for odd $k$. For even $F$ only odd $k>F$ fail. For $(F,k)=(3,4),(3,7),(5,11)$, the corrected counts are **7, 21, 550** against **15, 28, 561**. The gap words $(2,2,2,1),(1,1,2,2,2,2,2),(2,2,4,\ldots,4)$ with nine fours in the last give divisible values $213,5463,1172812402965$.

### Joint transfer and exact limiting law

For $0\le i\le r$ set $D_i=2^{i+1}, F_i=B^{2^i}+1$, $D=D_r$, $Q=\operatorname{lcm}_i F_i$, $H=\{B^j\bmod Q:0\le j<D\}$. The order at $F_i$ is exactly $D_i$ by the half-power $-1$. Define $C(y)=[F_i\nmid y\text{ for every }i]$. Gap classes modulo $D$ are in bijection with arbitrary prefix powers $x_1,\ldots,x_k\in H$, starting at $x_0=1$. Write $u=x_k, W_i=\sum_{j<i}x_j,T=W_k$. Since $x_{j+k}=ux_j$, the rotated value times the unit $x_i$ is
$$
 T+(u-1)W_i+ux_i.
$$
On states $s\bmod Q$ give the transition $s\to s+x$ weight $C(T+(u-1)s+ux)$ for each $x\in H$, obtaining $A_{T,u}$. The first step is fixed at $x_0=1$. The exact generating function for all ordered words is
$$
 \sum_{k\ge1} a_k z^k
 =z\sum_{u\in H}\sum_{T\bmod Q} C(T+u)
 [(I-zA_{T,u})^{-1}]_{1,T}.
$$
Restricting the alphabet, including $u$, to powers of $B^{2^m}$ counts words with every gap divisible by $2^m$. Subtract the next restriction for exact minimum $m$. Zero gap classes can always be lifted to positive gaps. Binary counts below give **all / at least one odd gap**, independently enumerated and compared with the transfer.

| levels | $k=2$ | 3 | 4 | 5 | 6 | limit $a_k/D^k$ |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 3 / 3 | 1 / 0 | 8 / 7 | 5 / 5 | 19 / 18 | 1/6 |
| 3, 5 | 6 / 6 | 1 / 0 | 67 / 52 | 85 / 85 | 428 / 376 | 1/60 |
| 3, 5, 17 | 24 / 24 | 1 / 0 | 896 / 668 | 2155 / 2155 | 21046 / 18138 | 3/680 |

For the binary rows the restriction to at least one odd gap has the same limit, since all-even words have mass $2^{-k}$. In the output, “primitive” refers to this restriction.

**Limit theorem.** Fix $B,r$, let $d=\gcd(B-1,2)$. If $B$ is odd and $k$ even every word survives. In the remaining cases, with exponential convergence,
$$
 a_k/D^k\longrightarrow \frac{1}{D}\prod_{i=0}^r\left(1-\frac{d D_i}{F_i}\right).
$$
For $u=B^j\ne1$ put $h=v_2(j)\le r$. At $F_h$ a step $x=1$ fails if $2s=T-1$, solvable because $F_h$ is odd or $T$ is odd. Hence a block of $Q$ consecutive unit steps kills every start. The surviving fraction for any fixed $T,u$ decays at least as fast as $(1-D^{-Q})^{\lfloor(k-1)/Q\rfloor}$. For $u=1$ a forbidden symbol likewise loses exponentially. The remaining $T$ allow every symbol. Their frequency follows from uniform mixing of $T=k+\sum_{j=1}^{k-1}(x_j-1)$ on $k+d\mathbb Z\bmod Q$. The increments include zero and $B-1$ generating the subgroup since $\gcd(B-1,Q)=d$. Every nonconstant Fourier mode on that subgroup therefore contracts strictly. The moduli $F_i/d$ are pairwise coprime since any common divisor of two $F_i$ divides two. On each allowed parity class exactly $D_i$ residues are forbidden by $-H$. CRT and the probability $1/D$ of $u=1$ prove the formula.

### Sharp existence theorem for every finite set of initial levels

Prescribe $m\le r$, write $q=B^{2^m}$, and require minimum valuation exactly $m$. A surviving word of length $k\ge2$ exists **if and only if**

* no $F_i$ with $i<m$ divides $k+1$,
* $k\ne3$, and
* $k$ is even or $q\ne3$.

If all gaps vanish modulo $D$, the single word survives precisely when every $F_i$ avoids $k+1$. In particular binary $k=3$ has exactly this one residue word for any finite cutoff. It fails at its own active level beyond that cutoff.

**Proof.** Lower levels see only ones. At the active level $F_m=q+1$, the one-level formulas force extinction at $k=3$ and at every odd $k$ when $q=3$ (all odd $T$ are $\pm1\bmod4$). At even $k$ use every gap equal to $2^m$. A higher or active divisor of $1+q+\cdots+q^k$ would require the even order of $q$ there to divide $k+1$.

For odd $k\ge5$ with $q\ne3$, choose $u=1$ and use $x$ copies of $q$ and $k-x$ copies of 1 among the first $k$ prefixes, starting with 1, $1\le x\le L=k-1$. A transition between these values enforces the minimum valuation. At and above $m$ we need
$$
 k+(q-1)x+1,\qquad k+(q-1)x+q
$$
to avoid every $f_j=q^{2^j}+1$. Both are at most $qk+1$.

For $q=2$, the first two moduli leave three allowed classes modulo 15, giving at least $3\lfloor L/15\rfloor$ choices. The rest exclude at most $2L\sum_{j\ge2}1/f_j+2\#\{j\ge2:f_j\le2k+1\}$. Each modulus costs at most two additional choices for rounding. The reciprocal tails starting at 2 and 3 are bounded by $1/15,1/255$ via geometric series, so more than $L/15-5-(4k+2)/255$ choices remain, positive for $k\ge101$. For $q\ge4$, each forbidden congruence has period $f_j/\gcd(q-1,2)$ when solvable. The first two periods are at least 3 and 13 respectively, so the first two moduli exclude at most $2L(1/3+1/13)+4$. The tail excludes at most $2(2L+qk+1)/(q^4-1)\le4k/85$ by counting only moduli up to $qk+1$. Together these exclude fewer than $L$ for $k\ge33$. For smaller $k$ and $q\ge61$, only $f_0$ matters and each congruence excludes at most one choice. Exhaustion of the remaining odd lengths through 99 at $q=2$ and 31 at $4\le q\le60$ finishes the proof. The construction works for each finite cutoff, with gap lifts depending on the cutoff.

## 3. Minimal multiples and local dominance

**HIDDEN_DEEP_THEOREM_UNCOVERED (N2).** The raw v2.3 reference text (p. 10, §5) calls $w(p)$ the minimal-weight multiple invariant. Its list is $w(31)=5,w(89)=4,w(127)=5$. The source routine tests weights 2, 3 and 4, then returns 5 unconditionally. That fallback proves only $w\ge5$. The first two values survive. The third is **N0**. The precise definition is $w(p)=\min_{n\ge1}s_2(np)$. Here $s_2$ counts ones. The signed non-adjacent form (NAF) measures something different. For example $127=2^7-1$ has NAF weight two, while $w(127)=7$. The finite search finds 983 strict Fermat wins. Only 66 come from $w\ge4$. The remaining 917 have a different explanation that can also be stated entirely in terms of sparse sums.

### Reduction to one period

For an odd prime $p$ write $o=\operatorname{ord}_p(2)$, $e=(p-1)/o$ and $H=\langle 2\rangle$ in the multiplicative group modulo $p$. Then $w(p)$ is the smallest size of a **nonempty subset** of $H$ summing to zero. Indeed, reduce the exponents modulo $o$ and carry every repeated pair of powers to its successor cyclically. Each carry preserves the residue and strictly reduces the number of terms, never to zero terms. Conversely a subset gives a genuine binary multiple. In particular
$$
w(p)=2\iff -1\in H\iff 2\mid o.
$$
There is a gap at the other end too. If $p=2^o-1$, only the full subset can work since every smaller nonempty sum lies strictly between 0 and $p$. Otherwise $p$ and $(2^o-1)-p$ are positive complementary multiples in $o$ bits, so $w(p)\le\lfloor o/2\rfloor$. The same carry proof with period $r$ gives $w(2^r-1)=r$ for every $r\ge2$, including composite moduli.

### A complete threshold on odd order

Count ordered pairs in $H^2$ by
$$
A^+=\#\{x+y=-1\},\qquad A^-=\#\{x+y=1\}.
$$
Here $L^\pm$ counts ordered pairs in $H^2$ at which neither orientation of the corresponding bowl is divisible by $p$. The $A$ counts refer to one orientation. With $u=2^c,v=2^b$, divide $uv+v+1=0$ by $v$ to get the first count. For $2uv-v-1=0$ we get $2u=1+1/v$ and division by $2u$ gives the second via a bijective change of variables. Reversal exchanges $u,v$. A simultaneous zero requires $u=v$, giving $u^2+u+1=0$ or $(2u+1)(u-1)=0$. Thus for $p>3$ with $d=[3\mid o]$,
$$
L^+=o^2-2A^++2d,\qquad
L^-=o^2-2A^-+1+[2\mid o].
$$
At $p=3$ the roots merge and both live counts are 3. For even $o$ negation gives $A^+=A^-$, so $L^--L^+=2-2d$ for $p>3$.

For **odd** $o$, let $T$ count unordered triples of distinct members of $H$ summing to zero. Let $D$ count unordered pairs of distinct members whose sum belongs to $H$. In binary these count unsigned and signed three-term relations within one period. Then
$$
\boxed{L^+>L^-\iff D\ge3T.}
$$
To prove this, an unsigned zero triple cannot repeat a member since that would put $-2$ in $H$. Normalize one member to 1 and order the other two, giving $6T=oA^+$. For each prescribed sum in $H$ there is one repeated pair (its half twice), giving $2D=o(A^--1)$. Multiplication by $H$ acts freely on unordered distinct pairs since the group has odd order. On triples, a nontrivial stabilizer must have order three since it acts freely on the three elements. Such triples are exactly the cosets of the order-three subgroup when it exists, all summing to zero. Hence for integers $u_0,v_0\ge0$,
$$
T=o u_0+d\,o/3,\qquad D=o v_0,\qquad
L^--L^+=12u_0-4v_0+2d-1
=4(3T-D)/o-1-2d.
$$
Since $3T-D$ is a multiple of $o$, this proves the threshold, including equality, and excludes ties. At $p=631$ we get $(T,D)=(15,45)$ and $(L^+,L^-)=(2023,2020)$. At $439$ the corresponding counts are $(73,511)$ and $(5317,5300)$.

For odd order, $w=3$ exactly when $T>0$. For even order, $1+1+(-2)=0$ supplies a normalized solution too. Consequently $w\ge4\iff A^+=0$, forcing odd order, $3\nmid o$, $T=0$ and a strict win by $1+4D/o$. The index must be even and at least four by the index-two calculation below. This margin ranges from 1 to 33 in the census. The converse fails at both examples above. On a Mersenne prime of exponent $q\ge5$, two distinct powers sum to an ordinary two-bit integer strictly below $2^q-1$, so $D=0$ and the win is exactly one.

### Exact census and reproducibility

The table covers every odd prime through 200,000, including 3. The remaining prime 2 has $w=1$ and no multiplicative order for base two.

| $w$ | $L^+>L^-$ | Tie | $L^->L^+$ |
|---|---:|---:|---:|
| 2 | 0 | 4,748 | 7,974 |
| 3 | 917 | 0 | 4,278 |
| 4 | 53 | 0 | 0 |
| 5 | 6 | 0 | 0 |
| 6 | 3 | 0 | 0 |
| 7, 9, 13, 17 | 1 each | 0 | 0 |
| Total | 983 | 4,748 | 12,252 |

Above weight four the complete lists are $5\mapsto\{31,1801,9719,55871,122921,150287\}$, $6\mapsto\{13367,69431,179951\}$, and $7,9,13,17\mapsto127,178481,8191,131071$ respectively. Among odd primes with $s_2(p)\le3$, the same three outcome columns are $(0,20,20)$. With NAF weight at most three they are $(7,32,83)$. Both comparisons are finite observations. For instance $s_2(23)=4$ yet $1+2^2+2^6=3\cdot23$ and the Mersenne count wins.

The verifier’s `--tables` option writes `primes_200000.csv`. It records $p$, the ordinary and signed expansions and their weights, $o,e,w$, space-separated exponents of a minimizing multiple, $A^\pm,L^\pm$, the odd-order $T,D$ and the winner (F, M or T for a tie). NAF uses `m` for $-1$. At odd $n$ take $2-(n\bmod 4)$ as the low digit so the next digit vanishes, then subtract the digit and halve. This determines the unique non-adjacent expansion. Empty cells denote inapplicable quantities.

Prime enumeration uses the sieve of Eratosthenes. Trial division of $p-1$ and prime-factor deletion give the order, checked against every remaining prime divisor. For $e=1$ both $A$ counts equal $p-2$. For $e=2$, with $t=\chi(-1)$ for the quadratic character,
$$
4A^+=p-2-3t,\qquad 4A^-=p-4-t.
$$
Indeed expand $(1+\chi(x))(1+\chi(s-x))$ off $0,s$ for $s=\mp1$ respectively. Each linear sum is $-\chi(s)$ and the product sum is $-t$ since $x/(s-x)$ traverses all residues except $-1$ when $x\ne s$. For odd order at index two this gives $L^--L^+=3-2d>0$. All remaining counts use the membership vector of $H$, intersected with its reflection for $A^+$ and a unit translation for $A^-$ (divide $x+y=1$ by $y$). The oracle also tests the original two-coordinate equations directly through 251.

After the weight-two and weight-three criteria, the search adds 1 at unit cost and closes each layer under free doubling modulo $p$. The first positive return to zero has minimum weight. Any binary expansion gives such a walk, and any walk with $j$ additions represents a positive sum of $j$ powers, with weight at most $j$ after carrying. Earlier visits therefore dominate later ones. As a separate lower-bound check for **every** $w\ge4$ and every odd prime through 300, the oracle scans the $o$ distinct powers using subset-sum bitsets modulo $p$. For each power $h$ it updates cardinalities downward by adjoining sums from the preceding cardinality rotated by $h$. The first nonempty cardinality containing residue zero must equal the reported weight.

### The staircase is certified through 1752

This staircase concerns the binary weight of a prime itself, $s_2(p_j)=j+1$. Its exponents $e_j$ are unrelated to the index $e$ above. The implementation starts at $p_1=3=2^0+2^1$ and calls the top bit $e_1=1$. At each later step it seeks the least $e>e_{j-1}$ making $p_{j-1}+2^e$ prime. The PDF labels the seed $p_0$ in one sentence. Applying an extra increment at exponent 1 would change the sequence. With the implementation's indexing the certified list is
$$
(e_1,\ldots,e_9)=(1,2,4,7,16,53,66,207,1752).
$$
The primes through $p_5$ are $3,7,23,151,65687$. The final three have 67, 208 and 1753 bits. The last has 528 decimal digits.

**Conditional continuation law.** From a prime $p>3$, any successful step must add $2^e\equiv p\pmod3$, since the other nonzero residue gives a larger multiple of three. The new prime is congruent to $-p$ modulo three. Thus successive increments from such primes alternate parity, whether greedy or not. Here $e_3$ is the first increment from a prime greater than three. The differences starting at $e_4$ are $3,9,37,13,141,1545$. No infinite continuation is assumed.

**Greediness and positive proof.** Of 1,743 skipped exponents, 1,660 have a proper divisor among odd primes through 20,000. The other 83 fail $2^{n-1}\equiv1\pmod n$. This uses a failed congruence solely as a compositeness witness. Trial division proves the small terms. For $p_6$ and the ends of the three larger certificates the oracle checks a complete factorization of $n-1$ by trial-proved primes and an element of exact order $n-1$, which forces $\varphi(n)\ge n-1$.

For $p_7,p_8,p_9$ I used [PARI/GP primecert](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html) offline for **witness discovery**. The Python oracle contains only the resulting integer witnesses, simplified to 1, 6 and 68 links respectively. It needs no PARI installation, probability assumption or external certificate file. Here is the independent verification argument.

* A link gives $(q,A,x,y)$ for the current $n$. Recover $b=y^2-x^3-Ax\bmod n$. Require $\gcd(n,6)=\gcd(n,4A^3+27b^2)=1$, $2<q<n$ and $(q-1)^2>4n$. The next link proves $q$ or its terminal proof does.
* For $P=(x,y)$ check $[q-1]P=-P$ in Jacobian coordinates. Doubling multiplies $Z$ by $2Y$ and addition of the affine point multiplies $Z$ by $xZ^2-X$. A nonunit at an intermediate step would persist. The final unit check therefore validates all denominators modulo every prime divisor of $n$. The tests $X=xZ^2$ and $Y=-yZ^3$ verify the claimed affine equality.
* For each prime $r\mid n$ the reduction has a finite point of order $q$. If $n$ were composite its least prime divisor would satisfy $r\le\sqrt n$. At most two points per abscissa and one at infinity give $q\le2r+1$, a contradiction. This elementary bound suffices for every embedded link.

The PDF reported the ninth step as a probable prime. The published routine stores 1752 as a literal. The integer certificates and skipped-candidate tests establish both primality and minimality through that step.

## 4. The reciprocal divisor theorem

**HIDDEN_DEEP_THEOREM_UNCOVERED (N2).** Fix $0=s_0<\dots<s_{w-1}=a$ with $s_i=g_1+\cdots+g_i$. Write $P(X)=\sum_i X^{s_i}$, $P^*(X)=X^aP(X^{-1})$ and $G=\gcd(P(B),P^*(B))$. There are three distinct questions.

### Given the gaps, which primes divide both?

No prime dividing $B$ can occur. For any $p\nmid B$ let $o=\operatorname{ord}_p B$, $z=B\bmod p$, and $c_j=\#\{i:s_i\equiv j\bmod o\}$. Then
$$
 p\mid G\quad\Longleftrightarrow\quad
 \sum_{j=0}^{o-1}c_jz^j=\sum_{j=0}^{o-1}c_jz^{-j}=0\quad\text{in }\mathbb F_p.
$$
The same rule using the order modulo $p^e$ tests $p^e\mid G$. This follows simply by multiplying the second evaluation by the unit $B^a$. When $o>2$ the folded polynomial must be divisible modulo $p$ by $X^2-(z+z^{-1})X+1$, since the roots are distinct. When $o=1$ the exact condition is $p\mid w$. When $o=2$ it is $p\mid(E-O)$ for the numbers of even and odd positions **including endpoints**. In particular for $p=2$ and odd $B$ the condition is even $w$.

Arbitrary nonzero digits work by replacing the counts by digit sums. In that model a prime dividing $B$ occurs precisely if it divides both endpoint digits. The stronger conclusions below use the paper's unit digits.

### Given only the weight and radix, can a common prime ever occur?

The following finite test over a prime $p\nmid B$ is necessary and sufficient for every $w$, with no ceiling on the gaps. Form the columns $v_j=(z^j,z^{-j})$ in $\mathbb F_p^2$. A nonempty multiset of $w$ columns must sum to zero. Conversely translate all indices by the negative of one chosen index, scaling the coordinates by inverse units. Keep that chosen position at zero, lift the others to distinct positive positions modulo $o$, then sort. This realizes positive gaps.

For $o=1$ the answer is $p\mid w$. Otherwise a zero sum of length $p$ uses repeated copies of one column and one of length $o$ uses a complete period. If $o$ is even there is also a length-two antipodal pair. Choose $\ell=2$ for even $o$, or $\ell=o$ for odd $o>1$. In the finite graph on $\mathbb F_p^2\times\mathbb Z/\ell$ add $(v_j,1)$ on each edge. For each $r$ let $h_r$ be the shortest **positive** walk from zero to $(0,0,r)$. Repeated length-$p$ blocks attain every $r$ because $p$ and $\ell$ are coprime. Then
$$
 \boxed{\text{possible at weight }w\quad\Longleftrightarrow\quad w\ge h_{w\bmod\ell}.}
$$
Necessity follows by definition and sufficiency by padding with length $\ell$. In particular for even order all even weights occur and all odd weights from one threshold occur. For $o>1$ every $w>po-p-o$ occurs, since one of $w-jo$, $0\le j<p$, is a multiple of $p$ strictly greater than $-p$.

**The sharp four-term law.** For odd $p$, four nonzero residues $x_i=z^{s_i}$ pass the test precisely when they pair as opposites. Indeed the elementary symmetric functions $e_1,e_3$ vanish, the latter by multiplying the inverse sum by $e_4$. The polynomial with these four roots is even, so multiplicities at $x$ and $-x$ agree. Conversely the pairs cancel both sums. This requires even $o$ and equality of counts at $j,j+o/2$. Equivalently one of the following pairs consists of two copies of $o/2$ modulo $o$.
$$
 (g_1,g_3),\qquad(g_1+g_2,g_2+g_3),\qquad(a,g_2).
$$
For $p=2$ use the preceding parity criterion. This explains why in binary the odd primes possible at weight four are exactly the primes with minimum multiple weight two.

There is **no parity-only rule for general weights**. In binary, supports $(0,2,4,10)$ and $(0,2,4,8)$ give $(1045,1345)$ and $(277,337)$ with gcds 5 and 1. At weight five $(0,1,3,4,7)$ gives $(155,217)$ with gcd 31 of odd order five, while $(0,1,3,4,5)$ gives $(59,55)$ with gcd 1. In each comparison even the individual gap parities agree.

### Given the support, what integer confines all possible radices?

Let $C$ be multiplication by $X$ in the integral basis $1,X,\ldots,X^{a-1}$ modulo the monic $P$, and put $D=\det(I-\bigwedge^2 C)$. Then
$$
 G\mid\operatorname{Res}_X(P(X),X^aP(1/X))=(-1)^a P(1)P(-1)D^2.
$$
The divisibility follows by the integral Bézout identity from the Sylvester adjugate. For roots $r_i$ with multiplicity the resultant equals $\prod_{i,j}(1-r_ir_j)$. The diagonal gives $(-1)^aP(1)P(-1)$ and the off-diagonal gives $D^2$ by triangularizing $C$. This remains valid for repeated roots. A zero resultant gives no finite bound, as with a palindrome. Even a nonzero resultant can have primes arising from other roots, including roots outside the ground field.

In fact the part of $G$ coprime to $B^2-1$ divides **$D$ itself**. For $p^e\mid G$ with $p\nmid B^2-1$, the evaluation rows at $B,B^{-1}$ modulo $p^e$ are left eigenvectors of $C$. Their exterior product is fixed by $\bigwedge^2 C$, and its first minor $B^{-1}-B$ is a unit. Multiplying by the adjugate of $I-\bigwedge^2 C$ forces $D=0\bmod p^e$. For the excluded primes the two evaluations coalesce modulo $p$ and the order-one and order-two tests supply exactly the missing conditions. The oracle's Sylvester rows list coefficients in ascending order. Its determinant is $\operatorname{Res}(P^*,P)=(-1)^a\operatorname{Res}(P,P^*)$, explaining the sign in the code. It checks the determinant identity independently for every endpoint-one support of degree 2 through 7 with at least three terms.

### Trinomials and the corrected quantifier

Write $a=b+c,\ \delta=|c-b|$. Subtract the two values, use coprimality to $B$, then reduce $B^c$ to $B^b$. Exactly
$$
 G=\gcd(B^\delta-1,\Phi_3(B^b)),\qquad \Phi_3(t)=t^2+t+1.
$$
The companion minus-bowl formula replaces $\Phi_3(t)$ by $Bt^2-t-1$. For the plus bowl and $p\ne3$, the condition is $o\mid\delta$ and $o/\gcd(o,b)=3$. For $p=3$ it is $B^\delta=B^b=1\bmod3$, with valuation exactly one since $\Phi_3(1+3u)\equiv3\bmod9$. Hence when $3\nmid\delta$, binary $G=3$ precisely for **even $\delta$ and even $b$**, and otherwise $G=1$. At $(a,b)=(6,2),(10,4)$ the pairs are $(69,81),(1041,1089)$. Exactly 145 of 590 pairs with $b<c,\ a\le60,\ 3\nmid\delta$ have gcd three.

For fixed $\delta$ the coprimality guarantee **for every $b$** is equivalent to $3\nmid\delta$ and $3\nmid B^\delta-1$. If $3\mid\delta$ take $b=1$, and if $3\mid B^\delta-1$ take $b$ a multiple of the order at three. For binary the original $3\nmid\delta$ guarantee is **N0**. The corrected uniform criterion is exactly $\gcd(\delta,6)=1$. It is sufficient but unnecessary for an individual pair, for example $b=3,c=5$.

With unrestricted gaps the weight-three prime test therefore reduces to $p=3$ or $3\mid o$ for $p\nmid B$. Choose both gaps equal to $o$ in the first case and $o/3$ in the second.

There is also a closed resultant. For $\delta>0$ let $g=\gcd(b,\delta)$ and $\lambda=\delta/g$. Then $|\operatorname{Res}|$ is zero if $3\mid\lambda$ and $3^g$ otherwise. Subtract $P$ from $P^*$ to obtain up to sign $X^{\min(b,c)}(X^\delta-1)$. The $X$ factor contributes absolute value one. On the $\delta$-th roots the values reduce to $\Phi_3(\zeta^b)$, each $\lambda$-th root appearing $g$ times. A primitive cube root kills the product when available. Otherwise cubing permutes the nonidentity roots, so $\prod (u^3-1)/(u-1)=1$ over those roots and the identity contributes three. At $\delta=0$ the polynomials coincide.

## 5. Immunity, the three characters and pre-sieve compression

**GENUINE_DIRECTIONAL_SEED_REPAIRED (N1).** There are two real extremal properties here. The first possible prime divisor is largest at shift 23 on the stated interval. Among totally real octic multiquadratic fields the conductor is smallest at the paper's field. Neither property determines a prime count.

### 5a. First divisors and the difference between two sieve models

Put $x=2^c,t=2^d$ with $c,d\ge1$. In the paper's convention the diagonal of the first member is **$-d$**. The four functions in order are
$$
 P=tx^2+tx+1,\quad R=tx^2+x+1,\quad
 M=2tx^2-tx-1,\quad S=2tx^2-x-1.
$$
For a family $J$ use the union of the divisibility conditions. Define $R_{p,J}(d)$ as the set of $c\bmod o_p$ where any member vanishes, $o_p=\operatorname{ord}_p(2)$. The paper's $p_{\min}$ is the least prime with a **nonempty** set. It need not divide every term. Divisibility becomes proper by lifting $c$.

The exact scan uses $x\in\langle2\rangle$ once per prime. A zero requires respectively
$$
 t=-(x^2+x)^{-1},\quad -(x+1)/x^2,\quad
 (2x^2-x)^{-1},\quad (x+1)/(2x^2).
$$
Skip a zero denominator or zero target. Repeated targets for the same $x$ contribute once to a union. This proves the finite algorithm, cross-checked by direct evaluation at every exponent class through 61.

| Family | Largest $p_{\min}$ and maximizing $d$ in 1–500 | Best $d$ for joint sieve through 61 | Joint live fraction there | Best $d$ for separate product through 10,000 |
|---|---|---:|---:|---:|
| $P$ | 59 at 23 | 23 | 14/15 | 191 |
| $R$ | 53 at 457 | 289 | 41/45 | 49 |
| $M$ | 13 at 7,19,23,43,47,59 mod 60 | 427 | 5/6 | 227 |
| $S$ | 13 at 1,13,17,37,41,53 mod 60 | 421 | 5/6 | 421 |
| $PR$ | 5 at every odd $d$ | 337 | 42/145 | 392 |
| $MS$ | 5 at every odd $d$ | 133 | 133/261 | 461 |
| $V_4$ | 5 at every odd $d$ | 77 | 60/667 | 433 |

For $P$ the successive records $(d,p_{\min})$ through 500 are $(1,5),(3,7),(7,13),(11,17),(23,59)$. The runners-up are $191$ with 53 and $407$ with 41. The distribution is

| $p$ | 3 | 5 | 7 | 11 | 13 | 17 | 23 | 29 | 37 | 41 | 53 | 59 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| number of $d$ | 250 | 125 | 42 | 33 | 25 | 13 | 4 | 3 | 2 | 1 | 1 | 1 |

**Global ceiling.** For $P$, evaluating the 60 classes against $3,5,7,11,13,31,41$ leaves only $11,23\bmod60$. Their orders all divide 60. Prime 61 has order 60 and hits both remaining classes. Checking all smaller primes shows the first positive $d$ attaining 61 is **743**. At $d=23$ the first hits are $c=45,48\bmod58$ at 59 and $1,36\bmod60$ at 61. Each set contains one class of each parity. The period-60 sieve sees 61 but misses the order 58 at 59. Its $29/30$ live fraction answers a different question. Including both primes, the joint surviving fraction is $(28/29)(29/30)=14/15$.

**What can be computed exactly.** The [Bateman–Horn conjecture](https://encyclopediaofmath.org/wiki/Bateman-Horn_conjecture) concerns polynomial values at integer arguments. Here the argument $c$ enters exponentially. Treating $x$ as an unrestricted integer would change the question. In fact $P_2(c)=(2^{c+1}+1)^2$ for every $c$, even though the finite product below is positive. There is no classical Bateman–Horn $C(d)$ for these sequences and hence no such maximizing $d$. The earlier audit’s value of 6.3896 agrees after rounding with the following finite model at $Y=10{,}000$.
$$
 C_{J,Y}(d)=\left(\prod_{p\le Y}\frac{p}{p-1}\right)^{|J|}
 \underbrace{\prod_{2<p\le Y}\left(1-\frac{|R_{p,J}(d)|}{o_p}\right)}_{U_{J,Y}(d)}.
$$
At $Y=10{,}000$, $P_{23}$ ranks **fifth** and $P_{191}$ ranks **first**. The exact integer floors of $10^{10}C$ are 63,895,725,799 and 86,811,354,000 respectively. The leader is 23 at cutoff 61, then 191 at 1,000 and 10,000. No passage to an infinite product or prime-count prediction is justified by this comparison.

**Joint sieve theorem.** The periods share factors. For a finite set of odd primes let $L=\operatorname{lcm}_p o_p$, $H=\operatorname{lcm}_{p<q}\gcd(o_p,o_q)$, $g_p=\gcd(H,o_p)$. The exact number of live $c\bmod L$ is
$$
 \sum_{v\bmod H}\prod_p
 \left(\frac{o_p}{g_p}-\#\{u\in R_{p,J}(d):u\equiv v\bmod g_p\}\right).
$$
Fix $v$. Each compatible choice at each prime agrees with every other choice on its common modulus, since each pairwise gcd divides $H$. Generalized CRT gives exactly one class modulo $L$. This proves the formula. Through 61, $L=240{,}360{,}120$ while $H=1260$. The formula therefore exhausts a full period without iterating 240 million residues per row.

On $1\le d\le500$ the joint sieve through 61 completely covers $PR$ exactly for $d=2\bmod4$, and $V_4$ exactly for $d=2\bmod4$ or $3\mid d$. These obstructions already occur through 7. No other family in the table is covered through 61. The separate product misses complete covers, for example $PR$ at $d=2$. These are statements about specified prime sets. For the covered classes only small terms equal to their divisor could escape compositeness.

`diagonals_500.csv` (regenerable via `--tables`) gives all 3,500 rows. The two exact fractions are the joint live fraction through 61 and $U_{J,10000}$. Multiply the latter by the displayed common rational factor raised to 1, 2 or 4 to recover the exact normalized product. The final columns give its scaled floor and its within-family rank, computed before rounding.

### 5b. Minimum conductor and density of eight-prime cubes

**What the field determines.** Use distinct squarefree radicands $d_i\ne0,1$, with fundamental discriminants $\Delta(d)=d$ for $d\equiv1\bmod4$ and $4d$ otherwise. For degree eight the square classes must be independent. With distinct representatives this rules out a square product $d_1d_2d_3$. Otherwise the eight sign triples cannot occur. For every independent triple the exact conductor is
$$
 f=\operatorname{lcm}_i|\Delta(d_i)|.
$$
Indeed the quadratic field of radicand $d$ has primitive character $(\Delta(d)/\cdot)$ of conductor $|\Delta(d)|$. Each generator must factor through the field conductor, and the lcm carries all generators and their products. On units, the map to their three signs is onto because a proper subgroup would force a nontrivial product to be trivial. All fibers have size $\varphi(f)/8$. In the real field at 120 the all-positive kernel is $\{1,49,71,119\}$. Including nonunits gives 21 sign vectors for $(\chi_8,\chi_{12},\chi_5)$ and 27 for $(\chi_8,\chi_{-3},\chi_5)$. For the former, at odd arguments the first coordinate has two choices and the other two have three each, giving 18, of which 8 are corners. At even arguments both first coordinates vanish and the last has three choices. The latter triple separates the three prime factors by CRT.

**Two sharp minima.** Write $s=v_2(f)$ and let $t$ count the distinct odd prime factors. The dimension of the quadratic character space is
$$
 r=t+[s\ge2]+[s\ge3].
$$
Each odd prime power contributes one independent sign by cyclicity. The units modulo $2^s$ give the sign modulo 4 from $s=2$ and the extra sign modulo 8 from $s=3$, by the decomposition into the subgroups generated by $-1$ and 5 for $s\ge3$. Total reality requires even characters, reducing the dimension by one if $4\mid f$ or any odd prime divisor is 3 modulo 4, since then evaluation at $-1$ is nontrivial.

* Allow either sign. To reach rank three, the cheapest choices with $s\ge3$, $s=2$, $s<2$ cost respectively $8\cdot3=24$, $4\cdot3\cdot5=60$ and $3\cdot5\cdot7=105$. The minimum field is $\mathbb Q(i,\sqrt2,\sqrt3)$.
* Require total reality. With $s\ge3$ one needs two odd primes, costing at least $8\cdot3\cdot5=120$. With $s=2$ one needs three. For $s<2$ one needs either four or three all congruent to 1 modulo 4. Both alternatives exceed 120. Equality gives $\mathbb Q(\sqrt2,\sqrt3,\sqrt5)$.

In both minima the admissible space has dimension exactly three, so the field is unique. Its unordered bases number $7\cdot6\cdot4/6=28$. The verifier independently enumerates all independent triples through each bound. Uniqueness of a generating triple is **N0**.

**Explicit prime witnesses.** For these four conductors put $h=f/2$. Translation by $\pm hk$ for any odd $k$ acts on units as multiplication by $1+h$ modulo $f$, since the units are odd. Thus it multiplies the sign vector by a constant. The table gives front primes $A$ and the four primes $A+hk$ in matching order. Trial division and character evaluation give eight distinct corners in each row.

| Radicands | $f$ | $h$ | Sign multiplier | $A$ | $k$ | $A+hk$ |
|---|---:|---:|---|---|---:|---|
| $-1,2,3$ | 24 | 12 | $(+,-,+)$ | 11,13,17,19 | 15 | 191,193,197,199 |
| $2,3,5$ | 120 | 60 | $(-,+,+)$ | 11,13,17,19 | 3 | 191,193,197,199 |
| $2,3,7$ | 168 | 84 | $(-,+,+)$ | 11,17,19,37 | 193 | 16223,16229,16231,16249 |
| $3,7,11$ | 924 | 462 | $(-,-,-)$ | 13,17,29,43 | 27 | 12487,12491,12503,12517 |

In particular $84$ belongs to the third row. In the last row $37$ is a unit but $37+84=121$ is divisible by 11. Reusing the original $(19,9)$ front at conductor 168 gives only three distinct signs. Changing fields requires checking the front as well as the shift.

**What the forms determine.** For $b$ distinct integer offsets $a_i$ with common positive slope $L$, let $\nu_p$ count the roots of $\prod_i(Ln+a_i)$ modulo $p$. It equals the number of distinct offset residues if $p\nmid L$, and otherwise equals $p$ if any offset is divisible by $p$, zero if none is. Define
$$
 \mathfrak S_b=\prod_p\frac{1-\nu_p/p}{(1-1/p)^b},
 \qquad K_b=\prod_{p>b}\frac{1-b/p}{(1-1/p)^b}.
$$
The common tail $K_b$ converges to a positive number because the factors are $1+O_b(p^{-2})$. The exact rational coefficient $\mathfrak S_b/K_b$ uses the full factors through $b$ and $(p-\nu_p)/(p-b)$ at the larger primes dividing $L\prod_{i<j}(a_i-a_j)$. All others cancel. This is an exact series identity. Interpreting it as a prime-count asymptotic remains conjectural.

1. **Four moving forms.** Fix the front primes and put $k=2n+1$. The translated forms have slope $f$ and offsets $a_i+h$. For mixed directions multiply each negatively sloped form by $-1$ for root counting, giving offsets $\pm a_i+h$. The common translation by $h$ leaves the root counts unchanged here, since every prime dividing $f$ divides $h$. Only four primality conditions vary. For the source front $(524801,525313,1048063,1047551)$ at 120, the parallel and $(+,+,-,-)$ coefficients are respectively $40087950300000/77309295947$ and $14231040/25201$. The verifier checks prime cubes at $k=99$ and $113$ respectively.
2. **Eight moving forms.** To make a reproducible comparison, take $L=\operatorname{lcm}(210,f)$ and the least positive unit modulo $L$ representing each sign vector. Then vary all eight by $Ln$. This choice avoids every prime through 7 and fixes the signs. It is one specified family for each field. Unlike the previous experiment, these forms impose eight varying primality conditions.

| $f$ | $\mathfrak S_4/K_4$ for the witness front | $L$ | Offsets for eight moving forms | $\mathfrak S_8/K_8$ |
|---:|---:|---:|---|---:|
| 24 | 81 | 840 | 1,11,13,17,19,23,29,31 | 2251875390625/12582912 |
| 120 | 405 | 840 | 1,11,13,17,19,23,31,43 | 450375078125/2097152 |
| 168 | 420 | 840 | 1,11,17,19,23,31,37,43 | 3152625546875/12582912 |
| 924 | 660 | 4620 | 1,13,17,19,29,43,47,97 | 76293538234375/84934656 |

For these eight-form examples the ratio for 924 over 120 is **$1694/405$ per parameter**. For equal ranges of translated values the leading constant includes $1/L$, giving **$308/405$**. Even the direction changes with the normalization.

**No field-only maximum (N0).** At fixed $f$ and $L$ as above, preserve each of the eight offsets modulo $L$ and make all congruent to 1 modulo arbitrarily many additional primes $p>8$ coprime to $L$. CRT permits this with distinct offsets. Each such prime contributes $(p-1)/(p-8)$ to the rational coefficient. Other primes above 8 contribute at least one, and the small-prime factors are fixed. The product is unbounded by divergence of the prime reciprocal sum. Thus no finite maximum exists over unrestricted representatives, even at fixed conductor. The minimum real conductor and the equal sizes of the sign fibers survive independently of these choices.

### 5c. Exact pre-sieve counts for the four-member orbit

The earlier audit’s **10/14** is a count of claims it identified as also applying to composites. It supplies no probability measure on candidates. Fix instead the uniform distribution on ordered binary gap classes modulo $m\in\{4,12,24\}$. Test the primes dividing $2^m-1$, exactly those odd primes with order dividing $m$. Lift each gap by a multiple of $m$ to positive guarded positions. All divisibility tests persist, and sufficiently large lifts make every detected factor proper. Primality of survivors remains undecided.

The prime sets are $\{3,5\}$, $\{3,5,7,13\}$ and $\{3,5,7,13,17,241\}$ respectively. Each column through “All primes” gives the cumulative number of live classes. First reject any zero among the four members at 3, then 5, then 17 if present. Next reject any common divisor from the set within either mirror pair. Finally reject any individual zero at the remaining primes. “Dead” is the cumulative fraction eliminated by all divisibility tests. The final column imposes the additional four-vertex condition.

| $m$ | $w$ | Total | After 3 | After 5 | After 17 if present | After common divisors | All primes | Dead | Four vertices |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 16 | 12 | 3 | 3 | 3 | 3 | 13/16 | 2 |
| 4 | 4 | 64 | 40 | 13 | 13 | 13 | 13 | 51/64 | 0 |
| 12 | 3 | 144 | 108 | 27 | 27 | 18 | 12 | 11/12 | 8 |
| 12 | 4 | 1728 | 1080 | 351 | 351 | 324 | 144 | 11/12 | 0 |
| 24 | 3 | 576 | 432 | 108 | 81 | 54 | 36 | 15/16 | 24 |
| 24 | 4 | 13824 | 8640 | 2808 | 2025 | 1870 | 834 | 2165/2304 | 0 |

**Independent count.** For a support including endpoints, write $x=\sum 2^{s_i}$, $y=\sum 2^{-s_i}$ and $z=2^a$ in each residue field. The four evaluations are
$$
 (x,zy,3z-x,z(3-y)).
$$
Iterate the $m^{w-1}$ gap vectors once, applying those predicates in order. The oracle cross-checks against direct lifted integers. At $5=\Phi_4(2)$, put $U=c_0-c_2,V=c_1-c_3$ using the support counts modulo 4. The first product is $z(U^2+V^2)$ since $2^{-1}=-2$ there. More generally at any odd prime dividing $\Phi_4(B)=B^2+1$ the same product formula holds with $B$ in place of 2 and $z=B^a$. For the binary complement, folding $3X^a-P(X)$ gives the correct first value. The reversed polynomial evaluates to $3-zy$, so one must add $3(z-1)$ to obtain the actual fourth member. These identities implement overlapping tests. Multiplying their marginal survival rates would double-count exclusions.

Two distinctions matter for compression.

* An exact palindrome $(u,v,u)$ factors as $(1+B^u)(1+B^{u+v})$ in the plus bowl. Among the weight-four survivors the counts with $g_1\equiv g_3\bmod m$ are 1, 6 and 6 respectively. Equality of residues allows unequal lifts. It cannot eliminate the entire class by this factorization.
* Requiring every cyclic rotation to survive at 3 would eliminate 10, 108 and 628 of the corresponding weight-four survivors. Cyclic rotation is a different operation from reversal. Likewise requiring four face vertices removes all 834 live classes at period 24. Neither extra condition proves a member of the requested quartet composite.

## Reproduction and integrity

Run the [standalone verifier](verify_mirror_prime_steelman.py) with Python 3 from this directory. The default invocation computes and checks both table digests in memory without writing any files. The optional flag `--tables` writes `primes_200000.csv` and `diagonals_500.csv` beside the script.

```sh
WEIGHTS=0 python3 -I -B verify_mirror_prime_steelman.py
WEIGHTS=0 python3 -I -O -B verify_mirror_prime_steelman.py
WEIGHTS=0 python3 -I -B -W error verify_mirror_prime_steelman.py
```

Python 3.14.9 returned **exit 0** with empty stderr in all three modes, producing byte-identical stdout (682 bytes) with **270,832 positive checks and 32 rejected negative controls**. The verifier uses only the Python standard library, integers and exact fractions. Static AST inspection confirms zero `assert` statements, zero floating-point literals and zero host-path references.

| Item | SHA-256 |
|---|---|
| Verifier (`verify_mirror_prime_steelman.py`) | `2b64df003b0acbbcc481e38cd0aff8cf6cc9de0b3f739ba0e10f92af384f55d1` |
| Generated prime census (`primes_200000.csv`, via `--tables`) | `ed98a021fd4cd082c1bee0bef5b358f2db75bccd4ad95e0f60b66d695411903f` |
| Generated diagonal census (`diagonals_500.csv`, via `--tables`) | `8c5a78fa64bdc5de8784cfa00f0416b143ee9a4cd09fb8723176b7889e6577d3` |
| Common stdout | `ccdfdaf2bbdee87924b94d4f041a5acc5b0378072445e4753c19af6b62b19ea5` |
