## From strip paths to two references

We use the two cuts and the common rule of [Jing Qian](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee), with the joint deficit, translated continuation and winding argument of [Jiarui Xu](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper). The quarter width can be rational. In particular we take

$$
 Q=\frac{4999}{100},\quad H=2Q,\quad N=4Q,\quad
 h=Q-1,\quad q=Q-4,\quad T=42,\quad \gamma=Q-21.
$$

Delete rows of size zero, which simply repeat a cut. If there is anything left, multiply both entries of every row by $N/\max_i(u_i+v_i)$. The maximum size is now $N$. Suppose that every choice of steps has cost strictly above $N+h$. Write $S_i$ for the sums of the first $i$ steps, $0\le i\le l$. A path has heights $P_i=P_0+S_i$. When its ends are opposite the cost is $2\max_i|P_i|$. We call a path in $I=[-H,H]$ a strip path.

Two changes of presentation preserve the cost of each word. Reversing the rows reverses and negates the list of discrepancies. Moving an initial segment ending at $i$ to the end and exchanging the two entries of every moved row negates those steps. The new total is $S_l-2S_i$, so the unmoved discrepancies retain their signs and the wrapped ones change sign.

For size $d=u+v$ put $c=(u-v)/2$. The steps up and down are $v$ and $-u$, even if one vanishes. Up is legal at input $p\in I$ when $p\le H-v$ and down when $p\ge u-H$. These regions cover $I$ and overlap in an interval centred at $c$ of radius $(N-d)/2$. For a backward construction the overlap is reflected about zero.

**Reference paths.** Some presentation has last row with choices $-w\pm R$, $|R-Q|<1$. With $f=Q+1-R$ there are strip paths $P_+,P_-$ on the preceding $n=l-1\ge1$ rows, called the body, satisfying

$$
 |P_{\pm,0}-w|\le f,\qquad (H-P_{+,n})+(H+P_{-,n})<2f.
$$

To prove this, put a maximum row first. Also consider the cut obtained by moving it to the end with its entries exchanged. At either cut, for any strip paths $F,G$ with $F_0=x$, $G_l=-x$, one has $|F_i-G_i|>h$ at every vertex. Otherwise translating the prefix of $F$ and suffix of $G$ by opposite halves of their signed gap would join them with opposite exterior heights and cost at most $N+h$.

We prescribe forward and backward rules. At input $p$ take up below $c+\lambda$, down above. In constructing a path backwards from output $z$ take the forward down step below $-c+\mu$, the forward up step above. Either choice is allowed at a threshold. The biases vanish unless $2h<d<N-2h$. For such an intermediate row write $f_d=(N-d)/2-h\in(0,2)$.

Assume the asserted pair does not exist in any presentation. Put this intermediate row last, with midpoint $c$, and take $\alpha$ to be the infimum of the set consisting of $2f_d$ and all deficits $H-y$ of strip paths across this body from $p$ to $y$ with $|p-c|\le f_d$. Then every such path satisfies

$$
 H-y\ge\alpha,\qquad H+y\ge 2f_d-\alpha.
$$

Indeed $2f_d-(H+y)$ is a lower bound for the set by the absence of the pair. Such a pair would necessarily have nonempty body since its starting heights differ by at most $2f_d$ and its ends differ by more than $N-2f_d$.

Use bias $\alpha-f_d$ in this presentation, which lies within the legal overlap relative to its centre. For any body path from $p$ to $-z$,

$$
\begin{aligned}
 p-c\le\alpha-f_d &\implies p-z-u\le h,\\
 p-c\ge\alpha-f_d &\implies p-z+v\ge-h.
\end{aligned}
$$

A failure in the first line gives $0\le H+z<p-c+f_d\le\alpha$, so the path qualifies and contradicts the first deficit bound. In the second line it gives $0\le H-z<f_d-(p-c)\le2f_d-\alpha$, contradicting the second.

For a row between input $p$ of $F$ and output $z$ of $G$, move that row and its predecessors to the end with entries exchanged. The remaining suffix of $G$ followed by the negated prefix of $F$ runs from $z$ to $-p$, with the row now last and midpoint $-c$. Use this presentation for $\mu$. Reverse the list and move its now first row to the end with entries exchanged. Reversing time and negating the body heights gives a body from $p$ to $-z$ with final midpoint $c$. Use that presentation for $\lambda$. These choices depend only on the ordered rows. They agree on the common rows of the two cuts since the maximum row is exchanged once in forming either body.

Suppose $F$ takes up and $G$ takes down in forward time. The signed gaps before and after are $p-z-u$ and $p-z+v$. When $d\le2h$ they cannot change sign. For an intermediate row the first implication applied in both presentations gives the first gap $\le h$ and the second $\ge-h$. When $d\ge N-2h$ the same bounds follow from $p\le c$, $z\le-c$ and the strip bounds. Thus for $d>2h$ the order reverses, by the strict gap at both vertices. The second implication gives the opposite reversal for the exchanged choices. Equal steps preserve the order.

Let $K$ count up steps on rows of size $>2h$. The change of $[F_i>G_i]$ therefore sums to $K(F)-K(G)$, giving

$$
 K(F)-[F_0+F_l>0]=K(G)+[G_0+G_l>0]-1.
$$

For each $x$ one backward path fixes the left side for every forward choice. Each prescribed forward word is available on a closed interval of starting heights, possibly empty, by the weak threshold inequalities. Its endpoint sum never vanishes there, by the gap at $l$. These finitely many intervals cover $I$ and the constants agree on overlaps, so the left side is constant on $I$ at either cut.

At the first cut take $x=c$ of the maximum row and either up indicator $a\in\{0,1\}$. The next height is $(2a-1)H$. Keep the remaining steps and heights at the second cut, appending the exchanged maximum row. Its up indicator is $1-[x+F_l>0]$, and the new endpoint sum is positive exactly for $a=1$ because it cannot vanish. The change of the constant is $1-2a$, impossible for both choices of $a$. This proves the reference assertion.

## Joining and tracking

Fix the resulting presentation and write $r=R-h$, so $f,r>0$ and $f+r=2$. For a body assembled from strip pieces with start $w+s$ and end $Y$, let $g_j$ be each left height minus the next right height at a join. Then

$$
 \sum_j |g_j|>\Phi(s+Y),\qquad
 \Phi(x)=h-\big||x|-R\big|=\min(|x|-r,H-f-|x|).
$$

Indeed choose the last step and put $M=s+Y\pm R$. Translate the piece after $i$ joins by $(-M+\sum_{j\le i}g_j-\sum_{j>i}g_j)/2$. The pieces meet, and appending the step makes the endpoints opposite. The cost is at most $N+|M|+\sum_j|g_j|$. Minimising $|M|$ gives the inequality, including the case of no joins. Empty pieces are allowed. The last step into a join may land outside $I$ if the next piece starts in $I$, since the translated heights coincide.

A label $t$ starts at $w+t$ with $a=|t|\in[2,Q-2]$. This lies in $I$ since $|w|\le R<Q+1$. Its reference is $P_-$ for $t>0$ and $P_+$ for $t<0$. Let $A=A_t$ be the corresponding terminal deficit, $H+P_{-,n}$ or $H-P_{+,n}$, respectively. Thus $0\le A<2f$. Reflection negates heights and labels and swaps the steps, retaining the reflected choices at ties.

For $t>0$ a strip path can only end centrally, $|t+Y|<r$, or outside, $t+Y>H-f$, by the join bound and $t>f$. Use reflection for negative labels. Joining any prefix from the label to its reference suffix gives a distance $g$ at the join satisfying

$$
 g>\min(a+A-f,H-a-A-r),\qquad H-a-A-r>Q-2,
$$

since $A+r<4$. For a positive cap $U\le Q-2$ put $\kappa_t=\min(a+A-f,U)$. We have $g>\kappa_t>0$. Call the prefix controlled if $g\le N-\kappa_t$. The initial gap is below $a+2$, so control holds initially. It persists by taking the reference step whenever legal. If the step is illegal the higher path moves down and the lower moves up, giving distance $|g-d|\le N-\kappa_t$.

**Common rule.** Any family of controlled prefixes can take steps preserving control with one up indicator nonincreasing in height. Moreover, for an up step above zero there is a forced up step at least as high, and for a down step below zero a forced down step at least as low.

A step is forced if the alternative is illegal or loses control. Suppose $p\le p'$ are forced down and up, respectively. The alternatives are legal by monotonicity of legality and must both lose control. This requires the first reference below $p$ moving down and the second above $p'$ moving up. With gaps $g_1,g_2$ and $\eta=p'-p$, the reference outputs and losses yield

$$
 g_1+g_2+\eta+d\le N,\qquad g_i+d>N-\kappa_i.
$$

Consequently $g_1+g_2+2\eta<\kappa_1+\kappa_2$, impossible. Choose up at $p$ if there is a forced up at or above $p$, or if $p<0$ and no forced down exists at or below $p$. This is a downward closed condition, respects all forced steps, and gives the stated witnesses without taking extrema.

**Separation.** On a controlled outer path with positive label,

$$
 -f<t+Y-H\le a+A-\kappa_t=\max(f,a+A-U).
$$

For $\rho(x)=\operatorname{dist}(x,H\mathbb Z)$, compare a prefix of label $s$ with a suffix of label $t$ ending within $b$ of $-t$ or $\operatorname{sgn}(t)H-t$. If $t(t-s)\ge0$ and $|t-s|\le H$, the absolute argument of $\Phi$ at the ideal endpoint is $|t-s|$ or $H-|t-s|$. Thus the gap exceeds $\rho(t-s)-b-2$, by the Lipschitz bound for $\Phi$. Opposite signs permit either suffix. For equal signs one may take the larger modulus as suffix. A central suffix works in either direction with loss four, and at ordinary distance $|t-s|=q$ the lower bound is $q-2r$ because $H-q-f-r=Q+2$.

For paths tracked from their starts by the common rule, any applicable uniform loss $L$ for the controlled continuation gives at every vertex

$$
 \rho(t-s)-L<|X_t-X_s|<N-\rho(t-s)+L.
$$

The lower bound follows by joining. The upper bound propagates from the starts because differing steps point inward and change the distance $s_0$ to $|s_0-d|$. There is also an inward comparison $|s_0-d|>\rho(t-s)-L$ before a row whenever the required suffix label can take its inward step under control. Continue that label after the step, and join to it the other prefix taking the other inward step. The latter need only land at the join. At least one controlled inward step is available by the common rule, so for opposite signs this comparison always applies. At equal heights either ordering can be used.

## An arbitrary legal step and the short side

Consider a controlled prefix taking any legal step on a row of size $d=H+\tau$ with $\tau\ge-T$. Thereafter follow the reference whenever possible. Either control holds at the end, or, in coordinates reflected to make the label positive, any outer endpoint satisfies

$$
 -f<t+Y-H<\tau+r.
$$

Indeed if control is ever recovered it persists. Otherwise every gap after the chosen step is above $N-\kappa_t$. No reversal can occur thereafter since it would leave a gap at most $N$ minus the preceding one. The path must be above its reference, for ending below it would give gap at most $A$. Thus the initial loss of control came from moving up above a reference moving down. If $g$ was the gap just before the row, the subsequent signed gaps are nonincreasing between $N-\kappa_t\ge g$ and $g+d\le N$. Taking the reference step instead and following that path translated by $g$ therefore stays in the strip, between the two paths. Its endpoint satisfies

$$
 Y'=-H+A+g\le A-\tau<4+T<Q.
$$

An outer endpoint would be above $H-f-t>Q$, so $Y'$ is central and $g<H-A-t+r$. The chosen continuation ends at $Y\le-H+A+g+d<H-t+\tau+r$ as required.

**The cycles.** Set $\delta=q/23\in(0,2)$ and $a_j=Q-2-j\delta$ for $0\le j\le23$. Take the positive cycle with exceptional edge $2\to Q-2$ and ordinary edges

$$
 a_j\longrightarrow a_j-Q-\delta\longrightarrow a_{j+1}
 \qquad(0\le j<23).
$$

The negative cycle is its reversed negative and begins with $-Q+2\to-2$. Both have $47$ edges, and a shared label always uses the same path. All labels have modulus in $[2,Q-2]$. Ordinary edges join opposite signs at absolute differences $Q+\delta$ and $Q$. The increments modulo $H$ are $Q-\delta$ and $Q$, so the sum around either cycle is $q+23(2Q-\delta)=46Q$. The two cross pairs $(2,-Q+2)$ and $(-2,Q-2)$ are antipodal.

**Short side exclusion.** There is no body row with $20\le H-d\le T$.

Track these cycles with cap $U=Q-2$. Every endpoint is within four of its ideal value since $a+A-U\le A<4$. For any ordinary edge or cross pair put $E=|t-s|\in[Q,Q+2]$. A central suffix costs at least $\min(E-2r,H-E-2)$ in the join inequality. For an outer suffix the reflected excess lies in $(-f,4]$, so the corresponding lower bound is $\min(H-E-f-r,E-4-f)$. Indeed the reflected argument at excess $\xi$ is $H-E+\xi>0$. Both bounds are at least $Q-6$.

Write $b_0=q-6=Q-10$. Suppose $H-T\le d\le H-20=2b_0$. Every ordinary edge and cross pair has input gap $s_0>Q-6$ and $|s_0-d|>Q-6$ by the inward comparison. As $d\le2b_0$, this implies $s_0>d+Q-6$.

We can improve this last bound because both inward steps are now legal. Indeed $s_0>d$ puts the lower input below $H-v$ and the upper above $u-H$. The label of smaller modulus has

$$
 \kappa_t\le |t|+A-f < (Q+2)/2+2 < Q-6.
$$

Its inward step preserves control. A loss would require the reference to lie on the side away from the other input, with reference gap $g\le N-s_0$ and $g+d>N-\kappa_t$, impossible. Continue this smaller label under control. Its outer excess is at most two since $|t|+A-U<2$. The same estimates with two in place of four now give a price at least $Q-4$, hence $s_0>d+Q-4$.

Set $c_0=Q-4-T>0$. Since $d\ge H-T$, one input of each ordinary edge or cross pair is below $-c_0$ and the other above $c_0$. The $46$ ordinary edges place the two ends of each exceptional edge on the same side, while the cross pairs put the two exceptions on opposite sides. At each exception separation with loss six yields

$$
 b_0<s_0<H-c_0\le d+b_0,
$$

where the last inequality uses $T\le Q-7$. Thus $|s_0-d|<b_0$ since $d\le2b_0$.

If the larger label in modulus could take its inward step legally, the translated continuation just proved would give a suffix with loss at most six. A central or controlled endpoint suffices, and an uncontrolled outer endpoint is impossible because $\tau+r\le-20+r<-f$. The inward comparison would force $|s_0-d|>q-6=b_0$. Hence that inward step is illegal.

At the negative heights both up steps are legal since $v\le d\le H$. Thus the larger label is higher and lacks a legal down step, implying $u>H+p_{\rm high}\ge s_0>b_0$. On the positive side reflection gives $v>b_0$, contrary to $u+v=d\le2b_0$. This proves the exclusion.
