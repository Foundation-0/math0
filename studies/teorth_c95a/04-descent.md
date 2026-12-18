## Descents and the size of the exit row

We use Qian’s conservation of descents and Xu’s two continuations at a long exit. The period stays fixed when we change the threshold for a long edge. We also keep the two different separation bounds in the comparison with the additional label.

### Order across a block

Write $I(a,b)=[a>b]$ and let $K(X)$ count the up-steps of $X$ on the rows of the block with size above $H$. For two paths taking inward steps whenever they differ, with all gaps in $(\gamma,N-\gamma)$, we have

$$
 I(X_{\rm end},Y_{\rm end})-I(X_{\rm start},Y_{\rm start})=K(X)-K(Y). \tag{D1}
$$

Every block row has size below $2\gamma$ or above $N-2\gamma$. In the first case a reversal would put the sum of the two adjacent gaps below $2\gamma$. In the second case unequal choices must reverse the order, since otherwise the new gap would be below $(N-\gamma)-(N-2\gamma)=\gamma$. These changes give (D1) on summing, including on an empty block.

For a forward and a backward greedy path with zero biases, gaps above $\gamma$ suffice. On a small row the argument with the sum of the gaps still applies. On a large row suppose the forward path goes up from $p$ and the backward path, read forwards, goes down from $z$. The greedy inequalities give $p\le c$ and $z-u\le-c$, with $c=(u-v)/2$. Therefore

$$
 p-z\le c+H-u=(N-d)/2<\gamma,\qquad
 p-z+d\ge-H+c+v=-(N-d)/2>-\gamma.
$$

The lower gap bounds force a reversal from below to above. Negating the heights and exchanging the steps handles the other unequal choices. Thus (D1) holds here too.

For successive labels of either 47-edge cycle the tracked gaps are in $(M,N-M)$ with $M=q-8=Q-12>\gamma$. Sum (D1) with $X$ the tail and $Y$ the head of each directed edge. The up-counts cancel. Consequently the number $D_0$ of descents is the same at the entrance and exit of the block.

### Counting with the period $W$

At a row mark write $v_0=A_F$ on the positive cycle and $v_0=A_G$ on the negative one. Set

$$
 L_0=\begin{cases}
 W-2.1 & \beta>9,\\
 W & \beta\le9,
 \end{cases}
 \qquad
 L=\begin{cases}
 W+4.1 & \text{retained descent},\\
 L_0 & \text{otherwise}.
 \end{cases}
$$

Use the retained descent case for $\sigma=1$, $v_0<0$ and also for $\sigma=-1$, $v_0=-W-\epsilon$ with $0<\epsilon\le0.01$ in the additional case at $k>41.9$ (so $\tau>0$). Both have $\beta=0$. Here $L\ge L_0\ge\max(H,d)$ and $L_0+d\ge N-2.1$. At either exterior mark put $L=L_0=W=H$. For an edge with successive heights $p,z$ use the tracked outputs at the entrance and the tracked inputs at the exit. A long edge has $|z-p|>L$. Let $J$ count long increases minus long decreases. We will show

$$
 D_0=(47-\sigma)/2+J. \tag{D2}
$$

Take the increments of $V$ in the direction of positive label steps modulo $H$, adding $W$ to each increment for $\sigma=-1$. Call these numbers advances. Since the steps sum to $46Q=23H$, the advances sum to $(47-\sigma)W/2$. At a row mark the exceptional advance is $v_0$ for positive orientation and $v_0+W$ for negative orientation. Except for a retained descent, the orientation estimate gives an advance in $(0,W)$ for $\beta=0$ and in $[m,W-m]$ for $\beta>0$. On ordinary edges the opposite-half parameters differ by at most $q/23<2$. The real cross comparison places their advances within $2+k/2+8$ of $W/2$, leaving margin at least $Q-10$ at both ends of $[0,W]$. The exterior lifts $w+t$ and $-t$ give margin at least $q$.

For each label write $i,j$ for the up indicators of projection and tracking, respectively. If $x$ is its projection then its actual input is $x+u-id$ and its tracked output is $x+(j-i)d$. Relative to the projected lift, their errors modulo $W$, up to a translation common to the family, are

$$
 i(W-d),\qquad (i-j)(W-d).
$$

Both indicators are nonincreasing in the input height, so their difference cannot take both signs. Each error family has range of length at most $2\beta<40$. Use zero errors initially and terminal errors of modulus at most six at the final mark.

Add the head error minus the tail error to each advance to obtain $a$. These corrections sum to zero and $z-p\equiv a\pmod W$. The required identity on one edge is

$$
 z-p=a+\big([z-p>L]-[p-z>L]-[p>z]\big)W. \tag{D3}
$$

If $L=W$, the margins just proved and $m>2\beta$ for $0<\beta\le9$ give $0<a<W$. Since $|z-p|\le2W$, the multiplier in (D3) is $0,-1,1,-2$ for a short increase, short decrease, long increase and long decrease, respectively.

If $L=W+4.1$, we have $\beta=0$. On the exceptional edge $-4.1\le a<0$. For positive orientation $a=v_0$ and $z-p=v_0-W$. In the additional negative case $a=v_0+W=-\epsilon$ and $z-p=v_0$. Thus in both cases $z-p=a-W$, a short decrease even at equality. For ordinary edges $4.1<a<W-4.1$, so the changed threshold leaves their classification unchanged.

If $L=W-2.1$, then $\beta>9$, $p_0=0$ and $W=H+\beta$. Every advance has margin greater than $2\beta-2.1$ by the bound on $m$ and $Q-10>40-2.1$. Hence $-2.1<a<W+2.1$. We need two implications,

$$
 a\le2.1\ \Longrightarrow\ z-p\ge-H,\qquad
 a\ge W-2.1\ \Longrightarrow\ z-p\le H.
$$

The first condition forces a decrease in error, the second an increase. An input error $2\beta$ requires a nonpositive input. An output error $2\beta$ requires projection up and tracking down, so the output is nonpositive. An output error $-2\beta$ requires projection down and tracking up, so the output is nonnegative. As the two nonzero signs cannot coexist, a decrease gives $p\le0$ or $z\ge0$, and an increase gives $z\le0$ or $p\ge0$. The strip bounds give the implications.

Write $z-p=a+jW$. The bounds $M<|z-p|<N-M$ give $-2\le j\le1$. For $j=-2,1$ the gap is long in the indicated direction. For $j=-1$ the difference is negative since $a-W<2.1<M$, and is at least $-(W-2.1)$ by direct substitution if $a\ge2.1$ and by the first implication otherwise. For $j=0$ the difference is positive and at most $W-2.1$, using the second implication if necessary. This proves (D3). Summing it gives (D2), and conservation gives on each cycle

$$
 J_{\rm entrance}-J_{\rm exit}=1. \tag{D4}
$$

### Which edges can be long at the entrance?

An initial exterior mark has $J=0$. At a row entrance every long cycle edge preserves its input difference. Indeed its input gap $g<N-M<d+L_0$, so unequal inward steps would give $|g-d|\le L_0$. For any two labels, an output gap above $W$ likewise requires equal choices since $g\le N$ and $N-d\le W$.

Recall $U=q-2r$ and $\kappa_t=\min(|t|+A_t-f,U)$. A useful estimate applies at either row mark. Suppose two inputs have gap $s_0>L_0$ and the higher input $p$ takes up. Then $p>\max(0,\tau)$, so a forced up-step occurs at some $y\ge p$, with label $t_y$. Since $u-H\le\tau$, down would be legal there and would lose control. Its reference must be above $y$, moving up, with gap $g$ satisfying $g+d>N-\kappa_{t_y}$ and $y+g+v\le H$. It follows that

$$
 p\le y<u-H+\kappa_{t_y},\qquad
 0<s_0-d\le p+H-d<\kappa_{t_y}-v\le U. \tag{D5}
$$

There is a reflected estimate when the lower input takes down.

On an ordinary edge, and also on either cross pair, put $E$ equal to the absolute difference of labels. We have $Q\le E\le Q+2$. If the input gap $s_0$ exceeds $d$, then the opposite-sign inward bridge gives $s_0-d>Q-10$. Both inward steps are legal by the strip bounds. The smaller label in modulus, say $t$, has $\kappa_t\le(Q+2)/2+2<Q-10$. Its inward step preserves control. Otherwise the reference would lie on the side away from the other input, with gap $g\le N-s_0$ and $g+d>N-\kappa_t$, a contradiction.

For this smaller label a controlled central suffix has price at least $\min(E-2r,H-E-2)$ against the other label. For a controlled outer suffix the signed excess lies in $(-f,2]$, giving price at least $\min(H-E-2,E-2-f)$. Both estimates are at least $Q-4$. Thus the bridge using its controlled inward step gives $s_0-d>Q-4>U$. A long ordinary entrance edge would preserve its input difference and contradict (D5) or its reflection.

Consider a long exceptional entrance edge with both labels taking up. The larger label in modulus must be higher. Otherwise this larger label takes its controlled inward step, so the bridge gives $s_0-d>q-8$. Hence $p>\tau+q-8$. By (D5), $\kappa_{t_y}>q-8$ and $y-p<8$. This requires $|t_y|>q-10$, so its circular distance from the label of modulus two exceeds $q-12$. Tracked separation would give $y-p>q-20>8$. Consequently it is the smaller label that takes the inward step. Its tracked endpoint is outer, since a central suffix gives $s_0-d>q-2r=U$. Reflect for two down-steps. In particular, both cycles cannot have long increases at the entrance. That would require a positive input moving up and a negative one moving down under the same nonincreasing up indicator.

### A long exit and two continuations

Suppose the exit mark is a row and $\tau>8$. Here $L\ge L_0=d=W$. For ordinary edges and cross pairs the smaller-label suffix just used gives a gap above $Q-4$ at every vertex through the exit input. The upper bound $N-Q+4$ holds strictly at the start and propagates, since unequal steps point inward. If an input gap $s_0$ exceeds $d$, the inward bridge from the same argument gives $s_0-d>Q-4$, implying $d<N-2Q+8=H+8$. Equality $s_0=d$ is also excluded by the opposite-sign bridge. Thus there are no long ordinary edges at the exit. In particular each cross gap $g$ satisfies

$$
 Q-4<g<d-Q+8, \tag{D6}
$$

using $|g-d|>Q-8$ on these antipodal pairs.

Only the exceptional edge can now be long at either mark of each cycle. By (D4), the possible pairs of counts are $(1,0)$ and $(0,-1)$. As the two cycles cannot both have a long entrance increase, at least one has a long exit decrease. Its two input heights differ by more than $d$, so each has modulus above $\tau$. In particular, if both inputs of labels $2,-2$ have modulus at most eight, a row exit must satisfy $\tau\le8$.

Choose any long exit decrease. Reflect heights and labels and exchange steps if needed so it is on the negative cycle, retaining reflected choices at ties. This operation also reverses the directed edge order, preserving the classification of the difference. Write $\ell=-Q+2$, let $p,z$ be the inputs of $\ell,-2$, respectively, and set $s_0=p-z>d$. In particular $p>\tau$ and $z<-\tau$.

**First continuation.** For the reference of $\ell$ use $A=A_\ell$ and $\kappa'=\min(Q-2+A-f,Q-2)$. From $p$ follow the reference whenever legal. If the initial gap exceeds $N-\kappa'$, then $p>0$ places this path above its reference. A reversal from an uncontrolled gap $g$ leaves a gap at most $N-g<\kappa'$, restoring control. Staying above until the end gives a terminal gap at most $A$. As recovered control persists, we can use any terminal error bound $b\ge\max(2,A)$, since $Q-2+A-\kappa'=\max(f,A)$.

Use this suffix after the tracked large path at every earlier comparison with the small prefix. Their gap exceeds $q-b-2$. The strict upper bound $N-q+b+2$ propagates from the start. Thus

$$
 0<s_0-d<Q+6+b-\tau. \tag{D7}
$$

Now suppose $\tau>16$. Taking $b=2+f>A$ gives $s_0-d<Q-8+f\le q-2r$. Hence the small inward step from $z$ followed by any legal continuation must end outer. A central suffix against the large prefix taking down would instead give $s_0-d>q-2r$.

**The opposite small label.** Let $s$ be the input of $2$. If its cycle also has a long exit decrease, take down from $s$ and continue legally. The reflected argument just given yields an outer path $S$. Otherwise that cycle had a long entrance increase and its tracked path from $s$ already ends outer. Use this path for $S$.

If $S$ begins with down, its first output is within $|s-p|<d$ of $p-u$. If it begins with up we must have $s<p$. Indeed $s\ge p$ gives $s-z>d$, and (D5) for $s,z$ yields $s-p<s-z-d<U<Q-4$, contrary to (D6). Thus opposite steps also leave a gap $d-(p-s)<d$. This argument that the first gap is below $d$ works for $\tau>8$ whenever the opposite small path is already known to end outer and follows the tracked step or takes down.

**Second continuation.** Write $S_n=H-2+\xi$ with $-f<\xi\le2$. Take the legal down-step at $p$ and then follow $S$ whenever legal. At every vertex starting with the first output, joining the new prefix to the remaining part of $S$ gives a gap above

$$
 m_\xi=\Phi(\ell+S_n)=Q+\min(\xi-r,-f-\xi)\in[Q-4,Q].
$$

The initial gap is below $d<N-Q$ since $\tau\le42<Q$. It stays below $N-m_\xi$ by the inward steps whenever following $S$ is illegal. Thus the terminal height $Y$ satisfies

$$
 Y>S_n-N+m_\xi=-Q-2+\min(2\xi-r,-f)>-Q-4-f.
$$

If $Y$ is central then joining the small prefix taking up to this large suffix gives $s_0-d>q-4$. If it is outer we have $Y<-Q-2+f$ and $Q+4-f<|Y-2|<Q+6+f$. Then $s_0-d>\Phi(Y-2)>Q-6-2f\ge q-4-f$. With (D7) this gives

$$
 Q-8-f<s_0-d<Q+8+f-\tau. \tag{D8}
$$

In particular $s_0-d>Q-10$ and $\tau<16+2f$. This excludes the additional negative case at the exit, so $L=W=d$ whenever $\tau>8$. If $\tau>17+f/2$ then $A_\ell>2$. Otherwise (D7) with $b=2$ gives $s_0-d<Q-9-f/2<Q-8-f$. All these conclusions apply to each decreasing exception in its own reflected coordinates.

### The additional label

We show that every row exit has $\tau\le17+f/2<18$. Suppose $\tau>17+f/2$. Then (D8) gives $f>2/3$ and $H+17<d<H+20$. There is exactly one long exit decrease because two would require two deficits above two, whereas their sum is below $2f<4$. The other cycle therefore has a long entrance increase, and the entrance is a row.

Continue in the coordinates with the decrease on the negative cycle. Write

$$
 s=-2,\qquad e=2,\qquad \ell=-Q+2,\qquad \ell'=-Q+3.
$$

For a label $t$ let $p_t$ be its exit input and $\Delta_t=p_t-p_s$. By (D6), (D7) with $b=4$, and (D8),

$$
 d+Q-10<\Delta_\ell<3Q+10,\qquad
 Q-4<|p_e-p_\ell|<d-Q+8. \tag{D9}
$$

We have $p_\ell>p_e$ since the opposite order gives $p_e-p_s>d+2Q-14>N$. The tracked path for $e$ ends at $Y=H-2+\xi$ with $-f<\xi\le2$ by the long entrance increase.

**A joint terminal test.** Put $t_j=\ell+j$ for $j=0,1$. Suppose the following three conditions hold together for $t=t_j$.

$$
 d<\Delta_t<3Q+10-j,\qquad
 0<p_t-p_e<d,\qquad
 Y+\Phi(t+Y)\ge3Q-2-f-j. \tag{D10}
$$

Take down from $p_t$, legal since $\Delta_t>d$. The result is within $d$ of the output of $e$ for either step of $e$. Following the tracked suffix of $e$ whenever legal keeps the gap below $N-\Phi(t+Y)$ by the preceding argument. The resulting endpoint $x$ satisfies $x>Y-N+\Phi(t+Y)\ge-Q-2-f-j$. In the central case $|x-(Q-2-j)|<r$, giving $\Phi(s+x)\ge Q-4-j-2r$. In the outer case $x<-Q-2-j+f$, giving $Q+4+j-f<|s+x|<Q+4+j+f$ and $\Phi(s+x)\ge Q-4-j-2f$. Both estimates are at least $Q-7-j-f/2$, using $2/3<f<2$ and $r=2-f$. Joining the small prefix taking up to the new suffix now yields the contradiction

$$
 Q-7-j-f/2\le\Phi(s+x)<\Delta_t-d<Q-7-j-f/2.
$$

By (D9) the first two conditions of (D10) hold for $j=0$. Since

$$
 Y+\Phi(\ell+Y)=3Q-2+\min(2\xi-r,-f),
$$

the third would hold if $\xi\ge1-f$. It remains to consider $-f<\xi<1-f$.

**The two intermediate heights.** Let $U_t$ be the tracked output at the entrance row, whose size and period are $d_0,W_0$. For any two labels the entrance output gap is below $d_0+q$. This follows from $W_0-d_0<40<q$ for gaps at most $W_0$. A bigger gap requires equal steps, so (D5) or its reflection applies. For $t=\ell,\ell'$ we have $\Phi(t+Y)\ge q$ from $-f<\xi<1-f$. Joining either step of $t$ at the entrance to the tracked suffix of $e$ requires a gap above $q$. Since $U_{-\ell}-U_e>L\ge d_0$ on the increasing exception, a value $U_t<U_e$ would violate the upper bound $d_0+q$ for the pair $-\ell,t$. Thus $D_t=U_t-U_e>q$.

The entrance increase uses two up-steps. If $t$ takes down then $D_t\le N-d_0<H+20$. If $t$ takes up then the trial down-step gives $|D_t-d_0|>q$, so $D_t<d_0-q\le H+42-q<H+20$. The two intermediate heights therefore differ by less than $H+20-q=Q+24$. Here it matters to keep their two distinct separation bounds from $U_s$. These are $Q-12$ and $Q-13$, respectively, and

$$
 Q+24=73.99<74.98=(Q-12)+(Q-13).
$$

Hence $U_s$ lies on the same side of both intermediate heights, as does $U_e$. This gives

$$
 I(U_s,U_\ell)+I(U_\ell,U_e)=I(U_s,U_{\ell'})+I(U_{\ell'},U_e).
$$

All four circular label distances are at least $Q-5$, so the four tracked gaps stay in $(Q-13,N-Q+13)$ throughout the block. This is inside $(\gamma,N-\gamma)$. Apply (D1) on each pair, exchanging steps as well as heights if reflected. The intermediate up-counts cancel, giving

$$
 I(p_s,p_\ell)+I(p_\ell,p_e)=I(p_s,p_{\ell'})+I(p_{\ell'},p_e). \tag{D11}
$$

**Order at the exit.** Put $g=|p_e-p_{\ell'}|$. The label distance is $Q-1$, so tracking and the inward bridge give $g>Q-9$ and $|g-d|>Q-9$. The small label $e$ has terminal error at most two. Its suffix gives a gap above $Q-5$ throughout, whence $g<N-Q+5$ by propagation. Since $d>H+17$, we obtain $g<d-Q+9$.

If $p_{\ell'}\le p_e$ then

$$
 p_{\ell'}-p_s>d+Q-10-(d-Q+8)-(d-Q+9)=3Q-27-d>0.
$$

Thus $p_{\ell'}$ would be strictly between $p_s$ and $p_e$ while $p_\ell$ is above both, contradicting (D11). It follows that $0<p_{\ell'}-p_e<d$ and

$$
 \Delta_{\ell'}>d+Q-10-(d-Q+8)+(Q-9)=3Q-27>d.
$$

**Recovery using the actual deficit.** For the negative label $\ell'$ set $a=Q-3$, $A=A_{\ell'}$ and $K_*=a+A-2$. Then $K_*\le Q$ and

$$
 K_*\le \Phi(\ell'+P_{+,n})=\min(a+A-f,H-a-A-r),
$$

because $f<2$ and $2A+r<4f+r<8$. From $p_{\ell'}>0$ follow the positive reference whenever legal. The gap always exceeds $K_*$ by joining. Once it is at most $N-K_*$, inward steps maintain that bound. If it starts larger, the tracked input lies above the reference. A reversal restores the bound and staying above to the end gives a gap at most $A$. Thus the terminal error is at most two, since the central error is below $r$ and the outer excess lies between $-f$ and $a+A-K_*=2$.

Using this continuation for $\ell'$ at all earlier comparisons with $s$ gives a tracked gap above $(Q-5)-2-2=Q-9$. Propagating the upper bound gives $\Delta_{\ell'}<3Q+9$. Finally

$$
 Y+\Phi(\ell'+Y)=3Q-2+\min(1+2\xi-r,-1-f)\ge3Q-3-f
$$

since $\xi>-f$ and $f+r=2$. This supplies all three conditions in (D10) for $j=1$, a contradiction. Together with the short-side exclusion the exit row satisfies

$$
 -20<d-H\le17+f/2<18.
$$
