## Orienting the projections

We adapt the two lifts and the four endpoint comparisons of [Xu](https://github.com/kryptonite309/ring-loading-249-200/blob/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper/span.tex). The estimates below use $Q=49.99$, $T=42$, $a=Q-2$, $q=Q-4$, $M=Q-12$ and $U=q-2r$. In particular $M=37.99$. All decimals denote rationals.

Write $p_t,x_t,o_t$ for the input, projected output and tracked output at a mark. A projection recovers if some continuation from it ends under control. Following the reference when possible suffices from a controlled output. It also works for a positive label below its reference. Indeed, an order reversal from a gap above $N-\kappa_t$ leaves gap below $\kappa_t$, and staying below until the end leaves gap at most $A_t$. This argument applies also with the stronger cap $Q-2$, provided the positive label is below its reference or starts with gap at most $N-\kappa'_t$ for that cap. Reflect both heights and labels for a negative label, keeping the choices at ties.

For the original cap, loss of control at projection requires motion away from the reference. A positive label failing to recover must therefore project up to $x_t>H-\kappa_t\ge Q+4$ and be forced down in tracking. A negative failure must project down to $x_t<-Q-4$ and be forced up. Both failures together would reverse the order of the two rules, since the projected up input is lower and the tracking up indicator is nonincreasing.

### One long increment

Put

$$
 A_F=F(a)-F(2),\qquad A_G=G(a)-G(2),\qquad
 p=F(2)-G(2),\qquad p'=G(a)-F(a).
$$

Then $A_G-A_F=p+p'$ and $|p|,|p'|\le b=k/2+8$. For a pair of the same sign, ordered by increasing modulus, the increment from small to large is $A_F$ or $-A_G$. The input distance belongs to $(M,N-M)$, so if the projections differ in step the output distance is strictly below $W-M$. When the larger label recovers, joining to its suffix forces output distance above $M$.

We claim $\max(|A_F|,|A_G|)>M$. Write $(f_0,f_1,g_0,g_1)=(x_2,x_a,x_{-a},x_{-2})$. If both increments had modulus at most $M$, recovery of a large label would force ordinary distance at least $W-M$ in its pair by congruence. If both recover and both changes have the same sign, the two starting projections are within $M$ of the same end of the projection interval. Yet $|f_0-g_0|>Q-8>M$. For opposite changes the sum of their lengths is at most $|f_0-g_0|+|f_1-g_1|<2(W-Q+8)$, also impossible.

By reflection we may now suppose $-a$ fails. Then $g_0<-Q-4$ and $a$ recovers. Any suffix at label $2$ has error at most two by the endpoint alternatives and strip bounds, so $|f_0-g_0|>q$, forcing $f_0>g_0$. A rise by $W-M$ from $f_0$ is impossible and $f_0-g_0<W-Q+8$, so $f_1\le f_0-W+M<g_0$. The two positive steps in projection agree by the input bound. Since $-a$ projects down, the input of $a$ is below the input of $-a$ (for an up projection subtract $v$ instead of adding $u$). The latter input is forced up in tracking, so $a$ can take its inward up-step under control. Joining the other prefix with its opposite inward step requires $|f_0-f_1-d|>M$. But

$$
 d-M\le W-M\le f_0-f_1\le H+|p_0|\le d+20,
$$

using $\tau>-20$ and $p_0=0$ for $\tau<0$. This proves the claim.

### The two antipodal comparisons

Take $(s,t,\pi)=(2,-a,p)$ or $(-2,a,p')$. Put $D=|p_s-p_t|$ and $D_x=x_s-x_t$. A suffix at $s$ has error at most two, so $|D_x|>q$ and the same lower bound holds after switching the step of $t$, even with a landing outside the strip at the join. Tracking and the inward bridge give

$$
 q<D<N-q,\qquad |D-d|>Q-8.
$$

By the lift bound and $q<|D_x|<W-Q+8$ we have $\pi=D_x-\operatorname{sgn}(D_x)W/2$. Thus if $|\pi|>b_0=k/2+4$ then $|D_x|>W-q$ with the sign of $\pi$. The projected steps agree, since otherwise $|D_x|=|D-d|<W-q$. Equal steps give $D=|D_x|\le(d+W)/2$. For $\tau\le-3$ we have $6\le W-d<40$, and $D-d\le(W-d)/2<20<Q-8$, so $D<d-Q+8\le W-Q+2$, impossible. Consequently $\tau>-3$. If $D_x>W-q$, two down-steps would permit switching $t$ up, reducing the gap below $q$ since $W-d<6$. Hence both go up. For $D_x<-(W-q)$ both go down by reflection.

### Short rows

For $-20<\tau\le-10$ we prove that both full increments have modulus at least $M$. Suppose first that the two projections of an antipodal pair above agree in step. Then $D=|D_x|<W-Q+8<d$, and $d-D<Q-6$. At least one inward step can be taken under control. A central end gives price at least $Q-4$ and outer excess in $(-f,6]$ gives price at least $Q-6-f$, so the inward bridge implies

$$
 Q-4<D<Q-4+f .
$$

Let $y$ be the end of a legal suffix from $x_s$. A central end would give $\Phi(t+y)\ge\min(Q-2r,Q-2)>Q-4+f$, contrary to the join of gap $D$. Reflect to take $s=2$. Then $y=H-2+\xi$, with $-f<\xi\le2$. Starting at $x_t$, follow this suffix whenever legal. The gap exceeds $\Phi(t+y)$ by joining and stays below $N-\Phi(t+y)$ by inward moves, starting from $D$. The new endpoint $x$ satisfies

$$
 x>y-N+\Phi(t+y)=-Q-2+\min(2\xi-r,-f)>-Q-6.
$$

It is either within $r$ of $Q-2$ or below $-Q-2+f$. In both cases $\Phi(s+x)\ge Q-6$. Changing the step at $s$ to join the suffix at $x_t$, or at $t$ to join the suffix at $x_s$, therefore gives two gaps above $Q-6$. One is $d-D$, a contradiction.

For the unequal steps, a higher output obtained by going up would yield distance $d-D<q$. Hence the higher output goes down and the lower goes up. The higher output exceeds $-H+q=-Q-4$ and the lower is below $H-q=Q+4$. All four projections recover. The higher input exceeds $-H+d+q$ and the lower is below $H-d-q$. Thus equal steps within a same-sign pair leave gap below $N-d-q=W-q$. Different steps give gap below $W-M$ as before, and recovery gives gap above $M$. This proves the assertion by congruence.

### Long rows with a large discrepancy

Let $\tau\ge0$ and $|p+p'|>37$. Then $W=d$ and $k>21$. If one discrepancy has modulus above $b_0$, both full increments have modulus at least $21$. Indeed reflect to make that discrepancy positive. Both projections on its antipodal pair go up and $x_s-x_t>W-q$, so $x_s>k-q>-30$ and $x_t<q-k<30$.

On either same-sign pair $(\alpha,\lambda)$ in order of increasing modulus we have $x_\lambda-x_\alpha<q$ by the projection interval of length $W$, since $\alpha=s$ or $\lambda=t$. An ordinary gap at most $21$ would require different steps. If $\alpha=s$ then $\lambda$ projects down above $-51$, and if $\lambda=t$ it projects up below $30$. Either way it recovers, contradicting the small gap. The only remaining possibility for a lift of modulus below $21$ is $x_\alpha-x_\lambda>W-21$. Both steps agree, hence both go up. Now $x_\lambda<21$ so it recovers, and switching $\alpha$ down leaves gap below $21$ to that suffix. This too is impossible.

### Long rows with both discrepancies bounded by $b_0$

Keep $\tau\ge0$ and $|p+p'|>37$, now with $|p|,|p'|\le b_0$. Then $k>29$ and $|p+p'|\le50$. Take a same-sign pair $(s,t)$ in order of increasing modulus, write $c=-t$, $h_0=-s$, and put

$$
 (X,Y,U_1,Z)=(x_s,x_t,x_{h_0},x_c).
$$

Denote its increment and that of the other pair in this order by $\nu,\omega$. Thus $\{\nu,\omega\}=\{A_F,-A_G\}$, $|\nu+\omega|\le50$ and $\nu,\omega$ represent $Y-X,Z-U_1$ modulo $W$. Also

$$
 q<|X-Z|\le W-q,\qquad q<|U_1-Y|\le W-q .
$$

Suppose $|\nu|<\delta=12.1$. We first find a step from the input at $t$ landing at $Y_0=X+\nu$. Up to reflection of heights, with the corresponding change of step names and signs of increments, $s$ projects down, $X>Q-8.1$, and there are two cases.

1. If $|Y-X|<\delta$, then $Y_0=Y$. The steps differ by the input separation and $t$ fails by the output distance. Orient so that $Y>Q+4$ and $t$ goes up.
2. Otherwise $|Y-X|>W-\delta$ and the steps agree. Orient so that $X-Y>W-\delta$. Two up-steps would give $Y<\delta-k<0$, permitting recovery and a join of gap below $\delta$ by switching $s$ down. Thus both go down, and $p_s-p_t>H+k-\delta$, $p_t\ge p_0\ge-k$. Hence $p_s>H-\delta$ and $p_0<\delta-k<0$. Since $p_0=H-v=u-k$, this gives $u<\delta$, $X>H-2\delta$ and $Y_0=Y+W$.

**Retaining the descent.** If $|\nu|\le4.1$, the displacement from $Y_0$ to $X$ cannot be inward, including zero. Apply the displaced output and signed cost estimates proved separately below, with starting label $t$, target $s$, $e=|\nu|$, $B=42+r$ and cost $P=48$. These estimates use no orientation. We have $e+4\le B$, $\tau+r\le B$, $|t|=Q-2$, $\kappa_t\ge |t|-6\ge |t|+A_t-B+e$, and

$$
 Q-P+B+f=q=|t-s|,\qquad Q-P+e+4\le H-q.
$$

The input condition follows from control. An inward displacement would therefore give price at least $Q-P=1.99$ against the prefix ending at $X$, impossible at zero gap.

An up-step to $Y_0$ must land strictly below $X$ and a down-step strictly above. The alternative landing is more than $W$ from $X$, so $Y_0=Y$. In original coordinates a failed positive $t$ goes up with $\nu<0$, a failed negative $t$ down with $\nu>0$. Order the pair now by label, $(i,j)=(2,a)$ or $(-a,-2)$, and let $v_0$ be the increment in this order. Then

$$
 -4.1\le v_0<0,\qquad x_j-x_i=v_0,\qquad
 p_j-p_i=o_j-o_i=v_0-W .
$$

Indeed unequal tracking steps would be inward and yield the forbidden tracked gap $|v_0|$.

**Two opposite suffixes.** For the remaining case $4.1<|\nu|<\delta$, the bridge from $t$ to $X$ excludes every central suffix from $X$, since its price would be at least $q-4$. Conversely all legal suffixes from $U_1$ are central. If one ended outer at $z$, then $\Phi(t+z)\ge Q-4$. Follow it from $X$ whenever legal. At each vertex of this walk a join of gap $g$ there, together with the first bridge, gives $g+|\nu|>Q-4$, hence $g>8$. Inward moves keep the gap below $N-8$, as it starts at most $W<N-8$. Two outer ends for labels $2,-2$ have gap above $N-8$, a contradiction.

For any such two suffixes ending at $y,z$ from $X,U_1$, write $\mu=\Phi(c+y)$ and $\mu'=\Phi(t+z)$. To calculate these prices reflect labels and heights if necessary so $s=2$. Then $y=H-2+\xi$, $-f<\xi\le2$, $z=2+\chi$, $|\chi|<r$, and

$$
 \begin{aligned}
 \mu&=Q+\min(\xi-r,-f-\xi)\ge Q-4+r,\\
 \Phi(c+z)&=Q-4-\chi-r,\\
 \mu'&=Q+\min(\chi-r,-f-\chi)\ge Q-\max(2r,2).
 \end{aligned}
$$

Thus $q\le\mu,\mu'\le Q$. Keeping the same $\chi$ in both prices and joining at $Z,U_1$ yields

$$
 \mu+|Z-U_1|+\mu'>3Q-8-\max(r,f+2\chi)\ge3Q-12+f.
$$

Return to the orientation $X>Q-8.1$ with $s$ going down. We claim

$$
 \mu\le\min(|X-Z|,W-|X-Z|),\qquad
 \mu'\le\min(|Y-U_1|,W-|Y-U_1|).
$$

The ordinary distances follow from joining. If $|X-Z|>W-\mu$, then $X>Z$ by the strip bounds and $k>29$. If $c$ went up we would have $X-Z\le N-W<W-Q$ since $2k>Q$. Thus $c$ went down and its other step lands at $Z+W$, giving a gap below $\mu$. For the second claim use both steps at $t$. In case 1, $Y>Q+4$ gives $U_1<Y-q$ and the other landing is $Y-W$. In case 2, $U_1>Y+q$ since otherwise $X-U_1>W$, and the other landing is $Y+W$. The second gap is precisely $W-|Y-U_1|$.

**The signs of the increments.** If $Z>X$ then necessarily case 1 holds, since case 2 would give $Z-Y>W$. We have $X<Q+4$, $\nu>0$ and $Z-U_1>2q-\nu>50+\delta$. But $|\omega|<50+\delta$, so congruence forces $\omega<0$. Otherwise $Z<X$ and the two minimum inequalities give

$$
 \mu+(Z-U_1)+\mu'\le W-\nu,\qquad
 \mu+(U_1-Z)+\mu'\le W+\nu .
$$

Indeed first bound the two left sides without $\mu'$ by $X-U_1$ and $W-X+U_1$. Substitute $X=Y-\nu$ in case 1 or $X=Y+W-\nu$ in case 2 and use the corresponding order of $Y,U_1$. Thus $|Z-U_1|<50+\delta$ since $W-2q=k+8\le50$. As $2(50+\delta)<W$, we have $\omega=Z-U_1$. Comparing with the strict three-price bound, a positive $\omega$ forces $\nu<W-3Q+12-f\le4.01$, and a negative $\omega$ forces $\nu>-4.01$. Consequently whenever $|\omega|>M$ the two increments have opposite signs.

### Full increments near one period

We will also use the retained descent for a full increment $A$ close to $W$ or $-W$. Suppose $k>41.9$, so $\tau>0$, and write $v_0=A\mp W$ according to the nearer period. If $|v_0|\le0.5$, then necessarily

$$
 v_0<0,\qquad x_j-x_i=v_0,\qquad p_j-p_i=o_j-o_i=v_0-W
$$

in increasing label order. Indeed the two cases producing $Y_0$ and the proof of the retained descent use only $k>29$, $W=d$, input separation, recovery and the small signed representative of the same-sign pair. In order of increasing modulus that representative is $v_0$ for the positive labels and $-v_0$ for the negative ones. Use it in place of $\nu$ there. The bounds involving the other pair and $|p+p'|$ enter neither argument.

### Orientation and the block

Set $\sigma=1$ if $A_F+A_G>0$, and $-1$ otherwise. Write $\beta=(W-d)/2$ and $E=\min(|A_F|,|A_G|)$. Choose

$$
 m=\begin{cases}
 M & \beta\ge10,\\
 2\beta-0.1 &9<\beta<10,\\
 2\beta+0.5 &0<\beta\le9,\\
 \min(0.5,E)&\beta=0,\ E>0,\\
 0.5 &\beta=E=0.
 \end{cases}
$$

For $k\le41.9$ each $A\in\{A_F,A_G\}$ satisfies $m\le\sigma A\le q+2b=W-M$, except possibly for one pair with the retained descent at a small increment, in which case $\sigma=1$ and $\beta=0$. For $k>41.9$ the corresponding ordinary condition is $0<\sigma A<W$. In addition to the small increment exception we then allow $\sigma=-1$ and $A=-W+v_0$ with $-0.01\le v_0<0$ and the tracked and input differences both $v_0-W$.

For the upper end of the ordinary condition use the same-lift estimate when $k\le41.9$. When $k>41.9$ the full increment estimate $|A|\le W+0.01$ and the preceding paragraph exclude $A\ge W$ and give precisely the stated form when $A\le-W$. The sign in the latter case must be negative since $|A_F-A_G|\le58<W$. For the lower end, recall that the larger modulus exceeds $M$. For $\beta\ge10$ both moduli are at least $M$ and $|p+p'|\le58<2M$. For $3\le\beta<10$ use $m+|p+p'|\le m+\beta+8\le37.9<M$. For $0<\beta<3$ the corresponding bound is $3\beta+16.5<M$.

When $\beta=0$ and $|p+p'|\le37$ this follows from $37+0.5<M$. Otherwise a discrepancy above $b_0$ in modulus gives two increments of modulus at least $21$ and difference at most $58<M+21$. If neither exceeds $b_0$, the difference is at most $50<M+12.1$. Only a modulus below $12.1$ needs attention, and the preceding sign argument gives agreement of the two full increments unless we have the retained descent. That descent is negative and the other increment determines the orientation. If the other increment is negative both satisfy the ordinary bound by the choice of $m$.

Set $V(s)=F(s)$, $V(s-Q)=G(s)-\sigma W/2$ for $2\le s\le a$, and extend by $V(t+H)=V(t)+\sigma W$. Include the initial vertex as a positive mark with lift $w+t$ and the final vertex as a negative mark with lift $-t$. Choose consecutive marks of positive then negative orientation. The unmarked rows strictly between them constitute the block. Its entrance is just after the positive row and its exit just before the negative row, using the vertex itself at an exterior mark.

### A sharper bound across the junctions

At the two junctions the increment of $\sigma V$ is $W/2$ minus one of

$$
 \sigma(F(a)-G(2))=\sigma(A_F+p),\qquad
 \sigma(G(a)-F(2))=\sigma(A_F+p').
$$

We prove that both increments are at most $k+19.8$. The gain uses the joint deficit inequality. A discrepancy near its extremum requires almost the entire allowance of the reference at one end. This gives a better comparison on the opposite half.

For an antipodal pair $(s,t,\pi)$ as above, suppose $|\pi|>b-0.2$. Both projections take the same step, $W-d<6$, and $D>W-Q+7.8$. Since $D\le(d+W)/2$ and $|D-d|>Q-8$, we have

$$
 Q-8<d-D<Q-7.8 .
$$

The controlled inward step in the bridge must belong to $t$, since a suffix for the small label $s$ would give price at least $q$. That suffix from $t$ must end outer with signed excess $\xi$ satisfying $\xi+f>7.8$. Indeed a central end gives price at least $q$, and an outer end gives $Q+\min(\xi-r,-f-\xi)$ with $\xi>-f$. Control gives $\xi\le\max(f,6+A_t-2f)$. Hence $f>1.8$, $A_t>1.8+f$ and $A_{-t}<0.2$ by the joint bound. A controlled suffix from $-t$ now has error at most $2.6$, since $6+A_{-t}-2f<2.6$. Its same-sign comparison with the small label has input gap in

$$
 (q-4.6,N-q+4.6)
$$

and projected gap above $q-4.6$ if $-t$ recovers. The other antipodal discrepancy has modulus at most $k/2+4.6$ by the opposite-sign projection estimate, using loss $4.6$ for either suffix.

There is also a restriction on the direction. A negative $t$ cannot project down in this situation. Otherwise $x_t-x_s>W-q$, so $x_t>-q$ and $t$ recovers with cap $Q-2$, since $H+q<N-(Q-2)$ bounds the possible excess of its reference above it. Switching the step at $s$ into this suffix gives $d-D>Q-6$, impossible. By reflection a positive $t$ cannot project up.

Take $|A_F|\ge|A_G|$. This suffices, as reflecting labels and heights via $t\mapsto-t$ exchanges $A_F,A_G$ and sends $(p,p')$ to $(-p',-p)$, preserving the two displayed junction expressions since $A_G-p'=A_F+p$ and $A_G-p=A_F+p'$. The reflected lifts are obtained by exchanging the halves, negating the values and reversing the parameter, so the estimates are preserved even at ties.

Suppose one junction exceeds $k+19.8$. Then $M<\sigma A_F<M+0.2$ and the corresponding discrepancy $\pi$ has sign $-\sigma$ and modulus above $b-0.2$. This follows from $W/2-k-19.8=M-b+0.2$.

* If $\pi=p$, the pair $2,-a$ must project up by the direction restriction. Then $x_2-x_{-a}>W-q$ and $\sigma=-1$. Congruence forces $x_a-x_2=A_F$, since the alternate positive representative $W+A_F$ would give $x_a-x_{-a}>W$. But $a$ has the improved error, and $|A_F|<M+0.2<q-4.6$. Thus $a$ fails to recover, so projects up as well. Equal steps leave the input gap unchanged, contradicting its lower bound.
* If $\pi=p'$, the pair $-2,a$ must project down, so $\sigma=1$. This time $-a$ has the improved error, $|p|\le k/2+4.6$, and
  $$
  -4.1\le A_G=A_F+p+p'<M+0.2+4.6-7.8<35 .
  $$
  If the projected steps at $-2,-a$ differ, the ordinary gap is below $W-q+4.6$ by the improved input interval. Congruence then forces the gap below $35$, so $-a$ fails and projects down, contrary to different steps. For two down-steps the gap exceeds $q-4.6$. The negative wrap would require $x_{-2}-x_{-a}\ge W-4.1$, impossible since $x_a-x_{-2}>W-q$ and the projection interval has length $W$. Hence $x_{-a}-x_{-2}=W-A_G>W-35$ by congruence and the projection interval. In particular $0\le A_G<35$ and $x_{-a}>-35$. Thus $-a$ recovers with cap $Q-2$. Switching $-2$ up gives gap $|W-d-A_G|<35$, whereas this suffix requires gap above $q-6$.

This proves the sharper upper bound for either orientation.
