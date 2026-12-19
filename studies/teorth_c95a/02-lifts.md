## Lifting marked rows

Restart common tracking on all real labels $2\le|t|\le a=Q-2$ with cap $U=q-2r=Q-8+2f$, where $q=Q-4$, $M=q-8$. Thus the outer excess is at most six since $|t|+A_t-U<6$, and at most two if $|t|\le Q-10$. The gap losses are eight and four respectively. Keep this family fixed.

Mark rows with $k=|d-H|\le T=42$, so $\tau=d-H>-20$. From every tracked input $p_t$ make a separate projection $x_t$, taking up below $p_0=\min(H-v,\max(0,u-H))$ and down otherwise. Write $o_t$ for the tracked output. The threshold is the point nearest zero in the legal overlap, with $|p_0|\le k$. The projections lie in $[p_0-u,p_0+v]$ for $\tau\ge0$, or $[-H+v,H-u]$ otherwise (then $p_0=0$), both of length $W=H+k$.

For opposite signs suppose either controlled suffix gives price at least $\lambda\ge0$ against the other prefix. The input gap $g$ satisfies $\lambda<g<N-\lambda$ by propagation and $|g-d|>\lambda$ by the bridge. The projected gap is in $(\lambda,W-\lambda)$. Unequal steps give $|g-d|$. Equal steps give $g\le H+|p_0|\le(d+W)/2$, hence $g<d-\lambda$ or $g\le d+W-g<W-\lambda$. Negative lower bounds are automatic.

For labels $s,t-Q$ with $s,t\in[2,a]$ put $E=Q+s-t,D=|s-t|$. Central ends give price at least $\min(E-2r,H-E-2)$ and outer ends with excess in $(-f,B]$ at least $\min(H-E-2,E-B-f)$ by substitution. Use $B=6$, or $B=2$ in the inner range $s\le Q-10,t\ge10$. Subtracting the signed half period from the projected difference, we obtain a representative of $x_s-(x_{t-Q}-W/2)$ modulo $W$ of modulus bounded by

* $D+b$, where $b=k/2+8$, improved to $D+b_0$ with $b_0=k/2+4$ in the inner range,
* $D+k/2+2$ for $s-t\ge3$ since $2E-H\ge6$,
* $|s-t-1|+A$, where $A=k/2+3$, in the inner range or for $s-t\ge3$.

The last bound uses price at least $Q-3-|s-t-1|$, from the minimum of $E-4,H-E-2$ in the inner case and $H-E-2$ in the wide case.

### Moving anchors

Let $F(s),G(t)$ lift $x_s,x_{t-Q}-W/2$ respectively. Use coordinates $s,t+1$. The fixed diameter 23 would cost $46+4A$, possibly above $W$. Instead put both types of anchor at each coordinate from $24.90$ through $26.10$ in steps of $1/100$. Each comparison with an opposite anchor admits the shifted bound, since outside the inner range $s-t\ge3$.

Lift the two types at the first anchor at distance at most $A$, then assign each type at the next anchor by comparison with the opposite type at the previous anchor. Choices are unique after the first lift since the radii are below $W/2$. The new pair is within $A$ by summing around the four-cycle with both old and both new points. Its signed sum is a multiple of $W$ of modulus at most $0.02+4A<W$. In general four comparisons with horizontal lengths summing to at most $45.94$ are consistent since $45.94+4A\le W-0.04$.

Lift each other point by an opposite anchor at distance at most $22.96$. All eligible anchors agree. For consecutive eligible anchors compare through their two opposite-type copies and the same-type copy at the earlier anchor. The horizontal sum is at most $2(22.96)+0.01$. Eligibility is an interval. This also applies to an anchor point starting with its own coordinate.

Thus the shifted comparison holds on the real line whenever applicable and $|s-t-1|\le22.90$. Choose an anchor $c$ making the diameter of $\{s,t+1,c\}$ at most $22.96$, possible as follows. For the smaller coordinate $x$ and larger coordinate $y$, choose the endpoint anchor if $x$ lies outside the anchor interval, and otherwise round $x$ to the nearest anchor. In the three cases $x<24.90$, $24.90\le x\le26.10$ and $x>26.10$, the diameter is bounded respectively by $\max(y-x,24.90-2)$, $y-x+0.005$, and $48.99-26.10$. All three bounds are at most $22.905<22.96$. Use both copies at $c$. The horizontal sum is twice the diameter.

This gives real cross bounds for $D\le21.9$, including $b_0$ in the inner range, and the wide estimate for $3\le s-t\le23.9$, once we treat the remaining cases outside the domain of the shifted comparison. If $s>Q-10$ and $s-t<3$, compare along $F(s),G(28),F(32),G(t)$. The first two links are wide and the third inner. Distances in the original parameters including the closing link sum to $2\max(s,t)-56\le40$. If $t<10$ and $s-t<3$, use $F(s),G(18),F(22),G(t)$, with inner, wide and wide links, summing with the closing link to $44-2\min(s,t)\le40$. In both cases $40+2k+16<W$.

### Distances on one lift

For $D\le21.9$ compare through an opposite point at one parameter for the bound $D+2b$, replacing $b$ by $b_0$ if both parameters are in $[10,Q-10]$. For $21.9<D\le45.9$ choose a common opposite anchor within $22.96$ of both coordinates. The two distances sum to at most $D+2.4$ (if the whole interval is to one side, its nearer end is within $1.1$ of the anchor interval). Thus $D+2b$ still suffices. When $k\le41.9$ use radius 23 throughout the anchor assignment, since $46.01+4A<W$. The lifts agree by uniqueness. This covers all $D$, using the central anchor at 25 for $F$ or 26 for $G$ at the largest distances.

For $k>41.9,D>45.9$, necessarily $d=W$. For $F$ go from the left point through the $G$ copy at $24.90$, the $F$ copy at $25.50$ and the $G$ copy at $26.10$ to the right point. Exchange types for $G$. All links are covered with horizontal distances summing to $D$. Thus the modulus of the increment is bounded by

$$
 D+4A\le q+2k+12\le W+0.01. \tag{1}
$$
