## The grid and the entrance

Put $a=Q-2$ again and use a second grid. On $[2,a]$ take 23 steps of length two except that the twelfth has length $1.99$. Use the translated grid on $[-a,-2]$ and start at $t_0=-a$, with the positive half starting at $t_{24}=2$. Write $t_i$ periodically, and $g_i=t_i+H\lfloor i/48\rfloor$. Then $g_{i+24}=g_i+Q$. Call the two steps of length four junctions, with the one from $a$ to $-a$ called the cut.

For the argument on levels **omit the interiors of the two outermost ordinary edges on each half**, i.e. keep only parameters in

$$
 \{2,a\}\cup[4,a-2].
$$

The tracking itself still includes every label. The restriction buys room for the comparisons at distance close to half the length of a parameter interval. Later, every divided test will be internal to the retained interval.

### Bounds on increments

At a row mark the increment of $\sigma V$ across either junction lies in $[-k-8,k+19.8]$. For the upper end see [the orientation proof](03-orientation.md). For the lower end the two cross differences there have modulus at most $q+1+3A$ where $A=k/2+3$. Indeed compare the two extreme points through both types of central anchor. For $F(a),G(2)$ one can use the common coordinate 25.5. For $F(2),G(a)$ go through the $G$ copy at 24.90 and the $F$ copy at 26.10. Horizontal distances sum to at most $q+1$. Subtracting the bound from $W/2$ suffices.

On an ordinary grid edge or retained subinterval the modulus is at most $k+14$. For $F(s),F(t)$ with $s\le t$, if $s\ge5$ use $G(s-3)$ for cost at most $k+12$ by the wide estimates. If $s<5$ use $G(\max(4,t))$. Both comparisons have constant six in place of eight since the two moduli are at most $Q-4$, so their outer errors are at most four. The modular estimate is real since its sum with the real estimate with constant eight is below $W$. The two parameter distances sum to at most two, including on $[2,4]$ where only the endpoints are used. The same estimates hold after reflection, with $G(t)$ corresponding to $F(Q-t)$.

For a full ordinary grid edge on $F$ with $s\ge6$ we will also use the bound $k+10$. Compare through $G(s-2)$. The first comparison has $E=Q+2$, with both label moduli at most $Q-4$, so the price is at least $Q-4$. The second has $Q+2\le E\le Q+4$ and both moduli at most $Q-2$. Since the edge has length at least $1.99$, the wide estimate gives price at least $Q-6$. Both bounds lift as above. This estimate too has its reflected version.

### Order of the lift

At an initial entrance take $x(t)=w+t,V(u)=w+u,W=H,k=0$. At a row entrance use $x(t)=x_t$ and the positive lift. For either entrance, along a forward arc of length in $[Q-2,H]$ between retained points the lift rises strictly. The initial case is immediate. On the same half the arc crosses a period. Every increment from a smaller retained parameter to a larger one on the same half is strictly below $W$. Indeed $D+2b$ suffices unless $D>45.9$ and $k>41.9$. For retained points this last possibility requires both extreme endpoints, so the full-period argument in [the orientation proof](03-orientation.md) applies.

On different halves we need $F(s)-G(t)$ and $G(s)-F(t)$ below $W/2$ for $t-s\ge-2$. For $t-s\le21.9$ use the real cross estimate. Otherwise put $a_1=s-2,a_2=a-t$. Subtract the larger full increment (above $M$). For example if it is on $G$ write

$$
 F(s)-G(t)=(F(s)-G(2))-A_G+(G(a)-G(t)).
$$

In either comparison this leaves one cross and one same-lift difference at respective distances $e,l$ with $\{e,l\}=\{a_1,a_2\}$. Thus $e+l<24.09$. Each is zero or at least two.

* For $F(s)-G(t)$, if $3\le e\le23.9$ use the wide estimate and $l+2b$, giving at most $24.09+2+16+3k/2-M<W/2$. For $e<3$ compare the same lift through $G(10)$ for $F$ or $F(Q-10)$ for $G$, at cost $k+8+8+|l-8|$ by the inner estimates. Adding $e+b-M$ gives less than $W/2$.
* For $G(s)-F(t)$ the wide bound suffices directly through $t-s=23.9$. Beyond that $e+l<22.09$. If $e\le21.9$, the same-lift term costs at most $l+k+10$. For $G(2),G(2+l)$ compare through $F(5+l)$ for $l\le20.9$, both links wide. Otherwise use $F(22)$, one link wide and the other inner. Reflect for the other half. Adding $e+b-M$ again gives less than $W/2$.
* In the remaining cases $l<0.19$, hence $l=0$. The cross distance $e$ is in $(23.9,24.09)$ in the first case or $(21.9,22.09)$ in the second. Use both anchor types. Take coordinate $24.90$ if the extreme is 2 or 3, and $26.10$ if the extreme is $a$ or $a+1$. The two outer distances sum to at most $25$. Thus $25+3A-M<W/2$ suffices.

For 23 grid edges the length is at least $Q-2$ unless the entire arc is one half without a junction. There the orientation proof gives strict rise or an increment equal to the actual projection difference in $[-4.1,0)$. Exact antipodes have projected gap strictly between $Q-8$ and $W-Q+8$ by opposite-sign comparison. At a negative row exit the lift drops over 24 edges by between $Q-8$ and $Q+k+8$ since the paired discrepancies have modulus at most $b$.

### Levels

Write $n(u)=(V(u)-x(t))/W$ at $u=t+pH$ for integer $p$, and $n_i=n(g_i)$. These are integers with drift one per period. Strict rise implies nondecreasing level because the projections have diameter at most $W$. In the exceptional 23-edge case levels agree. Thus $n_i\le n_j$ for $j-i\ge23$ by partition into lengths 23 through 45. Also $|\Delta n_i|\le1$ by the step bound below 62. A jump is a nonzero step in level.

Take $a_0+1$ the first index above level $n_0$, which exists by drift. Then $n_{a_0}=n_0$, and levels from $a_0$ through $a_0+48$ lie between $n_0$ and $n_0+1$. For the upper bound subtract a period and use minimality, for the lower compare with $a_0+1-48$. All levels from $a_0+24$ through $a_0+48$ equal $n_0+1$ by comparison with $a_0+1$. This is the window used for a terminal exit.

On any jump put $j=i+24,a_i=n_i-n_{i+1}$. If $|x(t_{i+1})-x(t_j)|>4.1$, then

$$
 [x(t_{i+1})>x(t_j)]-[x(t_i)>x(t_j)]=a_i.
$$

Indeed on an upward jump indices $i+1,j,i+48$ have equal levels by comparison of lengths 23 and 24, hence strictly increasing projections by the extra gap. On a downward jump use $i,j,i+49$ at equal levels instead.

For a row exit we need a half-circle at one level including retained interiors. Associate to each grid index the closed edge starting there if its interior is retained, and just its left endpoint otherwise. Take the least index $r_0$ whose set contains a point above level $n_0$. The levels are bounded on a period by the increment estimates and hence drift ensures existence. All sets before index $r_0+48$ have levels at most $n_0+1$. If $n_{r_0}>n_0$, take $u=g_{r_0}$ and start the half-circle at $r_0+23$. Otherwise take a higher witness $u$ in that set and start at $r_0+24$. In this second case the final grid point also satisfies the upper bound by drift. All required points are $Q-2$ to $H$ ahead of $u$, except possibly the first grid point in the first case, which uses the 23-edge comparison. Indeed if that first edge has retained interior its length is at most two and it ends at distance $Q$. Thus all required levels equal $n_0+1$.

### Comparing across the block

Run fresh forward greedy paths from the entrance projections through the block with common ties, ending at $z(t)$ with large-row counts $K(t)$. Each path has a prefix from $w+t$. Against a backward greedy test from $g$ at entrance to $y$ at exit with both gaps above $\gamma$, (D1) gives

$$
 \Delta[z>y]=\Delta K+\Delta[x>g].
$$

On ordinary same-level edges or retained subintervals the last term vanishes since $|\Delta x|\le42+14<2\gamma$. On junctions it vanishes for test gaps above $Q-19$ since $42+19.8<2(Q-19)$.
