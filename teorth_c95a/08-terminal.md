## The terminal exit

We finish the winding argument of Xu using the terminal heights directly. Write $x_i=x(t_i)$, $z_i=z(t_i)$ and $K_i=K(t_i)$ for the forward path across the block. Use terminal tests at $Q-t_i$ and $-Q-t_i$, with

$$
 C_i=[z_i>Q-t_i]+[z_i>-Q-t_i],\qquad
 J_i=C_i+\lfloor i/48\rfloor,\qquad
 \beta_i=\Delta J_i-2\Delta K_i.
$$

Here $\Delta$ takes the next value minus the current one. The two thresholds belong to $I$ and backward paths from them have gaps above $\Phi(\pm Q)\ge Q-2$ against the corresponding forward path throughout the block. The endpoint alternative gives $C_i=1$ for a central end, $2$ for a positive outer end and $0$ for a negative outer end. The integer correction jumps by one only on the cut from $Q-2$ to $-Q+2$.

### Forward comparisons

For opposite labels $a,-b$, $a,b>0$, put $e=|a+b-Q|\le4$. The two forward paths have gap greater than $Q-4-3e$ throughout the block. If either end is central, its suffix gives a join price at least $Q-e-4$. Otherwise write

$$
 z(a)=H-a+\xi_a,\qquad z(-b)=-H+b-\xi_b,\qquad
 -f<\xi_a\le a,\quad -f<\xi_b\le b .
$$

Using both suffixes gives gap greater than $\lambda=Q-e-2-\eta$, where $\eta=\min(|\xi_a|,|\xi_b|)$. Indeed the two arguments in absolute value differ from $Q$ by at most $e+|\xi_a|$ and $e+|\xi_b|$ respectively. We have $\lambda>0$ since $\eta\le\max(2,\min(a,b))\le(Q+4)/2$. The entrance interval has width at most $H+T<N-Q$. Thus the upper bound $N-\lambda$ propagates by inward moves. At the terminal vertex this means

$$
 \xi_a+\xi_b<a+b-\lambda\le2+2e+\eta.
$$

When both excesses are nonnegative their maximum is less than $2+2e$, and otherwise $\eta<2$. In either case $\eta<2+2e$, proving the gap claim. Also each excess is less than $14$ since a negative excess is greater than $-2$.

The lower bound exceeds $\gamma$ even at $e=4$. As before the upper bound $N-\gamma$ propagates from the entrance. We can therefore use the order identity for these two forward paths.

In particular no $24$ consecutive nonjump edges avoiding the cut can all have $\beta_i=0$. Indeed their endpoints $i,j=i+24$ are antipodes with $t_i<0<t_j$ and $t_j-t_i=Q$. The common entrance level and strict rise at the antipode give $x_j>x_i$. Writing $\chi=[z_j>z_i]$, the order identity gives $K_j-K_i=\chi-1$. But $C_j\ge1\ge C_i$, so

$$
 0\le C_j-C_i=J_j-J_i=2(\chi-1)\le0.
$$

Thus $\chi=1$ and both ends are central. This contradicts $z_j-z_i<-Q+2r<0$.

### The contribution of a jump

On any run of at most $15$ edges avoiding the cut there is a common $c\in\{1,2\}$ such that $\beta_i=c a_i$ for all its edges, where $a_i=n_i-n_{i+1}$. To see this, take the midpoint $p$ of the extreme labels on the run. At most one step has length four and all others have length at most two, so the spread is at most $32$. Use two backward paths ending at $y^\pm=\pm Q-p\in I$. For every label $t$ of the run, $|t-p|\le16$. The join inequality gives gaps greater than $Q-16-2>31$ throughout the block. Translating the thresholds by at most $16$ at the exit changes neither indicator there. With $g^\pm$ the backward starting heights, the order identity and the constant correction give

$$
 \beta_i=b_i^++b_i^-,\qquad b_i^\pm=\Delta[x_i>g^\pm]\in\{0,a_i\}.
$$

Indeed on nonjumps $|\Delta x_i|<62$, too small to straddle a test, and on jumps $\Delta x_i$ has the sign of $a_i$. The higher endpoint of every jump lies within $62$ of the upper end of the same entrance interval, because $|\Delta x_i|>W_{\rm in}-62$, where $W_{\rm in}$ is its width. The lower endpoints are likewise within $62$ of the lower end. Thus each test puts all the higher endpoints on one side of its starting height and all the lower endpoints on one side, since each gap exceeds $31$. Hence each $b_i^\pm/a_i$ is constant over the jumps. We need only exclude $\beta_i=0$ at a jump.

Suppose this happens. Then $\Delta C_i=2\Delta K_i$ is even. On an open half both endpoints are on the same branch and $\Delta C_i=0$. On the edge from $-2$ to $2$ either both are central or both are outer, giving changes zero and two respectively.

Compare the two endpoints with the single forward path for the antipode $t_{i+24}$ of the first label. We verify below that both gaps exceed $\gamma$ throughout. This gives the extra entrance gap $>41/10$ required for the jump comparison. The change of the order indicator against the partner at the entrance is therefore $a_i$. The upper bounds $N-\gamma$ propagate from the entrance width. Subtracting the two order identities now gives

$$
 \Delta K_i+a_i=[z_{i+1}>z_{i+24}]-[z_i>z_{i+24}].
$$

On an open half the two comparisons follow from the opposite-label estimate with $e\le2$. Two central ends are less than eight apart. Two outer ends of the same sign lie in an interval of length at most $Q+2<2\gamma$ by the strip and outer bounds. Neither pair can straddle the partner with both gaps above $\gamma$, so the right hand side is zero. Since $\Delta K_i=0$ this contradicts the jump.

On the edge through zero the partner is $Q-2$. For two central ends, their central suffixes give gaps above $Q-8$ against the partner, again excluding a straddle. For two outer ends, the partner ends within $16$ of $Q$ or $-Q$. This follows immediately for a central partner, and for an outer partner follows from the excess bound for $Q-2,-2$. Its suffix then gives gaps above $Q-20>\gamma$ against both endpoints. The two outer ends are within four of $-H$ and $H$ respectively, so the order change at the exit is one. But $\Delta C_i=2$ gives $\Delta K_i=1$, again forcing $a_i=0$. This proves the common coefficient assertion.

### One period

Use the window starting at $a$ with the last $24$ edges free of jumps. If the first $24$ include the cut, the last $24$ avoid it and each has $\beta_i=0$, contradicting the antipodal comparison. Otherwise split the first $24$ into runs of $14$ and $10$. Since

$$
 n_a\le n_{a+14}\le n_{a+24}=n_a+1,
$$

their contributions sum to at most $-1$, by telescoping $c(n_i-n_{i+1})$ on each run. All remaining edges except the cut contribute zero.

At the cut take one backward path ending at zero. The join prices against both labels are at least $Q-4>31$. This edge is a nonjump, so the entrance indicators agree and $\Delta K_i=\Delta[z_i>0]$. At $Q-2$ the lower test always contributes one, while the upper agrees with the zero test. At $-Q+2$ the upper test always contributes zero, while the lower agrees with the zero test. Indeed the gap from zero exceeds $Q-4$ at both ends and the far threshold is beyond both admissible branches by the endpoint alternatives. The correction increases by one, giving $\Delta J_i=\Delta[z_i>0]$. Hence the cut contributes at most one and the full period contributes at most zero. This is impossible because $J$ gains one while $K$ is periodic.

Both exit alternatives are excluded. Undoing the initial scaling gives

$$
 C_{95}\le\frac{N+h}{N}=\frac{5Q-1}{4Q}
 =\frac{24895}{19996}=\frac{249}{200}-\frac{1}{999800}.
$$
