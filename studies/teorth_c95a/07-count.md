## The obstruction at a row exit

Let $s_i=t_{i+24}$, and use the negative exit lift to define

$$
 \ell_i=X(s_i)+u,\qquad L_i=V(g_i+Q)+u,\qquad
 P=\begin{cases}p_0&\tau\ge0,\\-k&\tau<0.\end{cases}
$$

Thus $\ell_i$ and $\ell_i-d$ are the formal inputs. We have $P\le\ell_i\le P+W$, $|P|\le k$, $P\le d-H$, $\ell_i\equiv L_i\bmod W$, and $L_{i+48}=L_i-W$. Also

$$
 |L_{i+1}-L_i|\le k+19.8<40,\qquad Q-8\le L_i-L_{i+24}\le Q+k+8<W .
$$

For $z_i=z(t_i)$ and $K_i=K(t_i)$ write

$$
 C(z,\ell)=[z>\ell]+[z>\ell-d],\qquad
 J_i(z)=C(z,\ell_i)+(\ell_i-L_i)/W,\qquad J_i=J_i(z_i).
$$

### Changing the representative

On each edge of the half-circle at one level take the common pair of formal inputs given by [the tests](06-tests.md). We show that at the other endpoint $z$ we can use this pair with its own integer correction in place of the original pair, without changing the corrected count. All four distances are above $h_f$. Order the two indices $i,j$ so $E=L_i-L_j\ge0$ (only in this calculation). Write $\ell_j-\ell_i=-E+bW$. Except for a tie with $E=0$, $b=0,1$. In a tie order by increasing representative. With $b=0$ neither indicator changes since $E<2h_f$. With $b=1$, the middle thresholds $\ell_i,\ell_j-d$ differ by at most 40 since $0\le W-d\le40$. Their indicators agree. The extremes satisfy

$$
 \ell_i-d\le P+E-d\le-H+E,\qquad \ell_j\ge P+W-E\ge H-E.
$$

Whenever both extreme thresholds have distance strictly greater than $E$ from $z$, their indicators are one and zero respectively. The increase in the correction then cancels the lost unit. In particular this holds for $E\le h_f$ or if the two gaps exceed $E$.

For ordinary edges where the smaller antipode modulus is at least six, $E\le k+10<h_f$ by the full-edge bound. Otherwise the two antipodes have moduli at most six since the first two edges on either half have length two. The targets have modulus at least $Q-6$. For any such antipode its central suffix has price at least $Q-6$ against both targets by distance $Q\pm2$. For outer ends use $E'=|s-t|\in[Q-2,Q+2]$, excess between $-f$ and six, and price at least $\min(H-E'-2,E'-6-f)\ge Q-10$. Thus both gaps exceed $Q-10>39.8$. For antipodes $-2,2$ use their own opposite targets at cost four and the common choice at cost at most $8+f$ from its projection, again giving gaps above $Q-10$. Here the projection bound uses the preliminary choice or the long-cut continuation before any clipping.

For antipodes $a,-a$ the positive increment of the negative lift across this junction is at most $k+8<h_f$, so if $E>h_f$ the larger lift belongs to $a$. In the case $b=1$ we have $X(a)\le\ell_i\le\tau+E$ and $X(-a)\ge-\tau-E$. We show that the price from $X(a)$ against either small label can be at least $E$. The other assertion follows by reflection.

For $\tau\le0$, $X(a)\le19.8$. With $D=a+A_a-4\le Q$ we have $\Phi(a+P[a]_n)\ge D$ since $2A_a+r<8$. The possible excess of $X(a)$ over the reference is below $N-D$. Following the reference gives final gap at most $N-D$, as in the one-sided recovery argument in the descent proof. The error is at most four, giving price at least $Q-10>39.8$.

For $\tau>0$, $E\le\tau+19.8<37.8$. Recovery gives error six, hence price at least $M>37.8$. Otherwise $X(a)>Q+4$ is an up projection with $X(a)\le2\tau+19.8$, so $\tau>16$. Its input satisfies $p_a=\ell_i-d\le E-H<-Q-4$. If only the negative cycle had a long decrease then (D8) would give $p_{-2}<- \tau-Q+10<-Q-4$, contradicting (D6) between $p_{-2},p_a$ since both belong to $[-H,-Q-4]$. Thus the positive cycle has a long decrease and its second continuation starts at $X(a)$. Its endpoint modulus is between $Q-4$ and $Q+6$, giving price at least $Q-10$. This finishes the change of representative.

Consequently on each edge we may use the common pair at both ends. The correction cancels. Each legal test gives indicator difference $\Delta K$ because the entrance level is constant. For a divided test both subintervals have zero difference and the same forward path at the intermediate point, so again the full difference is $\Delta K=0$. Adding gives $\Delta J=2\Delta K$.

### Antipodal contradiction

We first sharpen the extreme cases, with the index omitted. Put $B_0=H-(Q-6)=Q+6$. We claim

$$
 \begin{aligned}
 z<\ell-d,\ \ell\le P+W-(Q-8)&\implies z<-B_0,\\
 z>\ell,\ \ell\ge P+Q-8&\implies z>B_0.
 \end{aligned}
$$

For $\tau\le12$ use (T2) at distance $Q$ with $B=12+r,P_*=14$, giving distances above $Q-14$. For $|X|\le Q+4$ recovery gives distances above $Q-8$. Either suffices since $P+W-d\le20$ and $P\ge-20$. Otherwise $W=d,\tau>12$. Failure in the first case implies $\ell-d>-B_0+29.9$ and $\ell-d\le P-Q+8$, hence $P>15$. Then $u>H+15,v<3$ and $X=\ell-d+v$ has modulus below 30, already covered. In the second case failure gives $\ell<B_0-29.9$ and $P<-15$, so $v>H+15,u<3$ and $|X|=|\ell-u|<30$.

The two endpoints $i,j=i+24$ of the constant-level half have labels $a',-b'$ in some order with $a'+b'=Q$. Their forward paths have gaps above $Q-6$ throughout the block. To see this use the strong cap $Q-2$, with $\kappa'_t=\min(|t|+A_t-f,Q-2)$. Their two thresholds sum to at most $Q+4<d$, so $u\ge\kappa'_{a'}$ or $v\ge\kappa'_{-b'}$. In the former case a path from $a'$ arriving at $z\le H-\kappa'_{a'}$ recovers by following the reference. From a higher point take down first, legal since $u\le H+20$, giving the required bound after the step. The latter case is reflected. Join to the recovered suffix with error at most four from the opposite prefix, proving the gap. Its upper bound $N-\gamma$ propagates from $H+T$.

By entrance rise $x(t_j)>x(t_i)$. Put $\chi=[z_j>z_i]$. Order conservation and transport give $K_j-K_i=\chi-1$, $J_j-J_i=2(\chi-1)$. With $D'=L_i-L_j$, $C_i=C(z_i,\ell_i)$ this yields

$$
 (C_i-C_j)W+\ell_i-\ell_j=D'+2(1-\chi)W.
$$

For $\chi=0$ only $(C_i,C_j)=(2,0)$ is possible, giving $\ell_i-\ell_j=D'$ and $z_i-z_j>D'+d+2h_f>N-\gamma$. For $\chi=1$ we have $C_i\ge C_j$. A drop of two gives $z_j-z_i<W-d-2h_f<0$. A drop of one gives $z_j-z_i<W-D'-2h_f<Q-6$ by using the upper thresholds for $(2,1)$ and lower ones for $(1,0)$. Two counts equal to one give $z_j-z_i<d-D'-2h_f<Q-6$. For two zeros or two twos we have $\ell_i-\ell_j=D'\ge Q-8$. The extreme estimates give $z_j<-B_0$ or $z_i>B_0$, respectively, again impossible. This excludes a row exit.
