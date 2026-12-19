## Two tests at a row exit

Write $p_s$ for an input, $X(s)$ for its projection, $P[s]$ for its reference and $A_s$ for the reference deficit. Put $S=|s|$. A continuation for target $t$ costs at most $B$ if its terminal height $Y$ and the sum $b$ of its joining distances satisfy $\Phi(t+Y)-b\ge Q-B$. The cost increases by at most the shift of the target.

The two formal inputs of $X(s)$ are $c=X(s)+u,X(s)-v$. One is $p_s$. A continuation of cost at most $B$ from $X(s)$ gives $|z(t)-c|>Q-B$ at either formal input by taking the corresponding step from $z(t)$ and joining. If $c\in I$, a greedy backward test ending there has gap above $Q-B$ throughout the block by joining at each vertex. Clipping an exterior $c$ to a boundary costs at most its clipping distance by the same argument with a second join. We will replace exterior inputs by tests that preserve the **difference** of the two exit indicators.

### Displaced output lemma

The following argument also applies before orientation. Take any marked row and a strip prefix from $w+s$ reaching $p$. Displace its landing inward by $e\ge0$ to a strip point $Z$, subtracting $e$ after up or adding it after down. Put $A=A_s$, $K=S+A-B$, $P=P[s]$. Assume

$$
 B\ge12,\quad e\le20,\quad \tau+r\le B,\quad |p-P_{\rm in}|+e\le N-K,\quad
 B-e\ge f,\quad 2S+2A+r\le H+B-e .
$$

Then there exists an unbroken continuation from $Z$ with terminal gap at most $N-K$ to $P$. To see this, follow $P$ whenever legal. A gap at most $K$ would give $\Phi(s+P_n)<e+K$ by joining twice, whereas both terms $S+A-f,H-S-A-r$ are at least $e+K$. Consequently once a gap is at most $N-K$ it stays so, by inward moves.

If all gaps exceed $N-K$, they cannot reverse and are nonincreasing. Write $D=p-P_{\rm in}$. The projected landing and reference must have used different steps. Since $0<d-e<N-K$, their gap is $|D|+d-e$ in the direction of $D$, and $|D|\le N-d+e\le H+40$. From $p$ the reference step and the reference suffix translated by $D$ are legal, between the two paths since $|D|\le N-K$. Their endpoint $P_n+D$ must be central. For $s>0$ it is at most $A+40<Q$, whereas an outer endpoint exceeds $Q$. Reflect for $s<0$. Therefore $|D|<H-S-A+r$. The final gap from $Z$ is at most $|D|+d<N-S-A+\tau+r\le N-K$, a contradiction.

Always $\Phi(s+Y)<e$. If $S\ge e+f$, the strip bounds and the terminal gap just proved give

$$
 |s+Y|<e+r\quad\text{or}\quad -e-f<\operatorname{sgn}(s)(s+Y)-H\le B. \tag{T1}
$$

If also $B\ge e+4$, $s(s-t)\ge0$ and $D=|s-t|$, a sufficient condition for cost at most $P_*$ is

$$
 P_*\le Q,\qquad Q-P_*+B+f\le D,\qquad Q-P_*+e+4\le H-D. \tag{T2}
$$

Indeed in the central case both circular distances exceed or equal $Q-P_*+e+4$, and $e+r+2\le e+4$. In the outer case the signed argument at $t$ lies between $H-D-e-f$ and $H-D+B$, giving the price by substitution. In particular for $B=42+r$ and $e\le4.1$ the hypotheses at a tracked input for a label of modulus $S>47$ follow from $\kappa_s\ge S-6$, $A<4$ and $2A+r<8$. This establishes the estimates used for orientation independently of the exit argument.

### Costs needed at the exit

Now $-20<\tau\le17+f/2$. Put $h_f=31.9$ for $\tau\le0$ and $29.9$ otherwise. On each edge $t,t'$ choose $s$ antipodal to one endpoint. We will ensure both formal inputs have both gaps above $h_f$. For each input find a legal backward test with the same indicator difference and gaps throughout above $Q-21$ for ordinary edges, $Q-19$ at junctions. An exterior input has zero indicator difference. A legal test with $|y|\ge H-27$ and these gaps also has zero difference because $Q-21>27$. We permit two such tests on successive parts of a retained ordinary edge with the same forward path at the dividing point.

With $e=0$ at the projection, (T1) and (T2) apply as follows, assuming $s(s-t)\ge0$.

|Condition|$B$|$P_*$|
|---|---|---|
|$\tau\le0,\ Q-4\le D\le Q+4$|$12$|$18$|
|$\tau>0,\ Q\le D\le Q+2$|$18+r$|$20$|
|$0<\tau\le11,\ Q-4\le D\le Q+4$|$12+r$|$19$|

Indeed $\kappa_s\ge S-6\ge K$, $2S+2A+r<H+4$, and $B+f$ is respectively at most $14,20,14$. In particular each endpoint is separated from both its own antipodal inputs by more than $h_f$.

Exterior inputs require $|p_s|\le\tau$ and $\tau>0$ by the threshold rule. Write $p=p_s$. The boundary trials use $y=H,-H$ and legal landings $Z_+=H-u,Z_-=-H+v$. Joining from $p$ by the opposite step has inward displacements $e_\pm=\tau\pm p$. Normally use the smaller $e=\tau-|p|$.

We use one fallback. If $|Z_\pm-P_{\rm out}|>N-27$ for a reference $P$, then $|P_{\rm in}|>H-27$, and for the opposite step $\sigma$ with $|\sigma|\ge Q$ we have $|P_{\rm in}+\sigma|\le Q$. For $Z_+\ge-20$ the reference must be below it moving down (up would give difference at most $H+20$). Thus $P_{\rm in}<-H+27$ and if $v\ge Q$ then $-Q\le P_{\rm in}+v\le45$. Reflect for $Z_-$.

### Ordinary edges

Choose the larger antipode in modulus. Then $4\le S\le a$ and $D=Q+j$, $j=0$ or $j=\lambda$ where $1.99\le\lambda\le2$ is the edge length. The table covers both formal gaps and all legal inputs. For exterior inputs with $e\le17$, it suffices at the selected trial to have

$$
 |s+Y|\le17+r\quad\text{or}\quad -17-f\le\operatorname{sgn}(s)(s+Y)-H\le21-f .
$$

These give price at least $Q-21$ since $0\le j\le2$ and $f+r=2$. For $S\ge19$ use (T1) with $B=21-f$ if $S\le Q-4$ or $e\le15$. Indeed $|p-P_{\rm in}|+e\le H+18<N-K$, $B-e\ge f$ and $2S+2A+r$ is below $H$ in the former case and below $H+4$ in the latter.

For $4\le S\le19$ follow the common reference of the targets with deficit $A$ and switch to it if the gap is at most $K=17+f+A-S$. This works since

$$
 K+Q-\Phi(t+P_n)=K+\max(j+A+r-S,S+f-A-j)
 \le\max(21+2A-2S,17+2f)\le21.
$$

Without a switch an initial gap at most $N-K$ persists. Then $\Phi(s+Y)<e$ gives the required endpoints. Indeed an outer sum of the wrong sign would give terminal gap above $N-K$, and in the correct direction the upper excess is at most $S$. For an initial gap above $N-K$ use the fallback with $0<K<27$ and test at $P_{\rm in}$ itself using the reference.

When $S=a$ and $e>15$, including $e>17$, we have $|p|<3$. The large label on a long decrease must be $-s$, since its input has modulus above $\tau$. Its small label has input of modulus below $d-Q+11$ by (D6) against $s$. There is no second decrease, so the opposite tracked small path ends outer. The second continuation of [the descent proof](04-descent.md) gives a drop above $d+Q-10$ (only the existence of that outer path was needed for this lower bound). The large input therefore has modulus above $H-21$. Use it as the test with this continuation, whose endpoint has modulus between $Q-4$ and $Q+6$. Both targets have modulus at most four.

### Two boundary trials

It remains that $e>17,S\le Q-4$, so $|p|<1$, $17<e_\pm<17+f$, $e_++e_-=2\tau\le34+f$. First assume $S\ge5$. Orient labels and endpoints by multiplying by $\operatorname{sgn}(s)$, so that targets are $S-Q-j$, $0\le j\le\lambda$. For $x=S+\operatorname{sgn}(s)Y$ supplied by a legal suffix from a trial $b$, we have $\Phi(x)<e_b$. A trial avoids a set if all its suffixes avoid it. Consider

$$
 \begin{aligned}
 D_0&=(-19,-17-r)\ \cup\ (H-17-2f,H-17-f),\\
 D_-&=[-H+21-f,-H+17+2f),\\
 D_+&=(H+21-f,H+17+2f).
 \end{aligned}
$$

For each set at least one trial avoids it. Use auxiliary labels in oriented coordinates

$$
 a_0=\begin{cases}S-32&S\le30,\\ S-28&S>30,\end{cases}
 \qquad a_-=\min(a,S+30),\qquad a_+=\max(-a,S-70).
$$

All are allowed. In the respective sets $44\le|a_i+x-S|\le56$, by subtracting 32 or 28 in the first case, and using $|x-S|\le H$ for the others (the clipped values have modulus at most $Q+2$). Thus the price is at least $41.98$. If both trials hit the set, take both steps from the same auxiliary input into each suffix. The input must have distance above $41.98$ from each of $\pm H,\pm\tau$. This requires modulus below $58$ and above $58.98$ simultaneously.

For $0\le l\le h'\le\lambda$ the targets $j=l,h'$ admit a common test of modulus at least $H-27$ if

$$
 \begin{aligned}
 e_b+h'\le19 &\quad\text{or } b\text{ avoids }D_0,\\
 e_b\le21-2f+l &\quad\text{or } b\text{ avoids }D_-\cup D_+ .
 \end{aligned}\tag{T3}
$$

Set $M_0=21-f+l$. An endpoint in $[-H+M_0,H+M_0]$ suffices. Indeed we need $Q-21+r\le|x-Q-j|\le Q+21-f$. In the central case $|x|<e_b+r<19$ and $x\ge-19-r+j$ by the first line. For $x>H-f-e_b$ it gives $x\ge H-21+r+j$. The upper bound follows from the band. For $x<-H+f+e_b$ the band is impossible by the second line.

If $S\ge M_0$ the lower side of the band holds automatically. Use the displaced output lemma with $B=\max(M_0,e_b+f)$. Here $2S+2A_s+r<H$, $B\ge19$, $\tau+r\le19$ and the input bound follows from $H+20<N-K$. The terminal gap gives $x\le H+B$. If $x>H+M_0$, then $e_b>21-2f+l$ and $x\in D_+$, impossible.

If $S\le M_0$ the upper side holds automatically. Follow the target reference with $K=M_0+A-S\in[0,27]$ for deficit $A$. A switch at gap at most $K$ works since

$$
 \Phi(t+P_n)-(Q-21+K)=\min(2S-2A-r+f-j-l,j-l)\ge0
$$

by $S\ge5,A<2f$. Without switching the terminal gap bound gives the lower side of the band. If the initial gap exceeds $N-K$ use the fallback test at the reference input. This proves (T3).

If a trial avoids both outer sets, use it when it avoids $D_0$ too. Otherwise split at $m=\min(\lambda,19-e_b)>0$. Use that trial through $m$ and if necessary the other one thereafter. The other avoids $D_0$ and $e_b+e_{\bar b}\le34+f\le40-2f$ proves the second line for it. The edge has retained interior because its larger antipode is neither $a$ nor 4.

If neither trial avoids both outer sets, distinct trials have endpoints giving $x_+\in D_+$ and $x_-\in D_-$, subscripts now naming the sets. Hence $19<21-f<S<17+2f<21$. Use the extra label $a'=S+2$ in oriented coordinates with input $p'$. If $|p'|>\tau$ then a legal formal input of its projection has modulus at least $H-27$. Indeed either $p'$ suffices or $|p'-p|<74$. The inner same-lift estimate gives a representative modulo $W=d$ of modulus $\le2+2b_0\le28$, so $|p'|\le29$ since $74+28<d$. The other input $p'-\operatorname{sgn}(p')d$ now works by the threshold rule. Use (T2) with $B=18+r,P_*=21$ at distances in $[Q+2,Q+4]$.

Otherwise $\Phi(x_-+2)>19$ since $-H+23-f\le x_-+2<-H+19+2f$. The corresponding trial displacement from $p'$ exceeds 19, so the trial giving $x_+$ has displacement below 17. At $j=0$ the large-label proof of (T1) with $B=21-f$ works from $a'$ at distance $Q+2$. At $j=\lambda$ use $x_+$ itself. Here $S$ lies strictly between 19 and 21 so this is a length-two edge (the shorter step is between 24 and 25.99 in modulus). Thus $H+21-f<x_+<H+17+2f$ gives $\Phi(x_+-Q-2)\ge Q-21$. The two continuations use the same boundary.

Finally for $4\le S\le5$ use the large and small inputs $p_L,p_S$ of a long decrease. Their distance exceeds $d+Q-10$ and the second continuation from the large inward step has endpoint with modulus in $(Q-4,Q+6)$. Its price against $s$ is at least $Q-13$. Joining from $p$ with the opposite step gives $d-|p_L-p|>Q-13$ since $|p|<1$ and $|p_L|>\tau$. Thus $|p_L|<d-Q+14$ and $|p_S|>H-24$. Test there with the inward step. Both labels $\pm a$ cost at most $8+f$ from that landing by the long-cut argument below using the outer continuation of the opposite small label, available also for two decreases since $\tau>17$. The present targets are within three of one of those labels.

### From $-2$ to $2$

For $\tau\le11$ the table covers both antipodes $\pm a$. If either has input of modulus at least four choose it. For an exterior input the nearer boundary trial has displacement at most eight, so (T2) with $B=12+r,P_*=19$ works since $Q-4\le D\le Q$, $|p-P_{\rm in}|+e\le H+19<N-K$. If both inputs have modulus below four choose $a$. For an exterior input at that projection take the upper trial. Any continuation from $Z_+$ ends with $\Phi(\pm a+Y)<15$ by joining both up-steps there. For $Y\ge0$ the positive argument must use the outer bound and $Y-a$ the central one. Reflecting for $Y<0$ gives $Q-13-f<|Y|<Q+13+r$, sufficient against both small labels.

For $\tau>11$ take a decreasing exception in coordinates where its large label is $-a$. Its input $p>\tau$ projects down and both formal inputs $p,p-d$ are legal. Choose the side so that some continuation ends at $Y\ge-Q-8$. With two decreases at least one such projection recovers. Otherwise $p-u<-Q-4$ and on the other side $p'+v>Q+4$ with $p'<-\tau$, forcing $d>2\tau+2Q+8$. Recovery gives the claim by error six. With one decrease the opposite small label ends outer in tracking and the second continuation gives $Y>-Q-4-f$. Therefore $|Y-a|<r$ or $-Q-8\le Y<-Q-2+f$. Each price is at least $Q-12$, proving both comparisons.

### The cut from $a$ to $-a$

Run greedy continuations from $X(2),X(-2)$ with common ties. A central end has modulus below four so its label gives cost at most eight against both targets. Otherwise the ends are $F>H-4$ and $G=-H+\delta$ with $\delta<2+f$. Put $D=4+\delta$. Since the gap starts below $N-D$ and ends above it, inward moves imply a meeting within $D$ immediately before the first crossing. Choose 2. Against $-a$ use $F$ at cost at most four. Against $a$ switch at the meeting to $G$ at total cost at most

$$
 D+Q-\Phi(a+G)=\max(4+2\delta-f,6+f)\le8+f .
$$

This preliminary choice covers formal gaps.

For $\tau>8$, on a decreasing exception the small input $z<-\tau$ projects up, with $z,z+d$ both legal, in the coordinates of (D7). Thus for two decreases the preliminary choice works. For one decrease choose its small label $-2$. Let $Z$ be the output of the opposite small path and $Y=H-\delta$ its outer end. By the argument for the second continuation $|p-u-Z|\le d$, hence $|X(-2)-Z|\le p-z<N-M<N-D$ with $D=4+\delta$. Follow this path from $X(-2)$ whenever legal, switching when within $D$. For $-a$ a switch costs at most $8+f$ by the displayed calculation with signs exchanged. Without a switch the gap stays below $N-D$, excluding a terminal value below $-H+4$. Thus the end is central. Against $a$ any legal continuation suffices since the end is central or below $-H+4$. This argument also works if the other small path starts with the inward down-step and ends outer.

For $\tau\le8$ retain the preliminary choice. Clip if the formal input is within nine of the strip, since $9+8+f<19$. Otherwise the opposite step $\sigma$ at the nearer-displacement trial has modulus at least $H$. Indeed $p-d<-H-9$ on a down projection gives $p_0\le p<\tau-9<0$, so $v>H$. Reflect for up. The displacement is at most eight.

Put $L=15-f$. Every unbroken continuation from this trial landing has $|Y|<L$ or $|Y|>H-L$, since a prefix with starting label of modulus at most two reaches within $L-4$ of the landing. For each target follow its reference, switching if within $K=L+A_t$. The cost of switching is at most $L+4+f=19$ since

$$
 A_t+Q-\Phi(t+P[t]_n)=\max(2A_t+r-2,2+f)\le4+f .
$$

If the initial gap is at most $N-27<N-K$, without a switch the end gap stays at most $N-K$. Thus an end with modulus above $H-L$ has the sign of the reference endpoint. Either permitted range gives cost at most $L+4$. If either initial gap exceeds $N-27$, test instead from that reference input by the fallback. Take $\sigma$ to a point of modulus at most $Q$. Both reference gaps are then below $N-27$, and the same two ranges hold because the reference prefix starts with label of modulus at most $f$ and reaches this point exactly after that step. This completes the test construction.
