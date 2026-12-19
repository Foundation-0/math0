# Exact uniform ceiling of the numbered scalar inequalities

The infimum of \(k/n\) allowed by this relaxation with integral orders and integral row excesses is attained at
\[
 (n,k)=(107,36),\qquad x=3k/n-1=1/107.
\]
Consequently every coefficient strictly below \(36/107\) is available for a strict lower bound through the relaxation. At \(36/107\) the relaxation yields only a weak lower bound.

## Scope

Use [the original definitions and displayed inequalities (1)–(7)](baseline/hull/BOUND.md), with \(3k\ge n+1\) as in the original argument, now justified separately in [SMALL.md](SMALL.md). Use exact \(Q=Q_0,b=b_0\), or relax them upwards when proving impossibility. Keep a single sequence of integral nonnegative excesses, the aggregate budget (1), and the induced tails and residuals at all cutoffs \(0\le a\le1/4\). For each applicable cutoff use scalar variables satisfying (2)–(5), with \(A=\lambda+h\), \(h\ge-\eta\), \(V\ge0\), and the positivity conditions there. Include (6)–(7) and their monotonicity and integration consequences. The only links across cutoffs needed here are the shared excesses and budgets, with identical radial data allowed on entire intervals where the retained set is constant.

This is a ceiling for the **printed scalar family**. Requiring actual incidence cells, point coordinates, or stronger intermediate bounds before the relaxations in (3) and (4) would change the optimization problem. In particular, the witness below fails the extra row-by-row requirement that an empty diameter cell forces at least one unit of excess at \((107,36)\). This distinction matters even before any use of second moments.

## Impossibility below the ceiling

Set \(d=3k-n\ge1\). If \(k/n<36/107\), then \(n>107d\) and \(n\equiv107d\pmod3\), hence \(n\ge107d+3\). Write
\[
 Q(n)=(d+1)/n,\qquad b(n)=d/n+(2d+3)/n^2.
\]
In particular \(b(n)<1/100\) throughout. Sort the integer excesses in nonincreasing order as \(s_1,\ldots,s_n\). Let \(t(a)=\#\{i:s_i>an\}/n\), \(F=1-t(a)\), and \(F^2\eta=n^{-2}\sum_{s_i\le an}s_i\).

Each line of [ceiling.tsv](ceiling.tsv) gives \(N,M,\beta,\gamma,Q,b\), an overrun, and a list \(i_j\) indexed from zero. Initialize \(H=b\). For each entry use
\[
 a=i_j/M,\quad \rho=(j+\beta)/N,\quad f=1-\rho,\quad
 T_*=\rho/f,\quad e=b/f,\quad y=H/f.
\]
When \(Q(n)\le Q, b(n)\le b, F^2\eta\le H\), the following test forces \(t(a)>\rho\). More generally if the last two bounds are established under the stronger hypothesis \(t(a)\le j/n\le\rho\), the test rules out that hypothesis. This is exactly (7), using the available bound \(H\) on retained excess directly in place of \(b-ap_0-I\).
\[
\begin{aligned}
 L&=\max\left\{f/4-a,\frac{(1-a)^2}{4(1+a)^2}-\rho/4-2y/(1+a)\right\}-Q-\rho,\\
 D_*&=\max\{0,Q+\rho+3e+2y-(1-9T_*/2)L\},\\
 R&=(1-3T_*-3T_*^2/4)L^2-(6e+y)L-ay-D_*^2 .
\end{aligned}
\]
Check \(0\le a\le1/4\), decreasing cutoffs, \(H\ge0\), \(9T_*<2\), \(L>0\), and \(R>0\). Then subtract \((i_j+\gamma)/(NM)\) from \(H\). Exact rational substitution gives these summaries, with final \(H\) equal to minus the indicated overrun.

| Orders | \(N\) | Tests | \(\lfloor10^9\min R\rfloor\) | Overrun |
|---|---:|---:|---:|---:|
| \(d=1,n=110\) | 110 | 9 | 51267 | \(1/3025\) |
| \(d=1,n\ge113\) | 113 | 8 | 4518 | \(13/255380\) |
| \(d=2,n\ge217\) | 217 | 16 | 14 | \(709/3363500\) |
| \(d\ge3\) | 500 | 42 | 542 | \(2837/267500000\) |

Here is why all four rows apply.

* For \(n=110\) the first \(j\) steps have forced \(s_{r+1}\ge i_r+1\) for \(0\le r<j\). These entries are discarded at the present cutoff. Their total divided by \(n^2\) accounts for the subtractions from \(H\). The test forces \(t(a)>j/n\), i.e. \(s_{j+1}\ge i_j+1\). The final negative residual contradicts the budget.
* For either grouped row \(n\ge N\) with fixed \(d\), both \(Q(n),b(n)\) decrease. Put \(S=\sum_{r<j}i_r/M\). Inductively \(s_{r+1}/n>i_r/M\) for \(r<j\), so the discarded excess divided by \(n^2\) is at least \(S/n\). Thus
  \[
  0\le F^2\eta\le \frac{d-S+(2d+3)/n}{n}
      \le \frac{d-S+(2d+3)/N}{N}=H.
  \]
  The middle comparison uses the nonnegative numerator on the left, even when \(S>d\). Assuming \(s_{j+1}/n\le a\) gives \(t(a)\le j/n\le j/N\), excluded by the test. After the last step the same comparison applied to total forced mass gives \(0\le H\), a contradiction.
* For \(d\ge3\), \(Q(n)\le4/324=1/81\) and
  \[
  b(n)\le b(107d+3)=\frac1{107}+\frac{312-107d}{107(107d+3)^2}\le\frac1{107}.
  \]
  Here \(N=500\) is a grid denominator independent of \(n\). Each step forces \(t(i_j/M)>(j+1)/N\). To see the mass accounting, draw the sorted step function with height \(s_l/n\) on \(((l-1)/n,l/n]\). Each completed step \(r\) guarantees height above \(i_r/M\) across \((r/N,(r+1)/N]\). These disjoint intervals lie in the discarded prefix at every later cutoff. Their areas account for all subtractions from \(H\), and their final sum exceeds \(b\).

## Simultaneous witness at the ceiling

At \(n=107,k=36\), take \(Q=2/107\), \(b=112/107^2\), \(D=C_+=0\), with sorted excesses
\[
 (20,19,17,15,13,11,8,5,3,1,0,\ldots,0).
\]
They sum to 112, saturating (1). The slack from the diameter subtraction in the preceding aggregate identity is \(3(107-73)=102\), giving \(112+102=214=107(3k-107+1)\).

For \(j=0,\ldots,10\), let \(a=s_{j+1}/107\), \(\rho=j/107\), \(H=(112-\sum_{l=1}^js_l)/107^2\). These are the smallest cutoff for this discarded prefix, the actual discarded fraction, and the exact residual, respectively. Compute \(f,T_*,e,y,L\) as above. Then \(f=F, T_*=T, e=FZ=FB, y=F\eta\). Define
\[
 p=Q+\rho=Fq,\quad d'=p+3e+2y-(1-9T/2)L,\quad
 w=\min\{p+2y,\max\{0,2d'\}\}.
\]
Use the following assignment, in which \(w\) is the scaled quantity \(F(h+\eta)\).
\[
\begin{aligned}
 F\lambda&=L,& Fh&=w-y,& FA&=A'=L+w-y,\\
 F^2V&=V'=(w-y)(p-w+y)+(p+a)y,\\
 Fr&=r'=\frac{A'((1+T)L-e)/2-(w+LT)^2/8}{L}.
\end{aligned}
\]
Thus (2), (3), and (5) hold with equality at this cutoff. In particular \(h\ge-\eta\) and \(h\le q+\eta\). The following integers are floors after multiplication by \(10^6\). For the last column use \(G=(1+3T)A'+3e/2+V'/(2L)-3r'\).

| \(j\) | \(107a\) | \(L\) | \(A'\) | \(V'\) | \(r'\) | \(G\) |
|---:|---:|---:|---:|---:|---:|---:|
|0|20|82144|72361|1732|31872|1966|
|1|19|77794|69683|1374|30746|3061|
|2|17|78429|89087|1560|39176|1548|
|3|15|79600|110008|1436|47399|1451|
|4|13|81347|131368|963|55054|2675|
|5|11|83714|151700|257|61948|5093|
|6|8|93561|169901|115|71278|2504|
|7|5|105275|190228|38|82009|31|
|8|3|110586|204422|10|88671|3870|
|9|1|116822|219721|0|96067|8080|
|10|0|114485|226635|0|97543|20283|

The last column proves (4) strictly. Keep the same assignment as \(a\) increases without changing the prefix. The right side in (2) increases weakly and the lower bound in (3) decreases weakly. Indeed the second branch there has derivative \(-(1-a)/(1+a)^3+2y/(1+a)^2<0\) since \(a\le1/4\) and \(y<1/80\). Thus these data work simultaneously on the entire range. Equations (6) and the validity of every (7) implication follow from (2)–(5). All true tail lower bounds and upper tests can therefore be applied without excluding these data.

This feasible point also evaluates every valid nonnegative linear combination of the printed inequalities consistently. It is a dual obstruction to any certificate by such combinations that would exclude \(k/n=36/107\). No geometric configuration is claimed. In particular, trying to realize the witness with genuine rows would require at least 34 rows missing the diameter. Each would contribute at least \(106-3\cdot35=1\) to its own excess, whereas only ten entries of the witness are positive.
