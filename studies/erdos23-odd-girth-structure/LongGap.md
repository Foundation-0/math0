# A linear harmonic gap on longer odd cycles

Let $g\ge9$ be odd. Let $G$ be a finite simple graph of odd girth at
least $g$, with nonnegative vertex weights of sum $W>0$. Write
$d_v=\sum_{u\sim v}w_u$. Charge edge $uv$ the product $w_u w_v$.
Write $\tau^*$ for the [fractional odd-cycle cover optimum](Packing.md)
and $D_2$ for the minimum total cost of monochromatic edges in a
two-coloring.

**Gap.** Every odd cycle $C$ of length strictly greater than $g$ satisfies
$$
         H=2W\sum_{v\in C}\frac1{d_v}>g^2+\frac{13}{50}g.
         \tag{1}
$$
As in [the harmonic degree inequality](Harmonic.md), take $H=\infty$
if a cycle vertex has zero degree.

**Integral consequence.** For these graphs,
$$
   \tau^*\ge\left(1-\frac1{4g}\right)\frac{W^2}{g^2}
   \quad\Longrightarrow\quad D_2\le\frac{W^2}{g^2}.
   \tag{2}
$$
Under this hypothesis equality in the cut bound holds exactly for a
complete blow-up of $C_g$ with equal class weights on positive support.
There is no minor restriction. This extends the range for the cut bound
in [fractional stability](FractionalStability.md). For unit weights the [edit bound](CycleCore.md#linear-edit-stability)
is $215(1-g^2D_2/N^2)N^2$ throughout this larger range. The smaller
constants in the earlier argument retain their original hypotheses.

## From the gap to a cut

Remove zero-weight vertices. This preserves both optima since incident
edges can be covered for free. Write $\varepsilon=1-g^2\tau^*/W^2$,
so $0\le\varepsilon\le1/(4g)$ under the hypothesis of (2). Some odd
cycle has $H\le g^2/(1-\varepsilon)$. Indeed the untruncated edge
lengths $W(1/d_u+1/d_v)/g^2$ have total cost at most $W^2/g^2$ and
sum to $H/g^2$ around each odd cycle. If all these sums exceeded
$1/(1-\varepsilon)$, division by their minimum would give a fractional
cover cheaper than $\tau^*$. There is at least one odd cycle since
$\tau^*>0$.

The cycle has length $g$ by (1), since
$$
    \frac{g^2\varepsilon}{1-\varepsilon}
      \le \frac{g^2}{4g-1}<\frac{13g}{50}.
$$
Cauchy–Schwarz now gives
$\sum_{v\in C} d_v\ge 2(1-\varepsilon)W\ge(2-1/(2g))W$.
The [one-cycle cut criterion](CycleCore.md) proves (2) and its equality
case.

## The marking bounds

For the proof of (1) normalize $W=1$ and suppose
$H\le H_0=g^2+13g/50$. Write $L=g+s$ for the odd cycle length,
where $s\ge2$ is even. We use the constructions of
[the marking proof](Harmonic.md#marking-one-cycle). A nonnegative
vector $p$ supported on $C$ with every neighborhood sum at most two
gives $H\ge(\sum_v\sqrt{p_v})^2$ by weighted incidence counting and
Cauchy–Schwarz. A square-root sum at least $g+13/100$ suffices.

At $g=9$ use the constant vector $4/(s+4)$ on $C$ when $s\ge4$.
At $g=11$ use it when $s\ge10$. Its squared bound exceeds $g^2$ by
$s(8g+4s-g^2)/(s+4)$, at least $7/2$ and $5$ respectively.
Thus $s=2$ for $g=9$ and $s\le8$ for $g=11$ in the remaining cases.
For $g\ge13$ skip the constant-vector shortcut.

If a vertex has at least three odd gaps between successive neighbors
on $C$, then $L\ge3(g-2)$, so we are in the range $g\ge13$.
The [odd layer construction](Harmonic.md#odd-distances-from-a-set-of-marks)
gives square-root sum $\sqrt6(g-3)/2+\sqrt3>g+13/100$, already
using $\sqrt6>22/9$ and $\sqrt3>5/3$.

Otherwise use the shortest
[sequence of moves](Harmonic.md#choosing-marks-by-traversing-the-cycle-twice).
It gives a set $M$ of $h\ge3$ distinct marks on $C$ with at most two
in any one neighborhood, and a closed walk of length $2h$ through the
marks in move order at even times. In particular $H\ge h^2$ using
only the marked terms. Thus $h\le g$. Put $t=g-h$.

## Degrees next to a mark

Suppose $0\le t\le2$. Let $v$ be an unmarked vertex of $C$ adjacent
on the cycle to a mark $m$. If $u\sim v$ sees a mark $m'$ that occurs
$j$ moves after $m$, $0\le j<h$, then $m,v,u,m'$ is a walk of length
three. Closing along either part of the realized walk yields
$$
     2j+3\ge g,\qquad 2(h-j)+3\ge g .
$$
This confines $m'$ to a cyclic interval of $4-t$ mark positions
determined by $m$. Therefore at least $g-4$ marks have no neighbors
in $N(v)$. If $S$ is any set of such marks, then
$$
     \sum_{m'\in S}d_{m'}\le2(1-d_v),\qquad
     d_v\le1-\frac{|S|^2}{H_0}
$$
by Cauchy–Schwarz on $S$. In particular $d_v<413/(50g)$.
If $n$ unmarked cycle vertices are adjacent on $C$ to marks, adding
their reciprocal terms to those from $M$ gives
$H>h^2+100ng/413$.

* For $t=0$, $n\ge2$ since there are at least two unmarked vertices.
  This gives $H>H_0$.
* For $t=2$, no two consecutive cycle vertices are marked, since
  closing their edge along the two parts of the realized walk would
  give $h\ge g-1$. Thus $n\ge h=g-2$, sufficient for $g\ge31$.
  For $g\le29$ the [mixing bound](Harmonic.md#longer-cycles)
  already gives excess $4(s-g+5)+16/s\ge8$ as $s\ge g-3$.
* For $t=1$ there are no three consecutive marks, by the
  [two traversals argument](Harmonic.md#two-traversals-of-the-original-cycle).
  Thus there are at least $h$ cycle edges from marks to unmarked vertices,
  counting two per run. At $g=9,11$ use the
  [mixing bound](Harmonic.md#recovering-the-last-unit)
  $H>h^2+4(r+1)\ge g^2+3$, where $r=L-h\ge h/2$.
  This suffices since $13g/50<3$.

For $t=1$ and $g\ge13$ let $a=1$ or $2$ be the number of cycle
neighbors of $v$ that are marked. When $a=2$ the two three-position
intervals above are distinct translates, so their intersection has
size at most two. Hence $|S|\ge g-5+a$ is possible, giving
$$
 \frac2{d_v}\ge\frac{2H_0}{H_0-(g-5+a)^2}
       \ge \frac{a H_0}{313g/50-9}.
$$
Summing and using the count of at least $h$ incidences gives
$$
 H\ge(g-1)^2+\frac{(g-1)H_0}{313g/50-9}>H_0.
$$
Indeed multiplying the difference on the right by $50(313g-450)$
gives $2500x^3+60281x^2+365656x+36039$ for $x=g-13\ge0$.

## More missing marks

Let $t\ge3$ and $J=\lfloor(t-1)/2\rfloor$. Use the
[layer and interpolation bounds](Harmonic.md#longer-cycles).
Keeping unit weights on the marks and adding six vertices of weight
$1/6$ in each of $J$ odd layers gives square-root sum
$B=h+\sqrt6 J$. For odd $t\ge7$ or even $t\ge12$ we have
$B-g>2/9$ by $\sqrt6>22/9$, which suffices.

In the remaining six cases put
$$
 e=t-2J-1,\qquad c=2J-5+4e,\qquad r=6J-t,\qquad R=s-r.
$$
The gap count in the marking proof gives $s\ge g+c$, and $R$ is
the number of unused positions. Interpolating with the constant
vector gives
$$
 H\ge B^2+4R^2/s\quad(s\ge22),\qquad
 H\ge\left(\sqrt6 J+\sqrt{h^2+4R^2/s}\right)^2\quad(s\le20).
$$
The first bound uses $R\le Bs/4$. In the second the layer weights
stay at least $1/6$ since $4/(s+4)\ge1/6$, and $R\le hs/4$
as in the marking proof. These two ranges cover every even $s$.
At $g=9$ no case remains. At $g=11$, $s\le8$ and $s\ge g+c$
force $t=3,s=8$. Here $h=8,R=5$, so the second square-root sum is
$\sqrt6+\sqrt{153/2}>22/9+87/10>11+13/100$.

Take $g\ge13$. Write $b=69$ and $D=bt-169J$, so
$\sqrt6>169/b$ since $6b^2-169^2=5$. In particular
$B>g-D/b>0$. Define
$$
\begin{aligned}
 P(s)&=50\big[4b^2(s-r)^2-Ds(2b(s-c)-D)\big]-13b^2s(s-c),\\
 Q(s)&=50\big[4b^2(s-r)^2-Ds(2b(s-c-t)+D)\big]-13b^2s(s-c).
\end{aligned}
$$
For $s\ge22$, expanding the first bound with $g\le s-c$ gives
$H-H_0>P(s)/(50b^2s)$. For $s\le20$ put
$U=\sqrt{h^2+4R^2/s}$ and $V=h+D/b$. Then
$$
     U^2-V^2-13g/50\ge Q(s)/(50b^2s)
$$
since $h\le s-c-t$. If the right side is positive then $U>V$.
Adding $169J/b$ to both increases their difference of squares, and
$V+169J/b=g$. Thus the second bound gives $H>H_0$.

Both quadratics have the same positive leading coefficient
$A=187b^2-100bD$. Here are their values and derivatives at the two
lower endpoints. Positivity proves the required signs throughout.
The [integer checker](check_harmonic.py) recomputes both tables.

| $t$ | $J$ | $c$ | $r$ | $D$ | $A$ | $P(22)$ | $P'(22)$ |
|---|---|---|---|---|---|---|---|
| 3 | 1 | -3 | 3 | 38 | 628107 | 167081450 | 21023429 |
| 4 | 1 | 1 | 2 | 107 | 152007 | 23784734 | 4252151 |
| 5 | 2 | -1 | 7 | 7 | 842007 | 158541242 | 23609765 |
| 6 | 2 | 3 | 6 | 76 | 365907 | 5046326 | 6721187 |
| 8 | 3 | 5 | 10 | 45 | 579807 | 69318 | 8430723 |
| 10 | 4 | 7 | 14 | 14 | 793707 | 8853710 | 9380759 |

| $t$ | $13+c$ | $Q(13+c)$ | $Q'(13+c)$ |
|---|---|---|---|
| 3 | 10 | 11669710 | 6591061 |
| 4 | 14 | 24812174 | 3628339 |
| 5 | 12 | 9483492 | 7006225 |
| 6 | 16 | 18992656 | 4899103 |
| 8 | 18 | 16690338 | 6073767 |
| 10 | 20 | 12195020 | 7152331 |

This completes (1), and hence (2).
