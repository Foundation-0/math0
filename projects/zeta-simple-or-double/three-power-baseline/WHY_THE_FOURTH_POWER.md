# Why the fourth power helps and the third drops out

This note explains the historical three-power baseline; [the merged 24-detector proof](../full-basis/README.md) supersedes its numerical bound. A double zero counts twice. The question is how many of all the zero occurrences can be accounted for by singles and doubles. The proof uses a triangular weight to compare nearby zeros. Each polynomial test, called a detector, reads a different part of that comparison.

With just $x$ and $x^2$, the best result in this family is $130144/133253$. Adding $x^3$ helps. Adding $x^4$ then brings the bound to $1821503/1864813$, and the best weight for $x^3$ becomes zero. The cubic still measures something different. What it measures beyond the other three tests contributes nothing to this particular bound.

## 1. Why did the earlier calculation stop?

The [earlier proof](https://github.com/josusanmartin/riemann/tree/c3d190257c51cb16e7b659b94cea0a9706a1e967/submissions/ajp88-rh-simple-or-double-second-order) fixes one Fejér hat $J$, a triangular weight, and one step window. It combines the constant and the hat as $(1-t)-tJ$ for $t\ge0$. We keep the window, the hat and the three identities that distinguish multiplicities one, two and at least three.

The matrix $D$ measures overlap between detectors. The column $\Delta$ gives the responses we want to reproduce. For positive powers $i,j$ at the same scale $1/2$, write

$$
a_j=\frac{j+2}{2(j+1)},\qquad
b_j=\frac1{24}-\frac1{12(j+1)}-\frac1{8(j+1)(j+3)},\qquad
\Delta_j=(1-t)a_j-tb_j,
$$

$$
D_{ij}=\frac1{12}+a_i a_j+\frac{ij}{6(i+j-1)},\qquad
B(t)=\Delta^\top D^{-1}\Delta+\frac53t-\frac34t^2.
$$

The constant response is half the endpoint value of $x^j$ plus half its integral on $[0,1]$. For the hat response put $q=1/[2(j+1)]$. The formula for the hat in section 10 of the decoded source splits at $1/2$. Extending the upper piece over the full interval and subtracting the correction gives

$$
b_j=\int_0^1(1-x)\left(\frac12+q-(1+q)x-\frac{x^2}{2}\right)dx
-\int_0^{1/2}(1-x)\left(\frac{(1-2x)^j}2+q(1-2x)^{j+1}\right)dx.
$$

The first integral is $1/24+q/3$. In the second, put $y=1-2x$. Integrating powers of $y$ gives $1/[4(j+1)]+1/[8(j+1)(j+3)]$. This is where the $j+3$ in the response comes from.

The last two terms of $B$ come from subtracting the cost of the fixed weight. In the two power calculation $B_2(t)=19/27+(991/3240)t-(133253/1555200)t^2$. Its maximum occurs at $237840/133253$. No further change to $t$ alone can help.

| Powers used | Best $t$ | Maximum |
|---|---|---|
| 1, 2 | 237840/133253 | 130144/133253 |
| 1, 2, 3 | 1902720/1065619 | 1040867/1065619 |
| 1, 2, 4 or 1, 2, 3, 4 | 3329760/1864813 | 1821503/1864813 |

The gain over the first row is $26516187/248491926689$, about 0.0106708445 percentage points. Under the site's RH foundation the bound holds asymptotically on both $(T,2T]$ and $(0,T]$. It allows an arbitrarily small loss for all sufficiently large $T$.

## 2. Why does a useful cubic get zero weight?

Remove from a new test $j$ everything its predecessors $S$ already measure. Put $v=D_{S,j}$ and $u=D_{S,S}^{-1}v$. The remaining squared length is $s=D_{jj}-v^\top u$ and the missing response is $r=\Delta_j-u^\top\Delta_S$. Solving the last row after eliminating the old variables gives the new coefficient $r/s$. The gain at fixed $t$ is $r^2/s$.

| Earlier powers | New power | $s$ | $r$ | New coefficient |
|---|---|---|---|---|
| 1, 2 | 3 | 1/120 | $t/1920$ | $t/16$ |
| 1, 2 | 4 | 6/175 | $3t/2800$ | $t/32$ |
| 1, 2, 3 | 4 | 1/1050 | $t/33600$ | $t/32$ |
| 1, 2, 4 | 3 | 1/4320 | 0 | 0 |

The projection of $x^4$ onto the first three powers has coefficients $(1/5,-6/5,2)$. Giving the quartic weight $t/32$ therefore removes $2(t/32)$ from the earlier cubic coefficient $t/16$. The cancellation holds for every $t$. The last row's positive $s$ rules out linear dependence as the explanation.

## 3. Why does the same answer extend past degree four?

Regard the row number $j$ as a variable in the rational formulas. The response has denominators $j+1$ and $j+3$. After cancelling common factors, the column for $x^3$ is the only one with a term proportional to $1/(j+2)$. There is nothing on the response side to match it. Any identity covering all rows must give that column weight zero.

For the quartic, the term $4j/[6(j+3)]$ has coefficient $-2$ on $1/(j+3)$. In $\Delta_j$ that coefficient is $-t/16$. Their ratio forces $w_4=t/32$. Matching the remaining terms gives

$$
w_1=\frac43-\frac{349t}{360},\qquad
w_2=\frac{181t}{4320}-\frac49,\qquad
D_{j1}w_1+D_{j2}w_2+D_{j4}w_4=\Delta_j\quad(j\ge1).
$$

This last identity proves sufficiency even for a finite set of rows. The argument with denominators explains how to find it. For a polynomial $p(x)=\sum c_i x^i$ with positive powers only,

$$
c^\top D c=\frac{(\sum c_i)^2}{12}+\left(\sum c_i a_i\right)^2+
\frac16\int_0^1 p'(x)^2\,dx.
$$

The integral is positive for every nonzero such polynomial. Thus the solution is unique on any finite set containing 1, 2 and 4. Extending by zeros solves every larger system. Every smaller set is contained in one of these extensions, so it cannot do better. This also covers changes of polynomial basis within the same span.

The exact ceiling for this hat, window, scale and family of ordinary detectors follows by completing the square.

$$
\frac{1821503}{1864813}-B_4(t)
=\frac{1864813}{21772800}\left(t-\frac{3329760}{1864813}\right)^2.
$$

At equality the weights in degree order are $(-741600,-689295,0,104055)/1864813$. The integer identity in `Arithmetic.lean` clears denominators for arbitrary $j$. The four actual rows and the two interval bounds use the full analytic development. General optimality above uses the displayed formulas for the ordinary family.

### What changes with a mark?

A marked test gives an extra weight to one factor in the detector. It has a different response. The archived matrix has 24 rows, seven ordinary powers including degree ten and 17 marked tests. Of the single additions to powers 1, 2 and 4 in that table, the largest numerical gain comes from `mk1 1 3`.

The rational integral calculation gives $a=-11/7680$ and $b=31/114688$. Subtracting the projection on the three ordinary tests leaves $s=4459409/624269721600$ and $r=-41t/7372800$. This would add $247107t^2/57080435200$ to the quadratic. Its vertex gives $4061265542324/4157771773255$ at $t=1484876171184/831554354651$.

At the historical baseline stage, that calculation needed Lean proofs connecting both integrals to the marked response in the harness; those proofs are now in [#349](../full-basis/README.md). Using all 24 rows gives a still higher numerical value. Neither calculation sets a ceiling for all marked detectors.

## 4. What information does each bound lose?

### Multiplicity counts

At each distinct location let $m$ be its multiplicity. Write $N=\sum m$, $L=\sum_{m\le2}m$ and $S_k=\sum m^k$. The slack in $3m\le 2m\mathbf1_{m\le2}+m^2$ is $m(m-1)$ through two and $m(m-3)$ thereafter. For positive integers it vanishes only at one and three. Thus $S_2/N\le1651/1250$ implies $L/N\ge2099/2500$.

Take 6,297 single locations and 401 triple locations. They give $N=7500$, $L=6297$ and $S_2=9906$. Both inequalities are equalities. This proves sharpness among permitted histograms. It leaves open which histograms zeta can realise.

More generally, for $p=L/N$ on singles and triples, $S_2/N=3-2p$ and $S_3/N=9-8p$. For the earlier bound, 390,432 singles and 3,109 triples meet caps $139471/133253$ and $158125/133253$ respectively. Even using both caps cannot force a strict improvement while this example is feasible. The detectors draw on information about nearby zeros that these totals discard.

### The finite model and Zeta23

In the finite analogue of the zero sums, write $(z^j+z^{-j})/2=a_j+ib_j$ for $0\le j<d$. A site on the line contributes a positive square. A reflected pair contributes $2m(aa^\top-bb^\top)/d$. Full column rank lets one read off one negative direction for each pair. Bareiss elimination counts positive, negative and zero directions with exact integer divisions.

With one site and a pair at radius $1+10^{-80}$, four coordinates give $(2,1,1)$. The constant test alone gives $(1,0,0)$. Coalescing the pair at radius one gives $(2,0,2)$ in four coordinates. A missing negative direction may reflect the choice of tests. A doubled site can also have the same rank as a single site.

Zeta23 supplies the actual counting definitions. The finite calculation supplies neither an estimate on the prime side nor control of the omitted zeros. Turning its rank information into a count with full credit for doubles would require an additional argument.

### Distance tables in the Delsarte linear program

[Note 000201](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit) compares distance tables allowed by linear inequalities with tables realised by binary codes. At relative distance one quarter the program's limiting rate rounds to 0.3496. Actual codes have a strictly smaller limiting upper bound. Oscillations in the distance counts separate the two.

Can a few moments recover the oscillation? At length eight and minimum distance two consider the feasible generating polynomials

$$
A=1+(z^3+6z^5+z^7)/16,\qquad B=1+(4z^4+4z^6)/16.
$$

Their difference $z^3(1-z)^4/16$ kills moments zero through three. Both have zero weighted count through distance two. Yet for a table $C$ the squared magnitude of

$$
\frac{256}{C(1)}\sum_{w=1}^8 C_w(1/3)^w(2/3)^{8-w}i^w
$$

is $200704/387420489$ for $A$ and $262144/43046721$ for $B$. No function of the retained statistics recovers this test on the whole feasible set. The example leaves open a richer projection and provides no transfer theorem from codes to zeta zeros.

## What could falsify the explanation?

| Test | Evidence | Scope |
|---|---|---|
| T1. Could rounding or a bug explain the gain? | Exact rational solves check positive pivots and residuals. Lean uses an explicit inverse and integrates the polynomial pieces. The verifier rejects three invalid dual certificates. | The numerical marked extension was subsequently given an analytic check in #349. |
| T2. Does the explanation survive a change of representation? | Projecting out lower powers and comparing denominators both give $w_3=0$ and $w_4=t/32$. The cleared equation holds at every positive index. | The fixed window and weight enter the response formula. |
| T3. Can an adversary keep the inputs and change the answer? | Singles and triples attain the moment floor. The finite pair vanishes from the constant test. Two feasible distance tables retain identical moments and different oscillations. | Each obstruction applies only to the statistics retained in that experiment. |
| T4. Which boundary is certified? | The square identity and positive integral fix the ordinary polynomial ceiling. The [replay guide](AGENT_CONTEXT.md) separates arithmetic, interval proofs and publication status. | A new window, different weight or verified marked response can change the optimisation. The unrestricted best asymptotic proportion remains open. |
