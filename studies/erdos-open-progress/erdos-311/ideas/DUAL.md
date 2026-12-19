# A seven-word obstruction for the six forms

**Conclusion.** In the relaxation below, all six inequalities hold simultaneously at the exact rational point
\[
 q=1.076085075281249685,\qquad c=0.8127213450919989 .
\]
Thus the main report's upper endpoint is within \(2\cdot 10^{-17}\) of a barrier for this specific argument. Increasing the number of consecutive records, the degree, or the number of exact cofactor levels cannot by itself reach 0.80 under the stated rules. This calculation imposes no lower bound on the actual Egyptian-fraction exponent.

## The relaxation

Take a geometric sequence of heights \(n_m=q^m\), indexed in both directions. Allow the idealized negative log error at height \(n_m\) to be \(c n_{m+1}\). The possible factors in a row are
\[
 X,\quad X-Y,\quad X-Z,\quad X-Y-Z,\quad X-Y+Z,\quad X+Y-Z,
\]
with most recent error \(X\), preceding error \(Y\), and third most recent error \(Z\). Charge each factor the upper bound on its absolute value from its oldest error. Count a saving for an ordinary zero of the leading label, and allow every form involving a wildcard to retain its pole. Take the prime number theorem main term for prime weights, so a normalized interval has weight equal to its length. No restriction from simultaneous realization by small rational errors is imposed.

A prime position \(p\) is born in \((n_{s-1},n_s]\). Its phase \(t=p/n_s\) lies in \((1/q,1]\). From birth until the height reaches \(2p\) its labels lie in \(\{0,2\}\). From then until \(3p\) they lie in \(\{0,1,2,3\}\). Before birth they vanish and from \(3p\) on they are wildcards. With the switch positions \(i=\lceil\log_q(2t)\rceil\), \(j=\lceil\log_q(3t)\rceil\), the three possible phase intervals, up to endpoints, are

|Phase interval|\((i,j)\)|
|---|---|
|\((1/q,q^{14}/3]\)|\((9,14)\)|
|\((q^{14}/3,q^9/2]\)|\((9,15)\)|
|\((q^9/2,1]\)|\((10,15)\)|

Indeed \(q^9<2<q^{10}\), \(q^{14}<3<q^{15}\) and the indicated cuts are ordered. 

## The dual witness

Write \(q=A/B\), \(c=C/D\) in lowest terms and \(U=6(A-B)B^{14}\), \(M=10^{21}U\). The following words carry integer masses \(m_w\), divided by \(M\) for probabilities. The first digit is the label at birth. Define
\[
 E=2(A^{15}-3B^{15})10^{21},\qquad
 T=3(A^{10}-2B^{10})B^5 10^{21}.
\]

|Row|Word|Mass|
|---|---|---|
|1|20202020231231|\(E\)|
|2|202020202312312|\(T-E-m_3-m_4-m_5\)|
|3|202020202313231|\(11271420296107884895\,U\)|
|4|222222202312312|\(287834507584034725068\,U\)|
|5|220222202312312|\(114792792275615204585\,U\)|
|6|202020202231231|\(53000371892085060623\,U\)|
|7|220220220231231|\(M-T-m_6\)|

All masses are positive. The three group masses divided by \(M\) equal the lengths of the three phase intervals divided by \(1-1/q\). Partition each interval into subintervals in the proportions given by its words. This assigns a single trajectory to every prime position, valid for all rows at once. It also shows that the two marginal moment constraints \(\mathbb E q^{-i}=1/2\), \(\mathbb E q^{-j}=1/3\) are met, which both oracles check separately.

At a fixed row \(m\), a position of age \(k=m-s\ge 0\) has normalized weight \((1-1/q)q^{-k}\). The conditional distribution of the birth phase is the same for each age. Write \(w_{-1}=w_{-2}=0\). For a form \(f\) let
\[
 S_f=\sum_w\frac{m_w}M (1-1/q)\sum_{0\le k<|w|}q^{-k}
  \mathbf1_{f(w_k,w_{k-1},w_{k-2})=0}.
\]
The allowed denominator cost in the relaxation, divided by \(n_m\), is \(1-S_f\). Since every form includes \(X\), the wildcard tail has zero savings. The required error contribution at this row is \(c r_f\) with
\((r_f)_f=(q,1,1/q,1/q,1/q,1/q)\) in the order above. Direct integer comparison gives
\[
 S_f+c r_f < 1\quad\text{for each of the six forms},\qquad
 2c(q+2)<5.
\]
Both Python checks verify slack greater than \(17/10^{18}\) in each of the six inequalities.

For any finite product of shifted rows with arbitrary multiplicities, add the inequalities with weights equal to multiplicity times relative row height. The relaxed assignment satisfies them all. In a common-cutoff calculation the extra primes above the row height have zero labels and yield automatic savings, giving the same cost. Taking a worst case over allowed labels at each position can only increase that cost. Extra rows or larger exponents inside these rules therefore cannot exclude this \((q,c)\). The same obstruction persists after replacing the wildcards by the full cofactor alphabets.

## Exact continuation at every higher cofactor level

Fix the last two ordinary labels of any word. Their values were expressed in halves, so multiplying by three expresses them in sixths. In the latter units, every new cofactor alphabet from height \(3p\) onward contains
\[
 \mathcal A=6 V_3=\{0,2,3,5,6,8,9,11\}.
\]
Indeed these are precisely the subset sums of \(6,3,2\), corresponding to the possible denominators \(p,2p,3p\). The rescaled preceding labels lie in \(\{0,3,6,9\}\subseteq\mathcal A\). Given a previous pair \(y,z\in\mathcal A\), choose the least
\[
 x\in\mathcal A\setminus\{0,y,z,y+z,y-z,z-y\}.
\]
There are at most six forbidden values and eight candidates. The new pair \((x,y)\) again belongs to \(\mathcal A^2\). This single recursion works for all subsequent levels and all six forms simultaneously. At each step the relevant integer differences are nonzero and have magnitude at most 22. They remain nonzero modulo every prime \(p>22\), where the denominator six is also invertible. Multiplication by three preserves all earlier zeros. Consequently the discounted tail savings are **exactly zero**, even when all labels are explicitly chosen and one tracks every cofactor level up to an arbitrary fixed depth.

This is a statement about the leading labels. In the prime number theorem calculation a fixed depth concerns primes comparable to the heights, for which the first-power reduction applies. The recursion does not require a compatible family of tiny real errors realizing those labels. New forms, higher prime digits, and arithmetic correlations tied to small real errors remain outside this obstruction.

## Discovery and verification

[stat.py](stat.py) searches by exact simplex and shortest-path pricing at a rational trial point. The four possible duration classes over the wider ratio interval in the main report are \((9,14),(9,15),(10,15),(10,16)\). Their total probability and two moments fix a line. The search tests the endpoints of the permitted portion. The normalization of each coordinate of a payoff column is \(S_f+c r_f\). A common integer scale clears every discount and every column entry. The generated matrix game suggests the weights and active paths. The search is diagnostic and no global optimum from the simplex is required. [poly.py](poly.py) reproduces the symbolic shortest-path calculation and rational crossing from the main report. The coefficients of each polynomial are stored in ascending order.

[make_dual.py](make_dual.py) writes [dual.json](dual.json). [by_integer.py](by_integer.py) keeps one integer scale and adds discounted hits in chronological order. [by_fraction.py](by_fraction.py) finds the phase intersections directly and evaluates retained costs backwards by exact rational arithmetic with tail value one. The first oracle also reconstructs the allowed sixths by integer subset sums and tests all 64 forbidden sets. The second enumerates all 512 triples of rational cofactor labels, evaluates the forms and verifies the least simultaneous nonroot for each pair. Neither imports any code from the generator, search, or other oracle. [verify_dual.py](verify_dual.py) checks both oracles in all three modes with 63 invalid inputs. The [log](verification.log) records 378 deliberate rejections and parity of output.

[Dual311.lean](lean/Dual311.lean) uses Lean 4.33.1 without Mathlib. The theorem `valid` proves membership in the ratio window, the pair inequality, word legality, total mass and both moments. Theorem `phases` proves the cut ordering and exact group lengths. Theorem `component` clears denominators in \(S_f+c r_f<1\) for every form. Theorem `obstruction` uses `sum_strict` to certify the inequality for every nonempty list with repetitions, which also permits positive rational weights by clearing denominators. Theorem `extension` supplies a single infinite continuation for every starting pair and all moduli above 22. It uses `transition_table`, `transition`, `safe_mod`, `stream_valid` and `rescale`. The interval interpretation, relation to shifted products and the scope of the relaxation are paper arguments. The [build and replay log](lean/verify.log) includes the axiom audit and successful fresh replay.

Run from this directory.

~~~sh
timeout -k 5 60 python3 -I -B stat.py
timeout -k 5 90 python3 -I -B stat.py 4
timeout -k 5 30 python3 -I -B poly.py
timeout -k 5 20 python3 -I -B make_dual.py
timeout -k 5 120 python3 -I -B -W error verify_dual.py
timeout -k 5 930 bash lean/verify.sh
~~~
