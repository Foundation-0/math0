# Conditioning modulo 12 for Erdős #273

Every finite cover by distinct moduli \(m=p-1\), \(p\ge5\) prime, satisfies both conditions below.

* It uses a prime \(p>300000\). The [finite calculation](finite.log) excludes all 25,995 eligible moduli through this cutoff together, with loss bounded by \(11998389115398/12000000000000<1\).
* Some prime \(q\ge23\) satisfies \(\sum_{P^+(m)=q}q^{-v_q(m)}\ge1\), where \(P^+\) denotes largest prime factor. The [baseline](smooth.log) and [infinite smooth tail](tail.log) give loss below \(998/1000\) on all 19-smooth moduli with arbitrary exponents.

Neither settles existence. This refines the [base distortion calculation](../distortion/README.md).

## Argument

Enlarge any subpool to the finite test pool by assigning arbitrary classes to unused moduli. Use a common period with enough prime-power digits for every test. CRT gives independent uniform coordinates, beginning with \(x\bmod12\), then the remaining binary digits, the remaining ternary digits, and one block per larger prime in increasing order. Within a prime use least significant digits first.

Translate the class modulo 4 to zero and delete the classes modulo 4, 6 and 12. Let \(F\) be the surviving prefix set. At least six of twelve residues survive. Case A has six survivors including three even, case B has six with any other parity split, and case C has at least seven. Initial losses are at most \(6/12,6/12,5/12\), respectively.

For every later modulus let \(h_m=\gcd(m,12)\), \(q=P^+(m/h_m)\), \(w_m=q^{v_q(m/h_m)}\) and \(d_m=m/(h_m w_m)\). It specifies a prefix class \(C_m\) modulo \(h_m\), the first \(v_s(d_m)\) remaining digits in each earlier block \(s\), and a fraction \(1/w_m\) of its assigned block \(q\).

Use the retention rates \(r_q\) tabulated in main in [check.cpp](check.cpp), extended by \(\lceil q/5\rceil/q\) in the finite run. Set \(\delta_q=1-r_q\). At a surviving past let \(\alpha\) be the forbidden fraction of block \(q\). Give forbidden values zero mass and allowed values their uniform probabilities divided by \(\max(1-\alpha,r_q)\). This transition loses \((\alpha-\delta_q)_+/r_q\) of its incoming mass and gives any prefix of \(k>0\) digits mass at most \(1/(r_q q^k)\).

Bound \(\alpha\) by summing \(1/w_m\) over assigned classes passing earlier tests. Inside the positive part replace previous noninitial tests in reverse order by \(J_s(k)=\mathbf1_{U_s\le1/(s^k r_s)}\) for \(k>0\) and \(J_s(0)=1\) with independent uniforms \(U_s\). Indeed, fixing all other variables, the integrand is \((\sum c_i I_i-b)_+\) with nonnegative coefficients and indicator masses bounded by \(t_i\) (take 1 for constants). If its positive region has transition mass \(u\), the integral is at most \(\sum c_i\min(u,t_i)-bu\). This is the nested sum minus \(b\) integrated over \([0,u]\), hence bounded by its positive-part integral over \([0,1]\). Reverse order allows dependence on earlier values.

Write \(z_m=w_m^{-1}\prod_{s<q}J_s(v_s(d_m))\). Summing positive parts over \(F\) equals maximizing the untruncated sum over subsets. Thus loss at \(q\) is at most
\[
 \frac1{12r_q}\mathbb E\max_{S\subseteq F}
 \left(\sum_{m\text{ assigned to }q} z_m |S\cap C_m|-\delta_q |S|\right).
\]
A total below one leaves positive mass on uncovered residues.

## Evaluating the expectation

Bound each free intersection by \(c_h(S)=\max_a|S\cap(a+h\mathbb Z)|\). For each case check_prefix enumerates all applicable choices among the 72 initial placements and all survivor subsets. Only coordinatewise maximal vectors \((c_2,c_4,c_6,c_{12},-|S|)\) matter, since their coefficients are nonnegative. For \(q\le23\), eval uses the maximum over this list. Consecutive differences of the nested probabilities give the masses of the possible valuations. The recursion removes one prime at a time.

In the finite test for A, the program checks by permutation search that each prefix is equivalent to \(\{2,6,10,3,9,5\}\) under relabelling preserving congruence modulo each \(h\). On this model heavy fixes simultaneous projections for moduli \(10,30,40,60,100,150\) at 5, \(28,42,70,112,126\) at 7 and \(22,66,88,198\) at 11. For each placement it evaluates the subset maximum with these projections fixed and the others free. It averages over all valuations and only then takes the worst placement, since the actual projections stay fixed across valuations. Empty projections are dominated by any nonempty projection. The FIXED lines show both costs.

For \(q\ge29\), extend the prefix sum to all twelve residues and rearrange the independent modulo 4 and modulo 3 coordinates too. Full binary tests are nested with probabilities \(2^{-i}\) through \(i=2\) and \(2^{-i}/r_2\) thereafter. Full ternary probabilities are \(3^{-i}\) since \(r_3=1\). This follows by multiplying the independent nested tests for the initial and remaining digits. The scalar recursion computes this single positive part with the full tests. Once the remaining threshold is nonpositive, linearity applies.

## Smooth tail

The second run has baseline loss \(11893284753001/12000000000000\) or less on the 3,745 admissible 19-smooth moduli through \(10^7\). Each extra modulus contributes at most
\[
 \frac1m r_2^{-\mathbf1_{8\mid m}}\prod_{s\mid m,\ s\text{ prime},\ s\ge5}r_s^{-1}.
\]
Indeed \((x+y)_+\le x_++y\) for \(y\ge0\), and one can bound prefix incidence by \(12/h_m\), multiply by the old test probabilities and divide by final retention. Over all even 19-smooth integers, dropping primality, the weighted sum by geometric series is
\[
 \left(\tfrac34+\tfrac1{4r_2}\right)
 \prod_{s\in\{3,5,7,11,13,17,19\}}\left(1+\frac1{(s-1)r_s}\right).
\]
[tail.py](tail.py) subtracts the finite sum through \(10^7\) including 2 and checks the resulting total with rational arithmetic. A surviving residue for the smooth subfamily could be extended through every larger prime in increasing order if the displayed necessary condition failed, by the union bound in each new block.

## Reproduction

For \(r_q=a/b\) and \(M=\max w_m\) take integral coefficients \(bM/w_m\), threshold \((b-a)M\), and divide by \(aM\) at the end. Divisions of nonnegative expectations round upward on a \(10^{12}\) grid. The fixed-placement probabilities additionally round up on a \(10^{18}\) grid. The logged denominator includes the factor 12. The two recursions and the fixed-placement procedure belong to a single implementation.

~~~sh
set -e
g++ -O3 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o verify
./verify finite > finite.repeat
./verify smooth > smooth.repeat
python3 -I -B tail.py smooth.repeat > tail.repeat
cmp finite.log finite.repeat
cmp smooth.log smooth.repeat
cmp tail.log tail.repeat
~~~

