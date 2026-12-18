# A bound on the largest shifted prime for Erdős #273

**Result.** Every finite covering by distinct moduli of the specified form uses
a prime \(p>70\,000\). There is no restriction here on the LCM. This result
leaves the existence question open.

More precisely, every such covering satisfies at least one of these conditions.

* There is a modulus \(p-1\) with \(p>70\,000\) and largest prime factor at most 73.
* For some prime \(q\ge79\), the moduli with largest prime factor \(q\)
  have \(\sum_m 1/q^{v_q(m)}\ge1\). In particular there are at least \(q\) of them.

The proof uses successive changes of measure of the type in the
[distortion method](https://arxiv.org/abs/1811.03547), with a direct
positive-part estimate. All ingredients needed for this calculation are proved below.

## CRT coordinates

Use the full pool of 6,933 moduli \(m=p-1\) with \(5\le p\le70\,000\) prime.
A subpool could always be enlarged by arbitrary choices on the unused moduli.
Use the CRT on the LCM and expose prime-power digits in this order.

1. The two lowest binary digits together.
2. The lowest ternary digit.
3. All remaining binary digits together.
4. All remaining ternary digits together.
5. For each prime \(q\ge5\) dividing the LCM, in increasing order, its full digit block.

Initially each coordinate is uniform and independent. In any block used by
a congruence, the congruence specifies a prefix (starting from the least
significant remaining digit), having uniform probability \(1/w\) with
\(w\) a positive power of the block prime. The product of the block
denominators is \(m\). Assign a modulus to its last used block \(j\),
with denominator \(w_m\) there and earlier denominators \(h_{mi}\),
where \(h_{mi}=1\) for unused blocks.

Use a parameter \(\delta_j\) for each block. For the first four it is
\(0,0,1/4,0\), respectively. For the next seven it is specified by

| \(q\) |5|7|11|13|17|19|23|
|---|---:|---:|---:|---:|---:|---:|---:|
| \(q^2\delta_j\) |11|16|59|84|158|231|394|

For the rest it is \(\lfloor4q/5\rfloor/q\). Put \(r_j=1-\delta_j\).
In every case \(r_j>0\) and \(r_j\) times the block prime is at least one.

## Mass removed

Start with unit mass. Given surviving earlier coordinates \(x\), let
\(\alpha(x)\) be the uniform fraction of the next block forbidden by
the classes assigned to it. Give each allowed value its uniform probability
divided by \(\max(1-\alpha(x),r_j)\) and forbidden values zero.
This transition has mass at most one and the fraction lost at \(x\) is
\((\alpha(x)-\delta_j)_+/r_j\), where \(t_+=\max(t,0)\).
Writing \(I_{mi}\) for the earlier prefix tests,
\[
 \alpha(x)\le B(x)=\sum_{m\text{ assigned to }j}
                 w_m^{-1}\prod_{i<j} I_{mi}(x_i).
\]
Each earlier transition gives any specified prefix of denominator
\(h>1\) mass at most \(1/(r_i h)\).

We can bound the integral of \((B-\delta_j)_+\) under these
subprobability transitions by replacing the earlier tests with
\[
 J_{mi}=\mathbf1_{U_i\le t_i(h_{mi})},\qquad
 t_i(1)=1,\quad t_i(h)=1/(r_i h)\quad(h>1),
\]
where the \(U_i\) are independent uniform on \([0,1]\).
Here is a direct argument. Integrate the earlier blocks in reverse order,
fixing any still earlier values and the already replaced uniforms.
The objective at this step is \((\sum c_m I_{mi}-b)_+\) with
nonnegative coefficients, including possible constant tests.
If the positive region has transition mass \(u\), its integral is at most
\[
  \sum c_m\min(u,t_i(h_{mi}))-bu
  =\int_0^u (\sum c_m J_{mi}-b)\,dU_i
  \le\int_0^1 (\sum c_m J_{mi}-b)_+\,dU_i .
\]
This handles dependence of a transition on earlier digits and also its
possible mass deficit. Repeating proves the claimed bound.

Thus block \(j\) costs at most
\[
 D_j=\frac1{r_j}\,\mathbb E\left[
   \left(\sum_{m\text{ assigned to }j}\frac{\prod_{i<j}J_{mi}}{w_m}
                  -\delta_j\right)_+\right].
\]
If \(\sum D_j<1\), positive mass survives on residues outside every class.

## Computation

Run `python3 -I -B exact.py` and `python3 -I -B check.py` here.
The logs record the two implementations. Run `sh parity.sh` to compare
the three interpreter modes against each log.

* `exact.py` factors by trial division. It keeps the digit blocks separate,
  labelled −4 through −1 for the first four. In each variable, consecutive
  differences of the sorted nested-test probabilities give integer
  frequencies after clearing denominators. It sums the weighted positive
  part recursively over all variables with memoization and an exact zero
  test. The exact sum is
  \[
  \frac{65749792161243645428589145565404822493403621171108961}
       {65805308377802504901701335940005006727607853056000000}<1.
  \]
* `check.py` sieves the primes and uses largest prime factors, labelling the
  first four stages 1 through 4. It combines the two old blocks for a
  given prime when evaluating a later stage. This works because as the
  required valuation increases the tests remain nested. Their probabilities
  multiply between blocks, giving \(1/2^a\) for \(a=1,2\),
  \(4/(3\cdot 2^a)\) for \(a\ge3\), and \(1/3^a\) for any
  ternary requirement. It branches by the least remaining prime, applying
  linearity of expectation once the positive part is certain to be linear.
  All divisions of scaled expectations round up. The resulting sum is at
  most \(999156356562614/10^{15}<1\).

For the dichotomy, suppose both conditions fail. The subpool with largest
prime factor at most 73 uses only primes up to 70,000, so choose an
uncovered residue for that subpool. If necessary extend it arbitrarily
on unused low-prime coordinates. Expose all remaining prime coordinates
in increasing order, beginning at 79. At each such prime the second
condition's failure means that even the sum of the forbidden fractions
is below one. Hence an allowed lift exists at every stage. This contradicts
coverage by CRT.

The calculated surviving **mass** belongs to a modified measure. It does
not give the same lower bound on uniform uncovered density.

## A weighted condition without a bound on the primes

Write
\[
 W(m)= (4/3)^{\mathbf1_{8\mid m}}
       \prod_{q\mid m,\ q\text{ prime},\ q\ge5} r_q^{-1}
\]
where \(r_q\) is the retention parameter for the whole block of prime
\(q\), with the schedule above extended to all primes. In every covering,
\[
 \sum_{m:\,m+1>70\,000}\frac{W(m)}m
 \ \ge\ \frac{843643437386}{10^{15}} .
\]
Indeed, enlarge the system to include the entire baseline pool, and use
the combined LCM for the block procedure. The extra digits have no effect
on the earlier test probabilities for the baseline. In each rearranged
expectation use \((x+y)_+\le x_++y\) for the contribution \(y\ge0\)
from all extra moduli. For one extra modulus the expected product of tests
is the product of their individual probabilities, by independence across
blocks. Dividing by its last-block denominator and last-block retention
gives precisely \(W(m)/m\). The displayed inequality follows from the
ceiling-arithmetic bound and the need for all initial mass to be lost.

## Unbounded powers of the first seven primes

**Second result.** Some prime at least 19 must divide the LCM, even if
the exponents of all smaller primes are unrestricted. In fact there must
be a prime \(q\ge19\) whose group with largest prime factor \(q\) has
\(\sum_m q^{-v_q(m)}\ge1\), by the same lifting argument.

To see this, first consider only moduli supported on
\(2,3,5,7,11,13,17\). Apply the weighted estimate to a different baseline,
consisting of all 2,602 admissible such moduli \(m\le10^7\).
For the extra moduli bound their total contribution by **all** even
17-smooth integers above this cutoff, regardless of primality. The
convergent weighted series for all even 17-smooth integers, including 2,
is
\[
 S=\sum_{m\ \text{even},\ 17\text{-smooth}}\frac{W(m)}m
 =\frac{13}{8}\prod_{q\in\{5,7,11,13,17\}}
    \left(1+\frac1{r_q(q-1)}\right).
\]
The factor for the binary powers is
\(1/2+1/4+(4/3)\sum_{a\ge3}2^{-a}=13/12\), and the factor for the
ternary powers is \(3/2\). Remove every term with \(m\le10^7\)
from \(S\), including 2. This yields an upper bound on the extra
contribution. Adding it to the baseline loss gives a sum strictly less
than \(998967/10^6\). The same comparison holds for every finite system,
since using a larger number of digits leaves the baseline estimates intact.

For this result run `python3 -I -B smooth.py` (trial division, recursive
smooth enumeration, exact integration via `exact.py`) and
`python3 -I -B smooth_check.py` (sieve, iterative enumeration,
upward-rounded integration via `check.py`). Their logs report the exact
tail and the loss estimates. The two calculation paths share no source.
