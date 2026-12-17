# What the common part makes accessible

## At nine coordinates

The linear map
$$
(x,y,z)\longmapsto (z,y,y+z,y-z,x,x+z,x-z,x+y,x-y)
$$
over $\mathbb F_3$ gives 27 rows. The verifier checks all 2,925 triples. The one-column upper bound from twenty is thirty. [Kurz](https://arxiv.org/pdf/2310.13563) has already excluded 28, so the value is 27. A separate replay of that exclusion would have to cover two different deletion sizes. A smallest class in 28 has size eight or nine, leaving twenty or nineteen. The equal-margins simplification at eight is unavailable here.

For two columns with class sizes $a,b$ and intersection $r$, the common surviving part has $28-a-b+r$ rows in seven coordinates. Its cap is sixteen. The two new groups have sizes $a-r,b-r$. In particular an intersection larger than $a+b-12$ is impossible. One could choose the largest common part and keep both labels of every surviving row when joining the extensions. Swapping the two extensions needs an explicit convention when their sizes differ.

## What can transfer to other alphabets?

The Delsarte calculation in [the proof](THEOREMS_AND_PEEL.md) uses a character sum. Replacing $2$ by $q-1$ in the positive factor gives the $q$-ary Krawtchouk row. This part transfers to ordinary distance codes. The additional box row comes from a condition on triples. For three distinct symbols among $q$ letters, keep the letter of a fixed word and one uniformly chosen other letter in each position. At most one other word survives, so the row has kernel $(q-1)^{-d}$. At a differing position there are $q-2$ possible completing letters. The single missing-letter mask and its two-bit implementation are specific to three.

For the ternary pair relaxation alone, take $A_0=1$ and $A_i=\binom ni2^i/(2^n-1)$ for $i>0$. The binomial theorem applied to the generating function gives every positive-degree harmonic sum as $K_j(0)(1-1/(2^n-1))$. The box row is tight. This feasible point grows on the $(3/2)^n$ scale. The branch condition that escapes this relaxation is the identity of the third word in $B$ forcing a particular bit. Keeping that identity for a small labelled subset would give an intermediate relaxation to test against the 105 failing triples in the certificate.

## What can transfer to the moment estimate?

The improvement from $190/81$ to $377/162$ uses the possible prefixes of **all** other rows once the closest few are fixed. The largest remaining row estimate is the repeated support with three neighbours, where every further row starts with $202$. That prefix is at distance two from zero, so the whole tail cost enters with weight $1/9$. The estimate uses $1/2$ for that tail cost.

A trifferent code of length ten with 17 words reaches $h_x=679/2187$ in this case, and its tail cost is only $85/243$. To improve the constant, ask for a sharper bound on the row sum of the trifferent code formed by those tails and zero, which has size $m-3$. A constant below $377/162$ needs that bound proved.

To go further after that, classify the intersection of the growth events of two endpoints. Replacing either probability by an independent copy would require a proof.

The [partition and projection estimate](https://github.com/Foundation-0/math0/blob/d136c9a8c1d8bedb1695bf29c00e7558a5bbedac/studies/six-exact-thresholds/SECOND_PROOFS.md) still gives $2+o(1)$ with a different error, sharp for the specified rules. The private-pair construction there gives a lower barrier $2+2/27$ for the unpartitioned component majorant. Neither lower barrier is a lower bound on the actual moment. Its asymptotic supremum remains separate, as does the exponential growth rate of the code size.
