# When prime reciprocals stop changing the sum

Start with zero and visit the primes in increasing order. Round $1/p$ to the nearest binary32 number and then round its sum with the previous accumulator to binary32. Both operations break ties towards the even significand. The denominator $p$ is an exact integer in this experiment. There is no regrouping of terms.

The last increase occurs at $p=8388593$. The next prime, $8388617$, is the first to leave the accumulator unchanged. It is the 564,164th prime. The accumulator now reads

$$
A=\frac{6391287}{2097152},\qquad
\text{binary32 word }\mathtt{0x40430bee}.
$$

This happens **before** the loss of consecutive integer representability at $2^{24}$. The spacing of the accumulator matters. Since $2<A<4$, the next binary32 number is $A+2^{-22}$. At the first unchanged addition the rounded reciprocal is $33554396/2^{48}$, strictly below the midpoint increment $2^{-23}=33554432/2^{48}$. Positive reciprocals decrease, and nearest rounding is monotone. Induction therefore keeps the accumulator at $A$ for every subsequent prime.

The first prime above $2^{24}$ is $16777259$. Its rounded reciprocal is $16777173/2^{48}$. If we first round the denominator itself to binary32, the tie goes to $16777260$, and the rounded reciprocal becomes $16777172/2^{48}$. Both increments are too small. Rounding the denominators before division leaves the earlier plateau unchanged too, since all denominators up to its onset are exactly representable and conversion is monotone.

## Two integer calculations

The [generator](../binary32.py) sieves through $16777259$ and performs all 1,077,872 additions, including 513,709 unchanged steps. In this range every non-zero operand and result is normal. Put $k=23+\lceil\log_2 p\rceil$, calculated from the bit length of $p-1$. The reciprocal has its leading bit at position $23-k$. Round $2^k/p$ to the nearest integer, breaking ties towards even, to obtain the significand. As $k\le48$, the rounded term is an integer multiple of $2^{-48}$. In these units the addition is exact before rounding. If its integer result has $b$ bits, round to a multiple of $2^{b-24}$.

The verifier sieves odd candidates separately. It keeps the accumulator in units of $2^{-24}$ and explicitly selects the spacing from the intervals $[1/2,1)$, $[1,2)$ and $[2,4)$. For odd primes the reciprocal significand cannot be a half-integer. This permits a direct integer quotient for the reciprocal, followed by nearest-even rounding of a rational number for the addition. The verifier stops updating at the first unchanged sum and checks the strict midpoint inequality there.

## How much growth is lost?

The certificate includes the exact rational sum of the first 32 skipped terms. One calculation adds reduced fractions. The other uses the product of the 32 primes as common denominator.

For the entire prefix, put $D=2^{48}$ and $F(x)=\sum_{p\le x}\lfloor D/p\rfloor$. Only the term for 2 is integral before taking the floor, so for $x\ge3$,

$$
F(x)<D\sum_{p\le x}\frac1p<F(x)+\pi(x)-1.
$$

At the final prime the lower and upper numerators are 864,986,463,978,694 and 864,986,465,056,565. The frozen sum has numerator 857,824,020,135,936 over the same denominator. Thus even the lower bound exceeds the frozen value. The verifier computes the upper numerator independently by summing ceilings.

The full calculation adds all 1,077,872 reciprocals as a single fraction. A balanced tree joins disjoint sets of primes by replacing $a/b$ and $c/d$ with $(ad+bc)/(bd)$. Every pair is already reduced. Indeed, modulo a prime $p$ dividing $b$, the new numerator reduces to $ad$, which is non-zero because the first fraction was reduced and $p$ does not divide $d$. The same reasoning applies to every prime dividing $d$.

The resulting numerator has 24,197,169 bits and the denominator has 24,197,167. The calculation checks the enclosure by cross-multiplication and compares the full fraction directly with $A$. The [two records](../data/prime-sum.txt) give the component, its bit length and the SHA-256 digest of its unsigned big-endian bytes without leading zero bytes.
