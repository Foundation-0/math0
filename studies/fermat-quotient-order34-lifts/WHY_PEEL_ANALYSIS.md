# Why a moving step can lift when the fixed step stops

Ahraz Arifuddin

The notation and equation numbers are those of [the proofs](THEOREMS.md).

## From the observations to the integer identities

| Level | Height and fourth digit | Surviving indices and the count | What transfers |
|---|---|---|---|
| 0 | At 3967 the orders are $3,2,2,\ldots$. At 17 they are $2,3,4,4,\ldots$ for step ten. | At 13 a fourth factor occurs at 424 even though none occurs in $13\le s<169$. | At step three the exceptional prime 3109 gives order exactly two. |
| 1 | The linear term can either cancel the next constant digit or supply the first nonzero digit. | A step in a fixed first class still has two free digits in (3). | One must evaluate the second polynomial at the actual argument. |
| 2 | After removing $p$, only two further digits are needed. At an ordinary prefix the terms from positive carries first enter at height one and then at height two. | A nonempty first support is a segment of multiples of $d$. Its length depends on $r$ and $d$. | The argument is $p^h-1$. The depth of the original difference stays one. |
| 3 | A positive remainder $t$ contributes order $h-v_p(t)+v_p(n+1)$. This also bounds the last unstable height. | The full carry indices with $p\mid b_j$ have a common valuation whenever they are positive. This gives the single jump in (6). | Complete unit blocks disappear to the first two digits after division in the interior. The paired endpoint requires an additional digit. |
| 4 | Multiples of $X$ telescope to $n+1$. Among the remaining factors only the top layer of denominators contributes to the linear correction. | Equality of two fractions follows because the numerator of their difference after cross multiplication is forced to vanish. | The ratio of adjacent factorials on units gives the same product as the Morita recursion. A lag in height changes its argument. |
| 5 | The exact identity $\binom{X+b-1}{b}=(X/b)\prod_{i<b}(1+X/i)$ with $i\ge1$, and pairing $i,p-i$, settle the local digits. | A multiple of $p^{h+1}$ of absolute value below $p^2$ is zero. The remaining root count is division in the prime field or completion of a square. | A shift fixes a constant. Every filter considered below has value one modulo $p$ on that constant. |

The last unstable height in (7) is a finite maximum because the terms with unit carry index vanish from the middle interval and the others equal one there to the required precision. Comparing residues at its last height keeps a late cancellation. A bound on the first possible stable height alone would miss this distinction.

## Five neighbouring calculations

### Vary the step and height separately

At $(7,347)$ the order is at least four at height one, exactly three at height two and one thereafter. Here $347=4+7\cdot49$. At height one the index parameter $z$ is seven. At height two it is one. At height three the support is empty. Keeping $d,r$ fixed while changing $h$ generally changes $s$. In contrast, for $s=5^{80}+1$ the successive first tests at a fixed step remain true through height 79 and all fail from 80.

### Recover the missing quotient digit

For the prefix product $P_{j-1}P_{sj}$ let $l=H_{j-1}+H_{sj}$ and $J=J_{j-1}+J_{sj}$. As a formal series with $p$ replaced by $x$, the logarithm starts with $-xl-x^2J/2$. The product itself starts with $1-xl+x^2(l^2-J)/2$. The cross term $l^2/2$ comes from exponentiating. Two is a unit and the quotient $(S-8q)/p$ is the division which exposes a new digit. This formal calculation uses only degrees zero through two, so it also holds at three.

At a fixed prefix write $q=q_0+pu$. After fixing $q_0$ at the first hit, the second test translates by $-8u$. This is invertible at every odd prime. Hence $L$ determines exactly one requested next digit for the stable test, and $L-B$ determines one at height one. The 36 misses compare those requests to the actual digit. No independence between different steps is available from the translation.

### Separate constant, linear and quadratic contributions

For $(p,d,r)=(13,2,3)$ the constant and linear parts at $z=2$ sum to 234. The quadratic contributes 104. Their sum is $2\cdot169$. Deleting the quadratic destroys the fourth factor. At height two the same class has polynomial $75+52z$ modulo 169, so every step in it fails the third test. The extra term at three in the complete blocks has its own check, $\binom53=10$ modulo 27.

### Follow the cancellation at 3109

The [Morita calculation](../bala-morita-depth2-odd-doubling/EXPOSITION.md) has exactly the same unit factor. For integer $m\ge0$ its ratio recursion contributes $(pm+i)/i$ on units and one on multiples, giving our unit product term by term. For general $m$ the remaining factor is $R_b(m)=\binom{m+b}b$. This identifies the finite products directly, and the polynomial formula continues to $m=-1$.

At $p=3109$, $s=3$ the upper bucket of the lower half sums to zero modulo $p$. The first polynomial is therefore identically zero. It equals the constant $-8q+\sum_{j\le M}w_j$ plus $m\sum_{j\le M,\ 3j\ge p}w_j$. The second polynomial has degree at most two. The lower half contributes degree at most one from $R_b$ and one from $mH_u$, and the upper half already has a factor $p$ and $b\le2$. The endpoint vanishes at this precision by complete blocks. Evaluations at $0,1,2$ give $0,1278,850$, determining $2256m^2+2131m$ modulo 3109. At $m=-1$ this is 125. Every $p^h-1$ therefore gives order two. The vanishing of a first bucket cannot imply a third factor.

### Compare the two shift directions

For $V(N,m)=\sum_{j=0}^N(-4)^{N-j}\binom Nj\binom{2j}j\binom{mN+sj}{sj}$ the exact common input is $V(p,m)-V(1,m)$. Here $m=p^h-1$. In the [depth recurrence](../bala-inert-harmonic-and-q21/README.md) a backward shift changes the scale $N$ while holding $m$ fixed. In the [factorial valuation calculation](../../projects/p2-legendre-carry-faulhaber-walls/README.md) the same counting of multiples gives $v_p(n!)=\sum_i\lfloor n/p^i\rfloor$ for $i\ge1$. This explains the upper-half factor in $W_j$. A loss at degree $p$ in a filtered expansion has another hypothesis, namely that the filter acts on the scale variable.

To test replacing the depth shift by the height shift $L$, take $p=5,s=3$. By (2) the whole sequence is $15\bmod25$. Both

$$
(1-5^3L)(1-5^4L),\qquad (1+5^3L^2)(1+5^5L^2)
$$

preserve this residue wherever all lags exist. These are the linear product through $K=p-1$ acting on differences and the two quadratic factors at trace zero. The verifier applies both to six consecutive heights. Each output has order one. More generally each product is one modulo $p$ at $L=1$. This excludes transporting a growing valuation bound by identifying the two shifts. It says nothing against the original bounds with their original depth variable.

## Scope of verification

The product identities, degree bounds and the uniform height argument are written proofs. The certificate supplies the exhaustive finite counts, independent factorial evaluations and the altered predictions rejected by the examples. The checks at 3109 verify the coefficients by interpolation after the degree argument. The shift counterexample uses an actual nonzero residue. Neither the number of missing prime classes outside the scan nor their density has been determined.
