# A third factor at 3967 which disappears at the next height

Ahraz Arifuddin

At step 2152 the second digit is 1409. The height-one correction is 2558. They add to 3967, so the first height gains a factor of the prime which every subsequent height loses. The next digit is 493.

I wanted to know whether the 36 misses after 29 came from the shape of the carries. With larger steps even the indices which survive the first test can change with height. The useful restriction is that **all surviving indices give the same reduced fraction**. Once its denominator is fixed we need only a prefix of its multiples. Two more digits then reduce to a quadratic congruence.

For an odd prime $p$, integers $s\ge3$, $h\ge1$ and $X=p^h$, the order here means $v_p(\Delta(X))$ with

$$
\Delta(X)=4-2\binom{X-1+s}s
 +\sum_{j=0}^p(-4)^{p-j}\binom pj\binom{2j}j\binom{p(X-1)+sj}{sj}.
$$

The [proofs](THEOREMS.md) give the all-step test, the first stable height at fixed $s$, and the two height corrections to the [earlier prefix test](https://github.com/Foundation-0/math0/pull/145), which is still open.

The prefix criterion already merged is in [convex-pentagons-disphenoid-carry-walls](../convex-pentagons-disphenoid-carry-walls). The [analysis](WHY_PEEL_ANALYSIS.md) works through the operator comparisons. [Further questions](FUTURE_BACK_UNLOCKS.md) separate the finite search from questions about primes.

## The original range of steps

Among 1,546,798 pairs with $3\le s\le p$ at the 668 odd primes through 5000, 2,119 pass the first test for order at least two. Exactly four reach order three at any height.

| $p$ | $s$ | Order at 1 | Order at 2 | Order at every $h\ge3$ | First stable height |
|---|---|---|---|---|---|
| 7 | 4 | 3 | 3 | 3 | 1 |
| 17 | 10 | 2 | 3 | 4 | 3 |
| 29 | 8 | 2 | 3 | 3 | 2 |
| 3967 | 2152 | 3 | 2 | 2 | 2 |

The first 75,791 pairs through 1000 reproduce the 49 earlier hits. Above 29 all 36 of those hits miss both second-digit targets. Among the empty prefixes through 5000 only 1093 and 3511 pass the first test. Both have order two throughout.

## All steps, including arbitrarily many carries

For each odd prime through 1000 we count **distinct step residues** modulo $p^{h+1}$, $p^{h+2}$ and $p^{h+3}$ respectively, then sum the counts across primes. Each class contains infinitely many steps $s\ge3$. The columns use different periods. To compare successive columns at the same modulus multiply the preceding count by $p$ at each prime before summing.

| Height | Order at least 2 | Order at least 3 | Order at least 4 |
|---|---|---|---|
| 1 | 23,274 | 252,027 | 62,515 |
| 2 | 23,274 | 251,440 | 23,415 |
| Each $h\ge3$ | 23,274 | 251,440 | 633 |

For example $p=13$, $h=1$ and $s\equiv424\bmod13^4$ give order at least four, with equality at 424. Restricting instead to $p\le s<p^2$ gives 47 third-order pairs at height one among 49,269,250 pairs, no fourth-order pair, and order one throughout at later heights. No distribution law in the prime follows from these counts.

## Replay

Use Python 3.11 or later with the standard library. Each run recomputes the data and requires byte equality with [the certificate](CERT.json). Only an explicit `--write` regenerates it.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_fermat_quotient_lifts.py
python3 -I -O -B verify_fermat_quotient_lifts.py
python3 -I -B -W error verify_fermat_quotient_lifts.py
```

The [verifier](verify_fermat_quotient_lifts.py) compares the product expansion with ordinary binomials, stripped factorial tables and a separate interpolation of factorial blocks.

The verifier includes 15 negative controls that compare a wrong value with the true residue. It also runs 4 mutations that alter the step polynomial or `evaluate` in the code itself and require the checks to reject the result. The infinite statements have written proofs.

* `prefix.hits` gives $p,s,k$, target, $L,D,B$ modulo $p$, then $\Delta/p^2$ modulo $p^2$ at heights 1, 2 and in the limit, the constant order, first stable height and orders at heights 1, 2, 3.
* `steps.classes` gives $p,d,r$ followed by three triples of coefficients in ascending order for $\Delta/p^2\bmod p^2$ at heights 1, 2 and every height from 3. The quadratic coefficient includes its factor of $p$. Use $s=(a_hp^{h+1}+r)/d+zp^{h+1}$ with the least nonnegative solution $a_h$ from Section 3. The three triples determine every surviving step.
* `steps.by_prime` gives the prime, first count and successive pairs of counts for orders at least three and four in the same height order. `steps.square_lifts` records $p,s,\Delta(p)/p^2\bmod p^2$ in the strip above.
* `stable` records $p,s,t_*,a_*,h^*$. `replay` records $p,s$ and three independent residues modulo $p^4$. Each of the first 15 mutations gives the modulus, altered residue and correct residue. Each code mutation gives `rejected` and the label of the check that failed.
