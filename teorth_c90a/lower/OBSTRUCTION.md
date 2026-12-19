# A bound on repairs of the Zhao–Bi cover

Remove the class $22+48\mathbb Z$ from the [Zhao–Bi construction](https://github.com/Naszt/covering-system-papers/tree/46a5adeb6056beb03b9e2d354ee0f158590237b9/verifier/lean48) and keep every other class fixed. **Any repair by new classes with pairwise distinct, previously unused moduli at least 49 must use a modulus at least 249001.** This restriction applies to the specified deletion. It leaves open both larger repairs and changes to the retained classes.

## A distribution supported on the gap

Work modulo a common multiple of the original LCM and all candidate moduli up to $B=249000=499^2-1$. First choose only the coordinates at primes through 491. Each of the 819 rows $(x_i,w_i)$ of `points48.txt` defines a product distribution, chosen with probability $w_i/W$, where $W=75499$. The boxes may overlap.

* At each prime through 11 fix the entire prime-power coordinate to that of $x_i$. Each seed is nonnegative, below $2^{36}$ and congruent to 22 modulo 48.
* For $13\le p<491$ choose the first digit uniformly in the allowed set defined below. At 491 choose it uniformly from 40 through 490. Choose all subsequent digits independently and uniformly.

In the tree, a plain edge with label $d$ reads the next digit $d$ in base $p$. An arrow reads a run of $p-1$ followed by the exit digit $d<p-1$. A node labelled 0 takes the union of its children. No child of an arrow tests that prime again.

The verifier checked each root branch starting below 13 for dependence only on primes through 11. Following the small digits gave exactly one hit per seed, at modulus 48. For each other root branch at $p$, exclude $p-1$ and discard an exit digit if any path below that exit matches the small digits, ignoring every further test at primes at least 13. This overestimates the possible hits. The recursive calculation unions child bitsets and intersects with the seeds whose next small digit matches the edge. Positions at primes absent below a child are immaterial. The run lengths on the fixed small coordinates are below the arrow cutoffs, since $x_i<2^{36}$.

Each closing class for a prefix $w$ on prime $p$ prescribes the low digits $w$ followed by at least one digit $p-1$. For $p\ge13$, discard the first digit of every nonempty prefix as well. For smaller primes the prescribed residue is $b=\mathrm{value}(w)-p^{|w|}$ modulo $p^k$, where $k\ge 1+d$ for digit $d$ modulo 491. The prefix check gave $-2^{36}<b<0$. Since $d\ge40$, we have $0<x_i-b<2^{37}<p^k$. This rules out every closing class. All the allowed sets were nonempty.

## Counting the possible repairs

Enumerating the original moduli through $B$ gave 83,402 including 48. For body classes it suffices to multiply along paths, trying each positive arrow exponent until the product exceeds $B$. The minimum arrow cutoff is 491 and $2^{491}>B$. The closing classes use their specified powers multiplied by 491.

There were 3,951 unused moduli $m\in[49,B]$ with all prime factors at most 491. Write $u$ for the part of $m$ supported on primes through 11 and $s_{i,p}$ for the number of allowed first digits at $p$ in box $i$. Any one class modulo $m$ has probability at most

$$
\frac1W\max_{r\bmod u}
\sum_{i\, :\, x_i\equiv r\bmod u}
\frac{w_i}{\prod_{p^e\parallel m,\ p\ge13}(s_{i,p}p^{e-1})}.
$$

Indeed, the small coordinates impose the displayed congruence, while each other specified prime power has probability either zero or the reciprocal of its factor in the denominator. The verifier rounded each summand upward to a multiple of $10^{-9}$ before maximizing. Summing the resulting bounds once per modulus gave at most

$$
\frac{70822191691284}{75499000000000}<1.
$$

So some choice of coordinates through 491 avoids all these additions and all retained classes. For each prime $q\ge499$ at most $\lfloor B/q\rfloor<q$ additions can have modulus divisible by $q$. Avoid their prescribed digits modulo $q$. The Chinese remainder theorem combines these choices to give a missed residue.

## Replay

Pass the directory containing the four Zhao–Bi data files to each script. The first script reconstructs the missed-point CNF and checks every reverse unit propagation step, the second tests the deletion and 19 other controls, and the third checks the weighted obstruction.

```sh
python3 -I -B audit48.py verifier/lean48
python3 -I -B controls48.py verifier/lean48
python3 -I -B obstruction48.py verifier/lean48
```
