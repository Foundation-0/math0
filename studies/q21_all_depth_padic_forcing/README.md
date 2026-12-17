# When two quadratic filters give three digits per depth

Ahraz Arifuddin

At step three and prime five with $m=n=1$ and $a=0$, the orders of the twice-filtered differences start $8,11,14,17$ from depth four. Change the step to eight and they become $4,5,6,7$. Both sequences follow from the same calculation once one keeps track of which fractional shifts survive the digit transfer.

Write

$$
 V(N)=\sum_{k=0}^N\binom Nk(-4)^{N-k}\binom{2k}k\binom{mN+sk}{sk},
 \quad \Delta_r=V(np^r)-V(np^{r-1}),\quad \Delta_0=0.
$$

Use falling binomials. Let $L$ shift back one depth and apply $Q_j=1-ap^jL+p^{2j+1}L^2$ first for $j=1$, then $j=2$, setting the first two slots (zero and one) to zero after each operation. Write $G=Q_2Q_1\Delta$.

**For every prime $p\ge5$, signed integer $m$, positive integer $n$ and $r\ge4$,**

$$
 v_p(G_r)\ge 3r-4
$$

holds under any of the following hypotheses.

* At step three use $a=p+1-\#E(\mathbb F_p)$ for $y^2=x^3+1$.
* At step four use the trace for $y^2=x^3-x$.
* For any $s\ge3$ dividing $p+1$ use $a=0$.

From depth five the bound gains $3v_p(n)$. Equality in the uniform bound occurs at every depth from four. At step twelve and prime five with $m=n=1$, **every integer trace fails** at all depths $4j+3$. Across arbitrary steps the best uniform slope is one.

The [proof](THEOREMS_AND_PEEL.md) starts with the four-digit loss, derives the two required transfer formulas and treats the exceptional denominators at 5 and 7. Section 8 gives the arbitrary-step test. Section 9 gives the exact criterion for the centre order $3r$, including the small primes. Section 10 gives the larger determinant filter when $3\le s\le p+1$ and $p\nmid s$.

The [consequences](FUTURE_BACK_UNLOCKS.md) include the now unconditional trace-zero staircase and a centre obstruction to slope four. The [earlier work](../bala-inert-harmonic-and-q21/README.md) proved the conditional recurrence and checked finite ranges. The contribution here is the transfer through second order, its all-depth consequences and the arbitrary-step obstruction. No literature priority is claimed.

## Reproduce the finite checks

Run in this directory with the standard library.

    sha256sum -c SHA256SUMS
    python3 -I -B verify_q21_forcing.py
    python3 -I -O -B verify_q21_forcing.py
    python3 -I -B -W error verify_q21_forcing.py
    sha256sum -c SHA256SUMS

The [certificate](Q21_FORCING_CERT.json) records 358 families at varying depths, the two exceptional rational differences, carry cycles, one Theorem 4 row and eight rejected mutations. Each table row specifies its prime, step, multiplier, starting index and trace. Outside the matched steps the sweep uses the formal zero trace, including at small primes.

A null order means zero at the recorded precision. The families include steps dividing $p+1$ at primes 11, 13, 17 and 23, to depth five or four.

The Theorem 4 row takes $p=7$, $s=5$, $m=n=1$ and the reduced $L$-polynomial of $y^2=x^5+1$ computed from point counts over $\mathbb F_7$ and $\mathbb F_{49}$. It finds the filtered order at depth eight equal to 16, which is $3r-4g$ with $g=2$.

It does not check that $\det(I-zM)$ equals that polynomial, and no depth above eight is run for it.

The finite checks include direct integer sums, a separate modular ratio evaluation and failure, equality and strict improvement across a complete Newton interpolation period. The all-depth results are written mathematical proofs.
