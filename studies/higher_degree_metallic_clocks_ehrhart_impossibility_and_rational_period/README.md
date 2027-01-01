# Higher-degree metallic clocks: Ehrhart impossibility in degrees 3, 4 and 5, and rational periodicity for 3722/2705

This study analyses greedy clock maps built from Multinacci Pisot units of degrees 3, 4 and 5, together with the rational greedy map of ratio 3722/2705. Every numerical claim is certified by one exact-arithmetic Python program that uses only integers and `fractions.Fraction`; no floating point is involved anywhere.

## Files

- `MANUSCRIPT.md`: the full mathematical write-up, with proofs and finite certificates.
- `verify_higher_clocks.py`: the verification program, standard library only.
- `SHA256SUMS.txt`: checksums of the three files in this directory.

## Results

- For each degree d in {3, 4, 5} a finite determinant formula counts the periodic points of the clock modulo every denominator q, and a second finite test decides exactly when the defect Delta_d(q) = P_d(q) - q^d vanishes.

- No eventual Ehrhart law exists in any of the three degrees: the defect admits no eventual quasi-polynomial, linear, quadratic or periodic law, because its zero set is not eventually periodic.

- The prime-power defect vanishes at every exponent: q = 3^e in degree 3 and q = 5^e in degrees 4 and 5. The collision exclusion behind this is certified by exhaustive finite searches, the longest ending at step 131 in degree 5.

- The number of residue vectors fixed at age pi(p) modulo p^2 equals p^(2d-r), where r is the carry rank. A census of all 303 primes through 2000 for the Tribonacci clock gives rank 3 everywhere except p = 2 (rank 2) and p = 11 (rank 1).

- A complete rank rule is proved for the metallic family X^2 - mX + 1, including the ramified cases at the primes 2 and 3.

- For the rational map with ratio 3722/2705 the denominator started at 1/2 grows without bound, yet positive periodic orbits exist: the strictly minimal positive period is 5, with one cycle each of least periods 5 and 6.

- Two proposed shortcuts are refuted: the rational fixed-point equation omits a factor b, and divisibility by a^k - b^k alone does not suffice for periodicity.

## Verification

Requires Python 3 (standard library only). From this directory:

```bash
python3 -I -B verify_higher_clocks.py
sha256sum -c SHA256SUMS.txt
```

The program prints `PASS` and exits with status 0.
