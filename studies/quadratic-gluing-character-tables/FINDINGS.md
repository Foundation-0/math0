# The sharp colour count for joining character tables

At a quadratic step, equality of $2^n-n-1$ bits decides whether two normalised integral tables on $2^n$ characters remain integral together. For every fixed first table, every pattern of agreements and disagreements occurs with some integral second table.

| Rank $n$ | Entries per half | Possible integral residue tables modulo $2^{n+1}$ | Minimum colours | Bits |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 1 | 0 |
| 2 | 4 | 16 | 2 | 1 |
| 3 | 8 | 32,768 | 16 | 4 |
| 4 | 16 | $2^{42}$ | 2,048 | 11 |

## Why individual residues still need full precision

Take the four entries $(1,1,1,1)$. Joining them to $(5,1,1,1)$ gives a constant Fourier coefficient of $12/8$. Both halves have integral coefficients. Joining the first half to $(5,5,5,5)$ gives coefficients $3,-2$ and zero elsewhere. The two second halves agree at every position modulo four.

At every rank $n\ge2$, adding $2^n$ at one chosen position preserves integrality of the half and spoils the join with its original. Adding four everywhere preserves the join and changes every residue modulo $2^{n+1}$. The saving comes from comparing products across entries.

## Where the result extends earlier work

- **N0.** The source gives a signed sum test at every rank, a product test at degree eight and a sufficient colouring by full residues. Earlier work on group determinants gives a necessary product congruence.

- **N1.** Products over the coordinate faces through the origin give a complete integrality test at all ranks. At degree sixteen this requires four products modulo eight and one modulo sixteen.

- **N2 candidate.** The relative product test works at every extra precision $k$. Inside one class the next bit has $2^n-n-1$ free positions for $k=0$, $2^n-1$ for $k=1$ and $2^n$ for $k\ge2$. Priority remains unverified.

The formal proof covers integer representatives at arbitrary ranks. Its application uses the point lattice results in the source. Which character tables come from abelian varieties remains a separate question.

## Independent checks

All 65,536 normalised tables of rank three modulo sixteen were tested. The rank four construction reached all 2,048 colours. Single changes at all 124 positions across ranks two through six broke the proposed joins. Each run passed 267,270 checks with identical output in three modes.
