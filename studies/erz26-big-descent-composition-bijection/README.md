# Big descents in permutations avoiding 123 and 132

Let $B_n(t)$ count these permutations by the number of adjacent drops of at
least two. Each entry has at most one larger entry to its right, since two
such entries in either order would complete a forbidden triple.

BinaryWord uses descending Lehmer codes. A one in the cut word selects the
largest remaining entry, a zero the second largest. The last entry is forced.
The same word specifies a composition by marking the gaps between parts.
For example, 010 gives (2,2) and the permutation 3412, with one big descent.

Pad the word with a one at each end. An original one contributes precisely
when it has a zero neighbour. Equivalently, sum the lengths of the runs of
ones, each capped at two, then subtract two. The transfer recurrence keeps
track of the unfinished run.

## Results and limits

For positive n, BinomialClosedForm gives the coefficient
$$[t^k]B_n(t)=\sum_{m=0}^{k+1}\binom{m+1}{k+1-m}\binom{n-1-m}{k},$$
where out-of-range binomial coefficients vanish. Recurrence derives the
order-three recurrence for the rows.

Write E for the contribution from permutations beginning with the maximum
and D for the remainder. The theorem `conditional_B` reduces log-concavity
to log-concavity of E and D and two shifted likelihood-ratio inequalities.
Lean proves log-concavity for sizes 1 through 12. The general case remains open
in this study.

Obstructions also treats the reciprocal of
$1-2x+(1-t)x^2+t(1-t)x^3$. Its eighth row begins 9, 28, 91.
Since $28^2 < 9\cdot91$, the certificate records `LC_c` as false.

## Reproduction

Lean 4.36.0 uses only Init for the proofs. Audit covers all 88 named theorems.
The Python standard library verifier runs 19 combinatorial and 32 binomial
checks. It enumerates permutations through size 9 and compositions through
size 13, and checks coefficients and log-concavity of B through size 250.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh Erz26BigDescent
python3 -I -B verify_erz26_bijection.py > /tmp/erz26-certificate.json
cmp certificate.json /tmp/erz26-certificate.json
sha256sum -c SHA256SUMS
```
