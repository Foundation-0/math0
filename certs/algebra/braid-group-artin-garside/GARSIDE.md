# Classical left normal form

`garside.normal(n, word)` computes $\Delta^p A_1 \cdots A_r$ from a signed
Artin word. The result is a pair `(p, factors)`. Each factor is the one-line
permutation of a proper simple braid, with values from 1 through $n$.
Right multiplication by $\sigma_i$ swaps positions $i,i+1$. Left
multiplication swaps the corresponding values. A simple braid is a
positive divisor of $\Delta$, uniquely determined by its permutation.
Its length is the number of inversions. Proper factors exclude the identity
and $\Delta$.

For example, in $B_3$ the commutator $\sigma_1^{-1}\sigma_2^{-1}\sigma_1\sigma_2$
has form `(-1, ((2, 1, 3), (2, 3, 1)))`. Its factors lift to
$\sigma_1$ and $\sigma_1\sigma_2$. Dropping the factor boundaries and
keeping just the product permutation would lose the repeated crossing.

## Correctness

1. Replace each inverse letter by $\Delta^{-1}(\Delta\sigma_i^{-1})$.
   The parenthesis is simple since the reversal has a descent at every
   position. Moving the inverse half-twists to the front flips indices
   $i\mapsto n-i$ once for each inverse half-twist to their right.
   Reading backwards makes the parity available at each letter.
2. For consecutive simple factors $A,B$, a generator $\sigma_i$ can start
   $B$ exactly when $B^{-1}(i)>B^{-1}(i+1)$ in permutation notation.
   It can extend $A$ to a simple braid exactly when $A(i)<A(i+1)$.
   These criteria follow from adjacent swaps changing inversion number
   by one. When both hold, replace the pair by
   $(A\sigma_i,\sigma_i^{-1} B)$ and omit any identity. This preserves
   the braid. The nonnegative integer $\sum_j j\,\ell(A_j)$ decreases
   by at least one, so the moves terminate.
3. Each move can affect only its pair and the neighboring pairs. The scan
   backs up one position and finishes with every pair left-weighted.
   In particular, a half-twist can only follow another half-twist, so all
   such factors join the initial power. The classical normal form theorem
   gives uniqueness for the remaining left-weighted sequence of proper
   simples. See [Garber, Theorem 2.3](https://imsarchives.nus.edu.sg/oldwww/Programs/braids/files/david.pdf#page=7)
   and [Lee and Lee, Lemma 2.5](https://arxiv.org/pdf/math/0506188#page=7).

`is_normal(n, form)` checks the permutation data and the inclusion of each
starting set in the preceding finishing set. `expand(n, form)` validates
the form and lifts each permutation by reversing a sequence of adjacent
inversion removals. This yields a reduced positive lift of each factor
and a signed Artin word for the entire form.
