## The minimum-48 cover

The inputs are [Zhao and Bi’s node table, axis orders, CNF and LRAT proof](https://github.com/Naszt/covering-system-papers/tree/46a5adeb6056beb03b9e2d354ee0f158590237b9/verifier/lean48). Throughout, digits are least significant first. A split at a prime reads one digit. An arrow at $p$ reads a run of $p-1$ digits and the first digit smaller than $p-1$, branching on the latter. An omitted branch is empty.

The verifier checks that no path returns to an axis after an arrow. Below 89, each path gives a product of singleton exponents and rays. For equal prime supports it checks that each pair of products has a disjoint coordinate. For each of the 70 outer terms the largest prime identifies the term. Stripping the axes in the given order leaves a set of residual nodes. At each fixed depth and each ray the code rejects repeated nodes before taking the union. Fixed depths and rays do not overlap, and the residual nodes omit the stripped prime. The final set consists of the unit alone, so two paths with the same exponents would have coincided at every step.

For each prime, order the distinct ordinary prefixes before its arrows by length and then lexicographically. With $s$ such prefixes retain $491s$ arrow levels starting at zero. For prefix $w_j$ and residue $d$ modulo 491, add the class with that residue and prefix $w_j$ followed by $491j+d+1$ copies of $p-1$ on the $p$ axis. The exponent intervals are disjoint and 491 is fresh. Every hit cut off by truncation is therefore caught by a completion class.

The recursive verification uses the ordinary prefix trie on each axis. At each terminal prefix, all arrows still waiting for an exit share the same next digit smaller than $p-1$. Branch once on this digit, independently on each axis. This accounts for every nonnegative integer, hence every residue of the full LCM. The resulting symbols do not encode run lengths. The completion argument already handles a run exceeding the cutoff.

To check the pinned CNF, suppose an integer misses the root. Walk down every child at a sum and the selected child at a split or arrow. The unit is unreachable. A gate is true when at least one of its associated contexts is reached. The remaining variables are predicates of the single-axis symbols or the constant true. The choice of numbering is immaterial to soundness because each clause is checked under these meanings.

For each clause, restrict the symbols to those falsifying all its digit and run predicates. If a negative gate literal remains, consider each possible visit to that gate. The checker recursively verifies that such a visit forces the positive gate in the clause, or reaches the unit if there is no positive gate. At a sum one successful child suffices. At a split every compatible digit must succeed, with its symbol set restricted again. Symbols inconsistent with the prefix cannot occur on a visit. Clauses without a source gate must be automatic or require the root. This verified all 767,006 clauses on 19,404 contexts. Reverse unit propagation then verified 656,991 additions through the empty clause, excluding any missed residue.

With `ZB` set to the pinned `verifier/lean48` directory, run

```bash
python3 -I -B quotient48.py "$ZB"
python3 -I -B fibre.py "$ZB"
```

## A restriction on deleting the least class

Delete $22+48\mathbb Z$ and keep all other classes fixed. No family of distinct unused moduli at least 49 can repair this deletion if their prime factors lie among the primes up to 19, the prime 491 and any five further primes above 491. The exponents are unrestricted.

The masks in `fibre.py` specify a product of residue sets on the axes up to 19. On the original axes from 23 through 487 take the residue of $20680220950$ modulo $p^{10}$. At 491 allow residues 11 through 490. Every point is congruent to 6 modulo 16 and to 1 modulo 3. The checker collects the possible digits and lengths at each node with its ordinary prefix. Every relevant arrow exits within the fixed digits, so the completion classes, which require at least 12 continuing digits, miss the entire product. Recursing through the table allows only a hit of modulus 48.

For a hypothetical finite repair, take the uniform distribution on this product in the common period of the product, the old cover and the repair. Let $b_p(e)$ be the largest probability of any residue modulo $p^e$. The code counts prefix frequencies exactly. Beyond the prescribed depth every further digit divides the probability by $p$. The Chinese remainder theorem bounds a class modulo $m$ by $b(m)=\prod_{p^e\parallel m} b_p(e)$.

Sum these bounds over every modulus supported on the specified primes. The product of geometric sums is largest when the five further primes are 499, 503, 509, 521 and 523, since each contributes $p/(p-1)$. Remove the terms for $m\le48$. Also subtract $b(m)$ for the occupied moduli above 48 obtained by keeping just the first 16 levels of each arrow in the small-prime paths. The distinctness check justifies this subtraction. The remaining sum is below $941/1000$, so the union bound excludes a repair. This restriction leaves open changes to other classes and the use of additional primes.
