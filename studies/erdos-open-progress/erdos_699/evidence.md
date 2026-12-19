# Statement and discussion audit

The statement on [erdosproblems.com/699](https://www.erdosproblems.com/699) reads:

> Is it true that for every $1\leq i<j\leq n/2$ there exists some prime $p\geq i$ such that\[p\mid \textrm{gcd}\left(\binom{n}{i}, \binom{n}{j}\right)?\]

The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/699.lean) has the same quantifiers and integer division. Rows below 4 have no admissible pair. The small-index proof covers 1 and 2, including equality \(p=i=2\). For \((28,5,14)\) the gcd is 1080 and its only eligible prime is 5. The [direct check](controls/direct.log) and [Legendre check](controls/legendre.log) find identical sets of eligible primes at all 328,350 triples through \(n=200\).

## Full forum inventory

The thread showed nine posts at the time of reading, plus one deleted post, two proof claims with three replies, and one exposition. Cross-reference the [thread](https://www.erdosproblems.com/forum/thread/699) and [claim archive](https://www.erdosproblems.com/forum/thread/699/proof-claims).

| Post | Relevance |
|---|---|
| 8023 | Del Pin gives the size criterion involving \(\binom{2j}i\) versus \(\binom ji^2\) and a limitation of this approach. |
| 8080 | Bloom restates the criterion and its limitation for proportional indices. |
| 8092 | The small-prime upper bound and terminal-prime observation give useful ranges for \(j\). The reported gap tables are unnecessary for the computations here. |
| 7857 | Bloom's divisibility transfer applies to the part supported on primes at least \(i\). |
| 6082 | The capture contains only a deletion marker. No original text was available. |
| 6123 | A prime between the indices need not divide the second binomial. This is why carry comparisons are imposed for the column. |
| 6379 | Bloom reports an invalid proof and mismatched formalization. No inference relies on it. |
| 2782 | Cong's reported searches and strict-threshold exceptions inform the controls. |
| 2791 | Sothanaphan requests shareable code. |
| 2803 | Cong links the Rust code. The submitted searches here were implemented separately. |
| Claim 86 and reply 7856 | The accepted cases are \(j\le3i/2\) or \(n=2j\). Bloom explains the first one, also in the exposition. |
| Claim 141 | Van Doorn and Rocca report reduction to the cubic case and ineffective finite exceptional sets. |
| Replies 8175 and 8216 | Subsequent bounds for large indices and reported refinements of the cutoff. Neither identifies an empty exceptional set at every index. |

The [Plasma research guide](https://erdosproblems.ai/wiki/research/erdos_699) and [claim register](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0699/claims) report exclusions for 7 and all indices from 9 up, subject to the review status there. The finite result here does not depend on accepting those exclusions. The conditional use of rational abc in the [index-three guide](https://erdosproblems.ai/wiki/research/erdos_699/remaining/index_three) is not invoked.
