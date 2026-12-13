# Codes and the four functions inequality

The corpus has five Kraft records, four binary Huffman trees and two
Ahlswede–Daykin instances. The record name identifies the example. The
numeric fields specify the mathematical claim.

## Kraft–McMillan

A `kraft` body contains `D n used capacity feasible`, then `n` positive
lengths. If `feasible = 1`, it also contains `n` words. A word is an integer
written in base `D` with leading zeros up to its stated length. For example,
the integer 1 at length 3 represents 001. The bounds are $2 \le D \le 16$,
$1 \le n \le 64$, maximum length $L \le 60$ and
$L\lceil\log_2 D\rceil \le 120$.

Both verifiers recompute

$$
  U=\sum_i D^{L-\ell_i},\qquad V=D^L.
$$

The body must give `used = U`, `capacity = V` and `feasible` equal to
the truth value of $U\le V$. The Python verifier checks disjoint
descendant intervals at depth $L$. C divides longer words by powers of
$D$ and compares the resulting prefixes. These checks include repeated
words of equal length.

When $U>V$, the lengths exclude every uniquely decodable code. Indeed,
the Kraft sum raised to power $r$ counts ordered concatenations of $r$
symbols with weight $D^{-k}$ for length $k$. Unique decodability allows
at most $D^k$ strings of each length. The sum to power $r$ could then
grow at most as $rL$, ruling out a base above one.

The `binary_tight` record uses each length from 1 through 53 once and
length 54 twice. The `binary64` record adds one more leaf at depth 54
to this full tree. The impossible case has
$U=2^{54}+1$ and $V=2^{54}$.

## Huffman optimality and redundancy

A `huffman` body has `n scale L gap_low gap_high`, followed by `n`
probabilities, `n` lengths, `n` words and $n-1$ ordered pairs of child
IDs. Leaf IDs are zero based. Pair $j$, starting at zero, introduces
parent $n+j$ with left digit 0 and right digit 1. The limits are
$2\le n\le16$, positive probabilities summing to one and depths
from 1 through $n-1$.

The flattened child list in reverse order must give every nonroot node
once in nonincreasing order of weight, with siblings adjacent. Python
checks that order and reconstructs the codewords from the root. C checks
both minimum extractions at each merge and reconstructs parents from the
leaf words. Minimum extraction gives the same ordering since each new
weight is at least as large as both summands. Both verifiers match the
claimed average length $L$ with the weighted leaf depths and the sum
of merged weights.

For optimality, contract unary nodes and choose a deepest sibling pair.
Exchanging two leaves places the smaller weight at the greater depth
without increasing the cost. Hence some optimum has the two minimum
weights in that deepest pair. Replacing them by a single leaf subtracts
their sum from the cost. Induction proves the verified minimum choices
give an optimal binary prefix tree. Kraft–McMillan extends this optimum
to uniquely decodable codes, since feasible lengths admit canonical
prefix words by packing the longest intervals first.

The gap fields enclose $L-H_2(p)$ in bits. With positive `scale`
$s\le64$, both endpoints must coincide at $g$, each $sp_i$ must
be integral and

$$
  \prod_i (1/p_i)^{sp_i}=2^{s(L-g)}.
$$

Python compares that rational product to an integer power of two. C
factors the counts and checks all prime exponents. In particular,

| Example | Probabilities | Optimal length | Entropy | Gap |
| --- | --- | --- | --- | --- |
| `dyadic` | 1/2, 1/4, 1/8, 1/8 | 7/4 | 7/4 | 0 |
| `rational_gap` | 3/8, 1/3, 1/4, 1/24 | 23/12 | 7/4 | 1/6 |

The latter example has counts 9, 8, 6, 1 at scale 24. The factors of
three cancel because $9=8+1$, leaving $2^{42}$. Non-dyadic sources
in general can have irrational entropy. With scale zero the two other
records use outward bounds on $\log_2 p_i$ to certify a strictly
positive interval for the gap.

## Ahlswede–Daykin

A `fourfun` body contains `m lhs rhs` and four nonnegative tables
$a,b,g,d$, each indexed by bit masks in increasing order from 0
through $2^m-1$, for $1\le m\le5$. Each record checks every pair of
subsets and both totals in the four functions inequality

$$
 a(S)b(T)\le g(S\cup T)d(S\cap T),\qquad
 (\sum a)(\sum b)\le (\sum g)(\sum d).
$$

The modular example checks all 16 comparisons and gives equality at $625/36$. On three elements let
$\mu(S)=2^{\binom{|S|}{2}}$, take $a,b$ as its restrictions to sets
containing the first or second element respectively, $g$ as its
restriction to sets containing both and $d=\mu$. All 64 local
comparisons hold and the resulting strict comparison is $169<180$.
These are finite witnesses for the inequality.
