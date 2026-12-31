# Why quotient tests agree and where they separate

A digit can disappear on reduction, a state can disappear from a history and a level can disappear from a filtration. The same question is useful in each case. Which inputs became indistinguishable, and does the next operation still distinguish them?

## T1. Why these examples look similar

The examples were selected for finite verification. A table rank, a count of states and a list of weights can all be computed with integer operations. This selection explains some of the similarity. It gives no reason to identify the three outputs.

A quick test is to remove the name of the subject. If a proposed defect only says that a computation lost information, it still lacks a comparison map. For instance, reduction modulo two is many-to-one and preserves addition exactly. Choosing representatives and adding them introduces an error at the very same pair of inputs.

## T2. What the comparison actually proves

Given a surjection $u:X\to Y$ and an output $h:X\to Z$, the rule $H(ux)=h(x)$ exists precisely when $ux=ux'$ implies $h(x)=h(x')$. Necessity follows by applying $H$. Sufficiency follows by defining $H$ from any representative. For linear maps this is the inclusion $\ker u\subseteq\ker h$.

Three transfers retain enough structure to go further.

| Retained data | Calculation | Extra conclusion |
|---|---|---|
| B1. The multiplicative section modulo $p^2$ and projectively distinct linear probes on $\mathbb F_p^r$ with nonzero weights | Unit factorials in both mixed degrees and independence of the reduced monomials preserve the ranks of the tensor blocks. | For $r\ge3$ the smallest nonempty cancellation has seven probes at $p=2$ and $3p$ at odd primes. For $r\le2$ no nonempty cancellation exists. |
| B2. One fixed scalar linear row on the full return set $\ker(A^n-I\bmod q)$, sampled at a finite set of times $S$ with $0\in S$ | On a subgroup of size $d^2$ all sampled powers act by scalars, where $d=\gcd(q,g_n,U_t:t\in S)$. | Each such row leaves at least $d$ states per realised word. The first coordinate attains this minimum. |
| B3. The delay kernels $P^k,Q^k$ of two observable linear systems on the same initial state space | The rank gained by adding the second history at depth $k$ is $\dim P^k-\dim(P^k\cap Q^k)$. | Summing over depths gives the sum of absolute values of the negative relative positions, with multiplicities. Reversing the systems gives the sum of the positive positions. |

The fixed row matters even on four states. For $a=1,n=3,q=2$ the clock returns every state at time three. At times $0,3$ a fixed row repeats its first reading, leaving at least two states per word. Reading the first coordinate at zero and the second at three recovers both coordinates.

## T3. What fails when a hypothesis is removed

| Proposed shortcut | Matched check | What remains unknown from the shortcut |
|---|---|---|
| A zero carry table settles first lifting. | Fifteen ternary directions give zero tensor. The tied ranks are 16 and 17. The independent ranks are both 60. | Which first-order corrections are allowed. |
| A primitive sensor always minimizes ambiguity. | On the binary grid with $a=2,n=2$, the row $(1,1)$ hides two states at times zero and one. The first coordinate hides one. | Whether the sensor and its translate span both coordinates. |
| Signed balance determines the flag. | Two distinct lines in a plane give changes $-1,+1$. Repeating one line gives $0,0$. | Which direction crossed each level. |
| A perfect trace pairing proves fullness. | Scalars in the rational diagonal plane have perfect trace pairing and miss one dimension. | The ambient space of admissible maps. |
| A small final digit sum certifies absence of carries. | In base three, squaring two gives final sum two after one carry. Squaring four gives no carry at the same initial mass. | The raw columns before normalization. |

These comparisons keep the numerical conditions visible. Changing the admissible corrections, observations or representatives can change the answer even with the same underlying state.

## T4. Where the argument stops

The most general conclusion is constancy on fibres. It requires only equality. Subtraction gives a difference on pairs in the same fibre. Additivity of an outer arrow gives the composition identity. A central extension and a section supply the binary carry cocycle by associativity.

There is a direct obstruction to going further with position labels. In a binary plane let the first two flags single out different lines. Choose the last line to be either the first or the remaining third line. Both successive position lists are unchanged. The endpoint lists differ. Any rule composing just the two lists would have to return both answers on the same input.

The precise stopping point matters for computation. Keep the derivative image for lifting, the observation kernel for reconstruction, and the two level maps for relative positions. Their zero tests and sizes are proved in the [report](UNIVERSAL_DEFECT_REPORT.md). The [primary program](verify_universal_defect_braid.py) and [independent program](verify_universal_defect_independent.py) test concrete instances. Generality comes from the proofs.

