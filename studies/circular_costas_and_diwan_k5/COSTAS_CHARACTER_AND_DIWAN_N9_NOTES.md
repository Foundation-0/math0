# Circular Costas character checks and Diwan Question 2 through nine vertices

## Attribution and scope

The circular existence condition and Welch classification have prior proofs: see Rubio and Torres, arXiv:2210.16661, Proposition 9, and Muratović-Ribić, Pott, Thomson and Wang, Theorem 3.4. No priority is claimed for those Golomb–Moreno circular Costas results. Diwan, arXiv:2407.01198, Question 2, p. 14, asks for a zero-sum cycle modulo `k` at minimum degree `k+1`, hence modulo five at minimum degree six when `k=5`.

These notes describe the finite checks in `verify_costas_f2_and_diwan_k5.py`. The companion proof audit supplies the general determinant moment argument, the independent enumeration through `p=23`, the order-ten certificate, and the all-order structural theorem.

## Circular Costas checks

- For a circular Costas permutation of order `n`, put `M=n+1`. The even-`M` telescoping obstruction and the odd-composite character argument give the prime-only existence classification; the classification itself is attributed above.
- The verifier exhaustively checks flat sign vectors for odd `M` through 27, exact autocorrelation and Gauss-sum identities at primes, and the composite case split through 2001.
- A separate binary Frobenius multiplier computation cross-checks the character obstructions through 500. It is a finite sieve, not a substitute for the general proof.
- Independent Welch searches cover `p=3,5,7,11,13` here. The complete verifier extends the independent census through `p=23` and checks the determinant moment spectrum.
- Projective-plane incidence and collineation checks are constructive finite controls at `p=3,5,7`.

## Exact `PureEdgeStall(A)` formula

For a finite abelian group `A`, let `T=A[2]`, `a=|A|`, and `b=|T|`. The stall predicate gives

```text
#PureEdgeStall(A) = (a-b)(a-2b).
```

Consequently `NoPureEdgeStall(A)` holds exactly when `[A:T] <= 2`: either `A` has exponent dividing two, or `A` is `Z/4Z` times an elementary abelian 2-group. This script checks 16 representative groups; the complete verifier checks all 117 group types of order at most 64 and independently evaluates the formula.

## Diwan Question 2 at `k=5`, `n <= 9`

Vertex weights are absorbed into edge weights using `2^{-1}=3 (mod 5)`. On a cycle, each vertex occurs twice, so this preserves every cycle sum. Global nonzero scaling is valid; an arbitrary spanning-tree gauge shift is not.

The search enumerates every edge-maximal complement graph for minimum degree at least six:

- `n=7`: only `K_7`.
- `n=8`: the complement extends to a matching.
- `n=9`: nine edge-maximal complement types of maximum degree at most two.

Every prefix symmetry is checked for extension to an automorphism of the target graph, and global scaling is included. All searches return zero zero-sum-free weightings. Thus the exact threshold statement proved by this finite certificate is: every vertex-and-edge weighting modulo five of every simple graph with `n <= 9` and minimum degree at least six has a zero-sum simple cycle.

The complete audit extends the same threshold statement through `n=10`, using 71 isomorphism types representing 64,971,795 labeled maximal complements.

## Sharpness and controls

At minimum degree five, explicit zero-sum-free witnesses are checked on `K_7-e`, `K_{5,5}`, and `K_{5,6}`. Restoring the deleted edge in `K_7-e` produces a zero-sum cycle for every possible label. Six mutation controls cover invalid circular inputs, even moduli, projective-plane breakage, edge restoration, the all-ones bipartite weighting, and an invalid gauge shift.

These finite witnesses establish sharpness only for the stated instances. They do not settle Diwan's question at arbitrary order; the separate all-order result is only the structural exclusion of `K_{5,5}` from a smallest counterexample at minimum degree at least six.
