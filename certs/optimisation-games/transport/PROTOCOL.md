# Falsifiable checks

These predictions fix the signs, identities and controls before evaluation.
The mathematical claims concern finite inputs. Code generation, parsing
and verification are separate steps. A positive instance must survive
verification after an independent change of dual gauge or atom order
where the problem allows it.

1. A feasible flow minimises cost exactly when its support admits
   potentials with zero slack there and nonnegative slack everywhere.
   Test the cycle criterion separately against permutations. A bad
   three-cycle can survive *all* two-pair tests.
2. Sorted quantiles attain the linear-program optimum for absolute and
   squared cost. For square-root cost on uniform (0,9) and (9,25),
   expect 7/2 against 5/2. Squaring the distances would change the
   question. Test the roots by nonnegative squaring.
3. For quadratic cost the full dual must be halved to recover convex
   conjugacy. A strictly positive minimum off-cell slack certifies the
   map. A boundary tie should pass ordinary duality and fail uniqueness.
4. Permutation subtraction must terminate by (n−1)²+1 terms including
   sparse faces. For masses (1/2,1/4,1/4) on (1,0,2) against equal
   masses on (0,2), predict two feasible maps, each costing 3/2, and
   a fractional optimum of 1/2. Equal source halves cannot make thirds.
5. For constant penalty Δ and ratio r, the Gibbs plan pays a linear
   excess Δ(n−1)r/(1+(n−1)r). For self-comparison, expect a positive
   regularised objective with exponential factor n/(1+(n−1)r) and a
   vanishing debiased value. Perturbing the factor must fail even if
   the cancellation equation still balances.

## Rejection criteria

Reject a result on any inconsistent objective, failed reconstruction,
missing evidence, accepted invalid document, disagreement between
implementations on the test set, sanitizer diagnostic or replay drift.
Test the source itself by removing individual cell constraints in
temporary verifier copies. Each mutant must accept its own invalid
witness, while the original must reject it. Keep the omitted constraints
and their witnesses distinct. This experiment measures the specified
mutation families only. The C arithmetic domain may be smaller than
the Python domain, and exceeding it must cause a checked rejection.
