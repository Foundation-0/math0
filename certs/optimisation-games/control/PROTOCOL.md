# Verification plan

The objects are rational polynomial and matrix witnesses. Acceptance means
that all claims on a record have been recomputed. A claim of instability
can therefore be a valid record. A failed computation cannot certify either
verdict. The positive controls include independently factored polynomials,
repeated poles, coordinate changes, and nontrivial gains. Predictions follow.

* Strict Routh and odd Hurwitz minors with coefficient signs must agree,
  including on a zero pivot. Strict Jury reduction and the Cayley transform
  must agree, including degree loss at −1. Compare both pairs over a
  complete small integer grid and exact factored cases through degree ten.
* The positive cubic box with lower end (1,2,2,1) and upper end (2,3,3,2)
  has one marginal corner and fifteen strictly stable vertices. Increasing
  the first upper endpoint to 5/2 makes that corner strictly unstable.
  Contracting it to 3/2 certifies the whole box. Test both directions of
  mismatch between an affine segment and a vertex-only heuristic.
* Opposite real parts of size 2⁻⁴⁰ collapse to one rounded companion.
  For the threshold 4/3 or 5/3 an exact input inside a rounding cell can
  even have the opposite strict verdict to the stored matrix.
* The two Kalman ranks must be full exactly when their corresponding PBH
  pencils have full rank everywhere in a checked factorization. A left
  eigenvector invisible to the input survives feedback. Prescribed poles
  must survive reconstruction of the closed-loop characteristic polynomial.
* Each regulator must pass stationarity and an exact Riccati identity with
  positive costs and storage. Reject equality in the bounded-real test,
  even if every leading pivot before the last is strictly positive.

## Falsification criteria

Require identical verdict streams in all supported verification modes on
the corpus and negative controls. Reject malformed encodings, omitted
evidence and wrong mathematical claims. Measure internal computation
mutants separately from record corruption. At each degree 1 through 10,
negate the sign of each positive Routh pivot in turn, reverse the sign of
each tested odd minor and force each successive Jury reflection to the
unit boundary. Every targeted site must execute on a valid control and
cause a rejection. Count neither build failures nor crashes as kills.
Include targeted state and interval faults and independently remove
checks to demonstrate detection of false acceptance.

Regenerate the corpus and report in isolated directories. Require identical
bytes across three runs, clean instrumentation and checked manifest hashes.
No extrapolation of finite test coverage to arbitrary implementations or
proof of new theory is intended.
