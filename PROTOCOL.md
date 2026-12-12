# Predictions and rejection rules

This file fixes the finite experiment before the verification runs. The test
object is a sequence of integer witnesses. Its serialization can vary where
a proof can vary. A checker that accepts only the generator's bytes would
fail the positive controls.

* The central element must survive word replay. The two relations give
  minus the identity. Flipping the sign of a replayed matrix must fail.
  Replacing a word by one with an extra fourth power of S must pass.
* The signs of the boundary forms select one representative. Removing
  a sign condition should double-count at least one orbit. Predict class
  numbers 1 for each of the nine specified fundamental discriminants,
  then 3, 3, 5 at −23, −31, −47. Demand the full primitive list and
  exact substitutions for two translates of **each** representative.
* The direct product, eighth power of the Jacobi series and logarithmic
  derivative must agree through index 280. Check the Hecke action at
  indices 1 through 40 for 2, 3, 5 and 7. Removing the lower-index term
  should first fail at index 2 for the prime 2. Test the coprime law and
  prime-power recurrence whenever the product fits. Test the squared
  prime bound up to 37.
* Predict agreement of the weight 8 and 10 identities through degree 40
  and of the weight 12 identities through 60. Recover j from degree −1
  through 40. Test the product through 41, accounting for its pole.
  Expect 60 successes modulo 691. Test all three partition progressions
  through 150. For modulus 13, require a least counterexample for **every**
  residue. A single failed progression would be insufficient.
* Perturb individual computed coefficients in temporary copies of both
  implementations. Use all degrees 0 through 40 of each of E4 and E6,
  the first 40 positive indices of Delta, and the 30 indices congruent
  to 4 modulo 5 up to 150. Require every one of the 152 mutant programs
  to activate and reject valid evidence in each build. Treat crashes,
  sanitizer messages, missed injections and skipped tests as failures.
  Separately tamper with evidence, including malformed encodings.
* Require three isolated regenerations, identical complete evidence and
  verifier output, and clean baseline unit tests. Reject any disagreement.
  Exactness claims concern these finite bounds. The structural explanations
  use classical results as explicit inputs.
