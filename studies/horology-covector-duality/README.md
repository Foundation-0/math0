# Compound Gear Pinion-Floor Duality and Discrete Pontryagin Adjoint Law

Standalone exact-arithmetic and pure-`Init` Lean 4.37.1 study checking bounded integer products, discrete transpose identities, and arithmetic for piecewise-linear schedules. The modeled tooth floor is not a physical gear certification, and the schedule lemmas are not a general optimal-control theorem.

## Contents

- `HorologyCovectorDualityCore.lean`: 30 standalone `import Init` Lean 4.37.1 public theorems (plus 19 private helper lemmas; zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats`).

- `check_axioms.lean`: exhaustive `#print axioms` check across all 30 public theorems (3 zero-axiom, 27 standard-only `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_horology_covector.py`: standard-library Python exact rational (`fractions.Fraction`) and integer verifier covering 3 suites with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Exact Python verifier (all three interpreter modes exit 0 with byte-identical stdout `78998f66b3e8dbf98c74f1b3631fdf577f5c81274e7b5f6cce9219d074f0bdf9` and payload hash `c370073163d785be51687bedd24ac6656c0efd18ee6d74406ec15c58ca0c918a`):

```bash
python3 -I -B verify_horology_covector.py > out_ib.json
python3 -I -O -B verify_horology_covector.py > out_iob.json
python3 -I -B -W error verify_horology_covector.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Standalone Lean 4.37.1 build, fresh kernel check, and axiom check (pure `Init`, no Mathlib build required):

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/HorologyCovectorDualityCore.olean" HorologyCovectorDualityCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh HorologyCovectorDualityCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 check_axioms.lean
rm -f "$TMPD/HorologyCovectorDualityCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Family | Exact theorems and witnesses proved |
|---|---|
| Pinion-floor multiplier duality (14 theorems) | Universal GCD factor extraction proves that with minimum tooth count `t_min = 1`, common arbor multipliers `c > 1` never unlock any new ratio for any stage count `w` or tooth cap `t_max`. Imposing a physical pinion floor `t_min >= 6` breaks this rule: `14/9` in `[6, 8]^2` needs unique multiplier `c = 4` (`(7*8)/(6*6)`), `45/28` in `[6, 12]^2` needs unique `c = 2` (`(9*10)/(7*8)`), `8/5` in `[6, 12]^2` needs `c in {12, 18}`, and `81/50` is killed for all `c >= 1` in `[6, 12]^2`. |
| Golden-ratio off-convergent and prime walls | Exact `Z[sqrt(5)]` rationalization proves off-convergent `81/50 = (9*9)/(5*10)` beats `8/5` by `(45 + 25*sqrt(5))/11 in (9.17, 9.18)` with Farey determinant `5`. Universal Euclid prime divisibility proves `29/18` (`t_max <= 8`) and `233/144` (`t_max <= 12`) are unrealizable for all `w` and all `c >= 1`; Lean proves feasibility and denominator divisibility of `5/3` and `77/48`; only the finite Python search compares errors. |
| Discrete `(I - J)^T p = grad` adjoint (4 theorems) | Universal equivalence between backward Pontryagin costate recursion and `(I - J)^T p = grad` for every horizon `T`, exact telescoping duality `<(I - J)^T p, dx> = <p, (I - J) dx>`, general `n x n` DAG transpose identity, and a non-autonomous 4-step witness where `(I - J)^T p = grad` holds while `H_t = [59/12, -3/16, 7/8]` is neither zero nor constant. |
| Kamm friction circle vs binary corners (4 theorems) | Universal Lagrange identity and Cauchy-Schwarz optimality `(p . u)^2 <= ||p||_2^2 * R^2` on `u_x^2 + u_y^2 <= R^2` vs universal `2 * R^2` overload of binary sign corners `(+-R, +-R)`, plus the `(3, 4, 5)` witness showing renormalized diagonal suboptimality (`49/2 < 25`). |
| Bang-singular ternary chattering floor (8 theorems) | Exact quadratic-segment sum-of-squares identity `4*(x0^2 + x0*x1 + x1^2) = 3*(x0 + x1)^2 + (x1 - x0)^2` and universal `List Nat` cubic power-mean inequality `(sum h_k)^3 <= M^2 * sum h_k^3`. The exhibited ternary trajectory has cost 1/6; Lean checks its numerator and the quadratic numerator of one linear segment. The sawtooth lemma checks cleared-denominator arithmetic only; Python evaluates exhibited schedules for N=1..30 with the stated cost difference from that trajectory, not an all-N schedule theorem. The rational-width binary schedule lemma establishes a lower bound on the cost over [1,2] under its stated assumptions, not a global optimality theorem. |

## Scope and Limits

The Lean theorems and Python checks address the specified algebra and finite examples. A general lower bound of 1/6 would require a control constraint and separate proof; it is not formalized here. Legacy declaration names containing optimum or exact gap are labels, not claims beyond their statements. They do not formalize continuous-time measure-theoretic optimal control beyond piecewise-constant controls, involute tooth-profile geometry, or gear-train synthesis beyond bounded integer products.
