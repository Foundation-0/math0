# Pisot finite-core certificates and conditional Dirichlet log-window arithmetic

This package studies collision counts through finite-core certificates and a
conditional Dirichlet unit window calculation for Pisot bases. It accompanies
[pull request 622](https://github.com/Foundation-0/math0/pull/622) in `Foundation-0/math0`,
addressing its Section 9 Question 1 upper-bound and multiplicity structure.

For a degree-`d` Pisot unit `b` with `R = Z[b]` and `T(x) = b*x - floor(b*x)` on `[0, 1)`,
each class `c` in `H_n = (b^n - 1)^-1 R / R` has `f_c(n)` fixed lifts. At Plastic age
`n = 29` (`|H_29| = 3481`), 29 missing classes and 29 double classes cancel to
`E_29 = 0`, whereas the unsigned defect `U_n = sum_c |f_c(n) - 1|` is `58`.

## Evidence boundaries

Lean proves the algebraic identities and the conditional obstruction for walks
already in the displayed core. It does not define the classes H_n or greedy
periodic lifts, and it does not derive core membership from periodicity and the
gap bound. The reduction and collision formulas below are a mathematical
interpretation, supported by direct finite censuses (Plastic ages 1..35,
Tribonacci 1..15, Tetranacci 1..12) and the Plastic recurrence check through
age 52; this is not an all-age Lean proof. The Lean trace comparison concerns
the supplied 13x13 matrix through age 35. The determinant and
Collatz-Wielandt certificates concern supplied matrices, not a formal identification
with full transfer graphs. The structural core certificate checks size,
distinctness, interval bounds, reversal and edge count, not positive degree or
strong connectivity. The Dirichlet inequalities assume the data, a solution of
the log system, and the unit relation; existence of independent units and
solvability are not formalised.

## Results and conditional interpretations

### 1. Plastic finite-core obstruction and proposed unsigned defect law (`b^3 = b + 1`)

- A 9-step telescopic ring identity bounds every periodic gap orbit in `Z[b]` with
  `|delta_t| <= 1` to `|b_t| <= 8` and `|c_t| <= 8` at every age `n >= 1`.

- The proposed ranking and reachability reduction is to 26 ordered states (13
  unordered pair states, 14 edges). Conditional on all pairwise trajectories already lying in that core, every periodic three-strand walk is forced onto the
  excluded `(10000)^inf` cycle (`5 * #ones = n`), which would imply `f_c(n) <= 2` for all `n >= 1` if the reduction is established.

- Under the no-triple hypothesis, `|f_c - 1| = 2 * C(f_c, 2) - (f_c - 1)`. The 13-node pair
  operator gives `U_n = L_n(1 - z^4 - z^5) - 5[5 | n]` and
  `E_n = L_n(1 + z^4 - z^5) - 5[5 | n]`, where `L_n(F) = [z^n](-z F'(z) / F(z))`.

- Factoring `1 + z^4 - z^5 = (1 - z + z^2)(1 + z - z^3)` splits `E_n` into a bounded
  period-6 term (`|L_n| <= 2`) plus a reciprocal Plastic power sum of exponent `1/2`.
  The unsigned root `rho` of `1 - z^4 - z^5` satisfies `0.550 < log_b(rho) < 0.551`.

### 2. Cubic and quartic multiplicity dichotomy

- Every degree-`d` multinacci base (`b^d = b^(d-1) + ... + b + 1`) satisfies
  `b^d * (2 - b) = 1` and `b^(j+1) - b^j = b^j * (2 - b) * (b^d - 1)`, grouping all
  length-`d` words of weight `k <= d - 2` into one class of size `C(d, k)`.

- Tribonacci (`d = 3`) attains `f = 3` at `n = 3` via the rotating triple
  `001, 010, 100`, with the proposed law `U_n = D_n - [3 does not divide n]` (checked through age 15).

- Tetranacci (`d = 4`) splits all 11 greedy-admissible length-4 words across `|H_4| = 3`
  into fiber sizes `1 + 4 + 6 = 11`. Its 26-node, 38-edge unordered pair matrix `A` has
  `det(I - z*A) = [1, -1, -3, 3, -2, 0, 14, -8, -12, 6, 3, -1, -1, 1]`.

- Collatz-Wielandt positive eigenvectors certify spectral bounds `279/235`,
  `861505/615769`, and `1723383959/1056328023`, proving `rho^d < b^(d-1)`
  (`omega(b) < d - 1`) for Plastic, Tribonacci, and Tetranacci.

### 3. Conditional Dirichlet unit window arithmetic (`d >= 4`)

- Single-power `b^k` rescaling fails at `d * h` depth whenever `b * |t|^3 < 1`. On
  `X^4 - X^3 - 1` at `q = 10^6`, single-power rescaling leaves `q * |alpha|^86 > 5084`
  and `q * |alpha|^129 > 362`.

- For any degree-`d` Pisot unit with `m = r_1 + r_2 - 1` independent units matching the
  `m` contracting places, rounding `L * x = -log(q) * 1` bounds all `m` contracting
  places within `O(1)` while locking the expanding place to `d * log(q) + O(1)`.

- On `X^4 - X^3 - 1`, `eta = b + 1` has inverse `2 - 2*b + 2*b^2 - b^3` (`N(eta) = +1`),
  contracting `t` and expanding `alpha`. At `q = 10^6`, `u = b^156 * (b + 1)^-10` gives
  `q * |u(t)| in (0.8200, 0.8203)` and `q * |u(alpha)| in (1.0203, 1.0206)`.

## Files

- `PisotDirichletTransferEngine.lean` is a standalone Lean 4.37.1 formalisation using
  only the `Init` prelude (zero imports, no Mathlib, no custom axioms, no `sorry`, no
  `native_decide`).

- `verify_pisot_dirichlet_transfer.py` builds interval-certified `r`-clique transfer
  graphs (`r = 2..7`), checks permutation-weighted traces (`E_n, D_n, U_n`) to age 52,
  and certifies the rational Dirichlet unit bounds.

- `independent_oracle_pisot_dirichlet.py` is a zero-shared-code oracle using cyclic-word
  DFS, Bareiss adjugate bucketing, Tarjan SCCs, Faddeev-LeVerrier and interpolated
  `det(I - z*A)`, companion norms, and 120-bit `math.isqrt` root enclosures.

- `SHA256SUMS.txt` pins the SHA-256 digests of the deliverables in this folder.

## Verification commands

```sh
lean -o PisotDirichletTransferEngine.olean PisotDirichletTransferEngine.lean
LEAN_PATH=. leanchecker --fresh PisotDirichletTransferEngine
rm -f PisotDirichletTransferEngine.olean
python3 -I -B verify_pisot_dirichlet_transfer.py
python3 -I -O -B verify_pisot_dirichlet_transfer.py
python3 -I -B -W error verify_pisot_dirichlet_transfer.py
python3 -I -B independent_oracle_pisot_dirichlet.py
python3 -I -O -B independent_oracle_pisot_dirichlet.py
python3 -I -B -W error independent_oracle_pisot_dirichlet.py
sha256sum -c SHA256SUMS.txt
```

## Scope and novelty accounting

Dirichlet's unit theorem, Parry's greedy admissibility criterion, and boundary pair
automata for Pisot substitutions are classical (`N0`). The signed Lefschetz clock
classification belongs to zero-aska.

The package supplies Lean finite-core and closed-form arithmetic certificates, a
conditional no-triple obstruction for all periods within that core, and
conditional log-window inequalities. The full periodic-lift reduction and the
all-age identification with collision counts are not formalised. No global
novelty claim is made.

The exact scalar limsup constant and non-unit Pisot bases (`|N(b)| >= 2`, where `b` is
not invertible in `Z[b]`) remain open.
