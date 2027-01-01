# Real-vs-Complex GTZ(6,3) Algebraic Obstructions, Sign-Mixed Covering Barrier, and Ising K_{1,3} Cumulant Obstruction

This study contains a standalone pure-`Init` Lean 4.37.1 proof module and two independent Python standard library verifiers covering exact real-versus-complex obstructions for the open `GtzWeighted 6 3` cell and the exact `K_{1,3}` elementary-symmetric cumulant obstruction for ferromagnetic Ising quotient polynomials.

## Contents

- `Gtz63RealBarrierSignMixed.lean`: 32 theorems in pure `Init` Lean 4.37.1 (533 lines), with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.

- Part I proves universal real-frame identities in `Z^3` (zero Bargmann phase defect `T^2 = m_ab m_bc m_ca`, exact `det(Gram - s I)` expansion, universal 5-vector Grassmann-Plucker 3-term identity and zero Heron defect) contrasted with exact `trineDesign` determinants (`det K = 279936`, `det M = 128/243`, `det G_7 = 256/729` unit and `186624` raw, Heron defect `62208`).

- Part II proves the exhaustive `K_6` Seidel two-graph and Rankin positive-Bargmann pigeonhole theorem across all `2^10 = 1024` gauge-fixed switching classes: forbidding an all-negative `K_5` leaves `948` valid classes, and every valid class has at least `8` of `20` triples with positive Bargmann product (`8:240, 10:392, 12:240, 14:60, 16:15, 20:1`).

- Part III proves the Sign-Mixed Covering Obstruction and refutes the Plucker and Cauchy-Binet weighted average on the uniform integer real `(6,3)` Parseval frame `[(17,17,12), (17,-17,-12), (-17,-17,12), (-17,17,-12), (0,0,16), (0,0,18)]` (`1156 I_3`, `Phi >= 2153/2000`, average `<= -5987/361250`, `0/12` in `T_+` and `4/4` in `T_-`), paired with icosahedron (`T_+`) and split-tetrahedron (`T_-`) pins.

- Part IV proves universal `Pal_1` nonnegativity, the universal Lemma 5.2 identity `(1-x)^2 sum_{k=0}^{n-1} (k+1) x^k = 1 - (n+1) x^n + n x^{n+1}`, and the exact `K_{1,3}` obstruction (`e_2(x)/(1-x)^2 = 2 - 2x` has negative `[x^1] = -2` while `Pal_1..4` remain at least `1`).

- `verify_gtz63_sign_mixed_r4.py`: standalone Python verifier with zero bare `assert` statements checking Parts I through IV in exact `Fraction` and `int` arithmetic.

- `verify_gtz63_r4.py`: independent exact `Q(omega)` and `Q(sqrt 5)` verifier checking `trineDesign`, `icosahedron`, `10,000` random rational frames, `0/1024` rank-3 sign lifts, dyadic and uniform integer Plucker breaks, and the `948/1024` Seidel pigeonhole.

- `SHA256SUMS.txt`: SHA-256 checksums for the verified files in this directory.

## Scope limits

- All theorems formalize exact real-vs-complex obstructions and counterexamples; `GtzWeighted 6 3` itself and coefficient-wise `Pal_n^G(x) >= 0` for general weighted graphs at `n >= 3` remain open.

## Verification

Compile and verify the Lean module with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh`:

```bash
lean -DwarningAsError=true -R . -o Gtz63RealBarrierSignMixed.olean Gtz63RealBarrierSignMixed.lean
LEAN_PATH=. leanchecker --fresh Gtz63RealBarrierSignMixed
```

Run both Python verifiers across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout with empty stderr:

```bash
python3 -I -B verify_gtz63_sign_mixed_r4.py
python3 -I -B verify_gtz63_r4.py
```
