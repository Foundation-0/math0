# Characteristic-p PGL_n Rigidity, Hurwitz Hopf Metallic Locks, and Conformal Inertia Obstructions

This standalone study uses exact integer arithmetic, commutative-ring identities, and pure `Init` Lean 4.37.1 proofs to establish three algebraic obstructions. It isolates `PGL_2` in characteristic 2, derives metallic energy floors across the four Hurwitz division algebras plus a pure `su(3)` phase lock, and fixes the conformal inertia exponent at `1/2` while breaking bare two-body momentum conservation.

## Contents

- `CllcRigidityHurwitzHopfCore.lean`: 59 public `import Init` Lean 4.37.1 theorems (44 study theorems across three pillars and 15 commutative-ring helper lemmas, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, and zero `maxHeartbeats`).

- `check_axioms.lean`: `#print axioms` audit over all 59 public theorems (17 zero-axiom, 2 `[propext]`, 40 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_cllc_hurwitz_mihsc.py`: standard-library Python verifier using exact integers, `fractions.Fraction`, and quadratic-field arithmetic across three suites, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `d4cd04c5f7fce4d638dbdb4eb858b1617a9c3bb892c9788200c9a141b841af57`:

```bash
python3 -I -B verify_cllc_hurwitz_mihsc.py > out_ib.json
python3 -I -O -B verify_cllc_hurwitz_mihsc.py > out_iob.json
python3 -I -B -W error verify_cllc_hurwitz_mihsc.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `CllcRigidityHurwitzHopfCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/CllcRigidityHurwitzHopfCore.olean" CllcRigidityHurwitzHopfCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh CllcRigidityHurwitzHopfCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/CllcRigidityHurwitzHopfCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Characteristic-p `PGL_n` rigidity (19 theorems) | Odd-modulus Koszul graded commutativity forces `p | c` from `p | 2*c` for every odd `p` (and kills cup squares whenever `2` is invertible), while characteristic 2 permits `2 | (1 + 1)` with `2` not dividing `1`. The universal matrix 1-cocycle `z(g) = g E g^{-1} - E` satisfies exact telescoping and `tr(z(g)) = 0` for all `n`. The Frobenius-twist dimension match `n^2 - 2 = n` holds only at `n = 2`. Unipotent commutator fixing mod `m >= 2` holds only at `n = 2` and `m = 2`, while every `n >= 3` has traceless `D = E_{11} - E_{33}` with `[E_{12}, D]_{12} = -1` (plus an explicit `SL_4` mod 2 witness). Every prime `p` divides `C(p, k)` for `1 <= k < p`, so the coadjoint nilpotent cone codimension `p - 1` equals `1` only at `p = 2`. The 2-adic threshold `2^k >= n^2` fails for all `q = 3 (mod 4)` and `n >= 2`, holds for `SL_2` iff `q = 1 (mod 4)`, and hits sharp prime floors `q = 17` (`SL_4`) and `q = 193` (`SL_6`). |
| Hurwitz Hopf metallic locks and `su(3)` phase lock (17 theorems) | Over any commutative ring `R`, the four quadratic Stokes/Hopf forms satisfy `R^2 + B^2 + V^2 = G^2`, real-slice elimination `G^2(R^2 + B^2 - G^2) = (RG)^2 + (BG)^2 - G^4`, the Lame squircle `2(x^4 + y^4) = (x^2 + y^2)^2 + (x^2 - y^2)^2`, and `G*B = x^4 - y^4`. The `(2, 1, 1)` crossing collapses to `G^2 = 2`, while `|B*G| = |B*V| = s > 0` on the null cone is impossible (ruling out symmetric triples). Any Hopf cone with `|B*G| = s` and off-diagonal norm sum `S_R >= D*s` obeys `G^4 >= D*s*G^2 + s^2`, paired with AM-GM locks, exact metallic minimal polynomials for all four Hurwitz dimensions `D in {1, 2, 4, 8}` (including `delta_4 = phi^3`), Euler's 4-square identity, and the quaternionic Hopf null cone `S^7 -> S^4`. Over any commutative ring, pure `su(3)` Gell-Mann coordinates obey `4*|y|^4*v_4*v_5 = v_1*v_2*(v_6^2 - v_7^2) + v_6*v_7*(v_1^2 - v_2^2)`, forcing `v_4 = 0` or `v_5 = 0` when `v_1^2 = v_2^2`, `v_6^2 = v_7^2`, and `y != 0`; equal positive pair norms kill both Cartan coordinates `v_3` and `sqrt(3)*v_8`; and the `S^7` purity sphere identity and witness are certified. |
| Conformal inertia exponent and two-body obstruction (8 theorems) | Over any commutative ring `R`, `1 - (1 - 2*a)*(1 + a)^2 = 3*a^2 + 2*a^3`. Cleared rational arithmetic proves `(1 + p/q)^(-2) > 1 - 2*(p/q)` for all `p, q > 0`, and exact `Q(sqrt(2))` arithmetic fixes the half-mass point at `a = sqrt(2) - 1`. Under `m_i/m_0 = (1 + (a_*/a)^(u/w))^(-2)`, flat rotation curves and baryonic Tully-Fisher scaling `v^4 ~ M` hold iff `2*u = w` (`beta = 1/2`), whereas `beta = 1` forces `v^6 ~ M`. Under Newton's third law with unequal masses `m_1 != m_2`, bare momentum conservation `m_1*a_1 = m_2*a_2` is impossible for every positive acceleration under both `beta = 1` and `beta = 1/2` (with exact integer witnesses giving net drift `-14` and `-28`). A spatial conformal Hamiltonian preserves energy identically over any commutative ring. |

## Scope and Limits

The Lean proofs and Python checks certify the algebraic, cohomology-obstruction, Hopf-cone, `su(3)` polynomial, and dynamical identities listed above. They do not formalize full geometric Langlands categories, non-associative octonionic manifolds beyond the metallic minimal polynomial, or cosmological field equations beyond the stated conformal Hamiltonian and two-body identities.
