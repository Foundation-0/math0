# Exact AKLT Edge Spins, All-Radii Hilbert-Kreiss Sturm Positivity, HN7 Cohomology, Canonical Core Lattice, and SFT/CF Invariants

This study bundles a pure-stdlib exact `int`/`Fraction` verifier
(`verify_aklt_kreiss_hn7_ordinal_sft_cf.py`) covering five exact-operator
pillars with 8 checks (`C01`..`C08`) and 8 adversarial traps (`T01`..`T08`).
Zero float literals, zero bare `assert` statements, zero third-party
imports. All arithmetic is exact over `Q` via `fractions.Fraction`.

## Pillar 1: Exact Rational AKLT Edge Spins & Ogata Z_2 Cocycle (`C01`, `T01`)

Reference: arXiv:2612.48330v1 (open quantum spin chains, edge spins).

- The exact spin-1 `P_2` projector on `Q^9` has `rank = 5` and is idempotent
  (`P_2^2 = P_2`, `tr P_2 = 5`), built from `S1.S2` with exact integer entries.
- Open-chain AKLT Hamiltonian nullity is `4 = 2x2` for `L = 2, 3, 4` (two
  spin-`1/2` edge degrees of freedom), versus periodic ring nullity `1` at
  `L = 3, 4`.
- `L = 4` half-chain magnetization `M_left = S_1^z + S_2^z` on the 4D kernel
  has exact polarized eigenvalues `+1/2` and `-1/2`.
- Both-end field `S_1^z + S_L^z` splits uniquely to `+-10/7` (`L = 3`) and
  `+-13/10` (`L = 4`); single-end `S_1^z` polarized values are `5/7` and
  `13/20`, shrinking toward `2/3` (deviation `1/21` then `1/60`).
- Ogata `Z_2` projective cocycle: spin-`1/2` edge pi-rotations satisfy
  `R_x R_z = -R_z R_x` (cocycle `-1`, verified as exact 4x4 real integer
  matrices), while spin-`1` edge rotations commute (cocycle `+1`, trap `T01`).

## Pillar 2: Exact Hilbert-Kreiss Exponent & All-Radii Q[s] Sturm Positivity (`C02`, `T02`)

- Lemma 1 / Lemma 2 rational polynomial identities verified exactly over `Q`
  (balanced perturbation, cross-cancellation, Mobius circle balancing,
  reflected identity, Corollary 4 square identity `(2-b)^2 - 4(1-b) = b^2`),
  plus Lemma 1 sharpness `C(m,k)^2 / m^k <= C(m,k)` for `q = 2m`, `m = 2..6`.
- Corollary 4: `K(S) = (2 - b) / (2 sqrt(1 - b))` with critical sampling
  exponents `q_crit = {8, 18, 50, 98, 242}` on the Pythagorean family
  (`K = 5/4, 5/3, 13/5, 25/7, 61/11`), and the large-`K` law
  `4 K^2 (1 - b) = 4 / (1 + d)^2 -> 1`.
- 8/8 exact all-radii `Q[s]` Sturm leading principal minor certificates:
  `N = 4, 8, 12, 16` at `K = 5/4` and `K = 5/3`, polynomial degrees `8..32`,
  every coefficient strictly positive, with zero grid discretization (the
  minors are polynomials in `s`, so positivity holds for all radii
  `R = 1 + s >= 1` at once).
- Trap `T02`: oversized `b = 3/2` (above the exact `b = 3/4` at `K = 5/4`)
  produces a strictly negative exact `LDL*` pivot at `s = 1/4` on the
  one-sided shift `N = 16`, and `1 - b = 1/49 < 7/250 = 0.1/K` at `K = 25/7`
  rules out any `O(1/K)` gap saving.

## Pillar 3: Hadwiger-Nelson chi(R^2) = 7 Product-Square Cohomology & Payne 2-Adic Bipartiteness (`C03`, `T03`, `T08`)

- Exhaustive verification of all `72/72` valid 3-color product squares
  obeying the matching condition (Eq. (1)): the boundary 1-form is exactly
  flat (`d omega = 0`) on every one.
- Triangle winding integral `I_W = +2` on the touching 3-color triangle
  `W = (0 -> 1 -> 2 -> 0)`, invariant (`+2`) along a 4-tile valid contact
  chain near `W`, versus `0` on a remote tile.
- Isbell norm-`7` Eisenstein tiling certificate: minimum ideal norm of
  `(2 + w)` in `Z[w]` is exactly `7`; at hexagon circumradius `r = 4/9` the
  same-color center margin is exactly `47/81 > 0` (intra-tile max distance
  `8/9 < 1`).
- Trap `T03`: violating Eq. (1) on a conflict square injects a curvature
  defect of exactly `+2`, and open radius-`1/2` disks on `2Z^2` achieve
  density `pi/16 > 1/6` (a lower bound `314159/100000 / 16 > 1/6` is
  certified exactly), so one-color density cannot exclude 6 colors.
- Payne rational unit-distance graph: all `17` primitive Pythagorean triples
  with `c <= 101` have odd `c` and odd `a + b`, so 2-adic parity of `x + y`
  flips on every rational unit step, giving `chi = 2`. Trap `T08`: a single
  irrational point `(1/2, sqrt(3)/2)` creates an exact unit-distance `K_3`
  (all three squared distances exactly `1`), which admits `0` valid
  2-colorings out of `8`.

## Pillar 4: Canonical Models & Forcing-Invariant Core Lattice (`C04`, `T04`)

- Finite partition-refinement model on 8 points separating canonical ordinal
  UA from outer-model incomparability: in the canonical chain `D_ord`
  (binary-prefix partitions of ranks `3, 2, 1, 0`) every pair admits a common
  refinement (UA holds), while in the outer model `W_ext` the two splitting
  quotients `U_A`, `U_B` share the same trace `T_0` and rank `1` yet admit no
  internal common refinement.
- Trap `T04`: even on the 2-bit Cantor image `{0,1}^2`, the two coordinate
  projections have incomparable kernels with no common coding map inside the
  restricted family.
- Forcing-invariant strict core: modeling `W = P({0,1,2,3})` (16 subsets)
  with ground automorphism `(0 1)` and extended automorphism `(2 3)`, the
  core sizes are exactly `|I| = 4 < |gHOD| = 8 < |W| = 16`, every core set
  invariant under both symmetries.
- Exact 3-ply minimax determinacy duality: `32/32` payoff predicates satisfy
  `val(A) + val(complement A) = 1` under backward induction on the
  `{0,1,2}^3` game tree.

## Pillar 5: SFT Ed. 5.0 Real vs Rational Dichotomy, Tripling Tower, & SL(2, Q) Continued Fractions (`C05`-`C06`, `T05`-`T07`)

- Explicit finite model refuting the claimed `propext` / `Quot.sound` /
  `Classical.choice` contradiction: on the domain `{1/4, 3/4}` with Fold
  `F(1/4) = F(3/4) = 1/2` and a phase predicate separating the two points,
  all three axioms hold on finite sets while no quotient-factored decoder
  exists (both candidate functions on the fiber fail). The contradiction is
  a conjunction-scope fallacy, not an inconsistency of the axioms (`T05`).
- Exact dichotomy of the probe `P(x) = F(x^4)` with `F` the doubling fold:
  - Over `Q`: collision requires `u^3 + u - 16 = 0` (`u = 2y + 1`), which has
    no root mod `5`, so `P` is injective on `(0, 1] cap Q`; verified
    exhaustively on all reduced rationals with denominator `<= 25` (and the
    `k = 3` probe separates `Q` via mod `2`, while `k = 2` collides on `Q`
    at `y = 1/2`).
  - Over `R`: exact rational bisection (36 steps) of `4y^3 + 6y^2 + 4y - 7`
    certifies a unique real collision root
    `y_* in (693843/1000000, 173461/250000)` with bracket width `< 10^-12`,
    and the branch wrap-around is active at `y_*` (`H(lo)^4 > 1/2`,
    `(hi/2)^4 < 1/2`).
- Exact tripling tower periods: levels `n = 0..4` have denominators
  `3^(n+1)` (`3..243`) and exact Fold-return periods `2 * 3^n` (`2..162`),
  with the divisibility certificate `3^(n+1) | (2^(2*3^n) - 1)` while
  `3^(n+1)` does not divide `2^(3^n) - 1`. Trap `T06`: every fixed step `k = 1..20` fails
  the divisibility at some finite level (finite periodicity, global
  aperiodicity).
- `SL(2, Q)` continued fractions: the gauge scaling `c_n = n` converts the
  Pickett-Coleman CF `pi/2 = 1 + K (1 / (1/n))` term-for-term to the integer
  CF `a_n = n(n-1)`, `b_n = 1` (exact equality of all convergents); dropping
  the `c_{n-1}` factor corrupts the limit (`T07`). Lange's CF
  `pi = 3 + K ((2n-1)^2 / 6)` has convergents `3, 19/6, 47/15, 1321/420` and
  is `> 300x` tighter than Pickett-Coleman at depth `12`, while the regular
  CF `[3; 7, 15, 1] = 355/113` is `> 100x` tighter than Lange at depth `3`.
  Cassini identities for `phi`, Pell identities for `sqrt(2)`, and
  `e`'s convergent `1264/465` are verified exactly.

## Cross-Pillar Unifiers (`C07`, `C08`)

- Local triviality vs global cocycle/section obstruction (AKLT Ogata `-1`,
  HN7 `I_W = +2`, SFT non-factorization).
- `Q`-vs-`R` domain artifacts (Payne 2-adic `chi = 2` vs plane `chi = 7`;
  SFT mod-5 `Q`-injectivity vs real collision `y_*`).
- Canonical rigidity vs outer degeneracy (`D_ord` UA vs `W_ext`
  incomparability; AKLT ring nullity `1` vs open nullity `4`).

## Reproduce

Requires Python 3.10+ standard library only. Run from the repository root:

```sh
python3 -I -B studies/aklt_kreiss_hn7_ordinal_sft_cf_exact/verify_aklt_kreiss_hn7_ordinal_sft_cf.py
```

or from inside the study folder:

```sh
cd studies/aklt_kreiss_hn7_ordinal_sft_cf_exact
python3 -I -B verify_aklt_kreiss_hn7_ordinal_sft_cf.py
```

The script writes `results.json` next to itself (its own directory), so both
invocations work standalone with zero external dependencies. Exit code is `0`
on `8/8 PASS` and `8/8 TRAPS FIRED`, `1` otherwise.

## Verification Receipts (3-Mode)

All three modes exit `0` with empty stderr and byte-identical stdout:

| Mode | Command | Exit | stderr |
| --- | --- | --- | --- |
| isolated | `python3 -I -B verify_aklt_kreiss_hn7_ordinal_sft_cf.py` | 0 | 0 B |
| optimized | `python3 -I -O -B verify_aklt_kreiss_hn7_ordinal_sft_cf.py` | 0 | 0 B |
| warnings-as-errors | `python3 -I -B -W error verify_aklt_kreiss_hn7_ordinal_sft_cf.py` | 0 | 0 B |

- Checks: `8/8 PASS` (`C01`..`C08`); traps: `8/8 FIRED` (`T01`..`T08`).
- AST hygiene: `0` `ast.Assert` nodes, `0` float literals, stdlib-only
  imports (`fractions`, `hashlib`, `json`, `os`, `sys`).
- Payload SHA-256 (first 12 hex): `8e32abc0ace1`.
