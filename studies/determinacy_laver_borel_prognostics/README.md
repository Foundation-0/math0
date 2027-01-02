# Ordinal Determinacy x Laver Self-Distributive Tables x Borel Prognostics: Exact Finite Collision Certificates

Standalone pure-stdlib Python study (`int`/`Fraction` exact arithmetic, zero floats, zero bare `assert` statements) verifying six exact checks `D1..D6` plus six strict adversarial traps `T1..T6` across Taranovsky referee-axiom (`TA`) determinacy vs ordinary determinacy on finite game trees, Laver self-distributive tables `A_1..A_4` as one-sided elementary-embedding comparison squares, a cyclic axiom-dependency fixed-point propagator audit, non-Archimedean infinitesimal bias `p* = 1/2 + eps` satisfying all six Borel-prognostic axioms `(P1)-(P6)` while no real bias represents it, Kesten `F_2` spectral expansion with Walsh-Bernoulli orthonormality, and simultaneous augmenting-path Borel matching with a weak-independence wall.

## Contents

- `verify_determinacy_prognostics_collision.py`: standard-library Python verifier using exact integers and `fractions.Fraction` across 6 check suites and 6 adversarial traps, with zero floats and zero bare `assert` statements (AST-verified: 0 `ast.Assert` nodes, 0 float constants).

- `DISCOVERY_MAP.md`: full discovery map with the prior-work delta, the exact verified results table, the adversarial-trap census, and the honest-scope statement on the audited public manuscripts.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with empty stderr and byte-identical stdout SHA-256 `8c4427f5710b39aede5499fa2e29449a7e39340b86d1d86f6f13e684781e5502` and payload SHA-256-12 `cc18ba50579e`:

```bash
python3 -I -B verify_determinacy_prognostics_collision.py > out_ib.json
python3 -I -O -B verify_determinacy_prognostics_collision.py > out_iob.json
python3 -I -B -W error verify_determinacy_prognostics_collision.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

All modes report `all_passed: true`, `checks: 6/6`, `traps: 6/6`.

## Certified Results

| Check | Exact verified result |
|---|---|
| `D1` Referee (`TA`) vs ordinary determinacy | Exhaustive over all `65,536` 4-ply binary games (`I` wins `22,687`, `II` wins `42,849`, `0` undetermined) and all `512` 2-ply ternary games (`169`/`343`): `TA` subset-move quasistrategy coincides with ordinary determinacy on every finite well-ordered game tree, with exact closed-form counts (`22687/65536`, `169/512`). Contrasts with imperfect-information Matching Pennies: pure maximin `0 < 1` minimax, exact mixed Nash value `1/2`. |
| `D2` Laver tables `A_1..A_4` as `UA` comparison squares | All `8+64+512+4096 = 4,680` left-distributive triples `L_j(L_k(l)) == L_{j*k}(L_j(l))` certified across sizes `2,4,8,16` with first-row periods `[1,2,4,4]`; finite ultrafilter dichotomy: all `4` ultrafilters on `{0..3}` principal, Sperner antichain of size `20` on `{0..5}` pairwise RK-incomparable, and `16` color-preserving maps on the 2-colored space split into RK-incomparable filters. |
| `D3` Cyclic axiom fixed-point propagator | On a 4-node mutual-recursion cycle with bitmask lattice `{propext=1, Classical.choice=2, Quot.sound=4}`: a stale 1-pass cached summary yields root mask `1` (silently dropping bits `2` and `4`), while the uncached fixed-point loop converges in exactly `4` rounds to `[7,7,7,7]` and flags an injected unauthorized axiom `bit=8` at the root. |
| `D4` Infinitesimal bias `p* = 1/2 + eps` | Exact `Q[eps]` polynomial arithmetic proves all six axioms `(P1)-(P6)` exhaustively on `2^2` (16 events) and `S_3`-permutation invariance on `2^3` (6 x 256 checks), yet no real `p in [0,1]` represents it: `H_1 > T_1` rules out `p <= 1/2`, `H_{n+1} < T_n` for all `n = 1..25`, and every real `p > 1/2` contradicts at explicit finite `n*` (`51/100 -> 17`, `11/20 -> 3`, `3/5 -> 2`, `3/4 -> 1`, `9/10 -> 1`). |
| `D5` Kesten `F_2` expansion & Walsh orthonormality | Exact Bernoulli-Walsh orthonormality `E_p[phi_S phi_T] = (p(1-p))^{\|S\|} delta_{ST}` across all `256` pairs on `{0,1}^4` for `p in {1/5, 1/3, 1/2, 3/4}`; Kesten bound `rayleigh^2 <= 12` (max `9216/1369 < 12` on the 17-node 4-regular tree); sharp threshold `n* = 20` (`(3/4)^19 > 1/256 > (3/4)^20`); Cauchy-Schwarz expansion `B(u) >= min(8u, 15/16)` on all `63` grid points with `u = 1/16 -> > 256/271 > 15/16`. |
| `D6` Simultaneous augmenting matching & WI wall | Layer-by-layer simultaneous augmenting-path matching achieves `16/16` on the 3-regular `Z_16` expander (shifts `{0,1,5}`) and the exact multi-round length `1,3,5,7` cascade `[9,3,2,1,0]`; weak-independence failure for `P = {1/3, 2/3}`: symmetric odd-`n` events keep `max_P beta_p > 1/2` while the joint probability drops below `1/100` at `n = 51`; Dedekind-finite zero defect on `S_6` (`720/720` bijections). |
| `T1..T6` adversarial traps | All 6 caught: Matching Pennies breaks determinacy (`0 < 1`); Laver `A_3` has `250/512` non-associative triples while `100%` left-distributive and the Sperner antichain of size `20` breaks linear filter comparison; stale 1-pass cache misses cyclic `Classical.choice` while the fixed-point audit catches it and unauthorized `bit=8`; exact integer contradiction `51^17 < 100*49^16` and `51^18 > 100*49^17` at sharp `n* = 17`; `n = 19` fails the `1/256` Kesten threshold while `n = 20` succeeds; Hall deficiency `\|N({0,1,2})\| = 2 < 3` caps matching at `15/16`. |

## Scope and Limits

The verifier certifies the finite exact-arithmetic identities listed above on explicitly constructed witnesses. It does not formalize the audited manuscripts' infinitary claims: large-cardinal relative consistency statements (Vopenka's principle, a proper class of extendibles, the HOD-conjecture refutation) and ZF Borel-code transfers are verified only via their exact finitary algebraic, combinatorial, and game-theoretic shadows plus the cyclic dependency-logic audit; no consistency proof of Vopenka cardinals is claimed. Cross-references: the Laver comparison tower continues the study in `math0#704`.

## Attribution

- Gabriel Goldberg (Berkeley IMT): `CanonicalModel_12_31_2026.pdf` (canonical inner model of `AD_R` + `omega_1` supercompact, HOD-conjecture refutation).
- Serafim Batzoglou: `ordinal-determinacy@v3.0.0` / `hexagonmath.org/2612.11755v3` (Taranovsky Referee Axiom `TA`, `UA_ord`, `UAIntegrity.lean` cyclic propagator).
- Elliot Glazer: `elliotglazer/coin-flips`, `borel-prognostics.pdf` (axioms `(P1)-(P6)`, Lemma 7.2 simultaneous augmenting-path matching, Lemma 7.3 Kesten `F_2` expansion, Section 9 infinitesimal counterexample).
- Richard Laver: self-distributive tables `A_n` and the `I_3`/`I_1` elementary-embedding hierarchy.
