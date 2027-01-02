# Selmer x Radon x Cap-Game x Bunkbed: Post-Millennium Exact Certificates

Standalone pure-stdlib Python study (`int`/`Fraction` exact arithmetic, zero floats, zero bare `assert` statements) verifying six exact check pillars `P1..P6` plus six strict adversarial traps `T1..T6` across `GL_2(F_p)` Radon/Steinberg collapse on symmetric powers, conductor-162 elliptic-curve transfer at `p=5` and `p=7`, `Sym^5(176c2)` `admissibility_29` invariants with `Q_8 -> SL_2(F_7)` Schur-index contrast, the `PG(2,29)` vs `PG(2,31)` Plate 9 `A_5` 6-arc cap-game bifurcation, the `H_54` bunkbed counterexample with its razor-thin asymmetric rational refutation pocket, and Baez PMP7 Goldreich-Levin / Valiant `perm == det (mod 2)` shadows.

## Contents

- `verify_selmer_radon_cap_bunkbed.py`: standard-library Python verifier using exact integers and `fractions.Fraction` across 6 check pillars and 6 adversarial traps, with zero floats and zero bare `assert` statements (AST-verified: 0 `ast.Assert` nodes, 0 float constants).

- `DISCOVERY_MAP.md`: full discovery map with the prior-work delta, the exact verified results table, the adversarial-trap census, and the honest-scope statement on the audited public manuscripts.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `6cc80f08e071876c2f15f5547bc5056ddd45c95ca9e71e1c022f3fdc3b9fd827` and payload SHA-256-12 `f19c1d8f0edf`:

```bash
python3 -I -B verify_selmer_radon_cap_bunkbed.py > out_ib.json
python3 -I -O -B verify_selmer_radon_cap_bunkbed.py > out_iob.json
python3 -I -B -W error verify_selmer_radon_cap_bunkbed.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

All modes report `status: PASS`, `pillars_passed: 6/6`, `traps_caught: 6/6` with empty stderr.

## Certified Results

| Check | Exact verified result |
|---|---|
| `P1` `GL_2(F_p)` Radon exactness & Steinberg collapse | For all 7 admissible `(p,k)` pairs (`p in {5,7,11}`, `N=2k+1 <= p-2`): injective `Phi` (`rk = 4k+2`), `GL_2(F_p)`-stable, exact Radon sequence `im(R) == im(Phi) == ker(S)`. Prop 4.1 binomial multipliers certified mod `p`. At `N = p` (`(5,2),(7,3)`): `rk(Phi)` collapses from `2p` to exactly `p-1` (`4` at `p=5`, `6` at `p=7`) and `S*R = 0` breaks (`60`/`112` nonzeros). |
| `P2` Conductor-162 curve, `p=5` & `p=7` transfer | Minimal model `[1,-1,1,25,1]` scales to `Y^2=X^3+405X+486`, supersingular at `5` (`a_5=0`); 5-torsion line-sum sextic certified irreducible mod `13` and `37`; exact `Q[w]/(f)` arithmetic proves the duplication map identically interchanges the two quadratic roots. All 7 `p=7` transfer curves pass pole-order and fixed-line exclusion checks. |
| `P3` `176c2` `admissibility_29` & `Q_8` Schur contrast | Legendre counts certify `a_p` at 8 primes (`a_29=0`); Weil `Sym^5` functional-equation symmetry holds at all 8; every invariant of `admissibility_29.json` reproduced exactly. `Q_8` Schur-index obstruction over `Q` (`a^2+b^2 != -1`, `rank(L)=2`) contrasts with explicit `Q_8 -> SL_2(F_7)` splitting via `2^2+3^2 == -1 (mod 7)`. |
| `P4` `PG(2,29)` vs `PG(2,31)` cap-game bifurcation | Regular pentad + 6th move has exact `\|Aut\| = 60` (`A_5`) on both boards; all 16 Plate 9 moves form a valid 16-arc. Plate 9 line at `(6,-12)` gives `319 == 0 (mod 29)` vs `9 (mod 31)`: `0` legal moves remain on `PG(2,29)` (Player 2 wins at move 16) vs exactly `4` legal moves on `PG(2,31)`, each leaving `0` moves (Player 1 wins at move 17). |
| `P5` `H_54` bunkbed & rational refutation pocket | Pure-integer `Bell(5)=52` transfer-matrix DP certifies exact `2^130` mass conservation and reproduces the exact 41-digit refutation gap `N^+ - N^- = -44048346544912417043202761606423595644343 < 0`. Generalized rational DP shows `H_54` refutes Bunkbed ONLY inside the asymmetric pocket `(49/100, 55/100)`, flipping back to `HOLDS` 1% below `p=1/2`. |
| `P6` Baez PMP7: Goldreich-Levin & Valiant shadows | Exact `Fraction` Walsh-Hadamard spectra on `F_2^4`, `F_2^6` certify Parseval `= 1`, the list-decoding bound `<= 1/(4*eps^2)`, and saturation on Rothaus bent functions. Exact Ryser `perm` vs Laplace `det` over `3x3`/`4x4` integer matrices certify universal `perm == det (mod 2)` vs strict `Z` separation and `perm(AB) != perm(A)perm(B)`. |
| `T1..T6` adversarial traps | All 6 caught: `N=p` Steinberg collapse; mutated 162-sextic breaking duplication interchange plus fake pole `q=11`; corrupted `176c2` `a_5` breaking `admissibility_29` plus `Q` vs `F_7` Schur contrast; `PG(2,29)` collinearity trap and `PG(2,31)` move-18 dead end; `K_3` bunkbed `N^+ = 40 > 25 = N^-` plus 1-spoke `H_54` perturbation destroying the gap; bent-function predictor ceiling and permanent non-multiplicativity. |

## Scope and Limits

The verifier certifies the finite exact-arithmetic identities listed above on explicitly constructed witnesses. It does not claim unconditional global resolution of the open `l=29` Bloch-Kato rank-2 upper bound for `Sym^5(176c2)`, the `q=37` cap game, or Impagliazzo's five-world separation; the `N=p` Steinberg collapse, the `H_54` `(49/100, 55/100)` refutation pocket, and the `PG(2,29)` vs `PG(2,31)` bifurcation are certified only on the tested finite witnesses.
