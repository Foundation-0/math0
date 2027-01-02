# Graph Canonical Labeling x Exceptional Cases: SRG/CFI Refinement Ceilings, Association-Scheme Twins, and Exact Exceptional-Geometry Bridges

Standalone pure-stdlib Python study (`int`/`Fraction` exact arithmetic, zero floats, zero bare `assert` statements) verifying six exact checks `C1..C6` plus six strict adversarial traps `T1..T6` across graph canonical labeling refinement thresholds, strongly regular graph (SRG) `2`-WL blindness, Cai-Furer-Immerman (CFI) killers, `D_4` vs `Q_8` association-scheme twins, and exceptional-geometry bridges (`E_7` minuscule weights to Schläfli `srg(27,16,10,8)` and `T(8)`/`Chang` Seidel two-graphs, 18 Deligne-Simpson cases, `AG(2,3)` Sidon caps).

## Contents

- `verify_canonical_exceptional_collision.py`: standard-library Python verifier using exact integers and `fractions.Fraction` across 6 check suites and 6 adversarial traps, with zero floats and zero bare `assert` statements (AST-verified: 0 `ast.Assert` nodes, 0 float constants).

- `DISCOVERY_MAP_CANONICAL_EXCEPTIONAL.md`: full discovery map with the prior-work delta, the exact verified results table, the adversarial-trap census, and the verdict on the audited public manuscripts.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `61f50dc601996e559500d39d7d5739522f767db6f0629a1470969eb3ae167b0a` and payload SHA-256-12 `f48ca89dce38`:

```bash
python3 -I -B verify_canonical_exceptional_collision.py > out_ib.json
python3 -I -O -B verify_canonical_exceptional_collision.py > out_iob.json
python3 -I -B -W error verify_canonical_exceptional_collision.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

All modes report `all_passed: true`, `checks: 6/6`, `traps: 6/6`.

## Certified Results

| Check | Exact verified result |
|---|---|
| `C1` SRG `2`-WL blindness & Ch. 24 `t(G)` ceiling | Exact Bose-Mesner identity `A^2 = kI + lam*A + mu*(J-I-A)` and `2`-WL indistinguishability on `srg(16,6,2,2)` (`L_2(4)` vs Shrikhande, `K_4` count `8` vs `0`), `srg(28,12,6,4)` (`T(8)` vs 3 Seidel-switched Chang graphs, identical `S^2+6S-27I=0`, all 4 split by per-vertex neighborhood-triangle spectra), and `srg(25,12,5,6)` (`Paley(25)` vs non-cyclic `L_3(5)`, while cyclic `L_3(5)` matches `Paley(25)`). Exhaustive Ch. 24 refinement threshold: cycle powers `C_{4m+1}^m` collapse to `t=2`, but every SRG hits the exact ceiling `t(G) = b(G) = k = Delta(G)` (`6, 12, 12, 10`). |
| `C2` CFI `2`-WL killers & exact canonical labeling | Strictly 3-regular `CFI_0/1(K_4)` (`n=40`) and `CFI_0/1(K_{3,3})` (`n=60`), both 100% `2`-WL indistinguishable. All-root Ch. 24 test: gadget roots give `t=3` while edge roots achieve the minimizing `t(G)=2 < Delta=3`. Exact individualization-refinement canonicalizer splits `CFI_0(K_4) != CFI_1(K_4)`, is relabeling-invariant, and certifies `\|Aut\| = 192 = 2^{b_1(K_4)} * \|S_4\|`. |
| `C3` `D_4` vs `Q_8` scheme blindness | Conjugacy-class association schemes of `D_4` and `Q_8` have 125/125 identical Bose-Mesner structure constants `p_{ij}^k` and are isomorphic as 5-colored graphs; the squaring operator (`6` vs `2` solutions to `g^2=1`) and directed 2-generator Cayley `2`-WL split them. |
| `C4` `E_7` Serre II + Schläfli/`T(8)` bridge | From `E_8` (240 roots) to `E_7` (126 roots) to 56 minuscule weights: exact `A_1 x D_6` branching (`24+32=56` minuscule, `3+66+64=133` adjoint), chiral perpendicular-system split across all 8 sign triples (4 of type `D_4` with 24 Hurwitz roots vs 4 of type `A_1^4` with 8 roots), exact Schläfli `srg(27,16,10,8)` from a fixed minuscule weight, and an explicit zero-sum 28-element antipodal transversal yielding exact `T(8) = srg(28,12,6,4)` with `S^2+6S-27I=0`. |
| `C5` Deligne-Simpson, all 18 cases | All 14 type-E cases (`3` `E_6`, `4` `E_7`, `7` `E_8`): root counts `36/63/120`, Levi-Richardson = Bala-Carter dominant coroot coincidence, and `m*dim = 2*\|Phi+\|*a` (dims `16..190`). All 4 non-simply-laced cases (`G_2`, `F_4`): tame-invariant minus Swan-conductor excess exactly `[1, 2, 1, 1]`. |
| `C6` Fake projective planes, `AG(2,3)` caps | Exhaustive cap census on `AG(2,3) = F_3^2`: max cap size 4 with exactly 54 four-point caps and 0 five-point caps; signed Sidon-set census in `F_3^2 x Z_2` is exactly `{0:1, 1:18, 2:144, 3:576, 4:432}` with 0 of size 5; `216 + 216 = 432` equality-case full-plane sumset coverings. |
| `T1..T6` adversarial traps | All 6 caught: `2`-WL blindness on non-isomorphic SRGs plus the cyclic Latin-square isomorphism trap; CFI blindness plus gadget-root vs edge-root `t` sensitivity; `D_4`/`Q_8` scheme blindness vs squaring and directed Cayley; `E_7` sign-flip and wrong spin chirality breaking the bridges; perturbed `E_8` Bala-Carter diagram dropping centralizer dim `190 -> 108`; exhaustive impossibility of size-5 caps and size-5 signed Sidon sets. |

## Scope and Limits

The verifier certifies the finite exact-arithmetic identities listed above on explicitly constructed witnesses. It does not formalize the audited manuscripts' asymptotic claims (e.g. `d^{O(log d)} n^{O(1)}` canonical labeling): the Ch. 24 refinement-threshold computations are exact exhaustive implementations of the manuscript's Definitions 24.1/24.4/24.10 on the tested graph families, and the SRG ceiling `t(G) = Delta(G)` is proved here only for the tested SRGs, not as a general theorem. The `E_7`/`E_8` root computations use the standard even-coordinate-model realizations; Deligne-Simpson centralizer dimensions are checked against the paper's Table 1 values row by row.
