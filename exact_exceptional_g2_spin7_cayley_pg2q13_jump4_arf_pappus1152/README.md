# Exact Exceptional G2/Spin(7) Split-Cayley, Exhaustive PG(2,13) Ramanujan, Jump #4 g(25)=30, and Q8-CFI Ribbon-Genus Arf Study

Verifier: `verify_exceptional_g2_spin7_cayley_pg2q13_17_jump4_3pin_q8cfi.py`
(10/10 exact checks, 12/12 adversarial traps, pure Python stdlib `int`/`Fraction`,
zero floats, 3-mode byte-identical `results.json`).

All arithmetic is exact rational arithmetic over `Q` (stdlib `int` and
`Fraction` only); no floating point is used anywhere.

## Pillar A: Exceptional G2 subset SO(7) and Spin(7) subset SO(8) Pade/Cayley obstruction and split retractions

- All-m Pade impossibility (checks C01-C02, traps T01-T03): constructing the
  14-dimensional `g_2` (from the Fano associative 3-form `phi`) and the
  21-dimensional `spin(7)` (from the Cayley 4-form `Phi = e_0 ^ phi + *phi`)
  over `Q`, the monolithic diagonal Pade approximants `[1/1]` (= Cayley),
  `[2/2]`, and `[3/3]` stay inside `SO(7)`/`SO(8)` yet strictly escape `G_2`
  (8/35 nonzero tensor errors, e.g. `-18/2125`) and `Spin(7)` (16/70 errors,
  e.g. `-2048/122825`). By Cauchy additive-angle positivity
  (`(w_1+w_2)^(2m+1) > w_1^(2m+1) + w_2^(2m+1)` on `G_2` and `3^(2m+1) > 3`
  on `Spin(7)`), no finite diagonal Pade `[m/m]` (`m>=1`) preserves the
  non-quadratic groups `G_2` or `Spin(7)`; only bilinear quadratic groups
  (`O`, `U`, `Sp`) close under the monolithic Cayley transform.
- Exact zero-inversion split-Cayley retractions (check C03, trap T04): all
  14/14 RREF basis matrices of `g_2` and all 21/21 RREF basis matrices of
  `spin(7)` satisfy `E^3 = -E` (equivalently `w^2 = 1`), so the 14-factor
  `G_2` and 21-factor `Spin(7)` products
  `prod_a (I + 2*(t_a*E_a + t_a^2*E_a^2)/(1 + t_a^2))`
  preserve `phi` (0/35 errors) and `Phi` (0/70 errors) identically, with no
  matrix inversion anywhere.

### Split-Cayley retraction handoff in results.json

Check `C03_rank1_split_cayley_retractions_and_quadratic_closure` in
`results.json` exports the full retraction schedules for downstream reuse:

- `split_cayley_formula`: `U(t) = prod_a (I + 2*(t_a*E_a + t_a^2*E_a^2) / (1 + t_a^2))`
- `g2_14_rank1_basis_schedule`: 14 entries, each `{idx, upper_entries, w_sq}`
  giving the exact nonzero upper-triangular entries of each rank-1 `E_a` with
  `w_sq = 1` (i.e. `E_a^3 = -E_a`)
- `spin7_21_rank1_basis_schedule`: 21 entries in the same format
- `g2_rank1_basis_count`: `"14/14"`, `spin7_rank1_basis_count`: `"21/21"`
- `g2_14factor_product_phi_errors`: `"0/35"`,
  `spin7_21factor_product_Phi_errors`: `"0/70"`
- `quadratic_bilinear_closure_verified`: `["SO(7)", "Sp_J8"]`

## Pillar B: Exhaustive PG(2,13), PG(2,16/17) non-conic arcs, Jump #4 g(25)=30, and mixed antichains

- Exhaustive PG(2,13) and PG(2,16/17) (checks C04-C05, traps T05-T06):
  lossless `S_4`-reduced enumeration finds all 9,544 complete arcs in
  `PG(2,13)`, partitions them into 54 verified `PGL(3,13)` isomorphism
  classes (`k=8:2, 9:29, 10:21, 12:1, 14:1`), and certifies 54/54 strictly
  Ramanujan by exact-`Z` Bareiss determinant evaluation (0 exceptions;
  combined with `q<=11`, zero non-Ramanujan complete arcs exist for `q<=13`).
  The sharpest non-conic/minimal/half-hyperoval arcs in `PG(2,16)` (`k=9`,
  `k=10` with `9 < lam2 < 19/2`) and `PG(2,17)` (`k=10`, `k=11`) also pass
  exact Bareiss, contrasting with `PG(2,19)` `k=12`
  (`110719327647/11314277740 > R_FL(132/41)`).
- Jump #4 `g(25)=30` and mixed antichains (checks C06-C07, traps T07-T08).
  Definitions used throughout:
  - `V(S) = max |I(P)|` over weighted posets `P` whose order-ideal weight
    sums all lie in `S - min(S)`, where `I(P)` is the set of order ideals of
    `P` and `|I(P)|` counts them.
  - `g(n) = min over all bipartitions S_0 union S_1 = [0..n]` of
    `V(S_0) + V(S_1)`.
  The lossless `E<=3` cascade for `n=11..25`
  (`[477,618,767,963,1105,1124,1039,870,598,368,188,78,20,2,0]`) proves
  exact `g(22..24) = [26,27,28]` and Jump #4 `g(25)=30` (`V0=15, V1=15`).
  Exact unrestricted mixed-block antichain maxima on `[0,256]` give
  `antiper113_P226: 64 < liouville(n+1): 256 < liouville(n^2+n+1)
  [non-automaticity open]: 512 < s_2^s_6: 4096 < liouville^tm: 8192 <
  cubic Beatty: 131072` (the other 4 sequences proved non-automatic), while
  `P=226` lifts to `2^9 = 512` on `[0,1024]`.

## Pillar C: First 3-pin 2-WL (5-WL shadow)-blind Q8-CFI(Pappus_18) and centerless S3-CFI law

- First 3-pin 2-WL and GF(2,3,5,7)-blind pair plus Ribbon-Genus Arf law
  (check C08, traps T09, T12): the exact `mod_{tw<=2}` frontier reaches
  `mod=5` (`McGee_24`). `Q_8-CFI(Pappus_18)` (`N=1,152`, `mod=4`,
  `GF(2,3,5,7)` ranks `[288,390,392,392]`, 0-pin blind) has
  `|Aut(Pappus_18)|=216` partitioning all 816/816 base triples into 10
  orbits; 10/10 verified order-4 brambles plus 60/60 explicit 1,152-vertex
  `Z(Q_8)` gauge-push isomorphisms prove 3-pin `2-WL` blindness across all
  254,158,080 vertex triples. Canonical `cn==8` gadget recovery
  (`same={8}`, `diff={1}`) and the universal `Q_8`-CFI Ribbon-Genus Arf law
  `T(G_0) - T(G_1) = 2^(3*b_1 - 2*g)` (`Arf=0`, `symp_r=2g`, certified
  across 10 embeddings including planar `K_4` `g=0` giving `512 vs 0`,
  `H_14` torus `g=1` giving `2^22`, and `Pappus_18` `g=3` giving
  `545259520 vs 528482304`, ratio `65:63`, `diff=2^24`) unconditionally
  prove `G_0 != G_1`.
- Centerless S3-CFI universal law and rank dichotomy (checks C09-C10, traps
  T10-T11): despite `Z(S_3)=1`, `S_3`-CFI still obeys
  `k_sep(G) = mod_{tw<=2}(G)` (`K_3` 0-pin, `K_4`/`K_{3,3}` 1-pin, `Q_3`
  1-pin blind `249==249` and 2-pin split). On bipartite bases (`K_{3,3}`,
  `Q_3`), the commutator twist `(012)` in `[S_3,S_3]=A_3` stays 100%
  `GF(2,3,5,7)`-blind while the odd twist `(01)` not in `[S_3,S_3]` breaks
  the `GF(2)` rank (`82 vs 80`, `108 vs 110`).

## Certified results (10/10 checks)

1. `C01_g2_pade_obstruction_and_all_m_cauchy`: 14D `g_2` Pade escape plus
   all-m Cauchy discrepancy (m=1..12 all nonzero).
2. `C02_spin7_pade_obstruction_and_all_m_cauchy`: 21D `spin(7)` Pade escape
   plus all-m Cauchy discrepancy.
3. `C03_rank1_split_cayley_retractions_and_quadratic_closure`: exact
   zero-inversion `E^3=-E` split-Cayley retractions for `G_2` (14 factors)
   and `Spin(7)` (21 factors); schedules exported (see handoff above).
4. `C04_exhaustive_pg2_13_pgl_census`: 9,544/9,544 complete arcs in
   `PG(2,13)`, 54/54 `PGL(3,13)` classes, all strictly Ramanujan.
5. `C05_pg2_16_17_nonconic_bareiss_and_q19_boundary`: sharp non-conic arcs
   in `PG(2,16)`/`PG(2,17)` pass exact Bareiss; `PG(2,19)` `k=12` boundary
   counterexample recorded.
6. `C06_erdos1183_exact_jump4_g25`: exact `g(22..24)=[26,27,28]` and Jump #4
   `g(25)=30` under the `V(S)`/`g(n)` definitions above.
7. `C07_unrestricted_mixed_antichains_benchmark`: exact mixed-block
   antichain maxima on `[0,256]` and the `P=226` lift to 512 on `[0,1024]`.
8. `C08_pappus18_first_3pin_2wl_5wl_shadow_blind_and_mod_frontier`: first
   3-pin 2-WL-blind `Q_8-CFI(Pappus_18)` pair (`N=1152`) plus the universal
   Ribbon-Genus Arf law `T(G_0)-T(G_1)=2^(3*b_1-2*g)`.
9. `C09_centerless_s3_cfi_mod_law`: `S_3`-CFI obeys
   `k_sep(G)=mod_{tw<=2}(G)` despite trivial center.
10. `C10_s3_cfi_abelianization_gf2_rank_dichotomy`: commutator twists stay
    `GF(2,3,5,7)`-blind on bipartite bases while odd twists break the
    `GF(2)` rank.

## Adversarial traps (12/12)

1. `T01_monolithic_cayley_escapes_G2`
2. `T02_monolithic_cayley_escapes_Spin7`
3. `T03_unsorted_cayley_4form_orientation_collapse`
4. `T04_so7_complement_breaks_G2_phi`
5. `T05_pg2_13_incomplete_7arc_caught`
6. `T06_pg2_16_sharp_k10_bareiss_lower_bound_gt_9`
7. `T07_erdos1183_n25_e3_impossibility`
8. `T08_mixed_antichain_5th_period_block_overflow`
9. `T09_pappus18_mod4_exact_sharpness`
10. `T10_s3_commutator_twist_noniso_despite_trivial_abelianization`
11. `T11_s3_odd_twist_breaks_gf2_rank_bipartite`
12. `T12_planar_g0_k4_zero_transversals_in_G1`

Each trap is a deliberate near-miss input that a correct verifier must
reject; all 12 are caught.

## Reproduction (3 modes, byte-identical results.json)

From inside this directory:

```
python3 -I -B verify_exceptional_g2_spin7_cayley_pg2q13_17_jump4_3pin_q8cfi.py
python3 -I -O -B verify_exceptional_g2_spin7_cayley_pg2q13_17_jump4_3pin_q8cfi.py
python3 -I -B -W error verify_exceptional_g2_spin7_cayley_pg2q13_17_jump4_3pin_q8cfi.py
```

Each mode must exit 0 with empty stderr and regenerate a `results.json`
byte-identical to the committed one (sha256 prefix `4c6c587e9397`).

## SHA256 digests

```
2eea818879a27b6eac4f0e46a156d1fcf9e0fe111ea803726fb436294a062435  verify_exceptional_g2_spin7_cayley_pg2q13_17_jump4_3pin_q8cfi.py
4c6c587e9397c5dabaf30fa84b462afc5e35f4f3fb9f9294c018d73a92e6e1bd  results.json
```

`SHA256SUMS.txt` in this directory lists the digests of all three files
(`.py`, `results.json`, `README.md`) with relative paths; verify with
`sha256sum -c SHA256SUMS.txt`.
