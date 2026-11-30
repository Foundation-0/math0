# Exact Verification Report: Spectral, p-Adic, and Combinatorial Finite Witnesses

- **Certificate Schema:** `math0.spectral_combinatorial_witnesses.v1`
- **Oracle Class:** `exact` (pure arbitrary-precision Python `int` / `fractions.Fraction`; zero floating-point literals or calls, zero bare `assert`s)
- **Lean Formalization:** `LuminaBenchPureInitCompanion.lean` (`leanprover/lean4:v4.36.0`, `167` LOC, `12/12` public theorems audited via `#print axioms`: `11` zero-axiom `[]` + `1` `[propext]`, `0` `Classical.choice`, `0` `sorry`, `0` external packages)

---

## 1. Exact Pure-Z/Q Oracle Modules

| Module | Scope & Primary Witness | Negative / Boundary Controls |
|---|---|---|
| `spectral_rank_bounds` | `102`-v `(34,17,17,34)` rank-4 $\lambda_2=17$ (`1445` edges, `15`-point $LDL^T$ inertia, `98`-d cell nullspace, Faddeev–LeVerrier `[1,0,-1445,0,334084]`); unrestricted $n \le 102$ exact search (`0` with $n \le 96$, `97`-v `(27,19,15,36)` min asym, `98`-v `(33,16,16,33)` min sym, `(34,17,17,34)` unique integer $\ge 17$) | 1-edge cell perturbation increases rank $>4$; `96`-v `(32,16,16,32)` boundary hits `(1,1,94)` at $\mu=16$ |
| `vandermonde_permanent` | $p=37$ Teichmüller tangent split mod `1369`, doubling sign `-1 mod 1369`, lift `222`, $6$-pair Fourier minor $M_{35} \equiv 5 \pmod{37}$, permanent `1110 mod 1369`; `p=5, 13, 17` Ryser mod $p^2$ | Eligible $n=13$ vanishes mod `169`; perturbed `quad_0` breaks $M_{35} \ne 5$ |
| `sun_prime_three_counterexample` | Direct binomial double-sum $(W_3 - 3 W_1)/9 = 43696784/1875$ at $x=12/5$ ($v_3 = -1$) | $p=7$ satisfies $7$-integrality; $p=5$ excluded ($5 \mid \mathrm{den}$) |
| `chromatic_cycle_clique_bound` | Exact calibration against colorings (`n=3..6, q=0..4`); `58/58` even cycles $n \in [6, 120]$ fail log-concavity at $x=9/4$ (`C_6 = -3869325/524288`) | $C_4$ (`6705/1024`), $C_5$ (`1117125/65536`), and odd $C_n$ ($n \le 51$) non-negative on rational grids |
| `pisano_pair` | $z_a(\operatorname{lcm}(m,n)) = \max(z_a(m), z_a(n))$ across all admissible triples (`m,n in 2..24`); $(0,-2)$ missing order `2` across $m \in [1, 400]$; `(t^2-t, t^3)` for $t=2,3$ | Off-domain `(a=4, m=2, n=3)` collapses `(1, 2, 1)`; `(0, -3)` hits zero-count `2` |
| `apery_spectrum_kb` | `114` coprime triples (`1 <= a < b <= 11`, `k=3..5`) two-floor Apéry spectrum vs direct sumset reachability | Non-coprime `(2, 4, 12)` raises `UNREACHABLE_RESIDUE` |
| `trinomial_cube_ratios` | `41` trinomial cube sums vs 6th-order holonomic recurrence + `10` Newton forward-difference polynomial sign certificates ($n \ge 10$) | Perturbed recurrence coefficient breaks equality at $n=3$ |
| `neighboring_products_plus_one` | Constructive valid permutations with neighboring-product sum $2^m + 1$ for all `138` orders $n \in [13, 150]$ | Invalid `[1, 2, 3, 4]` gives `20 - 1 = 19` (not $2^m$) |
| `rank_two_prime_power` | Bitmask DP differential check vs brute force (`q=3`, `625` inputs); sharp $4q-4$ lower & $4q-3$ upper witnesses for $q \in \{5, 7, 25\}$; Lucas carry-window checks | Inadmissible vector `(5, 0)` rejected with `INADMISSIBLE_VEC` |
| `classical_witnesses_and_obstructions` | Thābit $n=2,4$ prime vs $n=3$ $r=287=7 \cdot 41$; Qin Jiushao coprime vs non-coprime CRT; exact $D B_{\mathrm{eq}}$ inertia `(2, 0, 2)` & $102$-v adjacency inertia `(2, 98, 2)` | Qualitative scope notes explicitly separated from machine-verified witnesses |

---

## 2. Pure-`Init` Lean 4.36.0 Companion (`LuminaBenchPureInitCompanion.lean`)

`LuminaBenchPureInitCompanion.lean` uses zero `import`s (`lake-manifest.json` `packages = []`) and zero `Classical.choice`. All `12` public theorems are explicitly scoped as constructive arithmetic and quotient/recurrence witnesses (the full graph-rank, integer search, Fourier, and DP computations are executed by `spectral_combinatorial_oracles.py`):

- **Zero-Axiom (`[]`, `11` theorems):**
  `cellCount_total`, `eq_eig_34`, `eq_eig_17`, `eq_eig_neg17`, `eq_eig_neg34`, `spectral_102_refutes_631_and_642`, `spectral_97_asymmetric_p4_blowup_beats_102`, `spectral_98_symmetric_algebraic_gap`, `vandermonde_n37_padic_witness`, `sun_p3_n1_v3_minus_one`, `pisano_mod3_neg2_period_two`.
- **`[propext]` Only (`1` theorem):**
  `pisano_zero_two_odd_part_obstruction`.

---

## 3. Artifact Manifest & Verification Receipts

- **Sealed Certificate Payload SHA-256:** `4de2a5a20c3a76167a529877d31d4577522240603d0ab3f14a77de1e3ae1a23a`

| File | Bytes | SHA-256 |
|---|---:|---|
| `LuminaBenchPureInitCompanion.lean` | `6,502` | `c6ed7bf7f70a630fb234b2d4564bfd2f9dafb061d2d258d14b4072c71631ffcd` |
| `lakefile.toml` | `140` | `f549bc850da12bae300f5398f46b8d3e7660e45936824835ea3f42850364fea2` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `142` | `58b4720c6e0961ff3bcf3c3f801be85f2252831b631912cbf05a34f5d02a8950` |
| `spectral_combinatorial_oracles.py` | `64,090` | `ddd8b2ba81e3b4bdb66d9d4e7a50900ee4201f70711ea90d03c986a6b00d775f` |
| `spectral_combinatorial_verify.py` | `25,767` | `dcb8eac4a9ef890aa3c8286139159c1689d685a4fa6eebdaa978cefa19593224` |
| `test_spectral_combinatorial.py` | `12,858` | `0dab4bb41170852559550a845876bb3240549f5845777a47cd1a2a365a2d5ac2` |
| `spectral_combinatorial_certificate.json` | `8,670` | `21fd2203c3bbf673f232882123fa514e8ff27f1ebdb2d307c8397ccfbde8cfd7` |

## 4. Prior Work Attribution

All upstream mathematical problems and constructions belong to their original authors in `LuminaBench/solved-conjectures` and the respective literature (equitable blowup spectra, Vandermonde $p$-adic tangent lifts, Sun binomial congruences, chromatic cycle log-concavity, Pisano zero tables, Apéry spectra, trinomial cube recurrences, neighboring-product permutations, and zero-sum lifts over $\mathbb{Z}_q^2$, plus classical results of Thābit ibn Qurra and Qin Jiushao). This directory contributes clean-room zero-float Python verification engines, unrestricted finite search proofs (`n <= 102`), negative controls, and a standalone pure-`Init` Lean 4.36.0 arithmetic companion.
