# GaugeSterbenzFrobenius

Five families of exact, constructive invariants formalized in pure-`Init` Lean `4.36.0` (no Mathlib, no external Lake packages, zero `sorry`, zero `native_decide`), where all 242 public theorems report literal `[]` axioms—not even `propext`, `Classical.choice`, or `Quot.sound`—backed by an independent zero-float `Fraction` cross-oracle in Python.

## Why these five results live together

Each theorem isolates an algebraic boundary where a small change in representation—omitting a branch mass shift, mixing heteroscedastic coordinates under an orthogonal transform, rounding before subtracting, mean-centering mixed failure rewards, or lifting a prime-modulus identity to characteristic zero—turns an exact invariance into a sharp obstruction.

1. **Key-bias gauge invariance in hybrid exponential–linear attention (`GaugeSterbenzFrobenius/KeyBiasGauge.lean`):**
   In pure softmax attention, shifting keys $k_i \mapsto \tilde{k}_i + b_k$ multiplies every unnormalized exponential weight by $c = e^{q^\top b_k} > 0$, which cancels identically across any finite key list (`pure_softmax_list_kbias_invariant`). Once an exponential branch merges with a linear branch of mass $Z_{\mathrm{lin}} > 0$ (as in Ark, arXiv:2612.06276), that cancellation breaks unless $\log Z_{\exp}$ receives the matching gauge shift $+q^\top b_k$:
   $$o_{\mathrm{true}} - o_{\mathrm{shifted}}(\gamma) = \frac{(c - \gamma)\, Z_{\mathrm{lin}}\, Z_{\tilde{\exp}}\, (o_{\tilde{\exp}} - o_{\mathrm{lin}})}{(Z_{\mathrm{lin}} + c Z_{\tilde{\exp}})(Z_{\mathrm{lin}} + \gamma Z_{\tilde{\exp}})}.$$
   Under non-degeneracy ($o_{\tilde{\exp}} \ne o_{\mathrm{lin}}$), output invariance holds if and only if $\gamma = c$ (`hybrid_kbias_gauge_iff`). Omitting the shift ($\gamma = 1$) at $c = 5/2$ corrupts the merged output by exact error `5376/8023` (`ark_witness_naive_error_eq_5376_over_8023`). Also formalized: 3-branch convex-barycenter merge associativity (`hybrid_merge_assoc`), decode decay cancellation, a rational $SO(2)$ rotary inner-product counterexample (`-394/125 < 0`) in a positive-kernel linear branch, and anchor-centered convexity (`9/4` vs `7/4`).

2. **Walsh–Hadamard heteroscedastic commutator obstruction (`GaugeSterbenzFrobenius/HeteroscedasticCommutator.lean`):**
   For $Q_4 = \frac{1}{2} H_4$ ($Q_4 Q_4^\top = I_4$) and any diagonal variance $D = \operatorname{diag}(d_0, d_1, d_2, d_3)$, conjugation equalizes every diagonal entry to $\bar d = \frac{1}{4}\sum_i d_i$ (`conjScaled_diag_eq_sum`) and migrates 100% of the diagonal spread into off-diagonal covariance (`q4_offdiag_frob_sq_eq_variance_spread_rat`):
   $$\|\operatorname{offdiag}(Q_4 D Q_4^\top)\|_F^2 = \sum_{i=0}^{3} (d_i - \bar d)^2.$$
   Consequently $[H_4, D] = 0 \iff \|\operatorname{offdiag}(Q_4 D Q_4^\top)\|_F^2 = 0 \iff d_0 = d_1 = d_2 = d_3$ (`h4Comm_zero_iff_isotropic`, `q4_offdiag_zero_iff_isotropic`). Any orthogonal matrix preserves isotropic variance $D = \sigma I$ with zero leakage (`isotropic_orth_preserves_diag`), and any tangent Cayley retraction on $S^1(R)$ preserves $\|z'\|^2 = R^2$ (`cayley_retraction_preserves_sphere`, concrete witness `z' = (15/17, -8/17)`, `m' = (8/17, 15/17)`), whereas heteroscedastic `D = diag(100, 10, 2, 1)` under $Q_4$ yields exact off-diagonal Frobenius norm squared `27651/4` (`q4_witness_100_10_2_1`).

3. **Integer-mantissa `bfloat16` ($p = 8$) Sterbenz subtraction vs pre-rounding wipeout (`GaugeSterbenzFrobenius/Bf16Sterbenz.lean`):**
   Models normal positive `bfloat16` numbers $m \cdot 2^{\mathrm{exp}}$ ($128 \le m < 256$) and exact IEEE nearest-even rounding (`roundNearestEven`). Proves universally that for all normal pairs satisfying $y/2 \le x \le 2y$, exponents differ by at most `1` (`sterbenz_exp_le_succ`) and $|x - y|$ lands on the 8-bit `bfloat16` grid with zero rounding error (`bf16_sterbenz_exact`), plus exhaustive verification over all $128^2 = 16{,}384$ pairs on $[1, 2)$ (`bf16_sterbenz_all_16384_pairs`). Conversely, rounding before subtraction destroys every perturbation $0 < \Delta < 2^{e-8}$ (`bf16_preround_strict_half_ulp_wipeout`) and zeroes exact half-ULP ties at even LSB (`bf16_preround_even_tie_wipeout`, concrete `1/256` witness at $w = 1$) while overshooting by `2x` at odd LSB (`bf16_preround_odd_tie_overshoot`, concrete `129/128 + 1/256` witness). Also formalizes the `bf16(1/3) + bf16(2/3)` sum defect `1/512` and raw-vs-anchored constant-shift error (`3/1024` vs `0`).

4. **Mixed-failure group-relative advantage inversion and asymmetric clamping (`GaugeSterbenzFrobenius/AdvantageSignPreservation.lean`):**
   Unclipped group-relative advantages $A_i = r_i - \bar r$ sum to zero (`rawAdvScaled_sum_zero`), so in any zero-pass group where all rollouts satisfy $r_j \le 0$ and at least one carries a negative penalty $r_k < 0$ (as analyzed in Nemotron-Cascade §4.6.2, arXiv:2512.13607), the group mean is strictly negative and every wrong rollout ($r = 0$) receives strictly positive advantage (`mixed_failure_advantage_inversion_rat`). Seven `-1/2` penalties and one `0` failure give exact wrong-proof advantage `+7/16` (`witness_0_of_8_wrong_adv_7_over_16`), and `254/256` binary groups in $\{-1/2, 0\}^8$ invert (`exhaustive_0_of_8_inverted_254_of_256`). Clamping $A_{\mathrm{safe}}(r, \bar r) = \min(0, r - \bar r)$ whenever $r \le 0$ guarantees $A_{\mathrm{safe}} \le 0$ universally (`asymClip_nonpos_sign_preserved`), preserves $A_{\mathrm{safe}} > 0$ for passing rollouts in mixed groups (`asymClip_pass_strictly_pos`), and incurs `0/6,561` violations across all ternary groups in $\{-1/2, 0, 1\}^8$ (`exhaustive_ternary_6561_zero_violations`).

5. **Prime-modulus Frobenius forward-difference and Hasse–Schmidt annihilation (`GaugeSterbenzFrobenius/FrobeniusAnnihilation.lean`):**
   Proves a constructive zero-axiom Euclid's lemma (`prime_dvd_mul_of_lt`) and binomial absorption `(m + 1) * C(n + 1, m + 1) = (n + 1) * C(n, m)`, yielding universal Hasse–Schmidt hyperderivative annihilation $p \mid \binom{pj}{m}$ for every prime $p$, every $j \in \mathbb{N}$, and every $0 < m < p$ (`hasse_schmidt_annihilation`). Links the recursive iterated forward difference $\Delta^n f(x)$ to the alternating binomial sum (`iterDiff_eq_binomDiffSum`) and proves $\Delta^p f(x) \equiv f(x + p) - f(x) \pmod p$ for every prime $p$ (`frobenius_mozart_annihilation`), with the explicit $(-1)^p = -1$ odd-prime form (`frobenius_mozart_odd_prime`), the $\mathbb{F}_2$ simplification $\Delta^2 f(x) \equiv f(x+2) + f(x) \pmod 2$ (`frobenius_mozart_f2`), universal $\mathbb{F}_2[x]$ iterated Frobenius $2 \mid \binom{2^r}{k}$ for $0 < k < 2^r$ (`two_dvd_binom_pow2`), and the characteristic-$0$ carry obstruction $\Delta^3(n^3 + 2n + 5)(4) = 6 \ne 285 = f(7) - f(4)$ (`char0_carry_obstruction_p3`).

## Scope and boundaries

What is verified by the Lean `4.36.0` kernel (and replayed via `leanchecker --fresh`): the exact algebraic, integer, dyadic-grid, and unquotiented-rational statements in `GaugeSterbenzFrobenius/*.lean`, each depending on literal `[]` axioms. What remains outside the formal boundary: hardware FPU instruction semantics, GPU kernel execution, and empirical reinforcement-learning or quantization dynamics. Status: formally verified by the Lean kernel; not peer reviewed.

## Replaying the verification

```sh
cd packages/gauge-sterbenz-frobenius-lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh GaugeSterbenzFrobenius
python3 -I -B verify_gauge_sterbenz_frobenius.py --json
python3 -I -B test_gauge_sterbenz_frobenius.py -v
```

## License

Apache-2.0 (see [LICENSE](LICENSE)).
