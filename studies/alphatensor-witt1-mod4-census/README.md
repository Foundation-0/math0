# Witt-1 Mod-4 Bilinear Tensor Lifting, Farkas Coboundary Impossibility, and 2-Adic Ghost Resurrection

This package decides whether a binary ($\mathbb{F}_2$) matrix multiplication algorithm lifts to the integers or 2-adic integers. It provides a standalone Lean 4.37.1 proof library, portable pure-text certificates, and two independent Python verifiers for all 20 published AlphaTensor $\mathbb{F}_2$ factorizations.

Writing $U = U_2 + 2\Delta_U$, $V = V_2 + 2\Delta_V$, and $W = W_2 + 2\Delta_W$ eliminates all quadratic and cubic perturbation terms modulo 4. Every lifting step from $\mathbb{Z}/2^s\mathbb{Z}$ to $\mathbb{Z}/2^{s+1}\mathbb{Z}$ ($s \ge 1$) reduces to an $\mathbb{F}_2$-linear system governed by the first-order Witt-1 derivative $J(U_2, V_2, W_2)$.

## Certified Results

1. **20/20 AlphaTensor $\mathbb{F}_2$ Mod-4 Census:** Exactly 17 of the 20 published binary schemes in `factorizations_f2.npz` (all with maximum cell overlap $\max |S_{abc}| \le 6$, up to `(4,5,5)` rank 76) lift directly to exact $\{-1, 0, 1\}$ integer algorithms via $\mathbb{F}_2$ Gaussian elimination.

2. **Farkas Coboundary Impossibilities:** Published `(4,4,4)` rank 47, `(4,4,5)` rank 63, and `(5,5,5)` rank 96 (each with $\max |S_{abc}| = 8$) admit zero lifts to $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}_2$, or $\mathbb{Z}$ under unrestricted $F + 2Y$. Dual cell subsets $c$ with $J^\top c \equiv 0 \pmod 2$ and $c^\top b \equiv 1 \pmod 2$ certify impossibility directly.

3. **Orbit Invariance vs Flip Non-Invariance:** Unrestricted Witt-1 liftability is $GL(\mathbb{F}_2)^3$-invariant, and `(4,4,4)` rank 47 is rigid (`nullity = 139`, `0` excess, `0` flips). On `(4,4,5)` rank 63 (`+79` excess), four leg-2 $\mathbb{F}_2$ flips drop $\operatorname{rank}(J)$ from `3,269` to `3,263` and unlock an exact $\mathbb{Z}$ scheme with `55` mandatory $\pm 2$ carries (`0/6,400` errors).

4. **`(5,5,5)` Binary Rank Drop to 95:** Starting from `(5,5,5)` rank 96 (`+100` excess nullity), $\mathbb{F}_2$ flip-reduction drops binary rank to `95` (`0/15,625` $\mathbb{F}_2$ errors). An `895`-cell Farkas coboundary (`rhs = 105`) certifies mod-4 impossibility at that vertex.

5. **Strassen-Squared $2^{45}$ Ghost Resurrection:** Across $2^{45} = 35,184,372,088,832$ mod-4 signings on `4x4` rank 49, `311,907,840` are exact $\pm 1$ over $\mathbb{Z}$, `35,183,633,036,288` fail at mod 8, and `427,144,704` extend to mod 8.

6. **2-Adic Period-Locking and Integer Gauge:** Balanced Hensel lifting on the pinned mod-8 ghost period-locks from $s \ge 3$ ($8 - 16 + 32 - \dots = 8/3 \in \mathbb{Z}_2$). Rescaling term 40 via $(U_{40}, -3 V_{40}, -\frac{1}{3} W_{40})$ clears denominators into $\{-3, -1, 0, 1\} \subset \mathbb{Z}$ (`0/4,096` errors) while preserving the mod-4 ghost shadow ($-3 \equiv 1 \pmod 4$).

7. **Sub-Support Rank Cliff and $48 \log_2 N$ Tomography:** Any bilinear scheme of rank $R < |\operatorname{supp}_{A \times B}(T)|$ mixes distinct inputs in one factor, causing $B$-bit rounding error $\ge \frac{1}{2}(|x_u|/|x_v|)2^{-B}$. Pairing 48 probes ($S = 2^{60}$) across dyadic strides $s \in \{1, 2, \dots, N/2\}$ has `0` false positives on standard GEMM while catching $2^{\pm 300}$ shears and block cutoffs.

## Census Summary

| $\mathbb{F}_2$ Decomposition | Rank $R$ | $\max |S_{abc}|$ | Sign Vars / Rank | Full $F+2Y$ Vars / Rank | Sym Dim / Excess | Mod-4 & $\mathbb{Z}$ Verdict |
|---|---:|---:|---|---|---|---|
| `17` shapes up to `(4,5,5)` | `7..76` | `2..6` | Consistent (`null=3..26`) | Consistent | Varies | Exact $\{-1, 0, 1\}$ over $\mathbb{Z}$ (`0` errors) |
| `(4,4,4)` published | `47` | `8` | `356 / 347` (`20` cells, `rhs=25`) | `2,256 / 2,117` (`500` cells, `rhs=107`) | `139 / 0` (`0` flips) | Impossible mod 4, $\mathbb{Z}_2$, and $\mathbb{Z}$ |
| `(4,4,5)` published | `63` | `8` | `445 / 425` (`18` cells, `rhs=21`) | `3,528 / 3,269` (`351` cells, `rhs=43`) | `180 / +79` (`29` pairs) | Impossible mod 4, $\mathbb{Z}_2$, and $\mathbb{Z}$ |
| `(4,4,5)` after 4 leg-2 flips | `63` | `8` | `420 / 404` (`22` cells, `rhs=27`) | `3,528 / 3,263` (`null=265`) | `180 / +85` | Exact $\mathbb{Z}$ in $\{-2,-1,0,1,2\}$ (`55` $\pm 2$ carries) |
| `(5,5,5)` published | `96` | `8` | `770 / 743` (`16` cells, `rhs=19`) | `7,200 / 6,836` (`828` cells, `rhs=109`) | `264 / +100` (`33` pairs) | Impossible mod 4, $\mathbb{Z}_2$, and $\mathbb{Z}$ |
| `(5,5,5)` flip-reduced $\mathbb{F}_2$ | `95` | `8` | Inconsistent | `7,125 / 6,781` (`895` cells, `rhs=105`) | `262 / +82` | Valid $\mathbb{F}_2$ (`0/15,625` err); impossible mod 4 |

## Lean 4.37.1 Formalisation (`AlphaTensorWittLiftingEngine.lean`)

`AlphaTensorWittLiftingEngine.lean` is standalone pure-core Lean 4.37.1 (`0` Mathlib imports, `0` `bv_decide` imports, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`) and passes `leanchecker --fresh` kernel replay.

| Theorem Family | Key Lean Declarations | Scope |
|---|---|---|
| 1. Mod-4 / Mod-$2^{s+1}$ $\mathbb{F}_2$-Linearity & Farkas Impossibility | `hensel_step_mod_2pow_linearization`, `witt1_mod4_f2_linear_equivalence`, `overlap_le_two_zero_mod4_ghosts`, `farkas_dual_coboundary_no_mod4_lift`, `farkas_dual_coboundary_no_int_lift`, `farkas_dual_coboundary_no_2adic_lift`, `signed_farkas_forces_even_carry_outside_support` | Universal over $(m_A, m_B, m_C, R)$ |
| 2. $GL(\mathbb{F}_2)^3$ Orbit Invariance & Infinitesimal Rigidity | `odd_det_unit_mod4`, `hensel_matrix_inv_lift_mod4`, `evalTensor_transform_eq_pushTensor`, `witt1_mod4_liftable_orbit_invariance`, `trace_zero_rank_scaling_in_jacobian_kernel_mod2`, `symTangentDim_eq_square`, `infinitesimal_rigidity_and_excess_nullity_laws` | Universal $d \times d$ & $(m_A, m_B, m_C, R)$ |
| 3. 2-Adic Period-Locking & Integer Ghost Resurrection | `hensel_series_8_div_3_closed_form`, `hensel_series_8_div_3_mod_2pow`, `balanced_hensel_minus_one_third_tower`, `rank1_scalar_gauge_preserves_tensor`, `strassen2_denominator_clearing_integer_resurrection`, `strassen2_2pow45_partition_theorems` | Universal $k \in \mathbb{N}$ & $(m_A, m_B, m_C, R)$ |
| 4. Sub-Support Dynamic-Range Rank Cliff & Dyadic Strides | `pigeonhole_nat_lt`, `sub_support_rank_forces_mixed_term`, `b_bit_cancellation_cliff_lower_bound`, `round_to_nearest_mantissa_swallowing`, `dual_shear_reciprocal_ratio_ge_one`, `dyadic_stride_separates_block_cutoff` | Universal $(m_A, m_B, m_C, R, B, K)$ |
| 5. Concrete Kernel-Verified Witnesses | `witness_strassen_r7_exact_all_64_cells_and_overlap_le_2`, `witness_minimal_r3_mod4_ghost_and_resurrection`, `witness_hollow3_no_mod4_int_or_2adic_lift`, `witness_alpha444_r47_sign_cert_kernel_verified`, `witness_gauss_complex_mul_r3_forces_mixed_term`, `witness_gauss_fp16_two_scale_complete_wipeout` | End-to-end kernel verification |

## Scope Boundary

Each Farkas certificate rules out $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}_2$, and $\mathbb{Z}$ lifts of its specific $\mathbb{F}_2$ decomposition and $GL(\mathbb{F}_2)^3$ orbit. Because mod-4 liftability is not a flip-graph invariant, vertex impossibility at `(4,4,4)` rank 47 or `(5,5,5)` ranks 95 and 96 does not rule out disconnected $\mathbb{F}_2$ components or unrelated integer algorithms at those ranks.

## Standalone Reproduction

Both Python verifiers use only the Python 3.10+ standard library, zero floating-point literals, zero bare `assert` statements, and zero shared code, reading `./certs/` (`55.7 KiB` pure ASCII text/JSON).

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_alphatensor_witt_lifting.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B independent_oracle_alphatensor_witt.py
lean -o AlphaTensorWittLiftingEngine.olean AlphaTensorWittLiftingEngine.lean
LEAN_PATH="." leanchecker --fresh AlphaTensorWittLiftingEngine
rm -f AlphaTensorWittLiftingEngine.olean
sha256sum -c SHA256SUMS.txt
```
