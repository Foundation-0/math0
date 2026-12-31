# Complex reflectors, impulse trains and product spheres

This Lean 4 study proves the compact WY formula for products of rank-one reflectors, the steady amplitude under a periodic impulse train, and sharp bounds for the crest factor on products of spheres. The crest factor is the largest absolute coordinate divided by the root mean square of the coordinates. The study also bounds the error from rounding points to a uniform grid.

## Main theorems

Short proofs are in [PROOFS.md](PROOFS.md).

| Statement | Lean name |
| :--- | :--- |
| For $u\ne0$, $H(u,\beta)=I-\beta uu^*$ is unitary iff $\beta+\bar\beta=\lvert\beta\rvert^2\lVert u\rVert^2$. For unit $u$ this is equivalent to $\lvert1-\beta\rvert=1$, or $\beta=1-e^{i\theta}$ for some $\theta$. | `householder_unitary_iff`, `householder_unitary_iff_norm`, `householder_unitary_iff_phase` |
| $\det H(u,\beta)=1-\beta\lVert u\rVert^2$ | `det_householder` |
| For unit $u$, $Hu=(1-\beta)u$ and $H$ fixes $u^\perp$ | `householder_eigen_action`, `spectrum_householder` |
| For unit $u$ over $\mathbb R$, the only nonidentity unitary reflector has $\beta=2$ and $H^2=I$. Over $\mathbb C$ the phases form a circle group. | `householder_real_obstruction`, `householder_phase_mul`, `phaseHom_embedding` |
| $H(u_1,\beta_1)\cdots H(u_r,\beta_r)=I-UTU^*$, with $T$ upper triangular and given by the recurrence | `householder_product_wy`, `wyT_succ`, `wyT_upper_triangular` |
| $T+T^*=T^*(U^*U)T=T(U^*U)T^*$ if all factors are unitary and all $u_j\ne0$ | `householder_wy_orthogonality` |
| $\sum_j\langle k_j,q\rangle v_j=(\sum_jv_jk_j^*)q$. The right side uses fewer multiply-adds iff $d(m+n)<2mn$. | `ket_bra_reassociation`, `ket_bra_operation_counts`, `ket_bra_crossover` |
| $\lVert z_T\rVert\le\lVert\alpha\rVert/(1-e^{-\gamma})$ for every binary input | `oscillator_closed_form`, `oscillator_bibo_bound` |
| Steady amplitude $\lVert\alpha\rVert/\lvert1-e^{-\gamma P}e^{i\omega P}\rvert$ | `periodic_impulse_amplitude` |
| For $\omega=0$, $\gamma>0$, and $\alpha\ne0$, the amplitude is strictly decreasing in $P\ge1$ | `real_limit_monotone_obstruction` |
| At resonance $\omega=2\pi/(2h)$, the full-period amplitude exceeds the half-period amplitude by the ratio $A(2h)/A(h)=1/(1-e^{-\gamma h})$ for $\gamma>0$, $h\ge1$, and $\alpha\ne0$ | `resonant_period_selectivity` |
| Crest factor at most $\sqrt k$ on $(S^{k-1})^m$ and $\sqrt{mk}$ on $S^{mk-1}$, both attained | `product_sphere_crest_bound`, `crest_ceiling_reduction`, `bloch_crest_bound` |
| Rounding to step $1/L$: relative squared error at most $k/(4L^2)$, for any number of blocks | `sphere_uniform_grid_error` |

**Order convention.** The first reflector is leftmost and each new one multiplies on the right. The new column of $T$ is $-\beta_{k+1}T_kU_k^*u_{k+1}$.

## Hypotheses and bounds

- **The identity for $T$ needs $u_j\ne0$ when derived from unitarity.** With $u_1=0$ and $\beta_1=1$, the factor is unitary and the identity fails (`wy_orthogonality_fails_at_zero`).

- **The nonidentity real reflector has spectrum $\{-1,1\}$ in dimension at least two.** In dimension one its spectrum is $\{-1\}$.

- **Strict amplitude comparisons and amplitude ratios need $\alpha\ne0$.** With zero input amplitude every steady amplitude is zero.

- **Resonance can lose to a shorter period.** With $P^*=6$ and $e^{-\gamma}=1/2$, period $1$ gives a larger amplitude than period $6$ (`resonance_not_global_max`). The resonant period is the unique maximum if $P^*\in\{2,3,4\}$ or $1-e^{-\gamma P^*}<\sin(2\pi/P^*)$ (`resonant_global_max`).

- **A negative real multiplier can prefer period $2$.** With $\omega=\pi$, period $2$ is best. For either sign of a real multiplier, period $2$ beats all periods of $3$ or more (`real_multiplier_obstruction`).

- **$3/64516$ is slightly larger than $4.65\cdot10^{-5}$.** The relative squared rounding error on a product of Bloch spheres at $L=127$ is below $4.65\cdot10^{-5}$ because three odd squares never add up to $4L^2$ (`bloch_grid_error_127`).

- The operation counts measure multiply-adds in schoolbook matrix products.

## Reproduce

Build the study with Lean `v4.36.0` and Mathlib `v4.36.0`. The build treats warnings as errors. Replay each of the seven modules listed in `HouseholderEscapement.lean` in its own kernel-checking process in the project environment.

Run `VerifyAxioms.lean` in the same environment and compare its output with `axiom_audit.log`. The audit prints the axioms of 58 headline theorems and checks all 253 declarations, including 104 named theorems. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Run `verify_oracle.py` with `--json` in Python 3.11 or newer. Use `-I -B`, `-I -O -B` and `-I -B -W error` as interpreter options on three separate runs. Each run should match `certificate.json` byte for byte. Check the package files against `SHA256SUMS`.

The oracle uses the standard library and performs 2,871 exact checks for each of the default seeds 1, 2, and 3. It works over $\mathbb Q$, $\mathbb Q(i)$ and cyclotomic fields. It replaces $e^{-\gamma}$ with a rational number in $(0,1)$ and compares squared norms.
