# Prime-mirror Cayley scattering: a Lean 4 backbone, and where the critical line actually enters

Viktor Arvidsson's November 2026 abstract, *Digital Arithmetic Zero Encoding*, and its plain-language companion, *Prime Mirrors and the Critical Line*, describe a route to the Riemann Hypothesis through prime-indexed scattering. Each prime contributes a conservative 2 × 2 cell loaded with a delay $p^{1/2-s}$. The cells are coupled by a fixed isometry, and at a zero of $\zeta$ a nonzero state is supposed to be trapped in a loop that only the critical line can sustain. We formalised in Lean 4 every part of that picture that holds unconditionally, and checked it again in exact rational arithmetic. Then we isolated the steps that would have to carry the Riemann Hypothesis.

The result is a clean backbone of six theorems with a single mechanism behind them. It is not a proof of RH, and it is not evidence for one. We worked from the abstract and the guide only; the full technical manuscript was not available to us, so nothing here assesses it.

## One operator behind all six theorems

Write $Z(s) = \mathrm{diag}\big(p_k^{-(s-1/2)}\big)$. Its entries have modulus $p_k^{1/2-\operatorname{Re} s}$. They contract strictly when $\operatorname{Re} s > 1/2$, are unimodular on the line, and expand strictly when $\operatorname{Re} s < 1/2$. Every sign law below is this modulus fact seen through a Cayley transform: the Julia-cell norm defect, the tanh contact form, the nonvanishing of the scattering determinant, and even the mock Blaschke factor in the diagnostic. That is why the backbone is easy to prove, and also why it cannot see the zeros of $\zeta$. Mathematically, none of these statements needs $p_k$ to be prime, or even an integer. In Lean only Theorem 5b is stated for arbitrary real $p_k > 1$. `T3c_sign_gap` takes a natural number $p \ge 2$ and `T4_isometric_fixed_point_confinement` is stated on $\ell^2$ of the natural primes, so the extension of Theorems 3 and 4 to real $q > 1$ is an informal observation, not a formalised result: the arguments appear to use only the modulus $q^{1/2 - \operatorname{Re} s}$, but this has not been checked in Lean.

## Proved in Lean 4

`lean/` builds against Mathlib `v4.33.1`, the same pin as the repository's root Lean project. It contains 48 theorems, with no unfinished proofs and no added axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every one of them (`Audit.lean`). Both modules re-check under `leanchecker --fresh` with exit code 0.

| # | Statement | Lean |
|---|---|---|
| 1 | Quadratic area law: $\int_{r_0}^{R} 2\pi(1 - r_0/r)\,r\,dr = \pi(R - r_0)^2$ for all real $r_0, R$ | `T1_area_law` |
| 2 | Totient seam: $\varphi(n)/n = \prod_{p \mid n}(1 - 1/p) = \sum_{d \mid n} \mu(d)/d$ | `T2_totient_seam_product`, `T2_totient_seam_moebius` |
| 3 | Julia cell $J(r)$ is symmetric with $J^2 = I$. Its Redheffer load is $S(r,z) = (z - r)/(1 - rz)$, with $1 - \lvert S\rvert^2 = (1 - r^2)(1 - \lvert z\rvert^2)/\lvert 1 - rz\rvert^2$. For $r = p^{-1/2}$ and $z = p^{1/2-s}$ the defect has the sign of $\operatorname{Re} s - 1/2$ | `T3a_*`, `T3_redheffer_load`, `T3b_norm_defect`, `T3c_sign_gap`, `T3d_*` |
| 4 | Conditional confinement on $\ell^2(\text{primes})$: if $0 \ne \eta = W Z(\rho)\eta$ for a linear isometry $W$ with $Z(\rho)\eta \in \ell^2$, then $\operatorname{Re}\rho = 1/2$. The hypotheses are satisfiable, so the statement is not vacuous | `T4_isometric_fixed_point_confinement`, `T4_hypotheses_satisfiable` |
| 5a | Antiperiodic-vacuum taming: in any ring, $(I - VZ)(I + Z)^{-1} = I - (V + I)Z(I + Z)^{-1}$; at $V = -I$ this is exactly $I$ | `T5a_cayley_taming_ring`, `T5a_cayley_taming`, `T5a_vacuum` |
| 5b | For unitary $V \in U(n)$ and $D_V(s) = \det\big((I - VZ(s))(I + Z(s))^{-1}\big)$ with $z_k(s) = p_k^{-(s-1/2)}$ and real $p_k > 1$: $D_V(1 - \bar s) = \det(-V)\,\overline{D_V(s)}$, $\lvert\det(-V)\rvert = 1$, and $D_V(s) \ne 0$ whenever $\operatorname{Re} s \ne 1/2$ | `T5b_prime_mirror`, `T5b_reflection`, `T5b_det_ne_zero` |
| 6 | Helicoid limit: $\sqrt{r^2 + a^2} - r = a^2/(\sqrt{r^2 + a^2} + r) \in [0, a^2/2r]$, and $\sqrt{r^2 + a^2}\,d\theta \to r\,d\theta$ as $a \to 0^+$ | `T6_helicoid_*` |

The nonvanishing in 5b is the kernel argument written out. If $(I - VZ)v = 0$ with $v \ne 0$, then $\lVert v\rVert = \lVert VZv\rVert = \lVert Zv\rVert$. That is impossible when every $\lvert z_k\rvert < 1$ or every $\lvert z_k\rvert > 1$. Theorem 4 is the same argument in $\ell^2$, with the fixed vector assumed rather than produced.

## Exact-arithmetic oracle

`scripts/oracle_verify.py` re-derives Theorems 1–6 independently of the Lean code. It uses only integers, `Fraction` and Gaussian rationals, with unitary test matrices generated as Cayley transforms $V = (I - iH)(I + iH)^{-1}$ of Hermitian $H$ over $\mathbb{Q}[i]$. The prime-mirror instance runs at $s = 1/2 + m + it$, with a rational unit phase standing in for $p^{-it}$. The script makes 7,999 checks with 0 failures and rejects all 23 negative controls, each of which perturbs a statement and must fail. They include a non-unitary $V$, the wrong vacuum sign $V = +I$, the wrong reflection point $1 + \bar s$, a missing conjugation, mixed moduli $\lvert z_1\rvert > 1 > \lvert z_2\rvert$ (where $D_V = 0$ does occur), $\lvert z\rvert = 1$ on the line, and a non-Hermitian Cayley generator. Three further positive checks (finiteness of $D_V(1)$, the growth of $\prod_{p \le P}(1 + 1/p)$ past 7, and that the identities hold verbatim for non-integer $q_k$) restate properties shown by the main checks, so they are reported separately as `POSITIVE_CHECKS=3/3` and are not counted as controls.

## Blaschke off-line-zero diagnostic

Suppose an argument writes $\Delta_{\mathrm{phys}}(s) = E(s)\,b^*(s)$ with $b^*(s) = \zeta(s)/\zeta(s+1)$, and supports "E is a holomorphic unit" by computing $E = \Delta_{\mathrm{phys}}/b^*$ numerically. Plant an off-line zero $\rho_0 = \sigma_0 + it_0$ by replacing $b^*$ with $B\,b^*$, where

$$B(s) = \frac{(s - \rho_0)(s - \bar\rho_0)}{(s - (1 - \bar\rho_0))(s - (1 - \rho_0))}.$$

The diagnostic rests on the exact identity $\lvert s - \rho_0\rvert^2 - \lvert s - (1 - \bar\rho_0)\rvert^2 = (1 - 2\sigma_0)(2\sigma - 1)$. It makes $\lvert B\rvert = 1$ on the critical line, so a modulus check there cannot see the planted zero at all. On $\operatorname{Re} s \ge 1$, $B$ has neither zeros nor poles, so the mock quotient $E/B$ looks like a perfectly good unit wherever the Euler product converges. Its pole at $\rho_0$ shows up only when you evaluate inside the strip, off the line. `scripts/blaschke_diagnostic.py` verifies all of this in $\mathbb{Q}[i]$ for four planted zeros, including $\rho_0 = 7/10 + 14.13\,i$. It makes 12,400 checks with 0 failures and rejects both of its 2 genuine negative controls (a mis-paired mirror and $\lvert B\rvert = 1$ off the line). Five further positive checks (the line is blind, the anchor region is clean, $B(\rho_0) = 0$, an on-line plant cancels, and a left plant puts the pole at $1 - \bar\rho_0$) restate K1 to K3 and are reported separately as `POSITIVE_CHECKS=5/5`. The conclusion is a requirement rather than a refutation: a numerical check of $E$ has power only once $E$ is shown bounded and zero-free in the strip by an argument that never touches $\zeta$.

## Open: what any bridge to RH would still have to supply

These are claims we could not check, and they are where the Riemann Hypothesis would live.

1. **Continuation through $s = 1$.** $b^*$ has a simple pole at $s = 1$ with residue $1/\zeta(2) = 6/\pi^2$. For every finite $n$, $D_V(1)$ is finite and nonzero: Theorem 5b proves it, and the oracle certifies it with rational intervals. The pole only emerges in the limit; the oracle shows $\prod_{p \le P}(1 + 1/p)$ passing 7 by $P = 617$. In $\ell^2$, $Z(s)$ is trace class only for $\operatorname{Re} s > 3/2$. A determinant identity therefore needs regularisation, and every regularising factor has to be proved a unit. The kernel state at a zero also has to lie in $\ell^2$ together with $Z(\rho)\eta$, which is a strictly stronger condition when $\operatorname{Re}\rho < 1/2$.
2. **Constant phase against the archimedean factor.** $D_V$ reflects through the constant phase $\det(-V)$, so $\lvert D_V(1 - \bar s)\rvert = \lvert D_V(s)\rvert$. $\zeta$ reflects through $\zeta(1 - s) = \chi(1 - s)\,\zeta(s)$, where $\lvert\chi(1 - s)\rvert$ grows like $(\lvert t\rvert/2\pi)^{\sigma - 1/2}$ off the line. If $\zeta = E\,D_V$ on a region symmetric under $s \mapsto 1 - \bar s$, then $\lvert E(1 - \bar s)\rvert / \lvert E(s)\rvert = \lvert\chi(1 - s)\rvert$. So $E$ must carry the Gamma factor itself, and cannot be a reflection-symmetric unit.
3. **Beurling primes.** Theorem 5b is stated for arbitrary reals $p_k > 1$, and the oracle runs it on $3/2, 5/4, 7/3, 11/10$. Generalised prime systems with zeros off the line exist (Diamond, Montgomery and Vorhauer, *Math. Ann.* 2006), so a proof has to use additive structure of the integers at a step outside this backbone.
4. **Non-circularity of $E = \Delta_{\mathrm{phys}}/b^*$.** See the diagnostic above. The bound on $E$ has to come before $\zeta$, not from it.

[`REPORT.md`](REPORT.md) has the derivations, the reflection computation, the finite-truncation zero and pole lines, and the s = 1 certificate.

## Reproduce

```bash
cd studies/prime-mirror-cayley-scattering/lean
lake exe cache get          # prebuilt Mathlib v4.33.1
lake build
lake env lean Audit.lean    # 48 lines, each [propext, Classical.choice, Quot.sound] or a subset
lake env leanchecker --fresh PrimeMirrorCayley.Basic
lake env leanchecker --fresh PrimeMirrorCayley.Scattering
cd ../scripts
for m in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $m oracle_verify.py | sha256sum
  PYTHONDONTWRITEBYTECODE=1 python3 $m blaschke_diagnostic.py | sha256sum
done
```

The workflow [`prime-mirror-cayley-scattering-ci.yml`](../../.github/workflows/prime-mirror-cayley-scattering-ci.yml) runs these same steps on every change to this directory: `lake build`, an audit that fails unless every `#print axioms` line lists only those three axioms, both `leanchecker --fresh` commands, and both scripts in all three interpreter modes with a byte-for-byte comparison. It was written in review without a local Lean toolchain and has not yet run; until a green run exists, the Lean claims above rest on the original authors' local runs.

The output of both scripts is byte-identical across the three interpreter modes. Neither script reads files or needs anything outside the standard library.
