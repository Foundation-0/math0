# Higher-Rank Shtuka Integral Functoriality: Pure-`Init` Lean 4.37.1 & Exact Certificate Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.37.1** formalization and exact verification suite. Zero Mathlib, zero external dependencies, zero `sorry`, zero custom axioms. 140 theorems, `lake build` + `leanchecker --fresh` exit 0.

## Summary of Exact Formalizations & Results

1. **Exact integral comparison between $\mathrm{Sym}^m$ and $\Gamma^m$ over $\mathbb{Z}, \mathbb{Z}_\ell, \mathbb{Z}/\ell^n$:**
   - Exact pseudo-inverse $P = \mathrm{diag}(L/\binom{m}{j})$ with $L = \operatorname{lcm}(1,\dots,m+1)/(m+1)$, satisfying $DP = PD = LI$.
   - Tightens $v_\ell(m!)$ to $v_\ell(L)$; invertibility persists at primes below $m!$.
   - Smith factor tables for $m = 2,3,4,5,6$.

2. **Full adjoint rank-$r$ ($r \ge 3$, dimension $d = r^2 - 1$) order theory:**
   - Generated order has index $r^{d-1}$; trace-Gram has $2(d-1)$ factors of $r$, all others 1.
   - Integral order identification across integrally isogenous realizations of the same functorial lift.
   - Binary sixth-power order quotients $\mathbf{F}_2$ and $\mathbf{F}_5^{18}$ at 2 and 5.

3. **Finite-scale flag comparison and impossibility results:**
   - Explicit comparison inequalities using shear distances, heights, place mass, and integral tensor decomposition.
   - Positive-mass Frobenius uniqueness giving field 6 directly from fields 1 and 5.
   - Sharp impossibility proofs ruling out a universal cutoff $U_0(r, \theta, \Delta)$ across all filter indices under the stated axioms.

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.37.1` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/higher-rank-shtuka-integral-functoriality

# 1. Lean build + kernel replay + axiom audit
lake build
lake env leanchecker --fresh HigherRankShtukaComparison

# 2. Exact symbolic and finite certificate verification (3 modes, byte-identical stdout)
python3 -I -B verify_higher_rank_shtuka.py
python3 -I -O -B verify_higher_rank_shtuka.py
python3 -I -B -W error verify_higher_rank_shtuka.py

# 3. Checksum verification
sha256sum -c SHA256SUMS
```

## Files

| File | Description |
|---|---|
| `HigherRankShtukaComparison.lean` | 140 pure-`Init` Lean 4.37.1 theorems (`import Init` only) |
| `REPORT.md` | Full mathematical report with proofs and boundaries |
| `verify_higher_rank_shtuka.py` | Standard-library exact certificate verifier |
| `certificates.json` | Finite exact certificates |
| `R4.txt` | 3-mode verification receipt (byte-identical stdout) |
| `SHA256SUMS` | SHA-256 checksums of all committed files |
| `lakefile.toml` | Lake build configuration |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
