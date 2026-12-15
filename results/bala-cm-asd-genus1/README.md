# All-$r$ Genus-1 CM Modular ASD for the Bala Sums ($s\in\{3,4\}$), $s=6$ Split-Jacobian Euler Product, and the Exact $p=5$ Locus

Author: Ahraz Arifuddin. Toolchain: `leanprover/lean4:v4.36.0`. All Python verifiers are standard-library only with zero bare `assert`s; run them with `PYTHONDONTWRITEBYTECODE=1`.

## Conventions

$C_k=\binom{2k}{k}$; falling-factorial binomials for signed upper arguments;
$$B_s(N,M;c)=\sum_{k=0}^N\binom Nk c^{N-k}C_k\binom{M+sk}{sk},\qquad v_{m,s}(N;c)=B_s(N,mN;c),$$
$\Delta_r=v_{m,s}(np^r;c)-v_{m,s}(np^{r-1};c)$ for $r\ge1$ with $\Delta_0=0$ even when $p\mid n$; $L$ the backward shift; $Q_a=1-paL+p^3L^2$.

## Theorem statements

**Theorem 1.** For $c=-4$, every $m\in\mathbb{Z}$, every $n\ge1$, every prime $p\ge5$ and $r\ge2$,
$$(Q_a\Delta)_r\in p^{2r-1}\mathbb{Z}_p$$
for $s=3$ with $a=a_p(y^2=x^3+1)$ and $s=4$ with $a=a_p(y^2=x^3-x)$, where $a_p=p+1-\#E(\mathbb{F}_p)$. The standard modular identifications are the weight-2 eta quotients $\eta(6\tau)^4$ (level 36) and $\eta(4\tau)^2\eta(8\tau)^2$ (level 32). Sharp at $p=m=13$, $n=5$, where the orders are exactly $[3,5,7,9]$ for $r=2,3,4,5$.

**Theorem 2 (step 6).** With $b=a_p(y^2=x^3-1)=(\frac{-1}{p})a$: if $a=b$, Theorem 1 holds at $s=6$; always,
$$(Q_aQ_b\Delta)_r\in p^{2r-2}\mathbb{Z}_p\qquad(r\ge4),$$
sharp at $p=7$, $m=-1$, $n=1$ (exact orders 6, 8 at $r=4,5$), and no single integer trace works across $m=1,2$ mod 49.

**Theorem 3 (exact locus at 5).** For every $s,R\ge1$ and $c\in\mathbb{Q}_5$, the congruences $\nu_5(\Delta_r)\ge3r$ for all $m\in\mathbb{Z}$, $n\ge1$, $1\le r\le R$ at $p=5$ hold exactly on
$$\bigcup_{b\in B_s^*}(b+5^{R+2}\mathbb{Z}_5),\qquad B_s^*=\begin{cases}\{0,-4\}&s=1,2,\\ \{0\}&s\ge3.\end{cases}$$

**Empirically verified conjectures (NOT proved).** The inert-prime staircase $\nu_p(\Delta_r+p^3\Delta_{r-2})\ge\lfloor5r/2\rfloor-2$ (409/409 exact checks, $r\le8$) and the second Tate-twist tower $(Q_a^{(2)}Q_a^{(1)}\Delta)_r\in p^{3r-4}\mathbb{Z}_p$ with $Q_a^{(2)}=1-p^2aL+p^5L^2$ (268/268 exact checks) are backed by an explicit Dwork-crystal / Tate-twist mechanism but remain open for all $r$.

## Lean vs prose vs conjecture boundary

| Claim | Status |
|---|---|
| 12 algebraic core identities in `CmAsdCore.lean` (`scaled`, `split`, `reduceStep`, `poisson`, `rootCheck`, `allRoots`, `signedFilters`, `failureDigit`, `radiusDigit`, `shiftFactor`, `twistTerms`, `chooseShift`) | Kernel-checked, pure `import Init`, `7 [] + 5 [propext]`, `leanchecker --fresh` RC=0 |
| Theorems 1, 2, 3 (all $m,n,p,r$) | Written proofs in `FINDINGS.md` + 2,090 exact verification cases (`verify_asd.py`, `verify_bridge.py`, `verify_locus.py`) + independent blinded replay (13/13) |
| Inert staircase $\lfloor5r/2\rfloor-2$; $Q_a^{(2)}Q_a^{(1)}\ge3r-4$ | Empirical conjectures, `probe_inert_digit.py`, 0 bare asserts |
| $U(h)$ continuity, formal-series $PF=-4y$, CM formal-group Frobenius | Prose only; the exact missing Lean nodes before any formal promotion |

## Reproduction

```bash
lake build                                   # builds CmAsdCore (Lean 4.36.0)
lake env leanchecker --fresh CmAsdCore       # fresh axiom check, RC=0
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_asd.py                # grid + controls
python3 -I -B verify_bridge.py             # interior mechanism (202 Cartier + 40 transfer checks)
python3 -I -B verify_locus.py                # exact p=5 locus
python3 -I -B probe_inert_digit.py           # inert staircase + Tate-twist conjecture probes
```

See `FINDINGS.md` for the full proofs, `WHY_PEEL_AND_UNLOCKS.md` for the mechanism, `SESSION_TIMELINE.md` for the derivation phases, and `SOLVER_METAREFLECTION.md` for the self-audit.
