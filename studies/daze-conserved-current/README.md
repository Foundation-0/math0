# DAZE conserved-current confinement and the Schur-inlet obstruction, formalized unconditionally in Lean 4

Viktor Arvidsson's DAZE framework (*daze-core-2026-12-19* manuscript and the *DAZE Parallel Contact* notes, 25 November 2026, shared with us by the author) proposes reaching the Riemann Hypothesis through prime-indexed Cayley scattering: each prime contributes a conservative cell loaded with the half-density delay $p^{1/2-s}$, and at a zero of $\zeta$ a nonzero state is meant to be trapped in a loop that only the critical line can sustain. This study extends our earlier [prime-mirror Cayley scattering backbone](../prime-mirror-cayley-scattering/) (PR #180) with the conserved-current layer of that program.

Everything here is **100% unconditional**. The Lean module imports standard Mathlib only — no `abc-lean`, no external conjecture, no unproven hypothesis anywhere in the dependency chain. It proves the local algebra exactly, and it proves precisely where the global argument would have to produce something the local algebra cannot.

## Proved in Lean 4 (v4.36.0, nine theorems, no `sorry`, no added axioms)

`lean/DazeConservedCurrent.lean` elaborates with exit 0 and re-checks under `leanchecker -v` with exit 0. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem.

| # | Statement | Lean |
|---|---|---|
| 1 | Half-density norm rigidity: for real $p > 1$ and $s \in \mathbb{C}$, $\lvert p^{1/2-s}\rvert = 1 \iff \operatorname{Re} s = 1/2$, with $<$ iff $\operatorname{Re} s > 1/2$ and $>$ iff $\operatorname{Re} s < 1/2$ | `half_density_norm_eq_one_iff`, `half_density_norm_lt_one_iff`, `half_density_norm_gt_one_iff` |
| 2 | Julia-cell Möbius defect: for real $r \in (-1,1)$ and $z \in \mathbb{C}$ with $1 - rz \ne 0$, $1 - \lvert\Theta\rvert^2 = (1-r^2)(1-\lvert z\rvert^2)/\lvert 1-rz\rvert^2$ where $\Theta = (z-r)/(1-rz)$ | `julia_cell_mobius_defect` |
| 3 | Prime specialization: at $r = p^{-1/2}$, $z = p^{1/2-s}$ the defect is exactly $(1-p^{-1})(1-p^{1-2\sigma})/\lvert 1-p^{-s}\rvert^2$, $\sigma = \operatorname{Re} s$ | `julia_cell_half_density_defect` |
| 4 | Summable current balance: if $\sum_p (1-p^{1-2\sigma})\lvert\eta_p\rvert^2 = 0$ converges and some $\eta_p \ne 0$, then $\sigma = 1/2$ | `summable_current_balance_confinement` |
| 5 | Conserved-current confinement (finite primes): if $W$ preserves $\sum_p\lvert\eta_p\rvert^2$, $\eta \ne 0$, and $W(Z(s)\eta) = \eta$ with $(Z(s)\eta)_p = p^{1/2-s}\eta_p$, then $\sigma = 1/2$ | `conserved_current_confinement` |
| 6 | Schur-inlet obstruction: over any commutative ring, $(B-Q)x = (E_0 b^*)e_0$ with $b^* = 0$ forces $(B-Q)x = 0$, and $x \ne 0$ forces $\ker(B-Q) \ne \{0\}$ | `schur_inlet_zero_division_obstruction` |
| 7 | With $B - Q$ injective, the same inlet equation forces $x = 0$ | `schur_inlet_injective_zero` |

## The two sides of the audit

**Verified: local-to-global confinement.** The per-prime defect identity (3) is exact algebra, and it signs every current coefficient the same way: $1 - p^{1-2\sigma}$ is strictly positive for $\sigma > 1/2$ and strictly negative for $\sigma < 1/2$. Norm conservation across a square-norm-preserving $W$ gives

$$0 = \lVert\eta\rVert^2 - \lVert Z(s)\eta\rVert^2 = \sum_p \big(1 - p^{1-2\sigma}\big)\lvert\eta_p\rvert^2,$$

and a single nonzero component makes the sum strictly signed off the line. So whenever the closed-state equation $\eta = WZ(s)\eta$ holds with $\eta \ne 0$, confinement to $\operatorname{Re} s = 1/2$ follows unconditionally. The local scattering algebra and its Archimedean completion are mathematically clean at this layer; the classical $\xi(s) = \xi(1-s)$ reflection then moves any strict-left zero to the strict right, where exclusion suffices.

**Exact wall: the Schur-inlet non-triviality obstruction.** The global program needs the confined state to *exist* at a hypothetical off-line zero, and that is where the fixed-inlet linear system bites. In the physical variables the inlet equation is $(B - Q)\,x = E_0\, b^*\, e_0$ with $b^*(s) = \zeta(s)/\zeta(s+1)$. At a zero $\rho$ of $\zeta$ in the strip, $b^*(\rho) = 0$, so the right-hand side vanishes. Theorem 7 then says: if $B - Q$ is injective — which the right-half-strip coercivity is meant to supply — the unique solution is $x = 0$. A normalized inlet coordinate of $1$ is incompatible with $x = 0$. Closing the program at an off-line zero therefore requires producing a genuine non-vanishing state, or a singularity cancellation in $E_0$, not an algebraic rearrangement of the inlet equation. No division by $b^*$ occurs anywhere in our proofs; the obstruction is stated exactly where the peer's argument must answer it.

## The Henriksson–Selberg adversarial litmus test

The obstruction above is not specific to $\zeta$. Henriksson's Lean-verified degree-25 Selberg-class counterexample (hexagonmath.org/2612.03876v1) has unit-circle local roots at every prime, the Euler product, Ramanujan bound, analytic continuation and completed functional equation — and an unconditional strict-right zero, with $\operatorname{Re}\rho \approx 9/16$ in the constructed branch. Every local theorem in the table above holds verbatim for this function, because none of them uses anything beyond the modulus $p^{1/2-\sigma}$ and unit-modulus local phases.

The consequence is a litmus test for any completion of the program: a purely Selberg-class construction of the global unitary coupling $U_{\mathrm{DAZE}}$ together with a characteristic–kernel theorem — one that derives a nonzero occupied state at every strip zero from the Selberg axioms and the Archimedean reflection alone — must fail on this counterexample, since confinement would force $\operatorname{Re}\rho = 1/2$ against $\operatorname{Re}\rho > 1/2$. Any successful state-production argument must therefore import discrete arithmetic rigidity that $\zeta$ has and the counterexample lacks: Euler-factor integrality over $\mathbb{Z}[X]$, unramified twist families as in Li & Zhang (arXiv:2612.25674v1), or isometric prime-power digit filtrations. Which of these enters, and that it suffices, remains an open proof obligation. This study does not prove RH, and it does not show the global program impossible — it shows exactly which implication any proof must supply, and certifies that the implication is false at universal Selberg-class scope.

## Exact-arithmetic oracle

`scripts/verify_daze_local_confinement.py` re-derives the identities independently of the Lean code, over $\mathbb{Q}$ and $\mathbb{Q}[i]$ only — no floats, no `assert` statements, standard library only. Each run makes 924 checks: 567 Julia rational cells, 264 prime-specialized Julia/seam cases, 81 eight-prime current-sign balances, 8 Cayley $2\times2$/$3\times3$ propagation balances (including an on-line closed witness and off-line non-closure), and 4 Schur regular/singular cases (including the inlet-one nonzero kernel witness and the unique zero-inlet solution). It passes under all three interpreter modes:

```bash
python3 -I -B       verify_daze_local_confinement.py   # exit 0
python3 -I -O -B    verify_daze_local_confinement.py   # exit 0
python3 -I -B -W error verify_daze_local_confinement.py # exit 0
```

## Verification receipts

- Lean `v4.36.0` elaboration of `lean/DazeConservedCurrent.lean`: exit `0`.
- `leanchecker -v DazeConservedCurrent`: exit `0`.
- `#print axioms` for all nine theorems: exactly `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
- Python oracle: 3× R4 PASS (`-I -B`, `-I -O -B`, `-I -B -W error`), each exit `0`, zero bare `assert`s (AST-checked).

## Reproduce

```bash
cd studies/daze-conserved-current/lean
# against any prebuilt Mathlib for Lean v4.36.0:
lean -o DazeConservedCurrent.olean DazeConservedCurrent.lean   # exit 0; prints the #print axioms lines
leanchecker -v DazeConservedCurrent                            # exit 0
cd ../scripts
for m in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $m verify_daze_local_confinement.py
done
```

The module is standalone: it imports only `Mathlib` and defines its own namespace-free theorems, so it elaborates against any Mathlib built for Lean `v4.36.0` without a lakefile.
