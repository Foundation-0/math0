# DAZE conserved-current confinement and the Schur-inlet obstruction: local algebra formalized in Lean 4

Viktor Arvidsson's DAZE framework (*daze-core-2026-12-19* manuscript and the *DAZE Parallel Contact* notes, 25 November 2026, shared with us by the author) proposes reaching the Riemann Hypothesis through prime-indexed Cayley scattering: each prime contributes a conservative cell loaded with the half-density delay $p^{1/2-s}$, and at a zero of $\zeta$ a nonzero state is meant to be trapped in a loop that only the critical line can sustain. This study extends our earlier [prime-mirror Cayley scattering backbone](../prime-mirror-cayley-scattering/) (PR #180) with the conserved-current layer of that program.

**What is and is not claimed.** The Lean module imports standard Mathlib only: there is no `abc-lean` and no external conjecture in its dependency chain, and the proofs use no `sorry` or added axiom. That is a statement about the *dependencies*, not about the theorems' hypotheses. Several theorems below are explicitly conditional, and the hypotheses are the point:

- Confinement (theorem 5, `conserved_current_confinement`) assumes a map `W` that preserves the square norm and a **nonzero closed state** `eta` with `W(Z(s) eta) = eta`. Producing such a state at a hypothetical off-line zero is the hard part of the DAZE program; here it is a hypothesis.
- The summable version (theorem 4) assumes summability of the weighted sum and a zero balance.
- The Schur results (theorems 6, 7) assume `b* = 0`, and, for the conclusion `x = 0`, injectivity of `B - Q`.
- In both confinement theorems the prime function is only assumed to satisfy `1 < prime i`. The results therefore hold for any family of reals greater than 1 and are not specific to DAZE or to primes.

The formalization covers finite-index and abstract summable local algebra only. It contains no global coupling, no constructed state, no zeta function and no Archimedean factor. It does not prove RH, and it does not establish any global statement about zeta or the Selberg class.

## Proved in Lean 4 (v4.36.0, nine theorems, no `sorry`, no added axioms)

`lean/DazeConservedCurrent.lean` is built, audited and kernel-replayed by `.github/workflows/daze-conserved-current-ci.yml` (see [CI and reproduction](#ci-and-reproduction)). The author's local runs reported exit 0 for elaboration and for `leanchecker -v`, and only `propext`, `Classical.choice` and `Quot.sound` from `#print axioms`; CI now fails if any theorem depends on another axiom.

| # | Statement | Lean |
|---|---|---|
| 1 | Half-density norm rigidity: for real $p > 1$ and $s \in \mathbb{C}$, $\lvert p^{1/2-s}\rvert = 1 \iff \operatorname{Re} s = 1/2$, with $<$ iff $\operatorname{Re} s > 1/2$ and $>$ iff $\operatorname{Re} s < 1/2$ | `half_density_norm_eq_one_iff`, `half_density_norm_lt_one_iff`, `half_density_norm_gt_one_iff` |
| 2 | Julia-cell Möbius defect: for real $r \in (-1,1)$ and $z \in \mathbb{C}$ with $1 - rz \ne 0$, $1 - \lvert\Theta\rvert^2 = (1-r^2)(1-\lvert z\rvert^2)/\lvert 1-rz\rvert^2$ where $\Theta = (z-r)/(1-rz)$ | `julia_cell_mobius_defect` |
| 3 | Prime specialization: for real $p > 1$ and $s$ with $1 - p^{-s} \ne 0$ (the identity is undefined otherwise, e.g. at $s = 0$), at $r = p^{-1/2}$, $z = p^{1/2-s}$ the defect is exactly $(1-p^{-1})(1-p^{1-2\sigma})/\lvert 1-p^{-s}\rvert^2$, $\sigma = \operatorname{Re} s$ | `julia_cell_half_density_defect` |
| 4 | Summable current balance: if $\sum_p (1-p^{1-2\sigma})\lvert\eta_p\rvert^2 = 0$ converges and some $\eta_p \ne 0$, then $\sigma = 1/2$ | `summable_current_balance_confinement` |
| 5 | Conserved-current confinement (finite primes): if $W$ preserves $\sum_p\lvert\eta_p\rvert^2$, $\eta \ne 0$, and $W(Z(s)\eta) = \eta$ with $(Z(s)\eta)_p = p^{1/2-s}\eta_p$, then $\sigma = 1/2$ | `conserved_current_confinement` |
| 6 | Schur-inlet obstruction: over any commutative ring, $(B-Q)x = (E_0 b^*)e_0$ with $b^* = 0$ forces $(B-Q)x = 0$, and $x \ne 0$ forces $\ker(B-Q) \ne \{0\}$ | `schur_inlet_zero_division_obstruction` |
| 7 | With $B - Q$ injective, the same inlet equation forces $x = 0$ | `schur_inlet_injective_zero` |

## The two sides of the audit

**What is formalized: local confinement algebra (conditional on a nonzero closed state).** The per-prime defect identity (3) is exact algebra, and it signs every current coefficient the same way: $1 - p^{1-2\sigma}$ is strictly positive for $\sigma > 1/2$ and strictly negative for $\sigma < 1/2$. Norm conservation across a square-norm-preserving $W$ gives

$$0 = \lVert\eta\rVert^2 - \lVert Z(s)\eta\rVert^2 = \sum_p \big(1 - p^{1-2\sigma}\big)\lvert\eta_p\rvert^2,$$

and a single nonzero component makes the sum strictly signed off the line. So *if* a norm-preserving $W$ and a closed state $\eta = WZ(s)\eta$ with $\eta \ne 0$ are given, then $\operatorname{Re} s = 1/2$ follows. The existence of such a $W$ and such a state is not constructed or proved here. The Archimedean completion and the reflection $\xi(s) = \xi(1-s)$ mentioned in the DAZE notes have no formal counterpart in this study.

**The Schur-inlet step (elementary linear algebra; the rest is unproved input from the DAZE notes).** The global program needs the confined state to *exist* at a hypothetical off-line zero. In the DAZE notes' physical variables the inlet equation is $(B - Q)\,x = E_0\, b^*\, e_0$ with $b^*(s) = \zeta(s)/\zeta(s+1)$. The formalized part is only the abstract algebra: with $b^* = 0$ the right-hand side is zero, so $(B-Q)x = 0$ (theorem 6), and if $B - Q$ is injective then $x = 0$ (theorem 7). This is elementary; no Schur complement, inlet coordinate, coercivity, or the value $b^*(\rho) = 0$ at a zero of $\zeta$ is formalized here. Those, and the claim that right-half-strip coercivity supplies injectivity, are **unproved inputs taken from the DAZE notes**, not parts of an exact wall established in this PR. Taking them as given, theorem 7 says the unique solution is $x = 0$. A normalized inlet coordinate of $1$ is incompatible with $x = 0$. Closing the program at an off-line zero therefore requires producing a genuine non-vanishing state, or a singularity cancellation in $E_0$, not an algebraic rearrangement of the inlet equation. No division by $b^*$ occurs anywhere in our proofs; the obstruction is stated exactly where the peer's argument must answer it.

## The Henriksson–Selberg adversarial litmus test (informal discussion, not formalized)

*This section is an informal argument. It is conditional on external results cited from other sources, including Henriksson's formalization, which is itself still an open PR and is not part of this repository. No Lean theorem in this study mentions a Selberg-class function, so nothing here certifies that the implication below is false at Selberg-class scope.*

The obstruction above is not specific to $\zeta$. Henriksson's Lean-verified degree-25 Selberg-class counterexample (hexagonmath.org/2612.03876v1) has unit-circle local roots at every prime, the Euler product, Ramanujan bound, analytic continuation and completed functional equation — and an unconditional strict-right zero, with $\operatorname{Re}\rho \approx 9/16$ in the constructed branch. Every local theorem in the table above holds verbatim for this function, because none of them uses anything beyond the modulus $p^{1/2-\sigma}$ and unit-modulus local phases.

The consequence is a litmus test for any completion of the program: a purely Selberg-class construction of the global unitary coupling $U_{\mathrm{DAZE}}$ together with a characteristic–kernel theorem — one that derives a nonzero occupied state at every strip zero from the Selberg axioms and the Archimedean reflection alone — must fail on this counterexample, since confinement would force $\operatorname{Re}\rho = 1/2$ against $\operatorname{Re}\rho > 1/2$. Any successful state-production argument must therefore import discrete arithmetic rigidity that $\zeta$ has and the counterexample lacks: Euler-factor integrality over $\mathbb{Z}[X]$, unramified twist families as in Li & Zhang (arXiv:2612.25674v1), or isometric prime-power digit filtrations. Which of these enters, and that it suffices, remains an open proof obligation. This study does not prove RH, and it does not show the global program impossible — it shows exactly which implication any proof must supply, and argues, informally and conditionally on the cited external results, that the implication fails at universal Selberg-class scope. That argument is not a theorem proved in this study.

## Exact-arithmetic oracle

`scripts/verify_daze_local_confinement.py` checks exact-rational *instances* of the identities, using code that shares nothing with the Lean files, over $\mathbb{Q}$ and $\mathbb{Q}[i]$ only — no floats, no `assert` statements, standard library only. Each run makes 924 checks: 567 Julia rational cells, 264 prime-specialized Julia/seam cases, 81 eight-prime current-sign balances, 8 Cayley $2\times2$/$3\times3$ propagation balances (including an on-line closed witness and off-line non-closure), and 4 Schur regular/singular cases (including the inlet-one nonzero kernel witness and the unique zero-inlet solution). The Möbius grid is a genuine identity check; the current-sign and Schur sections illustrate examples (for instance `check_schur` verifies `b - q == response` for a `b` it constructs as `response + q`), so this is a sanity check on instances, not an independent proof of the theorems. It passes under all three interpreter modes:

```bash
python3 -I -B       verify_daze_local_confinement.py   # exit 0
python3 -I -O -B    verify_daze_local_confinement.py   # exit 0
python3 -I -B -W error verify_daze_local_confinement.py # exit 0
```

## CI and reproduction

This study is its own Lake package (`lean/lakefile.toml`, `lean/lean-toolchain` = `leanprover/lean4:v4.36.0`, Mathlib pinned to the `v4.36.0` tag, `lean/lake-manifest.json`). It is deliberately *not* part of `lean/Math0` or `catalog.json`: the repository's root project pins Lean `v4.33.1` and Mathlib `v4.33.1` and its audit counts catalog statement checks, whereas this study uses the `v4.36.0` toolchain like the other studies. `.github/workflows/daze-conserved-current-ci.yml` runs on every change under this directory and:

1. installs the pinned toolchain and Mathlib cache and checks `lean --version` is 4.36.0;
2. rejects `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` and `opaque` in the Lean sources;
3. checks `lean/Audit.lean` has one `#print axioms` line per `theorem`/`lemma` in the module;
4. runs `lake build` and `lake env lean Audit.lean`, failing unless every theorem reports no axioms or a subset of `propext`, `Classical.choice`, `Quot.sound` (so `sorryAx` or a custom axiom fails the job);
5. runs `lake env leanchecker --fresh DazeConservedCurrent`;
6. runs the Python verifier under the three interpreter modes and requires identical output.

Reproduce locally (needs [elan](https://github.com/leanprover/elan)):

```bash
cd studies/daze-conserved-current/lean
lake exe cache get                  # Mathlib's prebuilt cache for the pin
lake build
lake env lean Audit.lean            # one axioms report per theorem
lake env leanchecker --fresh DazeConservedCurrent
cd ../scripts
for m in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $m verify_daze_local_confinement.py
done
```

Status of the Lean evidence: the exit-0 elaboration, `leanchecker` and `#print axioms` results previously quoted in this README came from the author's local runs, so they are not repeated here as receipts. The CI workflow is the repository's check of them; if it is red, they are not established.
