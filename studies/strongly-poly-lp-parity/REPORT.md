# Exact Verification Report: Strongly-Polynomial LP (`D_+ D_- = I` / Sparse Farkas) & Constructive Rational `ParityGamesInPtime` Oracle

- **Verdict:** `PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS` (`LIVE_LEAN_436_VERIFIED`)
- **Spec SHA-256:** `a35f51d0169e35a9b8ef5e7e93fe10a04aa010385ba2d845b8c06fad139091b9`
- **Verification Gates:** `G1=True` (live kernel + leanchecker --fresh passed), `G2=True`, `G3=True`, `G4=True` (in-script AST/hygiene/R5; external CLI gates `3x -I`, direct Lean kernel, and CI hygiene run separately)
- **Lean 4.36.0 (`StronglyPolyLPAndParity`):** `20/20` zero-axiom theorems, `mode=live_lean`, `leanchecker_fresh_executed=True`, `live_lean_verified_by_this_run=True`, `live_exit_codes={"lake_build": 0, "leanchecker_fresh": 0, "verify_axioms": 0}`
- **Pillar 1 (Strongly-Poly LP & Farkas):** `d in [2,4,8,12,16]` `ratBits` compressed via `D_+ D_- = I`; Lean proves universal 1-step conic pivot & iterated Caratheodory `|supp(y')| <= r+1` reduction + `8x5` witness, while Python verifies RREF `rank(A)` & `|supp(y)| <= rank(A)+1` for `d <= 16`; Barrier quarantine `D=(d+1)^6 in [64,729,4096,15625]`, `enable_nanoda=False`
- **Pillar 2 (Parity Oracle):** Coupled 6-vertex fixed-point `W_Even=[0,1,2]` (`>=3/4`), `W_Odd=[3,4,5]` (`<=1/4`), ladder `N in [2..16]` `0` middle-band, `bigR(16,10)=2^72` (`73` bits > 64-bit word wall)
- **Pillar 3 (Bridge):** 32-state coupled 2-resource peeling `sum_H=124` (0 duality gap), 8x5 1-cochain Farkas `|supp|=6->5->2<=4`, parity->cochain round-trip nonnegative
- **R5 & AST Hygiene:** `20/20` killed, `0` AST float/complex/Div/Pow/Assert/dunder escapes, `0` CRLF, `0` leaks, `0` `__pycache__`/`.lake`
