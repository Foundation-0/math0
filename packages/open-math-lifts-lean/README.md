<!-- SPDX-License-Identifier: Apache-2.0 -->
# OpenMathLifts: Exact Algebraic, Combinatorial & Continued-Fraction Lifts (Pure-`Init` Lean `4.36.0`)

A zero-import Lean `4.36.0` library (`277/277` public theorems reporting literal `[]` empty axioms; zero Mathlib, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorry`) accompanied by an exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier and signature-lock check.

## Modules & Proved Families

- **Foundations (`OpenMathLifts`, lines `1–480`):** Constructive Euclidean division `qr` (`qrSpec`, `qrUnique`), base-2 parity decompositions, and elementary natural-number cancellation lemmas.
- **Family A (`OpenMathLifts.A`, noncommutative rings & one-sided shifts, `arXiv:1606.05050` §7):**
  - Parameterizes noncommutative rings via the explicit structure `NCRing` (zero global axioms), derives the degree-3 identity `ncC_one` proving `incompatible` ($XY = I \wedge YX = 2I$ is impossible whenever $1 \neq 0$) and `ncD_collapse`, contrasts this with commutative $n \times n$ matrix trace cyclicity (`trace_cycle`, `trace_discrepancy = natOne s n`), and separates one-sided sequence shifts (`shift_left_inverse`, `shift_failure`, `weave_split`, `split_weave`).
- **Family B (`OpenMathLifts.B`, explicit fooling-set rank factorization, `arXiv:1208.2920` §5 Q2):**
  - Constructs the $n \times n$ family $M_m$ for all $m \ge 1$ with $p = 2m$, $q = 2m + 1$, $n = p q \ge 6$: proves $\gcd(p,q) = 1$ (`consecutive`), $\{-1,0,1\}$ entry bounds (`entry_range`), nonzero diagonal $-1$ (`diagonal`), fooling orthogonality (`fooling`: $M_{kl} M_{lk} = 0$ for $k \neq l$), explicit $n \times 4m$ by $4m \times n$ factorization (`factorization`), and $4n = (4m)^2 + 2(4m)$ (`quadratic`).
- **Family C (`OpenMathLifts.C`, OEIS `A061313`, Stern–Brocot $SL_2(\mathbb{Z})$, & Zabolotskii's theorem):**
  - Formalizes `a061313`, Stern–Brocot matrix children (`sb_root`, `sb_children`, `unimodular`), and canonical Hirzebruch negative continued fractions (`canonicalStrong` with nonempty tail and `GoodTail`, `eval_exact` matching `sbMediant n`), proving `zabolotskii` ($\forall n \ge 2,\; \mathrm{hirzSum}(\mathrm{hirzCF}(n)) = a_{061313}(n) + 2$) and the exact boundary separation at $n = 1$ (`boundary`).
- **Family D (`OpenMathLifts.D`, tournament cube-volume bounds & circulant attainment, ECCC TR05-023):**
  - Proves exact closed forms for `scaledVmin`, discrete convexity `chord` and its equality characterization `chord_eq` ($d = q \lor d = q+1$), star lower bound `star_lower` and equality iff `Balanced r f` (`star_eq`), and constructive circulant tournament attainment for all $r \ge 2$ (`circ_loopless`, `circ_asymm`, `circ_total`, `circ_degrees`, `circ_admissible`, `circ_attains`).

## Scope & Verification Notes

- Every public theorem (`277/277`) is listed in `VerifyAxioms.lean` and prints `'...' does not depend on any axioms` (`[]` literal axioms); `OpenMathLifts.lean` uses zero `import` statements, zero `set_option`, zero `local infix`, and zero `private` theorems.
- Note on `OpenMathLifts.C.canonical`: `GoodTail []` evaluates to `True`, while `canonicalStrong` in `OpenMathLifts.lean` explicitly proves `xs ≠ []` for all $n \ge 2$ (and `boundary` exhibits the $n = 1$ exception `[1]`).

## Verification

```bash
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh OpenMathLifts
lake env leanchecker --fresh VerifyAxioms

PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_open_math_lifts.py --live-lean
```
