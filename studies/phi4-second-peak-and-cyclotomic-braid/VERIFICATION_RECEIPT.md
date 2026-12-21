# Verification Receipt

**Study:** `phi4-second-peak-and-cyclotomic-braid`  
**Lean:** 4.36.0, Pure `Init` (no Mathlib/Std dependencies), `-DwarningAsError=true`.

## Lean build and kernel replay

- `lake clean && lake build`: **RC=0**, **10/10 jobs**, 0 warnings, 0 errors.
- `lake env lean lean/CheckAxioms.lean`: **RC=0**, 34 public theorems audited.
  - 20 / 34: `does not depend on any axioms`.
  - 14 / 34: standard Lean kernel axioms only — 5 `propext` only, 7 `Quot.sound` only, 2 both.
  - 0 `sorryAx`, 0 custom axioms, 0 `Classical.choice`, 0 `native_decide`.
- `leanchecker -v Phi4SecondPeak AllRankCrtLift CyclotomicBraidAndHenriksson`: **RC=0**.
- `leanchecker --fresh <module>` (one module per invocation): **RC=0** for all 3 modules.
- Logs: `logs/lean_build.log`, `logs/axioms.log`, `logs/leanchecker.log`.

## Independent exact-arithmetic verifier

- Script: `scripts/verify_phi4_braid.py` — integer/`Fraction` only, zero floats,
  zero `math` imports, zero bare asserts; failures raise `RuntimeError`.
- **12,638 exact checks, ALL PASS.**
  - Rank-2 Phi_4 generator `m = 2..30`; exhaustive `m = 6` (`n = 216..222` =
    `36,32,34,34,35,35,36`; cliff `217..221 < 36`; break `222 = 36`).
  - All-rank CRT dichotomy `R = 2..6`, `m = 2..6`, `1 <= k <= R` (100 cases);
    exact rank-3 table `n = 16..24` = `8,7,6,7,8,7,8,8,8`.
  - Phi_6 identities and gcd law for `m = 1..2000` (`gcd = 7` iff `m == 5 mod 7`).
  - Henriksson discriminant identity; 12 rational samples in `[-1,25/23]`
    all on-circle; 8 outside samples all rejected; exact Sturm counts on `[-2,2]`.
- R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`): all **RC=0**,
  empty stderr, byte-identical stdout.
- Stdout **SHA-256:** `04a80cb7208c83691240bd780795067eb8e1cab08750c9fb5738597934011533`.
- AST hygiene: `floats=0 math_imports=0 bare_asserts=0 float_calls=0`.
- Log: `logs/verify_r4.log`.

## Scope note

Kernel-checked universal algebraic identities are accompanied by finite
kernel-decided instances; the broader finite ranges and Sturm samples are
checked by the exact Python verifier.  Universal Lean theorems for the
all-`m` peak, all-`R,k` CRT dichotomy, all-`m` gcd law, and all-`t`
Henriksson locus are not claimed here.
