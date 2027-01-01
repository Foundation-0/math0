# Famous conjectures: partial Lean 4 results

This bundle gives written arguments, Lean 4 modules and exact finite checks for three upstream challenges. Readers can inspect the proofs and rerun the verifiers. Status is PARTIAL, with 1/3 full unconditional upstream targets.

## Mathematical scope

`CliqueFreeLog` proves `logarithmic_independence_bound` unconditionally with the exact upstream signature:

```lean
theorem logarithmic_independence_bound (r : ℕ) (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ) := by
```

The 31 support modules advance BorsukNine to `LabelRigidity` and EuclideanRamsey to `BalancedRows <-> TwoScales`. The BorsukNine theorem remains conditional. The general EuclideanRamsey construction from `FieldCriterion` to `BalancedRows` remains open.

The bundle records 32 Lean modules, 111 public theorems and two named normality instances passing direct Lean 4.34.1 checks with standard axioms only. The reported dependencies are propositional extensionality, classical choice and quotient soundness. It is tagged `uncompiled_source` pending a full project `lake build` and `leanchecker --fresh`.

Prior upstream source exposure is disclosed as N0. No independent discovery or three-theorem seal is claimed.

## Verification

Run both scripts in all three modes from this directory. The reference directory is optional and is absent here.

```sh
python3 -I -B verify_famous_conjectures.py
python3 -I -O -B verify_famous_conjectures.py
python3 -I -B -W error verify_famous_conjectures.py
python3 -I -B verify_famous_conjectures_independent.py
python3 -I -O -B verify_famous_conjectures_independent.py
python3 -I -B -W error verify_famous_conjectures_independent.py
sha256sum -c SHA256SUMS.txt
```

Both scripts also passed from an empty external working directory. Every mode exited zero with 0 B stderr, byte-identical stdout within each script and PYCACHE=0.

| Script | Stdout SHA-256 |
| --- | --- |
| `verify_famous_conjectures.py` | `242e88e16c7064322effe02d5fcc3ea8f9ff88027099bd89e5aec1ed318781e5` |
| `verify_famous_conjectures_independent.py` | `aa76b9e0d9a87b5b93374dbec7bfe45dc60a62d53a7d08d9e7013f451bcce0a6` |

`SHA256SUMS.txt` covers every other file in this directory, including this README. The manifest check passes 42/42. No full project build or fresh kernel audit is claimed.

## Reading guide

Start with [FAMOUS_CONJECTURES_SOLVES.md](FAMOUS_CONJECTURES_SOLVES.md), then read the three proof documents. [CONJECTURES_ADVERSARIAL_AUDIT.md](CONJECTURES_ADVERSARIAL_AUDIT.md) records the remaining gaps, and [REVIEW_PROCEDURE.md](REVIEW_PROCEDURE.md) gives the acceptance checks.
