# When a verified claim stays verified: moving contexts and bounded certificates

A verifier sees a short commitment to a record and a certificate. It accepts a claim. The record then changes. When does the claim still hold?

DeHerrera and Collier answered this for one setting in [Factoring Trust](https://github.com/Cyphrme/factoring-trust). The claim verifies for good exactly when three conditions hold. This directory extends that theorem in two directions, checks its edge cases, and proves every new statement in Lean 4 with no library beyond the core one.

## The three conditions

A claim is a statement about a record and a context. The context is everything the verifier does not see.

- **D, determined.** The record alone fixes whether the claim is true.

- **C, certifiable.** Given the record and the context, some certificate exists exactly when the claim is true, and the verifier can check it.

- **M, monotone.** Once true, the claim stays true as the record changes.

"Growth" means any reflexive relation between records. Nothing else is assumed about it. A commitment function is "cohesive" when two records with the same commitment are joined by a chain of growth steps.

## What is proved

### The context moves too

The original model changes the record and keeps the context fixed. Here one step may change both.

- **A failure with two records and two contexts.** The claim is determined, certifiable, and monotone while the context is fixed. One step changes both parts and the claim becomes false. No verifier of any power fixes this. No smaller system shows it (`coupled_obstruction`, `coupled_obstruction_minimal`).

- **A reduction.** Forget the context in every step. The result is a growth relation on records alone. Verification under joint steps is ordinary verification under that relation, for every verifier class and every commitment function (`coupled_iff_push`).

- **The three conditions again.** With a cohesive commitment function and a closed verifier class, verification under joint steps is D, C and M, where M is read along the joint steps (`coupled_characterization`). Cohesion along the forgotten relation is exactly the right hypothesis when the verifier is unbounded (`coupled_cohesion_exact`).

- **When fixed-context checking is enough.** It is enough exactly when every joint step can be replaced by a chain of fixed-context steps on the record (`frozen_suffices_iff`).

The reduction needs D. If the context matters to the claim, monotonicity along joint steps and along the forgotten relation differ, in both directions (`monoC_push_separate`).

### Three conditions or four

Each verifier setting switches some conditions on. A table records which claims fail at which settings. Its rank is the least number of rectangles that cover the failures.

- **Joint steps alone keep the rank at three.** M changes its meaning but remains one condition (`eight_settings_rank`).

- **The rank is four when two kinds of step have separate switches.** One switch controls steps that keep the context. The other controls steps that move it (`sixteen_settings_rank`).

One system shows all sixteen patterns: four records, two contexts, two steps (`sixteen_profiles`). Within this family four records is the least possible. With three records a nontrivial symmetry leaves two classes, and two claims cannot fill the three growth patterns that are needed. The script checks that count. It is not in Lean.

The exact condition for rank three is also proved. Three claims must fail the three conditions in turn, and no two may fail each other's condition (`rank_three_iff`). Claims that fail exactly one condition each are enough but not needed. Of the 256 families of failure patterns, 180 have rank three, and 148 of those lack at least one single failure.

### Certificates with a size limit

A budget gives each record the largest certificate allowed there. Polynomial limits are one case.

- **The limit does not have to grow.** When the verifier holds the record itself, verification within a budget is C within that budget together with M. This holds for every budget (`within_iff`).

- **Through a commitment,** the certificate must also open the commitment. A family of budgets works if the verifier can test it and it absorbs that extra cost (`budget_characterization`). Polynomials absorb it (`poly_budgets`).

- **Where growth of the budget matters.** Take a certificate that stays valid and reject it when it exceeds the budget. The resulting claim is monotone for every such certificate relation exactly when no step makes an affordable size unaffordable (`trunc_monotone_iff`).

- **A budget that falls.** Two records and two certificates suffice. The claim without the limit meets D, C and M. The claim with the limit loses M (`budget_drop`). A falling budget can also remove C (`budget_starve`).

### Repairing a claim that is not monotone

There are two natural repairs. "It was true at some point" is the weakest monotone claim that the original implies. "It will be true from now on" is the strongest monotone claim that implies the original.

- **The first keeps bounded certificates,** if the growth relation has bounded certificates and the budget covers the past (`once_within`). It can fail when the budget falls (`once_budget_drop`).

- **The second can lose certificates altogether.** For every enumeration of checkers there is a claim, decided by one evaluation, whose second repair no checker certifies (`hence_diagonal`).

- **Both facts occur together** in one small verifier with a budget that never falls. The first repair exists. No best second repair exists (`adjoint_asymmetry`).

- **Best approximations.** Suppose checkers may be changed at one record. A best certifiable claim above P exists exactly when P is already certifiable. A best one below exists exactly when P, cut to the records where some certificate fits, is certifiable (`best_above_iff`, `best_below_iff`).

### Edge cases of the original theorem

- **Closure cannot be dropped.** In a verifier class that is not closed, a claim meets D, C and M and has no verifier. The commitment function is the identity, so nothing is hidden (`closure_gap`).

- **Permanent disagreement.** Two views of a history disagree when neither grows into the other. The original theorem says disagreement is permanent exactly when the past of each record is a chain, for transitive growth. That theorem is not limited to lists. Every parent function gives such a growth (`ancestor_downLinear`).

- **Without transitivity** the exact condition is that steps never reconcile two records that disagree (`divergence_iff_forkStable`). Three records on a path show that the chain condition is then too weak (`short_path`).

## What is not proved

- The class of polynomial time checkers is not built here. The theorem for polynomial budgets applies to any class that meets its stated hypotheses. One unbounded class is shown to meet them.

- The diagonal theorem covers every enumeration. Its instance for Turing machines follows from a universal machine, which is not built here.

- Verifiers make no errors and do not interact. Statistical acceptance is outside these theorems.

- The reduction under joint steps has a short proof. Its value is the exact statement, not its difficulty.

## Files

| Path | Contents |
|---|---|
| `lean/FactoringTrustExt/Model.lean` | definitions |
| `lean/FactoringTrustExt/Characterization.lean` | the baseline theorem, the closure gap |
| `lean/FactoringTrustExt/Coupled.lean` | joint steps |
| `lean/FactoringTrustExt/Rank.lean` | rectangle covers |
| `lean/FactoringTrustExt/Cube.lean` | eight and sixteen settings |
| `lean/FactoringTrustExt/Budget.lean` | bounded certificates |
| `lean/FactoringTrustExt/Reflector.lean` | the two repairs |
| `lean/FactoringTrustExt/DownLinear.lean` | permanent disagreement |
| `py/verify_counterexamples.py` | an independent finite check |
| `WHY_PEEL.md` | why three conditions, and where the picture stops |

## Checking it

```
cd lean
lake build --wfail
lake env lean PrintAxioms.lean
lake env leanchecker --fresh -v FactoringTrustExt
cd ../py
python3 -I -B verify_counterexamples.py
cd ..
sha256sum -c SHA256SUMS
```

The Lean version is 4.37.1. There are no dependencies. The three logs in `lean/` record these runs. Theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or none.

The Python script shares no code with Lean. It computes each verdict from the definition of a sound verifier and then compares it with the three or four conditions. It covers all 4096 joint growth relations on two records and two contexts.

## Credit

The definitions of verifier class, scheme, the three conditions and cohesion are from Factoring Trust by T. DeHerrera and Z. Collier, released under Apache-2.0. So is the baseline theorem. They are restated here so that the files compile alone. The proofs were written for this directory.
