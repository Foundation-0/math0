# The sharp Lubell bound for a forbidden triple, and every family above weight one

This study proves, in Lean 4, a conjecture from a December 2026 paper by Yuan Si about families of sets. It also proves a stronger statement: a complete list of the families whose weight is above 1. The proof uses only the Lean core library.

## The question

Take a ground set with n elements and a family F of its subsets. The **Lubell weight** of F adds 1/C(n,k) for each member of size k, so one full layer (all sets of one size) weighs exactly 1.

Call F **legal** when it leaves out the empty set and the full set, and has no three members A, B, C where A is strictly inside B and C is incomparable to both. Two sets are incomparable when neither contains the other.

How heavy can a legal family be? [The source paper](https://arxiv.org/abs/2612.37543v1) proves the bound 1 + 1/(n+2) for n at least 4. Its Conjecture 1.5 says the true maximum is 1 + 1/C(n,2).

## Results

For a set M, let F_M be this family: the one-element subsets of M, the set M itself, and the sets of size n-1 that contain M.

| Statement | Range | Lean theorem |
|---|---|---|
| The maximum weight is 1 + 1/C(n,2), and it is attained (Conjecture 1.5) | n >= 4 | `strong_lubell` |
| A legal family weighs more than 1 exactly when it is F_M with 2 <= size of M <= n-2 | every n | `lubell_gt_one_iff` |
| F_M weighs 1 + 1/C(n, size of M) | same M | `lubell_famM` |
| Different sets M give different families | same M | `famM_injective` |
| The maximum is attained exactly when M has size 2 or n-2 | n >= 4 | `lubell_eq_max_iff` |
| The next value below the maximum is 1 + 1/C(n,3), and it is attained | n >= 6 | `second_value` |
| If the empty and full sets are allowed, the maximum is 3 + 1/C(n,2) | n >= 4 | `whole_lattice` |
| With k colours, a one-coloured forbidden triple is forced exactly when n >= k+2 | k >= 1 | `ramsey_number` |

The second row is the main result, and the others about weight follow from it. Above weight 1 there is no freedom at all: the only possible weights are 1 + 1/C(n,k) for k from 2 to n-2. Counting the sets M gives 2^n - 2n - 2 such families. That count is a remark, checked by computer for n up to 6, and is not a separate Lean theorem.

## Statements that are false

These are also proved, to show that each condition is needed.

- The constant cannot be lowered to 1 + 1/(C(n,2)+1) (`not_tighter`).

- The formula fails at n = 3, where the maximum is 1 (`not_attained_at_three`, `lubell_le_one_of_le_three`).

- Without the condition on triples the bound fails (`triple_condition_needed`).

- "Above 1" cannot be relaxed to "at least 1" in the main result (`threshold_exact`).

## Why it is true

1. Having no forbidden triple means that incomparability is transitive (`noTriple_iff_weak_order`). So F is a stack of layers. Members of one layer are pairwise incomparable, and each layer lies inside every set of the next one.

2. Let D be the intersection of a layer with several members and U its union. The classical LYM inequality, applied between D and U, bounds the cost of the layer. Write d for the size of U minus the size of D. The cost is at most d/n.

3. A layer that has something below it and a gap above it costs at most d/n - 1/C(n,2). This saving pays for a one-set layer next to it.

4. Adding up from the bottom, the total is at most 1, except for one unpaid middle set M. If the layer below M is not all the one-element subsets of M, or the layer above is not all the (n-1)-sets containing M, at least 1/C(n,2) is lost and the total is at most 1 again.

## Earlier work

The conjecture itself was already settled on paper in two public repositories before this study.

- [Matthew-Eucaristo/math-problems](https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/sharp-lubell-legal), 26 December 2026: a written proof of the maximum and the equality cases. Its Lean file checks the arithmetic for a decomposition that is taken as given. Its text says that the decomposition of actual families, the LYM step and the equality cases are written arguments.

- [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/adjacent-math/strong-lubell-2-plus-1/paper/StrongLubell2Plus1.md), 27 December 2026: a written proof of the same two results, with no Lean file.

- [LyLyTM/lubellposet-lab](https://github.com/LyLyTM/lubellposet-lab), 23 December 2026: exact computer results for n = 4, 5, 6. It introduces the families F_M in general and finds the second value at n = 6.

So neither the maximum nor its equality cases is a first proof here. The Ramsey value k+2 is a theorem of the source paper.

What this study adds is a complete Lean proof about actual families of sets, together with the list of all families above weight 1, the second value for every n >= 6, and the version with the empty and full sets. We did not find these last three statements in a search on 28 December 2026. That search was limited and does not establish priority.

## Checking it

You need Lean 4.37.1 and Python 3.10 or later. There are no other dependencies.

```sh
lake build --wfail
lake env lean AxiomAudit.lean
for m in $(find LubellRigidity LubellRigidity.lean -name '*.lean' | sed 's/\.lean$//; s#/#.#g'); do
  lake env leanchecker --fresh "$m" < /dev/null
done
python3 -I -B src/verify_independent.py --full
python3 -I -B src/test_tamper.py
sha256sum -c SHA256SUMS
```

`axiom_audit.txt` lists the axioms behind every named theorem. Only `propext` and `Quot.sound` occur, and many theorems use none. The axiom of choice is not used. In Lean 4.37.1 the `omega` tactic and the core rational numbers depend on it, so the study has its own small tactic for linear arithmetic and compares weights as fractions of natural numbers.

The Python program shares no code with the Lean files. It lists all 7,977,308 legal families for n = 6 and all smaller cases, and finds exactly the predicted families above weight 1. It also writes a table of 282 families, which Lean then checks against its own definitions (`parity`). The tamper tests change 24 claims or table entries one at a time and confirm that each change is rejected.

## Files

- `LubellRigidity/Arith.lean`: factorials, binomials and the numerical estimates.

- `LubellRigidity/Sets.lean`: subsets, sizes and finite sums.

- `LubellRigidity/LYM.lean` and `LubellRigidity/Cost.lean`: the LYM inequality between two sets, and the cost of one layer.

- `LubellRigidity/Layers.lean`: the definition of a legal family and the main induction.

- `LubellRigidity/Rigidity.lean`: the list of all families above weight 1.

- `LubellRigidity/Main.lean`: the statements about weights.

- `LubellRigidity/Ramsey.lean` and `LubellRigidity/Variants.lean`: the colouring result, nearby statements and false variants.

- `LubellRigidity/Parity.lean` and the files next to it: agreement with the Python program.

- `leanchecker_receipt.txt` and `verifier_receipt.txt`: output of the runs above.

## Limits

- The Lean statements use lists without repetition in place of finite sets, and natural-number fractions in place of rational numbers. Both definitions are short and can be read in `Layers.lean` and `Main.lean`.

- Families of weight exactly 1 are not classified.

- The proof has not been reviewed by an outside expert.
