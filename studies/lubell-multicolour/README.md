# How heavy can a union of k legal families be?

This study answers a question about families of sets for every number of colours k. The answer is proved in Lean 4 with the core library only. It extends a conjecture from a December 2026 paper by Yuan Si, which is the case k = 1 and was already proved elsewhere.

## The question

Take a ground set with n elements and a family F of its subsets. The **Lubell weight** of F adds 1/C(n,j) for each member of size j, so one full layer (all sets of one size) weighs exactly 1.

A family is **legal** when it leaves out the empty set and the full set, and has no three members A, B, C where A is strictly inside B and C is incomparable to both. Two sets are incomparable when neither contains the other.

[The source paper](https://arxiv.org/abs/2612.37543v1) conjectures that a legal family weighs at most 1 + 1/C(n,2) for n at least 4 (Conjecture 1.5). It then uses a bound on one legal family to study colourings, where each colour class must be legal. That raises the question here: if F splits into k legal families, how heavy can F be?

Adding the single-family bound k times gives k + k/C(n,2). For k at least 3 this is never reached.

## Results

Let n be at least 4. The table gives the exact maximum weight of a family that splits into k legal families for positive colour counts k >= 1.

| Number of colours k | Maximum weight | Lean theorem |
|---|---|---|
| k = 1 | 1 + 1/C(n,2) | `strong_lubell` (known before) |
| 2 <= k <= n-3, and also k = 2 with n = 4 | k + 2/C(n,2) | `main_value` |
| k = n-2, with n >= 5 and n not 6 | k + 1/C(n,2) | `near_value` |
| k = 4, n = 6 | 4 + 2/C(6,3) = 4 + 1/10 | `six_value` |
| k >= n-1 | n - 1 | `full_value` |

The rows cover every k and every n >= 4. Each theorem states both the upper bound and a family that attains it.

All main theorems quantify over positive colour counts k >= 1, with k = 1, 2 <= k and other positive ranges as listed. In `LubellMulticolour/Upper.lean`, `Splits k F` is encoded through a total colouring `c : Sub n → Fin k` whose colour classes are the parts of F.

Because `Fin 0` has no element while `Sub n` contains the empty set, `Splits 0 F` is uninhabited even for `F = []`; the empty union of zero families is not represented. For every k >= 1, `Splits k F` agrees exactly with unions and covers of k legal families.

Overlapping covers can be made disjoint by assigning each member to one covering class, and any colouring of F extends to the whole lattice using a default colour.

Four further statements are proved.

- At most two colours can have weight above 1, for any k. Pick any point x. A colour of weight above 1 must be the colour of {x} or the colour of its complement (`heavy_colour`).

- If k + 2/C(n,2) is attained, two colours carry F_M and F_N, where N is the complement of M and M has 2 or n-2 elements. Every other colour weighs exactly 1 (`multicolour_equality`). Here F_M is the family of the one-element subsets of M, the set M itself, and the sets of size n-1 that contain M.

- Take an antichain whose members all have size at least j. If it contains one set of size j and misses another, it weighs at most 1 - 1/C(n,j) (`anti_gap`).

- For n >= 4, a legal family with every member of size from 2 to n - 2 that contains one pair (j = 2) and misses another pair, or contains one co-pair (j = n - 2) and misses another co-pair, weighs at most 1 - 1/C(n,2) (`pair_gap`).

## Why it is true

1. A legal family weighs more than 1 exactly when it is some F_M with 2 <= size of M <= n-2. This was proved in an earlier study, and its files are included here.

2. For each point x, the family F_M contains {x} if x is in M, and the complement of {x} otherwise. Different colours cannot share a set, so only two colours can be heavy, and each gains at most 1/C(n,2).

3. Two heavy colours must use complementary sets M and N. Together they take all sets of size 1 and n-1, plus M and N. If M is a pair, the sizes 3 to n-3 are untouched, so up to n-5 full layers can be added. This attains the bound for k <= n-3.

4. For k = n-2 there are not enough full layers left. If M is a pair, either some other colour contains some but not all of the pairs (or of their complements), and then it loses at least 1/C(n,2), or the other n-4 colours share only n-5 layers.

5. If M has size between 3 and n-3, the gain is at most 2/C(n,3), which is small enough for n >= 8. For n = 7 a separate argument shows that some colour falls below 1. For n = 6 the sets M and N can both have size 3 and then damage only one layer, which is why that case is an exception.

The loss in step 4 is `pair_gap`, stated separately above for legal families in sizes [2, n - 2] with a present and a missing pair or co-pair. For antichains it is proved by removing one point at a time, as in the classical LYM inequality, and counting the points whose removal leaves both a present and a missing j-set.

## Earlier work

The conjecture for one family (k = 1) is not new here. These public proofs and computations came first:

- [LyLyTM/lubellposet-lab](https://github.com/LyLyTM/lubellposet-lab), 23 December 2026: exact finite computations for n = 4, 5, 6 and a census of the families F_M. It introduces F_M in general and finds the second value at n = 6. Its computations do not give a proof for all n.

- [Matthew-Eucaristo/math-problems](https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/sharp-lubell-legal): a written proof with the equality cases.

- [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/adjacent-math/strong-lubell-2-plus-1/paper/StrongLubell2Plus1.md): a second written proof with the equality cases.

- [isitsolved/lean-receipts](https://github.com/isitsolved/lean-receipts/tree/main/receipts/505103007837-lubell-si-strong/project): a Lean proof with Mathlib.

- [Foundation-0/math0#439](https://github.com/Foundation-0/math0/pull/439): a Lean proof without Mathlib, and the list of all families above weight 1. The folder `LubellRigidity` is copied from it without changes. Its theorem `rigidity` is the main input here.

The colouring result of the source paper, that k colours always leave a one-coloured forbidden triple when n >= k+2, is also known. The source paper states its Ramsey bound as R_k = k + 2 for k >= 2. The base folder contains a proof.

We did not find the table for k >= 2, the limit of two heavy colours, `anti_gap` or `pair_gap` in a search of arXiv listings and public code on 28 December 2026. That search was short and does not establish priority. Both `anti_gap` and `pair_gap` are closely related to stability results for the LYM inequality, so similar statements may exist in the literature.

## Checking it

You need Lean 4.37.1 and Python 3.10 or later. There are no other dependencies.

```sh
lake build --wfail
lake env lean AxiomAudit.lean
lake env leanchecker --fresh LubellMulticolour < /dev/null
python3 -I -B verify/check_multicolour.py
sha256sum -c SHA256SUMS
```

`axiom_audit.txt` lists the axioms behind every theorem in the new files. Only `propext` and `Quot.sound` occur. The axiom of choice is not used.

The Python program shares no code with the Lean files. For n = 4 and n = 5 it exhaustively checks all legal families for k = 1, ..., n - 1, covering 374 and 11,479 legal families.

For higher k it verifies explicit extremal witnesses for n up to 8. There the maximum is the full lattice of weight n - 1, which follows by containment and padding from k = n - 1 rather than by exhaustive search.

## Files

- `LubellMulticolour/Upper.lean`: the limit of two heavy colours, the upper bound and its equality cases.

- `LubellMulticolour/Lower.lean`: full layers and the families that attain the bound.

- `LubellMulticolour/Gap.lean`: the gap for antichains.

- `LubellMulticolour/Middle.lean`: the gap for legal families with sizes from 2 to n-2.

- `LubellMulticolour/Exact.lean` and `LubellMulticolour/Values.lean`: the case k = n-2 and the exact values.

- `LubellRigidity/`: the base files from the earlier study.

## Limits

- The Lean statements use lists without repetition in place of finite sets, and fractions of natural numbers in place of rational numbers. The definitions are in `LubellRigidity/Layers.lean` and `LubellRigidity/Main.lean`.

- Equality cases are described only for the bound k + 2/C(n,2), where `multicolour_equality` classifies attainment. The colours of weight exactly 1 are not classified. For k = n - 2 with n >= 5, the equality cases are unclassified; the n = 4, k = 2 case is classified by `multicolour_equality`.

- For n = 6 and n = 7 the maxima rest on the Lean proof alone, since the complete search stops at n = 5.

- The proof has not been reviewed by an outside expert.
