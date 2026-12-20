# Convergences between the rational abc proof and math0

Reading the Alpöge–Anonymous–Claude rational abc proof closely (the 828-module
standalone `RationalAbc` library) next to this repository suggests several
places where one side has machinery the other would benefit from. This note
lists them, from most to least concrete, with what was checked against the
corpus.

**Status: draft, not a result.** Nothing here is proved. Each item names the
existing pieces, what would have to be proved, and where it would live. Every
mechanism attributed to math0 was checked by search or by reading the file
named. Every mechanism attributed to the abc proof was read in its source.

## What was checked

Each count is the number of files that `grep -rlE '<pattern>' lean/ | wc -l`
reports on `main` at `acdce3e`; [`counts.sh`](counts.sh) prints all of them for that commit, whatever is checked out (`counts.sh HEAD` shows how they have moved since).

- `WittVector`: no occurrence in `lean/`. The abc proof's p-typical derivative
  calculus has no counterpart here yet.
- `binEntropy`, `negMulLog`: no occurrence in `lean/`. The abc proof's entropy
  step (`entropy_decay`, `binEntropy q ≤ 2√q`) has no counterpart here.
- `∑'`/`Summable`: one file (`Frontier/OEIS/A354571.lean`). The abc proof's
  partition-function argument (`Weights/Dimension.lean`) is a much heavier use
  of infinite sums over exponent monoids.
- `primeCount`: three files. The abc proof's prime-counting lower bound
  (`PrimeWindow.lean`) is not present.
- `ℚ_[`: no occurrence in `lean/`, so the p-adic field itself is not used.
  `padic` matches 12 files, all through `padicNorm` and `padicValNat` (for
  example `Books/Bugeaud08_problem_10_8_variants_quadratic.lean`).
- `vonMangoldt`/`factorization`: 15 files (3 for `vonMangoldt`, 13 for
  `factorization`), with `Frontier/OEIS/A129455.lean`
  (von Mangoldt decomposition of gcd products) the closest use.
- `decide +kernel`: 145 files, the standard tool here for finite facts.

## 1. A reusable formal-abc core from the lifted interfaces

The abc proof isolates its arithmetic inputs as Lean structures: the
certificate predicate `Certificates.homogeneousCertificate`, the selection
predicate `PrimeSelection V`, the elimination statement
`Certificates.Elimination`, and the membership stages. Each is a `Prop` or a
record of `Prop`s, and the assembly theorems are pure implications between
them, for example

    abc_and_logGap_of_selection : UniformFiniteBound (...) → AbcInequality ∧ LogGap 12 78.

A math0-style port would keep the interface layer and replace the heavy proofs
by small ones, giving a reusable "abc from a certificate" skeleton. The parts
worth carrying:

- the reduction `abc_of_threshold_family` and `logGap_of_bounded_cutoffs`
  (`Reduction.lean`, `LogGap.lean`), which are short and self-contained once
  the cutoff family is given;
- the Frobenius evaluation contradiction (`WeightedPoint.lean`,
  `radical_bound`), which needs only `p ∤ bc` and injectivity of Frobenius;
- the two-stage binary-form decomposition (`BinaryForms.lean`,
  `decompose_with_Y`, `decompose_with_X_add_Y`), which is elementary and
  exactly the kind of kernel-checkable identity math0 already does.

What would have to be proved in math0's style: the cutoff family, which is the
hard part and would not be ported. The value is a template, not a proof of abc.

## 2. Exact certificate checking

The abc proof's final steps are exact polynomial identities with an explicit
degree budget: `(Y(X+Y))^(2κ+1) = h q₁ + ℓ^(3κ+2) q₂`, `x*y' − y*x' =
finiteModulus`, and `h δ ≤ κ`. These can be checked exactly as rational
arithmetic, the way `Frontier/OEIS/A129455.lean` and
`Frontier/OEIS/A178295.lean` do here, by verifying the identity and the degree
bounds for a given instance. A small certificate format

    { h, δ, q₁, q₂, κ, nodes }

whose checker proves `h ≠ 0`, `h.IsHomogeneous δ`, `δ ≤ κ` and the identity,
would be a genuine new piece of exact-verification infrastructure. It is the
same kind of object as the certificates already in `results/`.

## 3. Witt-vector library

The abc proof develops substantially more Witt-vector algebra than Mathlib
exposes here: a bialgebra coproduct, the ghost map injectivity over
ℚ-algebras, the p-typical Frobenius shift `D_{l,i}^p = D_{l,i+1}`, and
truncation calculus. math0 has no `WittVector` content at all. Even a small
port (the ghost map and the Frobenius shift for the Witt vector addition law)
would be useful downstream, and it fits math0's pure-`Init`+Mathlib style.

## 4. Entropy and partition-function lemmas

`binEntropy q ≤ 2√q` (for `q ≤ 1`) and the geometric first-moment identities
in `Weights/Geometric.lean`, `Weights/Mean.lean` and `Weights/Tail.lean` are
self-contained real-analysis lemmas about `∑ y^(k p^k)`. Neither `binEntropy`
nor a partition function over exponent monoids occurs in math0. These would
be natural additions to a shared analysis corner and are independent of abc.

## 5. Effective bounds as a problem source

The abc proof produces fully explicit constants (`B_j ≤ T₂(12j+65)`,
`certificateDegreeBound`, `instanceSize`). math0's whole point is machine-checked
statements, and the explicit numbers are the part of the abc architecture that
can be checked statement by statement. For instance, `instanceSize_bound`
(`Size.lean`) is a pure numeric inequality with a kernel-checked proof, the
kind of thing that could be turned into a frozen statement and independently
re-proved or improved.

## What I would not do

- Port the cutoff construction or the elimination theory: they are the hard core,
  and duplicating them would not add a result.
- Treat the abc interfaces as axioms in math0: that would violate the audit rule
  in `RESULTS.md`, which rejects any axiom beyond `propext`, `Classical.choice`
  and `Quot.sound`.

## Suggested next step

The smallest fully new, checkable piece is item 2: a certificate checker for
the binary-form identities with explicit degree bounds. It uses no abc-specific
machinery and can be verified on the same kind of exact-rational data as the
existing OEIS results. Item 1's template (the reduction and the final
contradiction) is the next smallest.
