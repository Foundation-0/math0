# Lean 4 proof and upstream interface

The completed standalone proof is [LineEven34.lean](LineEven34.lean). It uses Lean **4.36.0** and Mathlib **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**, matching the pinned upstream manifest. [The audit](LEAN_AUDIT.txt) records the successful compiler and fresh replay runs. No Lake build was run here.

## Exact source

* Repository commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`
* [FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean)
* Git blob `6b4918cc93f048ac575040dd4947ead0d85f256e`
* The following is the verbatim namespace, including both open declarations. The upstream text is copyright 2026 The Formal Conjectures Authors, licensed under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0).

```lean
namespace Arxiv.«2612.11566»

/-- The number of hyperplanes perpendicular to `u` that meet `S`. -/
noncomputable def hyperplaneCount {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℕ :=
  ((fun p => inner ℝ p u) '' S).ncard

/-- The number of lines parallel to `u` that meet `S`. -/
noncomputable def lineCount {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℕ :=
  ((Submodule.span ℝ {u}).mkQ '' S).ncard

/-- A finite nonempty set is *all-even* if every direction has an even number of occupied
parallel hyperplanes. -/
def IsAllEven {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ u, u ≠ 0 → Even (hyperplaneCount S u)

/-- A finite nonempty set is *line-all-even* if every direction has an even number of occupied
parallel lines. -/
def IsLineAllEven {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ u, u ≠ 0 → Even (lineCount S u)

/--
Does every nonempty finite set in $\mathbb{R}^3$ have a one-dimensional projection of odd
cardinality? Equivalently, is there no all-even set in $\mathbb{R}^3$? (Seoane-Sepúlveda.)
-/
@[category research open, question, AMS 52]
theorem no_all_even_set_in_R3 :
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S.Finite → S.Nonempty →
      ∃ u, u ≠ 0 ∧ Odd (hyperplaneCount S u) := by
  sorry

def smallest_non_planar_line_all_even.answer : ℕ := sorry

/--
What is the smallest cardinality of a non-planar line-all-even set in $\mathbb{R}^3$
(Problem 5.1)? A set of $40$ points is known, and at least $10$ are needed.
-/
@[category research open, question value, AMS 52]
theorem smallest_non_planar_line_all_even :
    IsLeast {n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven S ∧ affineSpan ℝ S = ⊤ ∧ S.ncard = n}
      smallest_non_planar_line_all_even.answer := by
  sorry

end Arxiv.«2612.11566»
```

## What was proved

The following excerpt is from the checked standalone module.

```lean
theorem upper_bound :
    ∃ T : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven T ∧ affineSpan ℝ T = ⊤ ∧ T.ncard = 34 :=
  ⟨S, line_even, spanning, card_S⟩

theorem minimum_le_34 {m : ℕ}
    (h : IsLeast {n : ℕ | ∃ T : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven T ∧ affineSpan ℝ T = ⊤ ∧ T.ncard = n} m) : m ≤ 34 :=
  h.2 upper_bound
```

The two local definitions at lines 14–19 have the same bodies and types as their upstream counterparts. Both use a real span of a singleton, the quotient map and set cardinality. In particular the witness is a `Set` in Euclidean space. The integer `List` is only a finite representation. The quantified direction is a real vector and the hypothesis excludes zero. There is no assumption on the number of points in a fiber.

The open theorem asks for `IsLeast`, which requires membership and a universal lower bound. The proof establishes membership for 34 and an upper bound on any such least value. It does not assign a value to the upstream answer placeholder or depend on either upstream proof. Three occupied heights also rule out this witness for `IsAllEven`.

## Proof architecture

Every signature and tactic is in the linked module. The dependency order is as follows.

| Lines | Work performed |
|---|---|
| 21–45 | `P` is a triple of integers. `data` contains 34 triples after translating the heights by 1. `delta` takes differences. `minors` computes the three integer two-row determinants. `distinct` counts each label at its last occurrence. `passes` handles diagonal pairs separately. |
| 48–56 | `length_check` computes the deduplicated cardinality. `checked` peels one outer list entry at a time via `List.all_cons` and checks every inner row by `decide +kernel`. No native computation axiom is required. |
| 59–72 | `transfer` uses list induction. If two label maps have the same equality relation, the image cardinal of the first equals the last-occurrence count for the second. The cons step uses image of insert and the two possible membership cases. |
| 74–89 | `embed` uses `WithLp.toLp` and casts. `embed_inj` reads all three coordinates. `embed_delta` uses `PiLp.ext` and `fin_cases`. |
| 91–109 | `real_test` proves membership in the span iff the three minors vanish. In the reverse direction choose a nonzero coordinate and divide by it. The final cross-multiplication is checked by `linear_combination`. |
| 111–121 | `labels` identifies equality of quotient images with equality of integer keys via `Submodule.Quotient.eq`, the real test, `Int.cast_inj` and algebra. |
| 123–130 | `S` is the embedded set. `card_S` uses `Set.ncard_image_iff` and injectivity. `finite_S` uses finiteness of the image. |
| 132–158 | `spanning` puts zero and the three axis points of lengths 2, 4, 2 in the affine span. Use subtraction into its direction submodule, take scalar multiples and add back zero. |
| 160–168 | `secant` specializes the checked rows to different points. Apply `transfer` to the quotient and minor labels and finish with `Nat.even_iff`. |
| 170–190 | `line_even` splits on injectivity of the quotient restricted to `S`. The injective branch has size 34. In the other branch, a collision gives a nonzero multiple of the real direction, and `Submodule.span_singleton_smul_eq` identifies the spans. |
| 192–204 | Package the witness, apply the lower-bound component of any `IsLeast` hypothesis to it and inspect both axiom lists. |

## Reproduction and integration

For a separate Round 2 checkout the included `lean-toolchain` and `lakefile.toml` pin the dependencies. From the package root use

```sh
lake update
lake exe cache get
lake build LineEven34
lake env leanchecker --fresh -v LineEven34
```

The local check instead used an existing matching dependency cache and direct `lean` followed by `leanchecker --fresh`. Kernel replay includes imported dependencies and is separate from the short Python verification. The two printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

To connect the proof in an upstream checkout, import both modules and use this bridge. The qualified original definitions are definitionally equal to the two mirrors. This integration snippet is supplied separately from the checked standalone module.

```lean
import FormalConjectures.Arxiv.«2612.11566».LineAllEvenSets
import LineEven34

namespace Arxiv.«2612.11566»

theorem line_all_even_witness_34 :
    ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven S ∧ affineSpan ℝ S = ⊤ ∧ S.ncard = 34 :=
  LineEven34.upper_bound

theorem smallest_non_planar_line_all_even_le_34 {m : ℕ}
    (h : IsLeast {n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven S ∧ affineSpan ℝ S = ⊤ ∧ S.ncard = n} m) :
    m ≤ 34 :=
  h.2 line_all_even_witness_34

end Arxiv.«2612.11566»
```

Keep the exact-value goal open. The grid classification and dimension-dependent results have separate written proofs and exact tests, outside this Lean module.
