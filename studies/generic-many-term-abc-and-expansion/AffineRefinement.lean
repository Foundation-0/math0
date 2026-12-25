/-
Adapted from lsernau/abc-lean, revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Licensed under Apache-2.0. See LICENSE and NOTICE.
Changes: arbitrary nonzero affine coefficients indexed by the intercept,
new line labels, scaled point ordinates and a uniform bound on the resulting affine image.
-/
import New.Corollaries.SumProduct.Refinement

/-!
# Expansion for families of affine maps with distinct constant terms

Adapted from `New.Corollaries.SumProduct.Refinement`. A line now records
`(ρ(b) a + b, c)`. The point still records `(b, ac, class)`, so the entropy
calculation sees the ordinary product. To apply slope clustering the point
will be read as `(b, ρ(b) ac)`. In particular no relation among the coefficients
for different b is needed. The nonzero condition keeps the abscissa fibres thin.
-/
open Finset Real
open scoped BigOperators Pointwise
namespace SumProduct
variable {K : Type} [Field K] [DecidableEq K] {A B C : Finset K} {ρ : K → Kˣ} {k m : ℕ}

/-- Evaluate the affine maps with constant terms in B on A. -/
def affineImage (ρ : K → Kˣ) (A B : Finset K) : Finset K :=
  A.image₂ (fun a b ↦ (ρ b : K) * a + b) B

section Degree

variable {α β : Type} {P : Triple K → α} {t t' : Finset (Triple K)} {ω : Triple K}

variable (ρ ω) in
/-- The line of a triple: the pair `(ρ(b) a + b, c)`, which determines `z + x c = (ρ(b) a + b) c`. -/
def affineLine := ((ρ ω.b : K) * ω.a + ω.b, ω.c)

variable (ρ m P t ω) in
/-- The log degree of `ω` in `t` is `max m (log d)`, where `d` is the lesser of the numbers of
triples of `t` on the line of `ω` and at its point `P ω`. Because of the lower bound `m`, a set with
small degrees loses nothing by being split into single triples. -/
noncomputable def affineLogDegree : ℝ := max m (min (log #(t.fibre (affineLine ρ) ω)) (log #(t.fibre P ω)))

omit [DecidableEq K]

/-- If the logarithm of the number of triples falls by at most `a ≥ 0` on the line and by at most
`b ≥ 0` at the point, then `affineLogDegree` falls by at most `a + b`. -/
theorem affineLogDegree_le_add {P' : Triple K → α} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (line_le : log #(t.fibre (affineLine ρ) ω) ≤ log #(t'.fibre (affineLine ρ) ω) + a)
    (point_le : log #(t.fibre P ω) ≤ log #(t'.fibre P' ω) + b) :
    affineLogDegree ρ m P t ω ≤ affineLogDegree ρ m P' t' ω + (a + b) :=
  calc max (m : ℝ) (min (log #(t.fibre (affineLine ρ) ω)) (log #(t.fibre P ω)))
    _ ≤ max (m + (a + b)) (min (log #(t'.fibre (affineLine ρ) ω) + (a + b))
        (log #(t'.fibre P' ω) + (a + b))) := by gcongr <;> linarith
    _ = _ := by rw [min_add_add_right, max_add_add_right, affineLogDegree]

/-- In a set of at most `exp m` triples the log degree has its least value `m`. -/
theorem affineLogDegree_eq_of_log_card_le (le : log #t ≤ m) : affineLogDegree ρ m P t ω = m :=
  max_eq_left (by grw [min_le_left, log_card_le_log_card (fibre_subset ω), le])

/-- Let the triples of `t` be at least `M` times as many as the values of `line` and of the point
map `P` together. Then `affineLogDegree`, the logarithm of the lesser number of triples on the line and at
the point of a triple, has mean at least `log M`. -/
theorem log_le_expect_affineLogDegree (ht : t.Nonempty) {M : ℝ} (hM : 0 < M) (lines : Finset (K × K))
    (points : Finset α) (maps : ∀ ω ∈ t, (affineLine ρ) ω ∈ lines ∧ P ω ∈ points)
    (few : M * (#lines + #points) ≤ #t) : log M ≤ 𝔼 ω ∈ t, affineLogDegree ρ m P t ω := by
  -- Let `X` be the line or the point of a triple, whichever has fewer triples. It has few values,
  -- so its entropy is small, and its fibres are no larger than the degrees.
  let X (ω : Triple K) : (K × K) ⊕ α :=
    if log #(t.fibre (affineLine ρ) ω) ≤ log #(t.fibre P ω) then .inl ((affineLine ρ) ω) else .inr (P ω)
  have mem (ω) (hω : ω ∈ t) : X ω ∈ lines.disjSum points := by
    grind [inl_mem_disjSum, inr_mem_disjSum]
  have le_degree (ω) (hω : ω ∈ t) : log #t - t.surprisal X (X ω) ≤ affineLogDegree ρ m P t ω := by
    grw [surprisal_eq_log_sub hω, sub_sub_cancel, affineLogDegree, ← le_max_right, min_def]
    split_ifs <;> exact log_card_le_log_card (by grind [mem_fibre])
  have pos : 0 < #lines := card_pos.2 ⟨_, (maps _ ht.choose_spec).1⟩
  calc log M ≤ log #t - t.entropy X := by
        grw [entropy_le_log_card ht mem, ← few, log_mul hM.ne' (by positivity)]
        simp
    _ ≤ _ := by simpa only [expect_sub_distrib, expect_const ht] using! expect_le_expect le_degree

/-! ### Sets of triples that no cut improves -/

variable (ρ k m P t) in
/-- No cut improves `t`: for every partition of `t`, the entropy of the part is at most `k` times
the mean loss of log degree when the triples are counted in the part only. The pieces of a
refinement of largest potential have this property, which serves as a form of expansion. For example
it fails if `t` falls into two halves with no common point or line: the cut has the entropy `log 2`
and keeps all degrees. -/
structure NoAffineCut : Prop where
  nonempty : t.Nonempty
  one_le : (1 : ℝ) ≤ k
  /-- The partition into the fibres of `Y` costs at least a share `1 / k` of its entropy. -/
  entropy_le {β : Type} (Y : Triple K → β) :
    t.entropy Y ≤ k * 𝔼 ω ∈ t, (affineLogDegree ρ m P t ω - affineLogDegree ρ m P (t.fibre Y ω) ω)

namespace NoAffineCut

variable (h : NoAffineCut ρ k m P t) {E : Triple K → Prop}
include h

/-- An event is unlikely if it can be split into small parts without lowering degrees. Let `t` be a
set of triples with `NoAffineCut ρ k m P t`, and `r ≥ 1`. Let `X` take each value with
probability at most `(e r) ^ (-2 k)`, and let `affineLogDegree` (the logarithm of the lesser number of
triples at the point and on the line) be no less in the part of `E` where `X` has a given value than
in all of `E`. Then `E` has probability at most `1 / r`. The parts are the connected components in
`hasLargeComponents` and the single triples in `mul_prob_le_one_of_degree_le`. -/
theorem mul_prob_le_one_of_small_parts (X : Triple K → β) {r : ℝ} (hr : 1 ≤ r)
    (keeps : ∀ ω ∈ t, E ω →
      affineLogDegree ρ m P (t.fibre E ω) ω ≤ affineLogDegree ρ m P ((t.fibre E ω).fibre X ω) ω)
    (small : ∀ ω ∈ t, E ω → k * (2 * (log r + 1)) ≤ t.surprisal X (X ω)) :
    r * t.prob E ≤ 1 := by
  -- Cut off these parts. The cut has a large surprisal on `E`. The degrees lose only the surprisals
  -- of `E` given line and point, and Gibbs' inequality with the odds `1 / r` for `E` bounds their
  -- means.
  classical
  have k_pos := one_pos.trans_le h.one_le
  set p := t.prob E
  let Y (ω : Triple K) := if E ω then some (X ω) else none
  have part (ω) (hE : E ω) : t.fibre Y ω = (t.fibre E ω).fibre X ω := by grind [mem_fibre]
  -- Learning whether `E` holds has its price on the line and at the point. The rest of the cut is
  -- free.
  have price {β : Type} (W : Triple K → β) {ω} (hω : ω ∈ t) :
      log #(t.fibre W ω) ≤ log #((t.fibre E ω).fibre W ω) + t.condSurprisal E W ω :=
    log_card_fibre_le hω E (by grind [mem_fibre])
  have free (ω) (hω : ω ∈ t) : affineLogDegree ρ m P (t.fibre E ω) ω ≤ affineLogDegree ρ m P (t.fibre Y ω) ω := by
    by_cases hE : E ω
    · exact part ω hE ▸ keeps ω hω hE
    · rw [show t.fibre Y ω = t.fibre E ω by grind [mem_fibre]]
  have loss_le (ω) (hω : ω ∈ t) : affineLogDegree ρ m P t ω - affineLogDegree ρ m P (t.fibre Y ω) ω ≤
      t.condSurprisal E (affineLine ρ) ω + t.condSurprisal E P ω := by
    grw [← free ω hω, sub_le_iff_le_add']
    exact affineLogDegree_le_add (surprisal_nonneg _) (surprisal_nonneg _) (price (affineLine ρ) hω) (price P hω)
  -- Whatever `W` is, never give up and guess that `E` fails. The guess is right outside `E`.
  have gibbs {β : Type} (W : Triple K → β) : t.condEntropy E W ≤ r⁻¹ + log r * p := by
    simpa [prob_eq_zero_iff.2] using
      condEntropy_le_prob_add_of_guess (Y := W) h.nonempty (T := ⊥) (g := ⊥) (D := E) (by simp) hr
  have gain_le := calc k * (2 * (log r + 1) * p)
      _ ≤ t.entropy Y := by
        rw [← mul_assoc]
        refine mul_prob_le_expect (fun _ _ ↦ surprisal_nonneg _) fun ω hω hE ↦ ?_
        -- On `E` the value of `Y` determines that of `X`.
        exact (small ω hω hE).trans (surprisal_le_surprisal hω (by grind))
      _ ≤ k * (t.condEntropy E (affineLine ρ) + t.condEntropy E P) := by
        grw [h.entropy_le Y, expect_le_expect loss_le, expect_add_distrib]
        rfl
      _ ≤ k * (2 * (r⁻¹ + log r * p)) := by grw [gibbs, gibbs, two_mul]
  have le_loss : 2 * (log r + 1) * p ≤ 2 * (r⁻¹ + log r * p) :=
    le_of_mul_le_mul_left gain_le k_pos
  have p_le : p ≤ r⁻¹ := by linarith
  grw [p_le, mul_inv_le_one]

/-- **Expansion.** Let no cut improve `t`. For `r ≥ 3`, every event of probability above `1 / r` has
a member joined to a share above `r ^ (-4 k)` of `t` by chains of steps inside the event, each to a
triple with the same point or the same line. -/
theorem hasLargeComponents : HasLargeComponents (4 * k) t P (affineLine ρ) where
  nonempty := h.nonempty
  exists_reach {r E} le_r likely := by
    -- Otherwise cut `E` by the small sets `X ω` that are reached. Neighbours reach the same set.
    set X := Reaches t P (affineLine ρ) E
    by_contra! small : ∀ ω ∈ t, E ω → r ^ (4 * k) * t.prob (X ω) ≤ 1
    have one_le : 1 ≤ log r := (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans le_r)
    have keeps (ω) (hω : ω ∈ t) (hE : E ω) :
        affineLogDegree ρ m P (t.fibre E ω) ω ≤ affineLogDegree ρ m P ((t.fibre E ω).fibre X ω) ω := by
      have closed (ω') (hω' : ω' ∈ t) (hE' : E ω') (step : P ω' = P ω ∨ (affineLine ρ) ω' = (affineLine ρ) ω) :
          X ω' = X ω := by
        ext
        exact ⟨.head ⟨hω', hE', step.imp .symm .symm⟩, .head ⟨hω, hE, step⟩⟩
      -- So the triples of `E` on the line or at the point of `ω` stay in the part of `ω`.
      set part := (t.fibre E ω).fibre X ω
      have on_line : (t.fibre E ω).fibre (affineLine ρ) ω ⊆ part.fibre (affineLine ρ) ω := by grind [mem_fibre]
      have at_point : (t.fibre E ω).fibre P ω ⊆ part.fibre P ω := by grind [mem_fibre]
      grw [affineLogDegree, affineLogDegree, log_card_le_log_card on_line, log_card_le_log_card at_point]
    have smaller (ω) (hω : ω ∈ t) (hE : E ω) : k * (2 * (log r + 1)) ≤ t.surprisal X (X ω) := by
      have pos : 0 < t.prob (X · = X ω) := prob_pos hω rfl
      have share_le : t.prob (X · = X ω) ≤ t.prob (X ω) := prob_mono fun _ _ eq ↦ eq ▸ .refl
      have log_le : (4 * k : ℕ) * log r + log (t.prob (X · = X ω)) ≤ 0 := by
        rw [← log_pow, ← log_mul (by positivity) pos.ne']
        exact log_nonpos (by positivity) (by grw [share_le, small ω hω hE])
      -- Use `log r + 1 ≤ 2 log r`.
      grw [surprisal, one_le]
      grind
    exact likely.not_ge (h.mul_prob_le_one_of_small_parts X (by linarith) keeps smaller)

variable (two : 1 < #t)
include two

/-- A set `t` of at least two triples that no partition improves (`NoAffineCut ρ k m P t`) has
more than `exp m` triples. -/
theorem lt_log_card : m < log #t := by
  -- Otherwise all log degrees are `m`, and cutting into single triples would keep them.
  by_contra! le
  have loss_le (ω) (hω : ω ∈ t) : affineLogDegree ρ m P t ω - affineLogDegree ρ m P (t.fibre id ω) ω ≤ 0 := by
    grw [affineLogDegree_eq_of_log_card_le le, affineLogDegree, ← le_max_left, sub_self]
  have nonpos := calc log #t
      _ ≤ t.entropy id := le_expect h.nonempty fun ω hω ↦ (surprisal_id hω).ge
      _ ≤ 0 := by grw [h.entropy_le id, expect_le h.nonempty loss_le, mul_zero]
  linarith [log_pos (Nat.one_lt_cast.2 two)]

variable {r : ℝ} (hr : k * (2 * r) ≤ m)
include hr

/-- An event with few triples at each point or on each line is unlikely. Let `t` be a set of at
least two triples that no partition improves (`NoAffineCut ρ k m P t`), and let `2 k r ≤ m`. If
every triple in `E` shares its point or its line with at most `exp m` triples in `E`, then `E` has
probability at most `1 / r`. -/
theorem mul_prob_le_one_of_degree_le (thin : ∀ ω ∈ t, E ω →
    log #((t.fibre E ω).fibre (affineLine ρ) ω) ≤ m ∨ log #((t.fibre E ω).fibre P ω) ≤ m) :
    r * t.prob E ≤ 1 := by
  obtain le | one_lt := le_or_gt r 1
  · exact (mul_le_of_le_one_left prob_nonneg le).trans prob_le_one
  -- In the event all log degrees are `m`, so cutting it into single triples keeps them.
  have least (ω) (hω : ω ∈ t) (hE : E ω) : affineLogDegree ρ m P (t.fibre E ω) ω ≤ m := by
    simpa [affineLogDegree] using thin ω hω hE
  -- Single triples are small parts, as `log r + 1 ≤ r` and `2 k r ≤ m < log #t`.
  have small (ω) (hω : ω ∈ t) : k * (2 * (log r + 1)) ≤ t.surprisal id (id ω) := by
    grw [surprisal_id hω, log_le_sub_one_of_pos (by positivity), sub_add_cancel, hr,
      h.lt_log_card two]
  exact h.mul_prob_le_one_of_small_parts id one_lt.le
    (fun ω hω hE ↦ le_max_of_le_left (least ω hω hE)) fun ω hω _ ↦ small ω hω

/-- Let no cut improve `t`, let `t` have at least two triples, and let `2 k r ≤ m`. The abscissa
takes each value with probability at most `1 / r`, since line and abscissa determine the triple. -/
theorem mul_prob_eq_le_one (b : K) : r * t.prob (·.b = b) ≤ 1 := by
  refine h.mul_prob_le_one_of_degree_le two hr fun ω hω eq ↦ .inl ?_
  have single : (t.fibre (·.b = b) ω).fibre (affineLine ρ) ω = {ω} := by
    have nz : (ρ b : K) ≠ 0 := (ρ b).ne_zero
    grind [mem_fibre, affineLine]
  simp [single]

end NoAffineCut

end Degree

namespace Refinement

variable (σ : Refinement A B C) (ω : Triple K)

variable (ρ k m) in
/-- The term of the potential at `ω = (a, b, c)` is `k max m (log d)` less the logarithms of the
sizes of the piece and of the class fibre. Here `d` is the lesser of the numbers of triples in the
piece with the same `point` and with the same `(ρ(b) a + b, c)` (`affineLogDegree`). -/
noncomputable def affineTerm : ℝ :=
  k * affineLogDegree ρ m σ.point (σ.piece ω) ω - log #(σ.piece ω) - log #(σ.classFibre ω)

variable (ρ k m) in
/-- Mean score for affine line labels, with the original point and class partitions. -/
noncomputable def affinePotential : ℝ := 𝔼 ω ∈ σ.triples, σ.affineTerm ρ k m ω

variable {σ ω} {α : Type}

/-- The gain and the price of splitting a class or dropping slopes, for the two results on hidden
entropy below: how `affineTerm` changes if one splits the parts of `A`, or keeps fewer values of
`c`, according to a variable `X`. Let `τ` have the same partition of the triples as `σ` and no more
values of `c`. Let the triples of `τ` with `a` in the part of `ω.a` (`classFibre`) be those of `σ`
that agree with `ω` in `X`. Then the term at `ω` gains the surprisal of `X` given the part of `a`.
It loses at most `k` times the surprisal of `X` given `(b, a c)` and the parts of both partitions
(`pieceAndPoint`). -/
theorem affineTerm_add_le {τ : Refinement A B C} (X : Triple K → α)
    (hω : ω ∈ τ.triples) (pieces_eq : τ.pieces = σ.pieces) (subset : τ.slopes ⊆ σ.slopes)
    (cut : τ.classFibre ω = (σ.classFibre ω).fibre X ω) :
    σ.affineTerm ρ k m ω + ((σ.classFibre ω).surprisal X (X ω) -
      k * σ.triples.condSurprisal X σ.pieceAndPoint ω) ≤ τ.affineTerm ρ k m ω := by
  have mem : ω ∈ σ.triples := by grind
  -- The line determines the slope, so the degree on the line does not fall.
  have line_le : log #((σ.piece ω).fibre (affineLine ρ) ω) ≤ log #((τ.piece ω).fibre (affineLine ρ) ω) + 0 := by
    simpa using log_card_le_log_card (by grind [mem_fibre, affineLine])
  -- A kept triple has the piece of `ω` exactly if it lies in that piece. Those at the point of `ω`
  -- stay there if they agree with `ω` in `X`.
  have same (χ) (hχ : χ ∈ σ.triples) : σ.piece χ = σ.piece ω ↔ χ ∈ σ.piece ω :=
    ⟨fun eq ↦ by simpa [← eq] using hχ, fun hχ ↦ fibre_congr (mem_fibre.1 hχ).2⟩
  have point_le := calc log #((σ.piece ω).fibre σ.point ω)
      _ = log #(σ.triples.fibre σ.pieceAndPoint ω) := by
        congr 3
        grind [mem_fibre, pieceAndPoint]
      _ ≤ log #((τ.piece ω).fibre τ.point ω) + σ.triples.condSurprisal X σ.pieceAndPoint ω :=
        log_card_fibre_le mem X fun χ hχ ↦ by
          grind [mem_fibre, pieceAndPoint, point, Finset.ext_iff.1 cut χ]
  have degree_le : affineLogDegree ρ m σ.point (σ.piece ω) ω ≤
      affineLogDegree ρ m τ.point (τ.piece ω) ω + (0 + σ.triples.condSurprisal X σ.pieceAndPoint ω) :=
    affineLogDegree_le_add le_rfl (surprisal_nonneg _) line_le point_le
  have piece_le : log #(τ.piece ω) ≤ log #(σ.piece ω) := log_card_le_log_card (by grind [mem_fibre])
  -- The class fibre shrinks by exactly the surprisal of `X` in it.
  rw [affineTerm, affineTerm, cut, surprisal_eq_log_sub (by simpa using mem)]
  linear_combination (k : ℝ) * degree_le + piece_le

section Maximum

variable (h : IsMaxOn (affinePotential ρ k m) Set.univ σ)
include h

/-- If `σ` maximises `affinePotential`, `(b, a c)` hides every event about `a` within its class. Take a
random triple `(a, b, c)` with `a` in the same part of `σ.classes` as `ω.a`, and let
`W = pieceAndPoint` consist of `(b, a c)` and the parts in `σ.classes` and `σ.pieces`. Then
`H(E) ≤ k H(E | W)` for every event `E` about `a`. -/
theorem affineHidesEntropy_classFibre (u : K → Prop) :
    HidesEntropy (σ.classFibre ω) σ.pieceAndPoint (u ·.a) k := by
  -- Cut the class of `ω` by the event `u`. The terms outside this class do not change.
  set t := σ.classFibre ω
  set X := fun χ : Triple K ↦ u χ.a
  obtain ⟨classes, classes_eq : ∀ a ∈ A, ∀ a' ∈ A, classes.part a = classes.part a' ↔
      σ.classes.part a = σ.classes.part a' ∧
        (σ.classes.part a = σ.classes.part ω.a → u a = u a')⟩ := σ.classes.exists_split ω.a u
  let τ : Refinement A B C := { σ with classes }
  have outside (χ) (hχ : χ ∈ σ.triples) (_ : χ ∉ t) :
      σ.affineTerm ρ k m χ ≤ τ.affineTerm ρ k m χ := by
    obtain ⟨class_eq, point_eq⟩ : τ.classFibre χ = σ.classFibre χ ∧
        (σ.piece χ).fibre τ.point χ = (σ.piece χ).fibre σ.point χ := by grind [mem_fibre, point]
    rw [affineTerm, affineTerm, affineLogDegree, affineLogDegree, class_eq, point_eq]
  have inside (χ) (hχ : χ ∈ t) : σ.affineTerm ρ k m χ +
      (t.surprisal X (X χ) - k * t.condSurprisal X σ.pieceAndPoint χ) ≤ τ.affineTerm ρ k m χ := by
    obtain ⟨class_eq, fibre_eq⟩ :
        σ.classFibre χ = t ∧ σ.triples.fibre σ.pieceAndPoint χ = t.fibre σ.pieceAndPoint χ := by
      grind [mem_fibre, pieceAndPoint, point]
    have cut : τ.classFibre χ = (σ.classFibre χ).fibre X χ := by grind [mem_fibre]
    simpa only [condSurprisal, class_eq, fibre_eq] using
      affineTerm_add_le (ρ := ρ) (σ := σ) (τ := τ) X (fibre_subset ω hχ) rfl subset_rfl cut
  -- The potential does not rise, so the mean gain over the class is at most `0`.
  have gain_le := calc t.entropy X - k * t.condEntropy X σ.pieceAndPoint
      _ = 𝔼 χ ∈ t, (t.surprisal X (X χ) - k * t.condSurprisal X σ.pieceAndPoint χ) := by
        rw [expect_sub_distrib, ← mul_expect, Finset.entropy, condEntropy]
      _ ≤ 0 := expect_nonpos_of_subset (fibre_subset ω) inside outside (h (Set.mem_univ τ))
  linarith

/-- If `σ` maximises `affinePotential`, `(b, a c)` hides every event about `c`. Take a random kept
triple `(a, b, c)`, and let `W = pieceAndPoint` consist of `(b, a c)` and the parts in `σ.classes`
and `σ.pieces`. Then `H(E) ≤ k H(E | W)` for the entropy `H` of the indicator of any event `E` about
`c`. -/
theorem affineHidesEntropy_slope (u : K → Prop) :
    HidesEntropy σ.triples σ.pieceAndPoint (u ·.c) k := by
  -- Keep only the slopes in the event `u`, or only the others, and average the two potentials.
  set X := fun ω : Triple K ↦ u ω.c
  -- The law of `X` on `A' × B × slopes` does not depend on `A'`; a class fibre has this form.
  have law {A' : Finset K} (hA' : A'.Nonempty) (v : Prop) : (A' ×ˢ B ×ˢ σ.slopes).surprisal X v =
      (B ×ˢ σ.slopes).surprisal (u ·.2) v :=
    congrArg (-log ·) (prob_product_snd hA' fun y : K × K ↦ u y.2 = v)
  have independent (ω) (hω : ω ∈ σ.triples) :
      (σ.classFibre ω).surprisal X (X ω) = σ.triples.surprisal X (X ω) := by
    rw [σ.classFibre_eq_product hω, law ⟨_, σ.classes.mem_part (mem_product.1 hω).1⟩,
      law σ.nonempty.fst]
  let gain (ω) := σ.triples.surprisal X (X ω) - k * σ.triples.condSurprisal X σ.pieceAndPoint ω
  have fibre_le (ω₀) (hω₀ : ω₀ ∈ σ.triples) :
      𝔼 ω ∈ σ.triples.fibre X ω₀, (σ.affineTerm ρ k m ω + gain ω) ≤ σ.affinePotential ρ k m := by
    -- The fibre is the set of triples of `τ`, which keeps the slopes that agree with `ω₀.c` in `u`.
    let τ : Refinement A B C := { σ with
      slopes := σ.slopes.fibre u ω₀.c
      subset := (fibre_subset _).trans σ.subset
      nonempty := ⟨ω₀, by simpa using hω₀⟩ }
    have term_le (ω) (hω : ω ∈ τ.triples) :
        σ.affineTerm ρ k m ω + gain ω ≤ τ.affineTerm ρ k m ω := by
      have cut : τ.classFibre ω = (σ.classFibre ω).fibre X ω := by grind [mem_fibre]
      simpa only [independent ω (by grind [mem_fibre])] using
        affineTerm_add_le (ρ := ρ) (σ := σ) X hω rfl (fibre_subset _) cut
    rw [show σ.triples.fibre X ω₀ = τ.triples by grind [mem_fibre]]
    exact (expect_le_expect term_le).trans (h (Set.mem_univ τ))
  have le := calc σ.affinePotential ρ k m +
        (σ.triples.entropy X - k * σ.triples.condEntropy X σ.pieceAndPoint)
      _ = 𝔼 ω ∈ σ.triples, (σ.affineTerm ρ k m ω + gain ω) := by
        rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, affinePotential, Finset.entropy,
          condEntropy]
      _ = 𝔼 ω₀ ∈ σ.triples, 𝔼 ω ∈ σ.triples.fibre X ω₀, (σ.affineTerm ρ k m ω + gain ω) :=
        (expect_expect_fibre ..).symm
      _ ≤ σ.affinePotential ρ k m := expect_le σ.nonempty fibre_le
  linarith

/-- At the largest `affinePotential`, no cut improves a piece (the kept triples in one part of
`σ.pieces`): the entropy of any partition of the piece is at most `k` times the mean fall of
`affineLogDegree` when the triples are counted in the new parts only. -/
theorem noAffineCut (hk : (1 : ℝ) ≤ k) (hω : ω ∈ σ.triples) :
    NoAffineCut ρ k m σ.point (σ.piece ω) where
  nonempty := fibre_nonempty hω
  one_le := hk
  entropy_le Y := by
    -- Cutting one piece does not change the terms outside it.
    obtain ⟨pieces, pieces_eq⟩ := σ.pieces.exists_split ω Y
    let τ : Refinement A B C := { σ with pieces }
    have outside (χ) (_ : χ ∈ σ.triples) (_ : χ ∉ σ.piece ω) :
        σ.affineTerm ρ k m χ ≤ τ.affineTerm ρ k m χ := by
      rw [affineTerm, affineTerm, show τ.piece χ = σ.piece χ by grind [mem_fibre, σ.subset]]
      rfl
    -- Inside, the piece shrinks by exactly the surprisal of `Y`; points and classes stay.
    have inside (χ) (hχ : χ ∈ σ.piece ω) : σ.affineTerm ρ k m χ +
        ((σ.piece ω).surprisal Y (Y χ) - k * (affineLogDegree ρ m σ.point (σ.piece ω) χ -
          affineLogDegree ρ m τ.point ((σ.piece ω).fibre Y χ) χ)) ≤ τ.affineTerm ρ k m χ := by
      obtain ⟨part, whole⟩ : τ.piece χ = (σ.piece ω).fibre Y χ ∧ σ.piece χ = σ.piece ω := by
        grind [mem_fibre, σ.subset]
      rw [affineTerm, affineTerm, part, whole, surprisal_eq_log_sub hχ]
      linarith
    -- The potential does not rise, so the mean gain over the piece is at most `0`.
    simpa only [expect_sub_distrib, ← mul_expect, sub_nonpos] using!
      expect_nonpos_of_subset (fibre_subset ω) inside outside (h (Set.mem_univ τ))

end Maximum

variable (ρ k m) in
/-- **Few affine values and products give a large potential.** Let `|affineImage ρ A B| ≤ |A| |B| / M` and
`|A C| ≤ |A| |C| / M`. Then some refinement has an `affinePotential` of at least
`k (log M - 1) - 2 log |A × B × C|`. The proof takes all of `C`, one class and one piece. -/
theorem exists_le_affinePotential {M : ℝ} (nonempty : (A ×ˢ B ×ˢ C).Nonempty) (hM : 0 < M)
    (hsum : M * #(affineImage ρ A B) ≤ #A * #B) (hmul : M * #(A * C) ≤ #A * #C) :
    ∃ τ : Refinement A B C,
      k * (log M - 1) - 2 * log #(A ×ˢ B ×ˢ C) ≤ τ.affinePotential ρ k m := by
  -- For the partitions `⊤` with one part, piece and class fibre are the set `t` of all triples.
  let τ : Refinement A B C := ⟨C, subset_rfl, nonempty, ⊤, ⊤⟩
  have whole {α : Type} [DecidableEq α] {s : Finset α} (a) (ha : a ∈ s) :
      (⊤ : Finpartition s).part a = s :=
    mem_singleton.1 (Finpartition.parts_top_subset s (by simpa))
  set t := A ×ˢ B ×ˢ C
  have value (ω) (hω : ω ∈ t) :
      τ.affineTerm ρ k m ω = k * affineLogDegree ρ m τ.point t ω - 2 * log #t := by
    obtain ⟨piece_eq, class_eq⟩ : τ.piece ω = t ∧ τ.classFibre ω = t := by grind [mem_fibre]
    rw [affineTerm, piece_eq, class_eq, two_mul, sub_sub]
  -- The lines lie in `(affineImage ρ A B) × C` and the points in `B × A C`, with the one class.
  have le_degree : log (M / 2) ≤ 𝔼 ω ∈ t, affineLogDegree ρ m τ.point t ω := by
    let lines := (affineImage ρ A B) ×ˢ C
    let points := B ×ˢ (A * C) ×ˢ {A}
    have maps (ω : Triple K) (hω : ω ∈ t) : (affineLine ρ) ω ∈ lines ∧ τ.point ω ∈ points := by
      have mem : (ρ ω.b : K) * ω.a + ω.b ∈ affineImage ρ A B :=
        mem_image₂.mpr ⟨ω.a, (mem_product.mp hω).1, ω.b, (mem_product.mp (mem_product.mp hω).2).1, rfl⟩
      grind [affineLine, point, mul_mem_mul]
    have few : M / 2 * (#lines + #points) ≤ #t := by
      -- Each of `M |lines|` and `M |points|` is at most `|A| |B| |C|`.
      push_cast [t, lines, points, card_product, card_singleton]
      linear_combination (#C / 2 : ℝ) * hsum + (#B / 2 : ℝ) * hmul
    exact log_le_expect_affineLogDegree nonempty (half_pos hM) lines points maps few
  use τ
  calc k * (log M - 1) - 2 * log #t
    _ ≤ k * 𝔼 ω ∈ t, affineLogDegree ρ m τ.point t ω - 2 * log #t := by
        grw [← le_degree, log_div hM.ne' two_ne_zero, log_two_le_one]
    _ = τ.affinePotential ρ k m := by
        rw [affinePotential, expect_congr rfl value, expect_sub_distrib, ← mul_expect,
          expect_const nonempty]

/-- **A largest potential with a piece of two triples.** Let some `affinePotential` exceed `k m`, an upper
bound for the cuts into single triples. Then there is a refinement of largest potential in
which the piece of some kept triple has at least two members. -/
theorem exists_isMaxOn_affinePotential (τ : Refinement A B C) (large : k * m < τ.affinePotential ρ k m) :
    ∃ σ : Refinement A B C, IsMaxOn (affinePotential ρ k m) Set.univ σ ∧
      ∃ ω ∈ σ.triples, 1 < #(σ.piece ω) := by
  have := Nonempty.intro τ
  obtain ⟨σ, greatest⟩ := Finite.exists_max fun σ : Refinement A B C ↦ σ.affinePotential ρ k m
  refine ⟨σ, isMaxOn_univ_iff.2 greatest, ?_⟩
  -- If all pieces are single triples, the terms are at most `k m`.
  by_contra! single
  have small : σ.affinePotential ρ k m ≤ k * m := expect_le σ.nonempty fun ω hω ↦ by
    have log_le : log #(σ.piece ω) ≤ m := by
      grw [log_natCast_le_log_natCast (single ω hω)]
      simp
    rw [affineTerm, affineLogDegree_eq_of_log_card_le log_le]
    linarith [log_natCast_nonneg #(σ.piece ω), log_natCast_nonneg #(σ.classFibre ω)]
  linarith [greatest τ]

end Refinement

end SumProduct

#print axioms SumProduct.affineLogDegree_le_add
#print axioms SumProduct.affineLogDegree_eq_of_log_card_le
#print axioms SumProduct.log_le_expect_affineLogDegree
#print axioms SumProduct.NoAffineCut.mul_prob_le_one_of_small_parts
#print axioms SumProduct.NoAffineCut.hasLargeComponents
#print axioms SumProduct.NoAffineCut.lt_log_card
#print axioms SumProduct.NoAffineCut.mul_prob_le_one_of_degree_le
#print axioms SumProduct.NoAffineCut.mul_prob_eq_le_one
#print axioms SumProduct.Refinement.affineTerm_add_le
#print axioms SumProduct.Refinement.affineHidesEntropy_classFibre
#print axioms SumProduct.Refinement.affineHidesEntropy_slope
#print axioms SumProduct.Refinement.noAffineCut
#print axioms SumProduct.Refinement.exists_le_affinePotential
#print axioms SumProduct.Refinement.exists_isMaxOn_affinePotential
