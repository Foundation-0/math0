import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card

/- Standalone mirror of the two upstream definitions, with the same argument order.
   In FormalConjectures import the original file and open its namespace instead. -/
namespace LineEven34
noncomputable def lineCount {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℕ :=
  ((Submodule.span ℝ {u}).mkQ '' S).ncard

def IsLineAllEven {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ u, u ≠ 0 → Even (lineCount S u)

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev P := ℤ × ℤ × ℤ

def data : List P :=
  [(0,0,0), (2,0,0), (0,4,0), (0,0,2),
   (2,2,0), (4,0,0), (4,2,0), (6,0,0), (6,4,0),
   (0,4,2), (2,0,2), (2,2,2), (4,0,2), (4,2,2), (6,0,2), (6,4,2),
   (-1,0,1), (-1,1,1), (-1,3,1), (-1,4,1), (0,0,1), (0,4,1),
   (1,3,1), (1,4,1), (2,0,1), (4,0,1), (5,3,1), (5,4,1),
   (6,0,1), (6,4,1), (7,0,1), (7,1,1), (7,3,1), (7,4,1)]

def delta (a b : P) : P := (a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2)

def minors (d a : P) : P :=
  (d.1*a.2.1 - d.2.1*a.1, d.1*a.2.2 - d.2.2*a.1, d.2.1*a.2.2 - d.2.2*a.2.1)

/-- Count one last occurrence per label. -/
def distinct : List P → ℕ
  | [] => 0
  | x :: xs => if xs.contains x then distinct xs else distinct xs + 1

def passes (a b : P) : Bool :=
  (a == b) || (distinct (data.map (minors (delta a b))) % 2 == 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem length_check : data.toFinset.card = 34 := by decide +kernel

theorem checked : data.all (fun a => data.all (passes a)) = true := by
  conv => lhs; arg 1; unfold data
  repeat
    rw [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · decide +kernel
  rfl

/-- The equality relation on the labels, alone, determines the count. -/
theorem transfer {α : Type} (f : P → α) (g : P → P)
    (hf : ∀ a b, f a = f b ↔ g a = g b) (xs : List P) :
    (f '' (↑xs.toFinset : Set P)).ncard = distinct (xs.map g) := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [List.toFinset_cons, Finset.coe_insert, Set.image_insert_eq, List.map_cons, distinct]
    have h : (xs.map g).contains (g x) = true ↔ f x ∈ f '' (↑xs.toFinset : Set P) := by
      simp only [List.contains_iff_mem, List.mem_map, Set.mem_image, Finset.mem_coe,
        List.mem_toFinset, hf]
    split
    next hx => rw [Set.insert_eq_of_mem (h.mp hx), ih]
    next hx =>
      rw [Set.ncard_insert_of_notMem (mt h.mpr hx) (xs.toFinset.finite_toSet.image f), ih]

noncomputable def embed (p : P) : V :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

theorem embed_inj : Function.Injective embed := by
  intro a b e
  have h (i : Fin 3) := congrArg (fun p : V => p i) e
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [embed] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem embed_delta (a b : P) : embed (delta a b) = embed a - embed b := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [embed, delta]

theorem real_test (u v : V) (hu : u ≠ 0) :
    v ∈ Submodule.span ℝ {u} ↔
    u 0 * v 1 = u 1 * v 0 ∧ u 0 * v 2 = u 2 * v 0 ∧ u 1 * v 2 = u 2 * v 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨h01, h02, h12⟩
    have hall (i j : Fin 3) : u i * v j = u j * v i := by
      fin_cases i <;> fin_cases j <;> first | rfl | assumption | (symm; assumption)
    have ex : ∃ i, u i ≠ 0 := by
      by_contra! hn
      exact hu (PiLp.ext hn)
    obtain ⟨i, hi⟩ := ex
    refine ⟨v i / u i, PiLp.ext fun j => ?_⟩
    change (v i / u i) * u j = v j
    rw [div_mul_eq_mul_div, div_eq_iff hi]
    linear_combination -(hall i j)

theorem labels (d : P) (hd : embed d ≠ 0) (a b : P) :
    (Submodule.span ℝ {embed d}).mkQ (embed a) =
      (Submodule.span ℝ {embed d}).mkQ (embed b) ↔ minors d a = minors d b := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, real_test _ _ hd]
  simp only [minors, Prod.mk.injEq]
  have one (i j x y z w : ℤ) :
      (i : ℝ) * ((y : ℝ) - w) = (j : ℝ) * ((x : ℝ) - z) ↔ i*y-j*x = i*w-j*z := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    constructor <;> intro e <;> linear_combination e
  exact and_congr (one _ _ _ _ _ _) (and_congr (one _ _ _ _ _ _) (one _ _ _ _ _ _))

noncomputable def S : Set V := embed '' (↑data.toFinset : Set P)

theorem card_S : S.ncard = 34 := by
  unfold S
  rw [(Set.ncard_image_iff data.toFinset.finite_toSet).mpr embed_inj.injOn,
    Set.ncard_coe_finset, length_check]

theorem finite_S : S.Finite := data.toFinset.finite_toSet.image embed

theorem spanning : affineSpan ℝ S = ⊤ := by
  let H := affineSpan ℝ S
  have inc (p : P) (h : p ∈ data.toFinset) : embed p ∈ H :=
    subset_affineSpan ℝ S ⟨p, h, rfl⟩
  have hz : (0 : V) ∈ H := by
    have h := inc (0,0,0) (by decide +kernel)
    have e : embed (0,0,0) = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [embed]
    rwa [e] at h
  have dir (p : P) (h : p ∈ data.toFinset) : embed p ∈ H.direction := by
    simpa using AffineSubspace.vsub_mem_direction (inc p h) hz
  apply top_unique
  intro v _
  have hv := H.direction.add_mem
    (H.direction.add_mem
      (H.direction.smul_mem (v 0 / 2) (dir (2,0,0) (by decide +kernel)))
      (H.direction.smul_mem (v 1 / 4) (dir (0,4,0) (by decide +kernel))))
    (H.direction.smul_mem (v 2 / 2) (dir (0,0,2) (by decide +kernel)))
  have e : (v 0 / 2) • embed (2,0,0) + (v 1 / 4) • embed (0,4,0) +
      (v 2 / 2) • embed (0,0,2) = v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [embed]
  rw [e] at hv
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv hz

theorem secant (a b : P) (ha : a ∈ data) (hb : b ∈ data) (h : embed a ≠ embed b) :
    Even (lineCount S (embed (delta a b))) := by
  have hd : embed (delta a b) ≠ 0 := by rw [embed_delta]; exact sub_ne_zero.mpr h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb
  have hab : a ≠ b := fun he => h (congrArg embed he)
  simp only [passes, Bool.or_eq_true, beq_iff_eq, hab, false_or] at ht
  unfold lineCount S
  rw [Set.image_image, transfer _ _ (labels _ hd), Nat.even_iff]
  exact ht

theorem line_even : IsLineAllEven S := by
  refine ⟨finite_S, ⟨embed (0,0,0), (0,0,0), by change (0,0,0) ∈ data.toFinset; decide +kernel,
    rfl⟩, ?_⟩
  intro u hu
  let q := (Submodule.span ℝ {u}).mkQ
  by_cases h : Set.InjOn q S
  · change Even (q '' S).ncard
    rw [(Set.ncard_image_iff finite_S).mpr h, card_S, Nat.even_iff]
  · unfold Set.InjOn at h
    push Not at h
    obtain ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, he, hne⟩ := h
    have hd : embed a - embed b ∈ Submodule.span ℝ {u} :=
      (Submodule.Quotient.eq _).mp he
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hd
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      exact hne (sub_eq_zero.mp hc.symm)
    have res := secant a b (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne
    rw [embed_delta, ← hc, lineCount, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0)] at res
    exact res

theorem upper_bound :
    ∃ T : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven T ∧ affineSpan ℝ T = ⊤ ∧ T.ncard = 34 :=
  ⟨S, line_even, spanning, card_S⟩

theorem minimum_le_34 {m : ℕ}
    (h : IsLeast {n : ℕ | ∃ T : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven T ∧ affineSpan ℝ T = ⊤ ∧ T.ncard = n} m) : m ≤ 34 :=
  h.2 upper_bound

#print axioms upper_bound
#print axioms minimum_le_34
end LineEven34
