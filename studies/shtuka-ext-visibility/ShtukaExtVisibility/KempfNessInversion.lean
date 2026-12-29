import ShtukaExtVisibility.ParabolicOneBit
import ShtukaExtVisibility.BruhatTitsApex

/-! Attainment along the diagonal conjugation path and at a discrete endpoint. -/
namespace ShtukaExtVisibility.KempfNess

open Apartment Global

def base (a d : Rat) := a^2 + d^2
def normSq (a d c t : Rat) := base a d + t^2 * c^2
def frobenius (x : Upper.Q) := x.a^2 + x.d^2 + x.c^2

theorem orbit_norm (a d c : Rat) {t : Rat} (ht : 0 < t) :
    frobenius (Upper.conjugate t ⟨a,c,d⟩) = normSq a d c t := by
  rw [Upper.conjugation (Rat.ne_of_gt ht)]
  simp only [frobenius, normSq, base]
  grind

theorem split_flat (a d t : Rat) : normSq a d 0 t = base a d := by
  unfold normSq
  grind

theorem square_abs (x : Rat) : x.abs ^ 2 = x^2 := by
  unfold Rat.abs
  split <;> grind

theorem positive_square {x : Rat} (hx : x ≠ 0) : 0 < x^2 := by
  rw [← square_abs]
  exact Rat.pow_pos (Rat.abs_pos_iff.mpr hx)

theorem nonsplit_strict (a d : Rat) {c t : Rat} (hc : c ≠ 0) (ht : 0 < t) :
    base a d < normSq a d c t := by
  have := Rat.mul_pos (Rat.pow_pos (n := 2) ht) (positive_square hc)
  unfold normSq
  grind

theorem lower_bound (a d c : Rat) {t : Rat} (ht : 0 < t) :
    base a d ≤ normSq a d c t := by
  by_cases hc : c = 0
  · rw [hc,split_flat]
    exact Rat.le_refl
  · exact Rat.le_of_lt (nonsplit_strict a d hc ht)

def escape (c ε : Rat) := ε / (c.abs + 1)

theorem denominator_pos (c : Rat) : 0 < c.abs + 1 := by
  have := Rat.abs_nonneg (x := c)
  grind

theorem escape_pos (c : Rat) {ε : Rat} (he : 0 < ε) : 0 < escape c ε :=
  Rat.mul_pos he (Rat.inv_pos.mpr (denominator_pos c))

/-- This estimate holds for every positive tolerance, even above one. -/
theorem escape_bound {c ε t : Rat} (ht : 0 < t) (hs : t ≤ escape c ε) :
    t * c.abs < ε := by
  have he := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt (denominator_pos c))
  rw [escape, Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos c)), Rat.mul_add,
    Rat.mul_one] at he
  grind

theorem escape_squared (a d : Rat) {c ε t : Rat} (ht : 0 < t) (hs : t ≤ escape c ε) :
    normSq a d c t < base a d + ε^2 := by
  have h := escape_bound ht hs
  have hw := Rat.mul_nonneg (Rat.le_of_lt ht) (Rat.abs_nonneg (x := c))
  have he : 0 < ε := by grind
  have hl := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) hw
  have hr := Rat.mul_lt_mul_of_pos_left h he
  have hh : t^2*c^2 = t*c.abs*(t*c.abs) := by rw [← square_abs c]; grind
  rw [normSq, hh, Rat.add_lt_add_left]
  grind

theorem escape_small (a d : Rat) {c ε t : Rat} (ht : 0 < t) (hs : t ≤ escape c ε)
    (he : ε ≤ 1) : normSq a d c t < base a d + ε := by
  have h := escape_squared a d ht hs
  have hp : 0 < ε := by
    have := escape_bound ht hs
    have := Rat.mul_nonneg (Rat.le_of_lt ht) (Rat.abs_nonneg (x := c))
    grind
  have := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hp)
  grind

/-- A right-hand limit over the rationals, with an explicit positive modulus. -/
theorem escape_limit (a d c : Rat) {ε : Rat} (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ →
      base a d ≤ normSq a d c t ∧ normSq a d c t < base a d + ε := by
  by_cases h : ε ≤ 1
  · exact ⟨escape c ε, escape_pos c he, fun _ ht hs =>
      ⟨lower_bound _ _ _ ht,escape_small _ _ ht hs h⟩⟩
  · refine ⟨escape c 1,escape_pos c (by grind),?_⟩
    intro t ht hs
    have := escape_small a d ht hs Rat.le_refl
    exact ⟨lower_bound _ _ _ ht, by grind⟩

def IsInfimum (f : Rat → Rat) (b : Rat) : Prop :=
  (∀ t, 0 < t → b ≤ f t) ∧ (∀ z, (∀ t, 0 < t → z ≤ f t) → z ≤ b)

theorem infimum (a d c : Rat) : IsInfimum (normSq a d c) (base a d) := by
  refine ⟨fun _ ht => lower_bound _ _ _ ht, ?_⟩
  intro z hz
  apply Classical.byContradiction
  intro h
  have hp := (Rat.lt_iff_sub_pos ..).mp (Rat.not_le.mp h)
  obtain ⟨δ,hd,hδ⟩ := escape_limit a d c hp
  have := (hδ δ hd Rat.le_refl).2
  have := hz δ hd
  grind

def Attained (a d c : Rat) := ∃ t, 0 < t ∧ normSq a d c t = base a d

theorem attained_iff (a d c : Rat) : Attained a d c ↔ c = 0 := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact Classical.byContradiction fun hc => Rat.ne_of_gt (nonsplit_strict a d hc ht) he
  · rintro rfl
    exact ⟨1, by grind, split_flat ..⟩

def localOrder (p : Prime) (c : Rat) := if c = 0 then none else some (valuation c p)

def UniqueEndpoint (p : Prime) (c : Rat) :=
  ∃ k, Least (localOrder p c) k ∧ ∀ j, Least (localOrder p c) j → j = k

theorem endpoint_iff (p : Prime) (c : Rat) : UniqueEndpoint p c ↔ c ≠ 0 := by
  constructor
  · rintro ⟨k,hk,_⟩ rfl
    simp only [localOrder,ite_true] at hk
    exact no_split_apex k hk
  · intro hc
    exact ⟨apex c p, (local_minimum hc p _).mpr rfl,fun _ h => (local_minimum hc p _).mp h⟩

theorem inversion (p : Prime) (a d c : Rat) :
    IsInfimum (normSq a d c) (base a d) ∧
    (Attained a d c ↔ ¬ UniqueEndpoint p c) ∧
    (c = 0 → (∀ t, 0 < t → normSq a d c t = base a d) ∧
      ∀ b, ∃ k, Stable (localOrder p c) k ∧ k < b) ∧
    (c ≠ 0 → (∀ t, 0 < t → base a d < normSq a d c t) ∧
      ∀ k, Least (localOrder p c) k ↔ k = -valuation c p) := by
  refine ⟨infimum .., ?_, ?_, ?_⟩
  · rw [attained_iff, endpoint_iff]
    simp
  · rintro rfl
    simp only [localOrder, ite_true]
    exact ⟨fun _ _ => split_flat .., split_unbounded⟩
  · intro hc
    exact ⟨fun _ ht => nonsplit_strict _ _ hc ht,fun k => local_minimum hc p k⟩

end ShtukaExtVisibility.KempfNess
