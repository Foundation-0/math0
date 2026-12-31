import KrawtchoukZero.SmallOffsets

namespace KrawtchoukZero

/-- An ordered zero with the indicated offset and its exact index. -/
def OrderedZero (m A B k : Nat) : Prop :=
  coeff A B k = 0 ∧ A ≤ k ∧ A+B-2*k = m

def offsetIndex (m A B : Nat) : Nat := (A+B-m)/2

private theorem at_offset (m A B : Nat) (hgap : A+m ≤ B) (hp : (A+B) % 2 = m % 2) :
    A+B = 2*offsetIndex m A B + m ∧ A ≤ offsetIndex m A B := by
  unfold offsetIndex
  omega

private theorem ordered_of_poly (m A B a b q p r : Nat)
    (hA : A = 2*a+p) (hB : B = 2*b+r) (hp : p < 2) (hr : r < 2)
    (hm : m = 2*q+p+r) (hgap : A+m ≤ B)
    (hz : offsetPoly (a : Int) (b : Int) m p q = 0) :
    OrderedZero m A B (offsetIndex m A B) := by
  obtain ⟨he, hk⟩ := at_offset m A B hgap (by omega)
  have he' := (coeff_eq_zero_iff_offset A B (offsetIndex m A B) a b q p r hA hB hp hr
    (by omega)).mpr (hm ▸ hz)
  exact ⟨he', hk, by omega⟩

theorem offset_three_family (n : Nat) (hn : 0 < n) :
    OrderedZero 3 (2*n) (6*n+1) (4*n-1) := by
  have h := ordered_of_poly 3 (2*n) (6*n+1) n (3*n) 1 0 1
    (by omega) (by omega) (by decide) (by decide) rfl (by omega) (by
      rw [offset_three_even]
      omega)
  have he : offsetIndex 3 (2*n) (6*n+1) = 4*n-1 := by unfold offsetIndex; omega
  rwa [he] at h

theorem offset_three_family_all (n : Nat) :
    OrderedZero 3 (2*(n+1)) (6*(n+1)+1) (4*(n+1)-1) :=
  offset_three_family (n+1) (Nat.succ_pos n)

/-- Quadratic root exchange followed by swapping the two coordinates. -/
def vietaOrbit (t u A B : Nat) : Nat → Nat × Nat
  | 0 => (A,B)
  | n+1 =>
    let (a,b) := vietaOrbit t u A B n
    (b,t*b+u-a)

private theorem vieta_invariant (t u m p A B : Nat) (C : Int → Int → Int)
    (ht : 2 ≤ t) (hte : t%2 = 0) (hue : u%2 = 0)
    (hm : 0 < m) (hgap : A+m ≤ B) (hA : A%2 = p) (hB : B%2 = p)
    (hC : C (A : Int) (B : Int) = 0)
    (step : ∀ a b : Int, C b ((t : Int)*b+(u : Int)-a) = C a b) (n : Nat) :
    let (a,b) := vietaOrbit t u A B n
    A+n ≤ a ∧ a+m ≤ b ∧ a%2 = p ∧ b%2 = p ∧ C (a : Int) (b : Int) = 0 := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, hgap, hA, hB, hC⟩
  | succ n ih =>
    rw [vietaOrbit]
    generalize vietaOrbit t u A B n = pair at ih ⊢
    obtain ⟨a,b⟩ := pair
    obtain ⟨hle,hgap',ha,hb,hc⟩ := ih
    have htb : 2*b ≤ t*b := Nat.mul_le_mul_right b ht
    have hsub : a ≤ t*b+u := by omega
    have hp : (t*b+u-a)%2 = p := by
      have hmod : (t*b)%2 = 0 := by rw [Nat.mul_mod, hte]; simp
      omega
    refine ⟨by omega, by omega, hb, hp, ?_⟩
    simpa only [Int.natCast_sub hsub, Int.natCast_add, Int.natCast_mul] using
      (step (a : Int) (b : Int)).trans hc

private theorem step_four (a b : Int) : C4 b (6*b+2-a) = C4 a b := by
  unfold C4
  grind

private theorem step_six (a b : Int) : C6 b (14*b+6-a) = C6 a b := by
  unfold C6
  grind

private theorem step_eight (a b : Int) : C8 b (6*b+2-a) = C8 a b := by
  unfold C8
  grind

theorem offset_four_family (n : Nat) :
    let (A,B) := vietaOrbit 6 2 14 84 n
    14+n ≤ A ∧ OrderedZero 4 A B (offsetIndex 4 A B) := by
  have hi := vieta_invariant 6 2 4 0 14 84 C4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) step_four n
  generalize vietaOrbit 6 2 14 84 n = pair at hi ⊢
  obtain ⟨A,B⟩ := pair
  obtain ⟨hle,hgap,hp,hr,hc⟩ := hi
  have hA : A = 2*(A/2) := by omega
  have hB : B = 2*(B/2) := by omega
  refine ⟨hle, ordered_of_poly 4 A B (A/2) (B/2) 2 0 0
    (hA.trans (Nat.add_zero _).symm) (hB.trans (Nat.add_zero _).symm)
    (by decide) (by decide) rfl hgap ?_⟩
  rw [offset_four_even]
  have hAc : (A : Int) = 2*((A/2 : Nat) : Int) := by omega
  have hBc : (B : Int) = 2*((B/2 : Nat) : Int) := by omega
  rw [← hAc, ← hBc, hc, Int.neg_zero]

private theorem even_six_of_curve (A B : Nat) (hgap : A+6 ≤ B) (ha : A%2 = 0)
    (hb : B%2 = 0) (hc : C6 (A : Int) (B : Int) = 0) :
    OrderedZero 6 A B (offsetIndex 6 A B) := by
  refine ordered_of_poly 6 A B (A/2) (B/2) 3 0 0 (by omega) (by omega)
    (by decide) (by decide) rfl hgap ?_
  rw [offset_six_even]
  have hAc : (A : Int) = 2*((A/2 : Nat) : Int) := by omega
  have hBc : (B : Int) = 2*((B/2 : Nat) : Int) := by omega
  rw [← hAc, ← hBc, hc, Int.mul_zero]

theorem offset_six_family (A B : Nat) (seed : (A = 34 ∧ B = 480) ∨ (A = 62 ∧ B = 870))
    (n : Nat) :
    let (a,b) := vietaOrbit 14 6 A B n
    A+n ≤ a ∧ OrderedZero 6 a b (offsetIndex 6 a b) := by
  have run (A B : Nat) (hgap : A+6 ≤ B) (hA : A%2 = 0) (hB : B%2 = 0)
      (hC : C6 (A : Int) (B : Int) = 0) :
      let (a,b) := vietaOrbit 14 6 A B n
      A+n ≤ a ∧ OrderedZero 6 a b (offsetIndex 6 a b) := by
    have hi := vieta_invariant 14 6 6 0 A B C6 (by decide) (by decide) (by decide)
      (by decide) hgap hA hB hC step_six n
    generalize vietaOrbit 14 6 A B n = pair at hi ⊢
    obtain ⟨a,b⟩ := pair
    obtain ⟨hle,hgap',ha,hb,hc⟩ := hi
    exact ⟨hle, even_six_of_curve a b hgap' ha hb hc⟩
  rcases seed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact run _ _ (by decide) (by decide) (by decide) (by decide)

private theorem odd_eight_of_curve (A B : Nat) (hgap : A+8 ≤ B) (ha : A%2 = 1)
    (hb : B%2 = 1) (hc : C8 (A : Int) (B : Int) = 0) :
    OrderedZero 8 A B (offsetIndex 8 A B) := by
  refine ordered_of_poly 8 A B (A/2) (B/2) 3 1 1 (by omega) (by omega)
    (by decide) (by decide) rfl hgap ?_
  rw [offset_eight_odd]
  have hAc : (A : Int) = 2*((A/2 : Nat) : Int)+1 := by omega
  have hBc : (B : Int) = 2*((B/2 : Nat) : Int)+1 := by omega
  rw [← hAc, ← hBc, hc, Int.mul_zero]

theorem offset_eight_family (A B : Nat) (seed : (A = 19 ∧ B = 113) ∨ (A = 31 ∧ B = 183))
    (n : Nat) :
    let (a,b) := vietaOrbit 6 2 A B n
    A+n ≤ a ∧ OrderedZero 8 a b (offsetIndex 8 a b) := by
  have run (A B : Nat) (hgap : A+8 ≤ B) (hA : A%2 = 1) (hB : B%2 = 1)
      (hC : C8 (A : Int) (B : Int) = 0) :
      let (a,b) := vietaOrbit 6 2 A B n
      A+n ≤ a ∧ OrderedZero 8 a b (offsetIndex 8 a b) := by
    have hi := vieta_invariant 6 2 8 1 A B C8 (by decide) (by decide) (by decide)
      (by decide) hgap hA hB hC step_eight n
    generalize vietaOrbit 6 2 A B n = pair at hi ⊢
    obtain ⟨a,b⟩ := pair
    obtain ⟨hle,hgap',ha,hb,hc⟩ := hi
    exact ⟨hle, odd_eight_of_curve a b hgap' ha hb hc⟩
  rcases seed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact run _ _ (by decide) (by decide) (by decide) (by decide)

/-- All bounds on A are exceeded by ordered zeros at offset eight. -/
theorem infinitely_many_offset_eight (L : Nat) :
    ∃ A B k : Nat, L ≤ A ∧ OrderedZero 8 A B k := by
  have hf := offset_eight_family 19 113 (Or.inl ⟨rfl,rfl⟩) L
  generalize vietaOrbit 6 2 19 113 L = pair at hf
  obtain ⟨a,b⟩ := pair
  exact ⟨a,b,offsetIndex 8 a b, by have := hf.1; omega, hf.2⟩

/-- One step of the alternating recurrence, returning the next odd and even entries. -/
def alternateStep (O E : Nat) : Nat × Nat :=
  let nextO := 10*E+4-O
  (nextO, 2*nextO-E)

def alternateOrbit (O E : Nat) : Nat → Nat × Nat
  | 0 => (O,E)
  | n+1 =>
    let (o,e) := alternateOrbit O E n
    alternateStep o e

private theorem C5_step_odd (O E : Int) : C5 E (10*E+4-O) = C5 E O := by
  unfold C5
  grind

private theorem C5_step_even (O E : Int) : C5 (2*O-E) O = C5 E O := by
  unfold C5
  grind

private theorem alternate_invariant (O E : Nat) (hgap : O+5 ≤ E) (hO : O%2 = 1)
    (hE : E%2 = 0) (hC : C5 (E : Int) (O : Int) = 0) (n : Nat) :
    let (o,e) := alternateOrbit O E n
    O+n ≤ o ∧ o+5 ≤ e ∧ o%2 = 1 ∧ e%2 = 0 ∧ C5 (e : Int) (o : Int) = 0 := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,hgap,hO,hE,hC⟩
  | succ n ih =>
    rw [alternateOrbit]
    generalize alternateOrbit O E n = pair at ih ⊢
    obtain ⟨o,e⟩ := pair
    obtain ⟨hle,hgap',ho,he,hc⟩ := ih
    simp only [alternateStep]
    have h₁ : o ≤ 10*e+4 := by omega
    have h₂ : e ≤ 2*(10*e+4-o) := by omega
    have hnext : C5 (e : Int) ((10*e+4-o : Nat) : Int) = 0 := by
      simpa [Int.natCast_sub h₁, Int.natCast_add, Int.natCast_mul] using
        (C5_step_odd (o : Int) (e : Int)).trans hc
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    simpa [Int.natCast_sub h₂, Int.natCast_mul] using
      (C5_step_even ((10*e+4-o : Nat) : Int) (e : Int)).trans hnext

private theorem five_coeff_even (E O k : Nat) (hm : E+O = 2*k+5) (he : E%2 = 0)
    (ho : O%2 = 1) (hc : C5 (E : Int) (O : Int) = 0) : coeff E O k = 0 := by
  apply (coeff_eq_zero_iff_offset E O k (E/2) (O/2) 2 0 1 (by omega) (by omega)
    (by decide) (by decide) (by omega)).mpr
  change offsetPoly ((E/2 : Nat) : Int) ((O/2 : Nat) : Int) 5 0 2 = 0
  rw [offset_five_even]
  have hEc : (E : Int) = 2*((E/2 : Nat) : Int) := by omega
  have hOc : (O : Int) = 2*((O/2 : Nat) : Int)+1 := by omega
  rwa [← hEc, ← hOc]

theorem offset_five_family (O E : Nat) (seed : (O = 23 ∧ E = 44) ∨ (O = 61 ∧ E = 116))
    (n : Nat) :
    let (o,e) := alternateOrbit O E n
    let nextO := (alternateStep o e).1
    O+n ≤ o ∧ OrderedZero 5 o e (offsetIndex 5 o e) ∧
      OrderedZero 5 e nextO (offsetIndex 5 e nextO) := by
  have hi : let (o,e) := alternateOrbit O E n
      O+n ≤ o ∧ o+5 ≤ e ∧ o%2 = 1 ∧ e%2 = 0 ∧ C5 (e : Int) (o : Int) = 0 := by
    rcases seed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact alternate_invariant _ _ (by decide) (by decide) (by decide) (by decide) n
  generalize alternateOrbit O E n = pair at hi ⊢
  obtain ⟨o,e⟩ := pair
  obtain ⟨hle,hgap,ho,he,hc⟩ := hi
  simp only [alternateStep]
  obtain ⟨h₁,hk₁⟩ := at_offset 5 o e hgap (by omega)
  obtain ⟨h₂,hk₂⟩ := at_offset 5 e (10*e+4-o) (by omega) (by omega)
  refine ⟨hle, ⟨?_,hk₁,by omega⟩, ⟨?_,hk₂,by omega⟩⟩
  · rw [coeff_swap e o, five_coeff_even e o (offsetIndex 5 o e) (by omega) he ho hc, Int.mul_zero]
  · apply five_coeff_even _ _ _ h₂ he (by omega)
    have hsub : o ≤ 10*e+4 := by omega
    simpa [Int.natCast_sub hsub, Int.natCast_add, Int.natCast_mul] using
      (C5_step_odd (o : Int) (e : Int)).trans hc

end KrawtchoukZero
