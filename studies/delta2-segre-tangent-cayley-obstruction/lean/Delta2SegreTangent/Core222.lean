/-
  2×2×2 classification over F_p (any prime p): a 2×2×2 tensor lies in sigma_2 ∪ Tan iff the
  binary quadratic form q_T(s,t) = det(s·T₀ + t·T₁) of its slice pencil has a non-trivial zero.
  For odd p this is "Cayley's hyperdeterminant is a square mod p"; for p = 2 it is
  "not all of the three coefficients of q_T are odd" (the hyperdeterminant mod 2 is NOT the
  right test).
-/
import Delta2SegreTangent.Invariance
import Delta2SegreTangent.Mod4

namespace Delta2SegreTangent

/-- 2×2×2 integer tensors -/
abbrev T222 := Ten (Fin 2) (Fin 2) (Fin 2)

/-- a vector of length two -/
def v2 (x y : Int) : Fin 2 → Int := fun i => if i.val = 0 then x else y

@[simp] theorem v2_zero (x y : Int) : v2 x y 0 = x := rfl
@[simp] theorem v2_one (x y : Int) : v2 x y 1 = y := rfl

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- the swap of `Fin 2` -/
def sw (i : Fin 2) : Fin 2 := if i.val = 0 then 1 else 0

@[simp] theorem sw_zero : sw 0 = 1 := rfl
@[simp] theorem sw_one : sw 1 = 0 := rfl
@[simp] theorem sw_sw (i : Fin 2) : sw (sw i) = i := by
  rcases fin2_cases i with rfl | rfl <;> rfl

/-- the binary quadratic form of the slice pencil, `q_T(s,t) = det(s·T₀ + t·T₁)` -/
def qf (T : T222) (s t : Int) : Int :=
  (s * T 0 0 0 + t * T 1 0 0) * (s * T 0 1 1 + t * T 1 1 1) -
    (s * T 0 0 1 + t * T 1 0 1) * (s * T 0 1 0 + t * T 1 1 0)

/-- coefficients of `q_T = A s² + B s t + C t²` -/
def qA (T : T222) : Int := T 0 0 0 * T 0 1 1 - T 0 0 1 * T 0 1 0
def qB (T : T222) : Int :=
  T 0 0 0 * T 1 1 1 + T 1 0 0 * T 0 1 1 - T 0 0 1 * T 1 1 0 - T 1 0 1 * T 0 1 0
def qC (T : T222) : Int := T 1 0 0 * T 1 1 1 - T 1 0 1 * T 1 1 0

theorem qf_eq (T : T222) (s t : Int) :
    qf T s t = qA T * (s * s) + qB T * (s * t) + qC T * (t * t) := by
  unfold qf qA qB qC; grind

/-- Cayley's 2×2×2 hyperdeterminant (a = t₀₀₀, b = t₀₀₁, …, h = t₁₁₁) -/
def cayley (T : T222) : Int :=
  T 0 0 0 * T 0 0 0 * (T 1 1 1 * T 1 1 1) + T 0 0 1 * T 0 0 1 * (T 1 1 0 * T 1 1 0) +
  T 0 1 0 * T 0 1 0 * (T 1 0 1 * T 1 0 1) + T 0 1 1 * T 0 1 1 * (T 1 0 0 * T 1 0 0) -
  2 * (T 0 0 0 * T 1 1 1 * (T 0 0 1 * T 1 1 0) + T 0 0 0 * T 1 1 1 * (T 0 1 0 * T 1 0 1) +
       T 0 0 0 * T 1 1 1 * (T 0 1 1 * T 1 0 0) + T 0 0 1 * T 1 1 0 * (T 0 1 0 * T 1 0 1) +
       T 0 0 1 * T 1 1 0 * (T 0 1 1 * T 1 0 0) + T 0 1 0 * T 1 0 1 * (T 0 1 1 * T 1 0 0)) +
  4 * (T 0 0 0 * T 0 1 1 * (T 1 0 1 * T 1 1 0) + T 0 0 1 * T 0 1 0 * (T 1 0 0 * T 1 1 1))

/-- Cayley's hyperdeterminant is the discriminant of the pencil form -/
theorem cayley_eq_disc (T : T222) : cayley T = qB T * qB T - 4 * (qA T * qC T) := by
  unfold cayley qA qB qC; grind

/-- the pencil form has a non-trivial zero modulo p -/
def Isotropic (p : Int) (T : T222) : Prop := ∃ s t : Int, ¬ (p ∣ s ∧ p ∣ t) ∧ p ∣ qf T s t

theorem qf_meq {m : Int} {T T' : T222} (h : Cong m T T') (s t : Int) :
    MEq m (qf T s t) (qf T' s t) := by
  have L : ∀ j k, MEq m (s * T 0 j k + t * T 1 j k) (s * T' 0 j k + t * T' 1 j k) :=
    fun j k => (MEq.mul_left s (h 0 j k)).add (MEq.mul_left t (h 1 j k))
  unfold qf
  exact ((L 0 0).mul (L 1 1)).sub ((L 0 1).mul (L 1 0))

theorem qf_sigma (x₁ y₁ z₁ x₂ y₂ z₂ : Fin 2 → Int) (s t : Int) :
    qf (fun i j k => x₁ i * y₁ j * z₁ k + x₂ i * y₂ j * z₂ k) s t =
      (s * x₁ 0 + t * x₁ 1) * (s * x₂ 0 + t * x₂ 1) *
        ((y₁ 0 * y₂ 1 - y₁ 1 * y₂ 0) * (z₁ 0 * z₂ 1 - z₁ 1 * z₂ 0)) := by
  unfold qf; grind

theorem qf_tan (u v w a b c : Fin 2 → Int) (s t : Int) :
    qf (fun i j k => a i * v j * w k + u i * b j * w k + u i * v j * c k) s t =
      (s * u 0 + t * u 1) * (s * u 0 + t * u 1) *
        ((b 0 * v 1 - b 1 * v 0) * (w 0 * c 1 - w 1 * c 0)) := by
  unfold qf; grind

theorem not_dvd_one {p : Nat} (hp : NatPrime p) : ¬ (p : Int) ∣ 1 := by
  intro h
  have := Int.le_of_dvd (by decide) h
  have := hp.1
  omega

/-- a functional that is non-zero mod p but kills `x` mod p -/
theorem exists_annihilator {p : Nat} (hp : NatPrime p) (x : Fin 2 → Int) :
    ∃ s t : Int, ¬ ((p : Int) ∣ s ∧ (p : Int) ∣ t) ∧ (p : Int) ∣ s * x 0 + t * x 1 := by
  by_cases h : (p : Int) ∣ x 0 ∧ (p : Int) ∣ x 1
  · refine ⟨1, 0, fun h' => not_dvd_one hp h'.1, ?_⟩
    obtain ⟨c, hc⟩ := h.1
    exact ⟨c, by grind⟩
  · refine ⟨x 1, -x 0, fun h' => h ⟨?_, h'.1⟩, ⟨0, by grind⟩⟩
    obtain ⟨c, hc⟩ := h'.2
    exact ⟨-c, by grind⟩

/-- **Obstruction (any prime).** sigma_2 ∪ Tan ⊆ {T : q_T is isotropic}. -/
theorem isotropic_of_secTan {p : Nat} (hp : NatPrime p) {T : T222} (h : SecTan (p : Int) T) :
    Isotropic (p : Int) T := by
  rcases h with ⟨x₁, y₁, z₁, x₂, y₂, z₂, hc⟩ | ⟨u, v, w, a, b, c, hc⟩
  · obtain ⟨s, t, hst, hφ⟩ := exists_annihilator hp x₁
    refine ⟨s, t, hst, ?_⟩
    have := qf_meq hc s t
    rw [qf_sigma] at this
    refine (this.dvd_iff).2 ?_
    exact dvd_mul_r (dvd_mul_r hφ _) _
  · obtain ⟨s, t, hst, hφ⟩ := exists_annihilator hp u
    refine ⟨s, t, hst, ?_⟩
    have := qf_meq hc s t
    rw [qf_tan] at this
    refine (this.dvd_iff).2 ?_
    exact dvd_mul_r (dvd_mul_r hφ _) _

/-! ### Converse: an isotropic pencil gives a point of sigma_2 ∪ Tan -/

section converse
variable {α β γ : Type}

theorem secTan_smul {m : Int} (d : Int) {E : Ten α β γ} (h : SecTan m E) :
    SecTan m (fun i j k => d * E i j k) := by
  rcases h with ⟨u₁, v₁, w₁, u₂, v₂, w₂, hc⟩ | ⟨u, v, w, a, b, c, hc⟩
  · exact Or.inl ⟨fun i => d * u₁ i, v₁, w₁, fun i => d * u₂ i, v₂, w₂, fun i j k =>
      (MEq.mul_left d (hc i j k)).trans (MEq.of_eq (by grind))⟩
  · exact Or.inr ⟨u, v, w, fun i => d * a i, fun j => d * b j, fun k => d * c k, fun i j k =>
      (MEq.mul_left d (hc i j k)).trans (MEq.of_eq (by grind))⟩

theorem secTan_of_unit_smul {p : Nat} (hp : NatPrime p) {c : Int} (hc : ¬ (p : Int) ∣ c)
    {E : Ten α β γ} (h : SecTan (p : Int) (fun i j k => c * E i j k)) : SecTan (p : Int) E := by
  obtain ⟨cb, ⟨k, hk⟩⟩ := exists_inv hp hc
  refine (secTan_smul cb h).of_cong (fun i j l => ⟨-(k * E i j l), ?_⟩)
  grind

/-- pulling back along arbitrary index maps preserves sigma_2 ∪ Tan -/
theorem secTan_pullback {α' β' γ' : Type} {m : Int} (f : α' → α) (g : β' → β) (h : γ' → γ)
    {E : Ten α β γ} (hE : SecTan m E) : SecTan m (fun i j k => E (f i) (g j) (h k)) := by
  rcases hE with ⟨u₁, v₁, w₁, u₂, v₂, w₂, hc⟩ | ⟨u, v, w, a, b, c, hc⟩
  · exact Or.inl ⟨fun i => u₁ (f i), fun j => v₁ (g j), fun k => w₁ (h k), fun i => u₂ (f i),
      fun j => v₂ (g j), fun k => w₂ (h k), fun i j k => hc (f i) (g j) (h k)⟩
  · exact Or.inr ⟨fun i => u (f i), fun j => v (g j), fun k => w (h k), fun i => a (f i),
      fun j => b (g j), fun k => c (h k), fun i j k => hc (f i) (g j) (h k)⟩

theorem cong_of_exact {m : Int} {X Y Z : Ten α β γ} (h : ∀ i j k, X i j k = Y i j k + Z i j k)
    (hz : ∀ i j k, m ∣ Z i j k) : Cong m X Y := fun i j k => by
  obtain ⟨c, hc⟩ := hz i j k
  exact ⟨c, by rw [h i j k, ← hc]; grind⟩

end converse

/-- the pencil member `s·T₀ + t·T₁` as a 2×2 matrix -/
def pen (T : T222) (s t : Int) : Fin 2 → Fin 2 → Int := fun j k => s * T 0 j k + t * T 1 j k

def det2 (M : Fin 2 → Fin 2 → Int) : Int := M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- correction coefficients for the normal form `e0⊗y⊗z + g⊗N` -/
def wAl (M N : Fin 2 → Fin 2 → Int) : Int := M 0 0 * N 0 0
def wBe (M N : Fin 2 → Fin 2 → Int) : Int := M 0 0 * (M 0 0 * N 0 1) - wAl M N * M 0 1
def wGa (M N : Fin 2 → Fin 2 → Int) : Int := M 0 0 * (M 0 0 * N 1 0) - wAl M N * M 1 0
def wDe (M N : Fin 2 → Fin 2 → Int) : Int :=
  M 0 0 * M 0 0 * (M 0 0 * N 1 1) - wAl M N * M 1 0 * M 0 1 - wBe M N * M 1 0 - wGa M N * M 0 1
def wA (M N : Fin 2 → Fin 2 → Int) (s t : Int) : Fin 2 → Int :=
  fun i => M 0 0 * M 0 0 * v2 1 0 i + wAl M N * v2 (-t) s i

/-- the exact polynomial identity behind the 2×2×2 converse -/
theorem key_poly (M N : Fin 2 → Fin 2 → Int) (s t : Int) (i j k : Fin 2) :
    M 0 0 * M 0 0 * M 0 0 * v2 (M j k - t * N j k) (s * N j k) i =
      (wA M N s t i * v2 (M 0 0) (M 1 0) j * v2 (M 0 0) (M 0 1) k +
        v2 (-t) s i * (wBe M N * v2 0 1 k) * v2 (M 0 0) (M 1 0) j +
        v2 (-t) s i * (wGa M N * v2 0 1 j) * v2 (M 0 0) (M 0 1) k) +
      (det2 M * (M 0 0 * M 0 0 * (v2 1 0 i * v2 0 1 j * v2 0 1 k)) +
        wDe M N * (v2 (-t) s i * v2 0 1 j * v2 0 1 k)) := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;>
    simp only [v2_zero, v2_one, wA, wAl, wBe, wGa, wDe, det2] <;> grind

theorem pen_slice (T : T222) (s t : Int) (i j k : Fin 2) :
    v2 (pen T s t j k - t * T 1 j k) (s * T 1 j k) i = s * T i j k := by
  rcases fin2_cases i with rfl | rfl <;> simp only [v2_zero, v2_one, pen] <;> grind

/-- unit corner: `s` and the (0,0) entry of the singular pencil member are units -/
theorem secTan_core_unit {p : Nat} (hp : NatPrime p) (T : T222) (s t : Int)
    (hs : ¬ (p : Int) ∣ s) (hm : ¬ (p : Int) ∣ s * T 0 0 0 + t * T 1 0 0)
    (hq : (p : Int) ∣ qf T s t) : SecTan (p : Int) T := by
  have hq' : (p : Int) ∣ det2 (pen T s t) := by
    have e : det2 (pen T s t) = qf T s t := by unfold det2 pen qf; rfl
    rw [e]; exact hq
  have hm' : ¬ (p : Int) ∣ pen T s t 0 0 := hm
  have hκ := not_dvd_mul hp hm' hm'
  have hc0 : ¬ (p : Int) ∣ pen T s t 0 0 * pen T s t 0 0 * pen T s t 0 0 * s :=
    not_dvd_mul hp (not_dvd_mul hp hκ hm') hs
  have key : ∀ i j k, pen T s t 0 0 * pen T s t 0 0 * pen T s t 0 0 * (s * T i j k) =
      (wA (pen T s t) (T 1) s t i * v2 (pen T s t 0 0) (pen T s t 1 0) j *
          v2 (pen T s t 0 0) (pen T s t 0 1) k +
        v2 (-t) s i * (wBe (pen T s t) (T 1) * v2 0 1 k) * v2 (pen T s t 0 0) (pen T s t 1 0) j +
        v2 (-t) s i * (wGa (pen T s t) (T 1) * v2 0 1 j) * v2 (pen T s t 0 0) (pen T s t 0 1) k) +
      (det2 (pen T s t) * (pen T s t 0 0 * pen T s t 0 0 * (v2 1 0 i * v2 0 1 j * v2 0 1 k)) +
        wDe (pen T s t) (T 1) * (v2 (-t) s i * v2 0 1 j * v2 0 1 k)) := fun i j k => by
    rw [← pen_slice T s t i j k]
    exact key_poly (pen T s t) (T 1) s t i j k
  by_cases hd : (p : Int) ∣ wDe (pen T s t) (T 1)
  · -- tangent case
    refine secTan_of_unit_smul hp hc0 (Or.inr ⟨v2 (-t) s, v2 (pen T s t 0 0) (pen T s t 1 0),
      v2 (pen T s t 0 0) (pen T s t 0 1), wA (pen T s t) (T 1) s t,
      fun j => wGa (pen T s t) (T 1) * v2 0 1 j,
      fun k => wBe (pen T s t) (T 1) * v2 0 1 k, ?_⟩)
    refine cong_of_exact (Z := fun i j k =>
      det2 (pen T s t) * (pen T s t 0 0 * pen T s t 0 0 * (v2 1 0 i * v2 0 1 j * v2 0 1 k)) +
        wDe (pen T s t) (T 1) * (v2 (-t) s i * v2 0 1 j * v2 0 1 k)) (fun i j k => ?_)
      (fun i j k => Int.dvd_add (dvd_mul_r hq' _) (dvd_mul_r hd _))
    rw [Int.mul_assoc _ s, key i j k]; grind
  · -- secant case: multiply by δ
    have hc1 := not_dvd_mul hp hd hc0
    refine secTan_of_unit_smul hp hc1 (Or.inl
      ⟨fun i => wDe (pen T s t) (T 1) * wA (pen T s t) (T 1) s t i -
        wBe (pen T s t) (T 1) * wGa (pen T s t) (T 1) * v2 (-t) s i,
       v2 (pen T s t 0 0) (pen T s t 1 0), v2 (pen T s t 0 0) (pen T s t 0 1), v2 (-t) s,
       fun j => wDe (pen T s t) (T 1) * v2 0 1 j +
         wBe (pen T s t) (T 1) * v2 (pen T s t 0 0) (pen T s t 1 0) j,
       fun k => wDe (pen T s t) (T 1) * v2 0 1 k +
         wGa (pen T s t) (T 1) * v2 (pen T s t 0 0) (pen T s t 0 1) k, ?_⟩)
    refine cong_of_exact (Z := fun i j k => det2 (pen T s t) *
      (wDe (pen T s t) (T 1) * (pen T s t 0 0 * pen T s t 0 0) *
        (v2 1 0 i * v2 0 1 j * v2 0 1 k))) (fun i j k => ?_) (fun i j k => dvd_mul_r hq' _)
    rw [Int.mul_assoc (wDe _ _), Int.mul_assoc _ s, key i j k]; grind

/-- the pencil member vanishes modulo p entirely -/
theorem secTan_core_zero {p : Nat} (hp : NatPrime p) (T : T222) (s t : Int)
    (hs : ¬ (p : Int) ∣ s) (h : ∀ j k, (p : Int) ∣ s * T 0 j k + t * T 1 j k) :
    SecTan (p : Int) T := by
  refine secTan_of_unit_smul hp hs (Or.inl ⟨v2 (-t) s, v2 (T 1 0 0) (T 1 1 0), v2 1 0,
    v2 (-t) s, v2 (T 1 0 1) (T 1 1 1), v2 0 1, ?_⟩)
  refine cong_of_exact (Z := fun i j k => v2 1 0 i * (s * T 0 j k + t * T 1 j k))
    (fun i j k => ?_) (fun i j k => dvd_mul_l (h j k) _)
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> simp only [v2_zero, v2_one] <;> grind

theorem qf_sw1 (T : T222) (s t : Int) : qf (fun i j k => T (sw i) j k) t s = qf T s t := by
  unfold qf; simp only [sw_zero, sw_one]; grind
theorem qf_sw2 (T : T222) (s t : Int) : qf (fun i j k => T i (sw j) k) s t = -qf T s t := by
  unfold qf; simp only [sw_zero, sw_one]; grind
theorem qf_sw3 (T : T222) (s t : Int) : qf (fun i j k => T i j (sw k)) s t = -qf T s t := by
  unfold qf; simp only [sw_zero, sw_one]; grind

theorem qf_sw23 (T : T222) (s t : Int) :
    qf (fun i j k => T i (sw j) (sw k)) s t = qf T s t := by
  unfold qf; simp only [sw_zero, sw_one]; grind

theorem dvd_neg_iff {p x : Int} : p ∣ -x ↔ p ∣ x :=
  ⟨fun ⟨c, hc⟩ => ⟨-c, by grind⟩, fun ⟨c, hc⟩ => ⟨-c, by grind⟩⟩

theorem secTan_of_isotropic_s {p : Nat} (hp : NatPrime p) (T : T222) (s t : Int)
    (hs : ¬ (p : Int) ∣ s) (hq : (p : Int) ∣ qf T s t) : SecTan (p : Int) T := by
  by_cases h00 : (p : Int) ∣ s * T 0 0 0 + t * T 1 0 0
  · by_cases h01 : (p : Int) ∣ s * T 0 0 1 + t * T 1 0 1
    · by_cases h10 : (p : Int) ∣ s * T 0 1 0 + t * T 1 1 0
      · by_cases h11 : (p : Int) ∣ s * T 0 1 1 + t * T 1 1 1
        · refine secTan_core_zero hp T s t hs (fun j k => ?_)
          rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;> assumption
        · have h := secTan_core_unit hp (fun i j k => T i (sw j) (sw k)) s t hs
            (by simpa using h11) (by rw [qf_sw23]; exact hq)
          have := secTan_pullback id sw sw h
          simpa using this
      · have h := secTan_core_unit hp (fun i j k => T i (sw j) k) s t hs
          (by simpa using h10) (by rw [qf_sw2, dvd_neg_iff]; exact hq)
        have := secTan_pullback id sw id h
        simpa using this
    · have h := secTan_core_unit hp (fun i j k => T i j (sw k)) s t hs
        (by simpa using h01) (by rw [qf_sw3, dvd_neg_iff]; exact hq)
      have := secTan_pullback id id sw h
      simpa using this
  · exact secTan_core_unit hp T s t hs h00 hq

/-- **Converse (any prime).** An isotropic pencil form gives a point of sigma_2 ∪ Tan. -/
theorem secTan_of_isotropic {p : Nat} (hp : NatPrime p) {T : T222}
    (h : Isotropic (p : Int) T) : SecTan (p : Int) T := by
  obtain ⟨s, t, hst, hq⟩ := h
  by_cases hs : (p : Int) ∣ s
  · have ht : ¬ (p : Int) ∣ t := fun ht => hst ⟨hs, ht⟩
    have h := secTan_of_isotropic_s hp (fun i j k => T (sw i) j k) t s ht
      (by rw [qf_sw1]; exact hq)
    have := secTan_pullback sw id id h
    simpa using this
  · exact secTan_of_isotropic_s hp T s t hs hq

/-- **2×2×2 classification (any prime p).** -/
theorem secTan_iff_isotropic {p : Nat} (hp : NatPrime p) (T : T222) :
    SecTan (p : Int) T ↔ Isotropic (p : Int) T :=
  ⟨isotropic_of_secTan hp, secTan_of_isotropic hp⟩

end Delta2SegreTangent
