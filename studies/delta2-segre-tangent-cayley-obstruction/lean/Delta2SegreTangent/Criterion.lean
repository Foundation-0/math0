/-
  Closed-form criteria.
  * odd p: a 2×2×2 tensor is in sigma_2 ∪ Tan iff Cayley's hyperdeterminant is a square mod p;
  * p = 2: iff not all three coefficients of the pencil form are odd; the hyperdeterminant
    mod 2 is NOT a criterion (odd on 120 tensors, while only 12 are excluded);
  * all dimensions: through any Tucker core with maps in both directions, Delta = 2
    reachability of E is decided by the core's pencil form (Cayley's hyperdeterminant for odd p).
-/
import Delta2SegreTangent.Core222
import Delta2SegreTangent.Flattening

namespace Delta2SegreTangent

theorem not_dvd_two {p : Nat} (hp : NatPrime p) (hodd : p ≠ 2) : ¬ (p : Int) ∣ 2 := by
  intro h
  have := Int.le_of_dvd (by decide) h
  have := hp.1
  omega

/-- **Odd p: Cayley criterion.** -/
theorem isotropic_iff_cayley_square {p : Nat} (hp : NatPrime p) (hodd : p ≠ 2) (T : T222) :
    Isotropic (p : Int) T ↔ ∃ d : Int, (p : Int) ∣ cayley T - d * d := by
  rw [Isotropic]
  simp only [qf_eq, cayley_eq_disc]
  constructor
  · intro ⟨s, t, hst, hq⟩
    obtain ⟨l, hl⟩ := hq
    by_cases ht : (p : Int) ∣ t
    · have hs : ¬ (p : Int) ∣ s := fun hs => hst ⟨hs, ht⟩
      obtain ⟨sb, ⟨k, hk⟩⟩ := exists_inv hp hs
      refine ⟨(2 * qC T * t + qB T * s) * sb, ⟨-(qB T * qB T - 4 * (qA T * qC T)) * k *
        (1 + s * sb) - sb * sb * 4 * qC T * l, ?_⟩⟩
      have e : qB T * qB T - 4 * (qA T * qC T) - (2 * qC T * t + qB T * s) * sb *
          ((2 * qC T * t + qB T * s) * sb) =
          -(qB T * qB T - 4 * (qA T * qC T)) * (s * sb - 1) * (1 + s * sb) -
            sb * sb * 4 * qC T * (qA T * (s * s) + qB T * (s * t) + qC T * (t * t)) := by grind
      rw [e, hk, hl]; grind
    · obtain ⟨tb, ⟨k, hk⟩⟩ := exists_inv hp ht
      refine ⟨(2 * qA T * s + qB T * t) * tb, ⟨-(qB T * qB T - 4 * (qA T * qC T)) * k *
        (1 + t * tb) - tb * tb * 4 * qA T * l, ?_⟩⟩
      have e : qB T * qB T - 4 * (qA T * qC T) - (2 * qA T * s + qB T * t) * tb *
          ((2 * qA T * s + qB T * t) * tb) =
          -(qB T * qB T - 4 * (qA T * qC T)) * (t * tb - 1) * (1 + t * tb) -
            tb * tb * 4 * qA T * (qA T * (s * s) + qB T * (s * t) + qC T * (t * t)) := by grind
      rw [e, hk, hl]; grind
  · intro ⟨d, hd⟩
    by_cases hA : (p : Int) ∣ qA T
    · refine ⟨1, 0, fun h => not_dvd_one hp h.1, ?_⟩
      obtain ⟨c, hc⟩ := hA
      exact ⟨c, by grind⟩
    · have h2 := not_dvd_two hp hodd
      have h2A : ¬ (p : Int) ∣ 2 * qA T := not_dvd_mul hp h2 hA
      refine ⟨d - qB T, 2 * qA T, fun h => h2A h.2, ?_⟩
      have h4A : ¬ (p : Int) ∣ 2 * (2 * qA T) := not_dvd_mul hp h2 h2A
      have hmul : (p : Int) ∣ 2 * (2 * qA T) * (qA T * ((d - qB T) * (d - qB T)) +
          qB T * ((d - qB T) * (2 * qA T)) + qC T * (2 * qA T * (2 * qA T))) := by
        obtain ⟨c, hc⟩ := hd
        refine ⟨-(4 * qA T * qA T) * c, ?_⟩
        have e : 2 * (2 * qA T) * (qA T * ((d - qB T) * (d - qB T)) +
            qB T * ((d - qB T) * (2 * qA T)) + qC T * (2 * qA T * (2 * qA T))) =
            -(4 * qA T * qA T) * (qB T * qB T - 4 * (qA T * qC T) - d * d) := by grind
        rw [e, hc]; grind
      rcases prime_dvd_mul hp hmul with h | h
      · exact absurd h h4A
      · exact h

theorem par_false_iff (x : Int) : par x = false ↔ (2 : Int) ∣ x := by
  have := meq2_iff_par x 0
  unfold MEq at this
  rw [Int.sub_zero] at this
  rw [this]
  constructor <;> intro h
  · rw [h]; decide
  · rw [h]; decide

/-- **p = 2: exact criterion.** The pencil form is isotropic over F₂ iff at least one of its three
coefficients is even. -/
theorem isotropic_two_iff (T : T222) :
    Isotropic 2 T ↔ ((2 : Int) ∣ qA T ∨ (2 : Int) ∣ qB T ∨ (2 : Int) ∣ qC T) := by
  rw [Isotropic]
  simp only [qf_eq]
  constructor
  · intro ⟨s, t, hst, hq⟩
    apply Classical.byContradiction
    intro hn
    have hA : par (qA T) = true := by
      cases h : par (qA T)
      · exact absurd (Or.inl ((par_false_iff _).1 h)) hn
      · rfl
    have hB : par (qB T) = true := by
      cases h : par (qB T)
      · exact absurd (Or.inr (Or.inl ((par_false_iff _).1 h))) hn
      · rfl
    have hC : par (qC T) = true := by
      cases h : par (qC T)
      · exact absurd (Or.inr (Or.inr ((par_false_iff _).1 h))) hn
      · rfl
    have hq' := (par_false_iff _).2 hq
    simp only [par_add, par_mul, hA, hB, hC] at hq'
    have hs' : ¬ (par s = false ∧ par t = false) := fun h =>
      hst ⟨(par_false_iff s).1 h.1, (par_false_iff t).1 h.2⟩
    cases hps : par s <;> cases hpt : par t <;> simp_all
  · intro h
    by_cases hA : (2 : Int) ∣ qA T
    · obtain ⟨c, hc⟩ := hA
      exact ⟨1, 0, by decide, ⟨c, by grind⟩⟩
    · by_cases hC : (2 : Int) ∣ qC T
      · obtain ⟨c, hc⟩ := hC
        exact ⟨0, 1, by decide, ⟨c, by grind⟩⟩
      · have hB : (2 : Int) ∣ qB T := by
          rcases h with h | h | h
          · exact absurd h hA
          · exact h
          · exact absurd h hC
        refine ⟨1, 1, by decide, ?_⟩
        have e : qA T * (1 * 1) + qB T * (1 * 1) + qC T * (1 * 1) = qA T + qB T + qC T := by
          grind
        rw [e]
        omega

/-- Over F₂, a 2×2×2 tensor outside sigma_2 ∪ Tan has odd hyperdeterminant ... -/
theorem cayley_odd_of_not_secTan (T : T222) (h : ¬ SecTan 2 T) : ¬ (2 : Int) ∣ cayley T := by
  have hi : ¬ Isotropic 2 T := fun hi => h (secTan_of_isotropic prime_two hi)
  rw [isotropic_two_iff] at hi
  have hB : ¬ (2 : Int) ∣ qB T := fun hB => hi (Or.inr (Or.inl hB))
  rw [cayley_eq_disc]
  intro hc
  apply hB
  have := Int.emod_two_eq (qB T)
  rcases this with h0 | h1
  · omega
  · exfalso
    have hBB : (qB T * qB T) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
    omega

/-- the diagonal tensor e₀⊗e₀⊗e₀ + e₁⊗e₁⊗e₁ -/
def diag222 : T222 := fun i j k => v2 1 0 i * v2 1 0 j * v2 1 0 k + v2 0 1 i * v2 0 1 j * v2 0 1 k

/-- ... but an odd hyperdeterminant does NOT exclude sigma_2 ∪ Tan over F₂: the rank-2 diagonal
tensor has hyperdeterminant 1. So "Det(T) = 1 over F₂" is not the criterion. -/
theorem cayley_mod2_not_criterion : SecTan 2 diag222 ∧ ¬ (2 : Int) ∣ cayley diag222 :=
  ⟨Or.inl ⟨v2 1 0, v2 1 0, v2 1 0, v2 0 1, v2 0 1, v2 0 1, Cong.refl _ _⟩, by decide⟩

/-! ### All dimensions -/

section general
variable {a b c : Nat}

/-- **General criterion via a core.** If `E ≡ (P,Q,R)·T` and `T ≡ (P',Q',R')·E` mod p for a
2×2×2 core T (this is available whenever all flattening ranks of E mod p are at most 2), then
Delta = 2 reachability of E is decided by the pencil form of T. -/
theorem reach_iff_core_isotropic {p : Nat} (hp : NatPrime p) (E : Ten (Fin a) (Fin b) (Fin c))
    (T : T222) (P : Fin a → Fin 2 → Int) (Q : Fin b → Fin 2 → Int) (R : Fin c → Fin 2 → Int)
    (P' : Fin 2 → Fin a → Int) (Q' : Fin 2 → Fin b → Int) (R' : Fin 2 → Fin c → Int)
    (h₁ : Cong (p : Int) E (act P Q R T)) (h₂ : Cong (p : Int) T (act P' Q' R' E)) :
    Reach (p : Int) E ↔ Isotropic (p : Int) T := by
  rw [delta2_mod_p2_iff_secant_or_tangent hp]
  exact (secTan_iff_of_core E T P Q R P' Q' R' h₁ h₂).trans (secTan_iff_isotropic hp T)

/-- **Odd p, all dimensions: Cayley-hyperdeterminant criterion.** -/
theorem reach_iff_core_cayley_square {p : Nat} (hp : NatPrime p) (hodd : p ≠ 2)
    (E : Ten (Fin a) (Fin b) (Fin c)) (T : T222) (P : Fin a → Fin 2 → Int)
    (Q : Fin b → Fin 2 → Int) (R : Fin c → Fin 2 → Int) (P' : Fin 2 → Fin a → Int)
    (Q' : Fin 2 → Fin b → Int) (R' : Fin 2 → Fin c → Int)
    (h₁ : Cong (p : Int) E (act P Q R T)) (h₂ : Cong (p : Int) T (act P' Q' R' E)) :
    Reach (p : Int) E ↔ ∃ d : Int, (p : Int) ∣ cayley T - d * d :=
  (reach_iff_core_isotropic hp E T P Q R P' Q' R' h₁ h₂).trans
    (isotropic_iff_cayley_square hp hodd T)

/-- **p = 2, all dimensions, mod-4 form.** -/
theorem reach4_iff_core {E : Fin a → Fin b → Fin c → Bool} (T : T222) (P : Fin a → Fin 2 → Int)
    (Q : Fin b → Fin 2 → Int) (R : Fin c → Fin 2 → Int) (P' : Fin 2 → Fin a → Int)
    (Q' : Fin 2 → Fin b → Int) (R' : Fin 2 → Fin c → Int)
    (h₁ : Cong 2 (liftB E) (act P Q R T)) (h₂ : Cong 2 T (act P' Q' R' (liftB E))) :
    Reach4 E ↔ ((2 : Int) ∣ qA T ∨ (2 : Int) ∣ qB T ∨ (2 : Int) ∣ qC T) := by
  rw [reach4_iff]
  exact (reach_iff_core_isotropic prime_two (liftB E) T P Q R P' Q' R' h₁ h₂).trans
    (isotropic_two_iff T)

theorem fsum_two (f : Fin 2 → Int) : fsum 2 f = f 0 + f 1 := by
  show 0 + f _ + f _ = _
  rw [Int.zero_add]; rfl

/-- the W-state core e₁⊗e₀⊗e₀ + e₀⊗e₁⊗e₀ + e₀⊗e₀⊗e₁ -/
def wcore : T222 := fun i j k =>
  v2 0 1 i * v2 1 0 j * v2 1 0 k + v2 1 0 i * v2 0 1 j * v2 1 0 k + v2 1 0 i * v2 1 0 j * v2 0 1 k

/-- **Existence form (any prime, any dimensions).** E is Delta = 2 reachable iff it is the image
of some 2×2×2 tensor with isotropic pencil form under mode-wise linear maps. -/
theorem reach_iff_exists_isotropic_core {p : Nat} (hp : NatPrime p)
    (E : Ten (Fin a) (Fin b) (Fin c)) :
    Reach (p : Int) E ↔ ∃ (P : Fin a → Fin 2 → Int) (Q : Fin b → Fin 2 → Int)
      (R : Fin c → Fin 2 → Int) (T : T222), Cong (p : Int) E (act P Q R T) ∧
        Isotropic (p : Int) T := by
  rw [delta2_mod_p2_iff_secant_or_tangent hp]
  constructor
  · rintro (⟨x₁, y₁, z₁, x₂, y₂, z₂, hc⟩ | ⟨u, v, w, a', b', c', hc⟩)
    · refine ⟨fun i r => v2 (x₁ i) (x₂ i) r, fun j r => v2 (y₁ j) (y₂ j) r,
        fun k r => v2 (z₁ k) (z₂ k) r, diag222, ?_, isotropic_of_secTan hp ?_⟩
      · refine hc.trans (fun i j k => MEq.of_eq ?_)
        simp only [act, act1, act2, act3, fsum_two, diag222, v2_zero, v2_one]
        grind
      · exact Or.inl ⟨v2 1 0, v2 1 0, v2 1 0, v2 0 1, v2 0 1, v2 0 1, Cong.refl _ _⟩
    · refine ⟨fun i r => v2 (u i) (a' i) r, fun j r => v2 (v j) (b' j) r,
        fun k r => v2 (w k) (c' k) r, wcore, ?_, isotropic_of_secTan hp ?_⟩
      · refine hc.trans (fun i j k => MEq.of_eq ?_)
        simp only [act, act1, act2, act3, fsum_two, wcore, v2_zero, v2_one]
        grind
      · exact Or.inr ⟨v2 1 0, v2 1 0, v2 1 0, v2 0 1, v2 0 1, v2 0 1, Cong.refl _ _⟩
  · intro ⟨P, Q, R, T, hc, hi⟩
    exact (secTan_act P Q R (secTan_of_isotropic hp hi)).of_cong hc

end general

end Delta2SegreTangent
