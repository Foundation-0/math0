import OAI.AtomBound
import OAI.Exponential
import OAI.Simulation

/-!
Computable names for all scalar factors in the differentiated pulse.
For positive s the atom G m s is a rational power times exp(-1/s).
The integer numerator of the power bounds the precision loss at rational s.
-/

namespace OAI.BalancedTransport.Jet
open RationalCoding
noncomputable section

private lemma precision (n k : ℕ) : k * error (n+k) ≤ error n := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  unfold error
  rw [pow_add, mul_left_comm, inv_pow, inv_pow]
  calc
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 ^ k * (2 ^ k)⁻¹) := by gcongr
    _ = _ := by simp

private lemma pow_bound (p : ℚ) (hp : 0 ≤ p) : (p:ℝ) ≤ p.num.toNat := by
  have h : (p.num.toNat:ℚ) = (p.num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)
  have h' : p ≤ (p.num.toNat:ℚ) := by
    rw [h]
    calc
      p = (p.num:ℚ) / p.den := (Rat.num_div_den _).symm
      _ ≤ _ := div_le_self (by exact_mod_cast (Rat.num_nonneg.mpr hp))
        (by exact_mod_cast p.den_pos)
  exact_mod_cast h'

private theorem G_name : ∃ U : ℚ × ℕ × ℕ → ℚ, Computable U ∧
    ∀ (s : ℚ) (m : ℕ), RealName (fun n => U (s,m,n)) (G m s) := by
  obtain ⟨E,hE,hspec⟩ := exp_name
  let p (a : ℚ × ℕ × ℕ) := a.1⁻¹ ^ a.2.1
  let k (a : ℚ × ℕ × ℕ) := (p a).num.toNat
  let U (a : ℚ × ℕ × ℕ) := bif decide (a.1 ≤ 0) then (0:ℚ)
    else p a * E (-(a.1⁻¹), a.2.2 + k a)
  have hp : Computable p := ratPow.comp (ratInv.comp Computable.fst)
    (Computable.fst.comp Computable.snd)
  have hk : Computable k := intPos.to_comp.comp (num.comp hp)
  refine ⟨U, Computable.cond (ratLe.comp Computable.fst (.const 0)) (.const 0)
    (ratMul.comp hp (hE.comp ((ratNeg.comp (ratInv.comp Computable.fst)).pair
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) hk)))), ?_⟩
  intro s m n
  by_cases hs : s ≤ 0
  · have hs' : (s:ℝ) ≤ 0 := by exact_mod_cast hs
    simp [U, G, hs, expNegInvGlue.zero_of_nonpos hs', error]
  have hs' : ¬(s:ℝ) ≤ 0 := by exact_mod_cast hs
  have hspos := not_le.mp hs
  have hp₀ : 0 ≤ p (s,m,n) := by unfold p; dsimp; positivity
  have hpr := pow_bound _ hp₀
  have ha := hspec (-(s⁻¹)) (n+k (s,m,n))
  rw [Rat.cast_neg,Rat.cast_inv] at ha
  simp only [U,hs,decide_false,Bool.cond_false,G,expNegInvGlue,hs',ite_false,Rat.cast_mul]
  have hp' : ((s:ℝ)⁻¹)^m = (p (s,m,n):ℝ) := by simp [p]
  rw [hp', ← mul_sub, abs_mul, abs_of_nonneg (by exact_mod_cast hp₀ : 0 ≤ (p (s,m,n):ℝ))]
  exact (mul_le_mul hpr ha (abs_nonneg _) (by positivity)).trans (precision n (k (s,m,n)))

private lemma inv_error (n : ℕ) (u v a b : ℝ) (h : 1/9 ≤ a+b)
    (hu : |u-a| ≤ error (n+10)) (hv : |v-b| ≤ error (n+10)) :
    |(u+v)⁻¹ - (a+b)⁻¹| ≤ error n := by
  have hδ : error (n+10) = error n / 1024 := by
    unfold error
    rw [pow_add]
    norm_num
    ring
  have h₁ : error n ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have h₂ : 0 ≤ error n := by unfold error; positivity
  have hg : |(a+b)-(u+v)| ≤ error n / 512 := by
    rw [abs_sub_comm, show u+v-(a+b) = (u-a)+(v-b) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hx : 1/18 ≤ u+v := by linarith [(abs_le.mp hg).2]
  have hb : 0 < a+b := by linarith
  have hy : 0 < u+v := by linarith
  rw [inv_sub_inv hy.ne' hb.ne', abs_div, abs_of_pos (mul_pos hy hb),
    div_le_iff₀ (mul_pos hy hb)]
  refine hg.trans ?_
  have hprod := mul_le_mul hx h (by norm_num) hy.le
  nlinarith [mul_le_mul_of_nonneg_left hprod h₂]

private theorem inv_name : ∃ B : ℚ × ℕ → ℚ, Computable B ∧
    ∀ s : ℚ, RealName (fun n => B (s,n)) (denom s)⁻¹ := by
  obtain ⟨U,hU,he⟩ := G_name
  let B (p : ℚ × ℕ) := (U (p.1,0,p.2+10) + U (1-p.1,0,p.2+10))⁻¹
  have hn := Primrec.nat_add.to_comp.comp (Computable.snd (α := ℚ)) (.const 10)
  have hu := (Computable.const (0 : ℕ)).pair hn
  refine ⟨B, ratInv.comp (ratAdd.comp (hU.comp (Computable.fst.pair hu))
    (hU.comp ((ratSub.comp (.const 1) Computable.fst).pair hu))), ?_⟩
  intro s n
  have h₁ := he s 0 (n + 10)
  have h₂ := he (1-s) 0 (n+10)
  simp only [G_zero, Rat.cast_sub, Rat.cast_one] at h₁ h₂
  simp only [B, Rat.cast_inv, Rat.cast_add]
  exact inv_error n _ _ _ _ (denom_lower _) h₁ h₂

private theorem angle_name : ∃ H : ℕ × ℕ → ℚ, Computable H ∧
    ∀ (M : FiniteMachine) (w : Input M),
      RealName (fun n => H (inputCode M w,n)) (Real.pi/2 + signal M w) := by
  obtain ⟨P,hP,hπ⟩ := pi_name
  obtain ⟨S,hS,hs⟩ := uniform_signal_name
  have hn := Computable.succ.comp (Computable.snd (α := ℕ))
  refine ⟨fun p => P (p.2+1)/2 + S (p.1,p.2+1),
    ratAdd.comp (ratDiv.comp (hP.comp hn) (.const 2)) (hS.comp (Computable.fst.pair hn)), ?_⟩
  intro M w n
  have ha := abs_le.mp (hπ (n+1))
  have hb := abs_le.mp (hs M w (n+1))
  have he : error (n+1) = error n / 2 := by simp [error, pow_succ, div_eq_mul_inv]
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith [show 0 ≤ error n by unfold error; positivity]

private def qr (x : Fin 3 → ℚ) : ℚ := (x 0 - 2)^2 + (x 1)^2 + (x 2)^2

private lemma qr_eq (x : Fin 3 → ℚ) : (qr x:ℝ) = q (rationalSpace x) := by
  simp [qr,q,rationalSpace]

private lemma qr_comp : Computable qr := by
  have hx (i : Fin 3) : Computable (fun x : Fin 3 → ℚ => x i) :=
    Computable.fin_app.comp Computable.id (.const i)
  exact ratAdd.comp
    (ratAdd.comp (ratPow.comp (ratSub.comp (hx 0) (.const 2)) (.const 2))
      (ratPow.comp (hx 1) (.const 2))) (ratPow.comp (hx 2) (.const 2))

private abbrev AtomRequest := ℕ × RationalPoint × A × ℕ

set_option maxHeartbeats 400000 in
theorem atom_name : ∃ E : ℕ × RationalPoint × A × ℕ → ℚ, Computable E ∧
    ∀ (M : FiniteMachine) (w : Input M) (z : RationalPoint) (a : A),
      RealName (fun n => E (inputCode M w,z,a,n)) (atom (signal M w) ((z.1:ℝ), rationalSpace z.2) a) := by
  obtain ⟨U,hU,hu⟩ := G_name
  obtain ⟨B,hB,hb⟩ := inv_name
  obtain ⟨H,hH,hh⟩ := angle_name
  obtain ⟨E,hE,he⟩ := exp_name
  let f (i : Fin 10) (p : AtomRequest) :=
    let t := p.2.1.1
    let x := p.2.1.2
    let m := p.2.2.1.2
    let n := p.2.2.2
    ![-(m:ℚ), x 0 - 2, x 1, x 2, U (t,m,n), U (1-t,m,n),
      U (5-qr x,m,n), B (t,n), E (1,n), H (p.1,n)] i
  have hf (i : Fin 10) : Computable (f i) := by
    have hp := Computable.snd (α := ℕ) (β := RationalPoint × A × ℕ)
    have hz := Computable.fst.comp hp
    have ht := Computable.fst.comp hz
    have hx := Computable.snd.comp hz
    have ha := Computable.fst.comp (Computable.snd.comp hp)
    have hm := Computable.snd.comp ha
    have hn := Computable.snd.comp (Computable.snd.comp hp)
    have hxi (i : Fin 3) : Computable (fun p : AtomRequest => p.2.1.2 i) :=
      Computable.fin_app.comp hx (.const i)
    fin_cases i <;> simp [f]
    · exact ratNeg.comp (ratNat.comp hm)
    · exact ratSub.comp (hxi 0) (.const 2)
    · exact hxi 1
    · exact hxi 2
    · exact hU.comp (ht.pair (hm.pair hn))
    · exact hU.comp ((ratSub.comp (.const 1) ht).pair (hm.pair hn))
    · exact hU.comp ((ratSub.comp (.const 5) (qr_comp.comp hx)).pair (hm.pair hn))
    · exact hB.comp (ht.pair hn)
    · exact hE.comp ((Computable.const 1).pair hn)
    · exact hH.comp (Computable.fst.pair hn)
  have hc : Computable (fun p : AtomRequest => fun i => f i p) := by
    refine (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hf)).of_eq ?_
    intro p
    funext i
    simp
  refine ⟨fun p => f p.2.2.1.1 p, Computable.fin_app.comp hc
    (Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))), ?_⟩
  rintro M w ⟨t,x⟩ ⟨i,m⟩ n
  have hn : 0 ≤ error n := by unfold error; positivity
  fin_cases i
  · simpa [f,atom] using hn
  · simpa [f,atom,rationalSpace] using hn
  · simpa [f,atom,rationalSpace] using hn
  · simpa [f,atom,rationalSpace] using hn
  · exact hu t m n
  · simpa [f,atom] using hu (1-t) m n
  · simpa [f,atom,qr_eq] using hu (5-qr x) m n
  · exact hb t n
  · simpa [f,atom] using he 1 n
  · exact hh M w n

end
end OAI.BalancedTransport.Jet
