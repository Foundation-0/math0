module

public import Bala.Joint

@[expose] public section

namespace Bala
variable {p r n i : Nat} {M : Int}

theorem closeIndex (L : Level p (p^(r+1))) {x y : Int}
    (hw : (↑(p^r):Int)*↑(p^r) ∣ y*((i:Int)*i))
    (h : ∀ d, Level p d → d ∣ p^(r+1) → d ∣ p*i → Ratio (p^(r+1)) d x y) :
    Mod (cube ↑(p^(r+1))) x y := by
  obtain ⟨a,k,eq,⟨t,rfl⟩,hi,v⟩ := splitOrder p r i
  have e : p^(r+1) = p^(t+1)*k := by rw [Nat.pow_succ,eq,Nat.pow_succ]; ac_rfl
  have hd : p^(t+1) ∣ p*i := by rw [Nat.pow_succ,Nat.mul_comm (p^t)]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) hi
  apply (h _ (level L.prime L.big t) ⟨k,e⟩ hd).close e
  cases v with
  | inl v => rw [v,Int.natCast_one,Int.one_mul]; exact Int.one_dvd _
  | inr v =>
    obtain ⟨u,rfl,hu⟩ := v
    rw [eq,Int.natCast_mul,Int.natCast_mul,
      show (↑(p^t):Int)*k*(↑(p^t)*k) = ↑(p^t)*↑(p^t)*(↑k*↑k) by ac_rfl,
      show y*(↑(p^t)*↑u*(↑(p^t)*↑u)) = ↑(p^t)*↑(p^t)*(↑u*↑u*y) by ac_rfl] at hw
    have z := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (n:=t) (Nat.lt_of_lt_of_le (by decide) L.big)))
    have dk : (k:Int) ∣ ↑(p^(r+1)) := Int.ofNat_dvd.mpr (by rw [e]; exact Nat.dvd_mul_left _ _)
    have m := (L.cubes u hu).down (Int.dvd_trans (Int.mul_dvd_mul dk dk) (Int.dvd_mul_right _ _))
    exact (m.mul m).drop (Int.dvd_of_mul_dvd_mul_left (Int.mul_ne_zero z z) hw)

theorem scaleU (L : Level p (p^(r+1))) (hn : p^r ∣ n) (hm : (↑(p^r):Int) ∣ M) (hi : i ≤ n) :
    Mod (cube ↑(p^(r+1))) (U (p*M) (p*n) (p*i)) (U M n i) := by
  apply closeIndex L (Ucarry (Int.ofNat_dvd.mpr hn) hm hi)
  intro d l hd hj
  have hN : p^(r+1) ∣ p*n := by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) hn
  have hM : (↑(p^(r+1)):Int) ∣ p*M := by
    rw [Nat.pow_succ,Nat.mul_comm,Int.natCast_mul]
    exact Int.mul_dvd_mul (Int.dvd_refl _) hm
  have hk : d ∣ p*(n-i) := by rw [Nat.mul_sub]; exact Nat.dvd_sub (Nat.dvd_trans hd hN) hj
  have ha := jointRatio L l hd hk hj (by rw [← Nat.mul_add,Nat.sub_add_cancel hi]; exact hN)
  have z := (ha.mul (chooseRatio L l hd hj hM)).left ((-1:Int)^(n-i))
  unfold U alt
  rw [← Nat.mul_sub,oddSign L]
  simp only [Int.mul_assoc] at z ⊢
  exact z

theorem scaleOne (L : Level p (p^(r+1))) (hn : p^r ∣ n) (hm : (↑(p^r):Int) ∣ M) :
    Mod (cube ↑(p^(r+1))) (B (p*M) 1 (p*n) (-4)) (B M 1 n (-4)) := by
  have hN : p^(r+1) ∣ p*n := by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) hn
  have hM : (↑(p^(r+1)):Int) ∣ p*M := by
    rw [Nat.pow_succ,Nat.mul_comm,Int.natCast_mul]
    exact Int.mul_dvd_mul (Int.dvd_refl _) hm
  exact stepOneReduction L hN M (fun _ => Uchange L hN hM) (fun _ => scaleU L hn hm)

theorem scaleTower (s : Nat) (H : ∀ {p r n : Nat} {M : Int}, Level p (p^(r+1)) →
    p^r ∣ n → (↑(p^r):Int) ∣ M →
    Mod (cube ↑(p^(r+1))) (B (p*M) s (p*n) (-4)) (B M s n (-4))) : Tower s (-4) := by
  intro m p n r hp hb _ hr
  cases r with
  | zero => exact False.elim (Nat.not_le_of_gt (Nat.succ_pos _) hr)
  | succ r =>
    rw [modulus,Nat.succ_sub_one]
    have e : n*p^(r+1) = p*(n*p^r) := by rw [Nat.pow_succ]; ac_rfl
    unfold v
    rw [e,Int.natCast_mul p,Int.mul_left_comm m]
    exact H (level hp hb r) (Nat.dvd_mul_left _ _)
      (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _)) (Int.dvd_mul_left _ _))

theorem stepOneTower : Tower 1 (-4) := scaleTower 1 scaleOne
end Bala
#print axioms Bala.stepOneTower
#print axioms Bala.closeIndex
#print axioms Bala.scaleU
#print axioms Bala.scaleOne
#print axioms Bala.scaleTower
