import Erdos367FromAbc
/-!
Statements from google-deepmind/formal-conjectures, ErdosProblems/935.lean
and 367.lean. Copyright 2026 The Formal Conjectures Authors, Apache-2.0.
-/
open Filter Erdos367 Wave4 Finset
namespace Erdos935

theorem erdos_935.variants.parts_i_of_abc (habc : FCAbc) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  fun _ he _ hl => two_bound habc hl he

theorem erdos_935.variants.parts_iii_of_abc (habc : FCAbc) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  intro ℓ hl
  simp_rw [← Real.rpow_natCast]
  have hℓ : (2:ℝ) ≤ ℓ := by exact_mod_cast hl
  apply decay (u := 2 + 1/2) (by push_cast; linarith)
  exact (two_bound habc (show 1 ≤ ℓ by omega) (by norm_num : (0:ℝ) < 1/2)).mono fun _ h => h.le

/- The Pell unit 19601 + 6930√8 has second coordinate 5 modulo 25.
Taking fifth powers advances the precision one digit at a time. -/
private lemma unit_step (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v : ℕ, u^2 = 8*v^2+1 ∧ u ≡ 1 [MOD 5] ∧ v ≡ 5^k [MOD 5^k*5] := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨19601,6930,by norm_num,by decide,by decide⟩
  | succ k hk ih =>
    obtain ⟨u,v,e,hu,hv⟩ := ih
    have q : 5^k ∣ v := (hv.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl
    have f : 5 ∣ v := (dvd_pow_self 5 (by omega : k ≠ 0)).trans q
    refine ⟨u*(1+96*v^2+1024*v^4), v*(5+160*v^2+1024*v^4), ?_, ?_, ?_⟩
    · rw [mul_pow,e]; ring
    · have zv := Nat.modEq_zero_iff_dvd.mpr f
      simpa using hu.mul (((Nat.ModEq.refl 1).add ((zv.pow 2).mul_left 96)).add
        ((zv.pow 4).mul_left 1024))
    · have dv : 5^(k+1)*5 ∣ v^3 := by
        rw [pow_succ,pow_succ,sq]
        exact mul_dvd_mul (mul_dvd_mul q f) f
      rw [show v*(5+160*v^2+1024*v^4) = v*5 + v^3*(160+1024*v^2) by ring, pow_succ]
      exact ((hv.mul_right' 5).add (Nat.modEq_zero_iff_dvd.mpr (dv.trans (dvd_mul_right _ _))))

private lemma lift (k : ℕ) (hk : 1 ≤ k) :
    ∃ x y : ℕ, x^2 = 8*y^2+1 ∧ x ≡ 3 [MOD 5] ∧ y ≡ 1 [MOD 5] ∧ 5^k ∣ x^2+1 := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨3,1,by norm_num,by decide,by decide,by decide⟩
  | succ k hk ih =>
    obtain ⟨x,y,e,hx,hy,z,hz⟩ := ih
    obtain ⟨u,v,p,hu,hv⟩ := unit_step k hk
    let q := 5^k
    have fq : 5 ∣ q := dvd_pow_self 5 (by omega : k ≠ 0)
    have qv : q ∣ v := (hv.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl
    have fv := Nat.modEq_zero_iff_dvd.mpr (fq.trans qv)
    have su : u ≡ 1 [MOD q*5] := by
      have cp : Nat.Coprime 5 (u+1) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
        (fun dv => (by decide : ¬ 5 ∣ 1+1) (((hu.add_right 1).dvd_iff dvd_rfl).mp dv))
      have cp' : Nat.Coprime (q*5) (u+1) := by rw [show q*5 = 5^(k+1) by rfl]; exact cp.pow_left _
      apply Nat.ModEq.cancel_right_of_coprime cp'.gcd_eq_one
      have dv : q*5 ∣ 8*v^2 := dvd_mul_of_dvd_right (by
        rw [sq]; exact mul_dvd_mul qv (fq.trans qv)) _
      rw [mul_add, ← sq, p, mul_one, one_mul, add_assoc, add_comm 1 u]
      simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right (u+1)
    have iter (i : ℕ) : ∃ a b : ℕ, a^2 = 8*b^2+1 ∧ a ≡ 3 [MOD 5] ∧ b ≡ 1 [MOD 5] ∧
        a^2+1 ≡ x^2+1 + q*(48*i) [MOD q*5] := by
      induction i with
      | zero => exact ⟨x,y,e,hx,hy,by simp; rfl⟩
      | succ i ih =>
        obtain ⟨a,b,g,ha,hb,c⟩ := ih
        refine ⟨u*a+8*v*b, v*a+u*b, ?_, ?_, ?_, ?_⟩
        · calc
            _ = 8*(v*a+u*b)^2 + (u^2*a^2+64*v^2*b^2) - (8*v^2*a^2+8*u^2*b^2) := by
              rw [Nat.sub_eq_of_eq_add' (by ring : 8*(v*a+u*b)^2 + (u^2*a^2+64*v^2*b^2) =
                (8*v^2*a^2+8*u^2*b^2) + (u*a+8*v*b)^2)]
            _ = _ := by rw [p,g]; ring_nf; omega
        · simpa using (hu.mul ha).add ((fv.mul_left 8).mul hb)
        · simpa using (fv.mul ha).add (hu.mul hb)
        · have av : v*b ≡ q [MOD q*5] := (hv.mul_right b).trans (by simpa using hb.mul_left' q)
          have aa : u*a+8*v*b ≡ a+8*q [MOD q*5] := by
            rw [mul_assoc 8]; simpa using (su.mul_right a).add (av.mul_left 8)
          have zz := Nat.modEq_zero_iff_dvd.mpr fq
          have t : 16*a + 64*q ≡ 48 [MOD 5] := by
            simpa using (ha.mul_left 16).add (zz.mul_left 64)
          apply ((aa.pow 2).add_right 1).trans
          rw [show (a+8*q)^2+1 = a^2+1 + q*(16*a+64*q) by ring,
              show x^2+1+q*(48*(i+1)) = x^2+1+q*(48*i) + q*48 by ring]
          exact c.add (t.mul_left' q)
    obtain ⟨a,b,g,ha,hb,c⟩ := iter (3*z)
    refine ⟨a,b,g,ha,hb,?_⟩
    rw [pow_succ]
    apply (c.dvd_iff dvd_rfl).mpr
    rw [hz]
    exact ⟨29*z, by unfold q; ring⟩

private lemma square_le {a n : ℕ} (hn : 0 < n) (h : a^2 ∣ n) : a^2 ≤ B 2 n := by
  have ha := Nat.pos_of_dvd_of_pos h hn
  apply Nat.le_of_dvd (B_pos _ _)
  apply (Nat.factorization_le_iff_dvd ha.ne' (B_pos _ _).ne').mp
  intro p
  have l := (Nat.factorization_le_iff_dvd ha.ne' hn.ne').mpr h p
  rw [fact_B]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at l ⊢
  split <;> omega

private lemma lower (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, C * (n : ℝ)^2 < ((∏ i ∈ Icc n (n+2), B 2 i : ℕ) : ℝ) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C)
  let j := m+N+2
  obtain ⟨x,y,e,_,_,hv⟩ := lift (2*j) (by unfold j; omega)
  let n := 8*y^2
  have h : (5^j)^2 ∣ n+2 := by rw [mul_comm,pow_mul,e] at hv; exact hv
  have l : j < (5^j)^2 := (Nat.lt_two_pow_self).trans_le (by
    rw [← pow_mul]; exact (Nat.pow_le_pow_left (by decide : 2 ≤ 5) j).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have le := l.trans_le (Nat.le_of_dvd (by omega) h)
  have pn : 0 < n := by unfold j at le; omega
  refine ⟨n,by unfold j at le; omega,?_⟩
  have left : n ≤ 2 * B 2 n := by
    have b := square_le (a:=2*y) pn (show (2*y)^2 ∣ n from ⟨2,by unfold n; ring⟩)
    unfold n at *; nlinarith
  have mid : n ≤ B 2 (n+1) := by
    have h1 : n+1 = x^2 := e.symm
    exact (Nat.le_succ n).trans (h1.le.trans (square_le (by omega) (dvd_of_eq h1.symm)))
  have right : m < B 2 (n+2) := (show m ≤ j by unfold j; omega).trans_lt
    (l.trans_le (square_le (by omega) h))
  have small : 2*C < B 2 (n+2) := hm.trans (by exact_mod_cast right)
  rw [show Icc n (n+2) = {n,n+1,n+2} by ext i; simp; omega,prod_insert (by simp),
    prod_pair (by omega)]
  push_cast
  have nl : (n:ℝ) ≤ 2 * (B 2 n:ℝ) := by exact_mod_cast left
  have nm : (n:ℝ) ≤ (B 2 (n+1):ℝ) := by exact_mod_cast mid
  calc
    _ < ((B 2 (n+2) : ℝ)/2) * n^2 := by gcongr; linarith
    _ = (n:ℝ)/2 * (n * (B 2 (n+2):ℝ)) := by ring
    _ ≤ _ := by gcongr; linarith

theorem erdos_935.parts.ii :
    ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) := by
  intro ℓ hl C
  apply ((lower C).and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨h,hn⟩
  apply h.trans_le
  apply Nat.cast_le.mpr
  exact (prod_le_prod_of_subset_of_one_le (Icc_subset_Icc le_rfl (by omega : n+2 ≤ n+ℓ))
    fun i _ _ => B_pos 2 i).trans (Nat.le_of_dvd (B_pos _ _)
      (prod_B_dvd 2 fun _ hi => hn.trans_le (mem_Icc.mp hi).1))

theorem erdos_935.variants.ell_two :
    ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) :=
  erdos_935.parts.ii 2 le_rfl

open Asymptotics in
theorem _root_.Erdos367.erdos_367.parts.ii : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro H
  obtain ⟨C,_,hc⟩ := (H 3 (by decide)).exists_pos
  obtain ⟨n,h,le⟩ := ((lower C).and_eventually hc.bound).exists
  simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (n:ℝ)),
    Nat.abs_cast, show n+3 = (n+2)+1 by omega, Ico_add_one_right_eq_Icc] at le
  exact h.not_ge le

end Erdos935
