/-
SPDX-License-Identifier: Apache-2.0
Adapted from Yan et al., matrix_completion_verification.zip, GrowingRank/
DegreeParameters, CertificateEvents, OriginalRecovery, ManuscriptOriginalTheorem and ManuscriptAudit.
https://github.com/AI45Lab/Cryptography/tree/main/matrix-completion
Changes: retain exponent 3/4, set d = 257^4, propagate C = 88d through
all three recovery bounds and expose numerical constants. License in
LICENSE-matrix-completion.txt. No change to the upstream declarations.
-/
import GrowingRank.ManuscriptAudit

namespace MatrixCompletion.Manuscript.Tighter
abbrev newConstant : ℝ := 383897395288
end MatrixCompletion.Manuscript.Tighter

namespace MatrixCompletion.Manuscript.Tighter
open Moments
noncomputable section

open private order_root_le_two from GrowingRank.DegreeParameters

theorem integer_gate :
    256^3 < (65536:ℕ)*(256+2) ∧
    257^3 = (65536:ℕ)*(257+2)+769 ∧
    88*257^4 = (383897395288:ℕ) ∧ 4*383897395288 = (1535589581152:ℕ) := by
  norm_num

theorem batch_contraction {a s h : ℝ} (ha : 0<a) (hs : 4 ≤ s)
    (rate : (4362470401:ℝ)*a*s ≤ h) : 1024*batchScale a s h ≤ 1/64 := by
  let d := (4362470401:ℝ) -- 257^4
  have dp : 0<d := by dsimp [d]; positivity
  have sp : 0<s := by linarith
  have hp : 0<h := lt_of_lt_of_le (by positivity) rate
  have var : Real.sqrt (s*a/h) ≤ 1/66049 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, (div_le_iff₀ hp).mpr ?_⟩
    norm_num at rate ⊢
    linarith
  let z := 1-1/s
  have threeQuarters : 3/4 ≤ z := by
    have bound := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) (by linarith : 4 ≤ s)
    dsimp [z]; linarith
  have ratio : a/h ≤ 1/(d*s) := (div_le_div_iff₀ hp (mul_pos dp sp)).mpr (by dsimp [d]; linarith only [rate])
  have jump : s*(a/h)^z ≤ 2*(1/16974593) := by
    have eq : s*(1/(d*s))^z = s^(1/s)*d^(-z) := by
      rw [one_div,Real.inv_rpow (mul_pos dp sp).le,← Real.rpow_neg (mul_pos dp sp).le,Real.mul_rpow dp.le sp.le]
      have same : s*s^(-z) = s^(1/s) := by rw [mul_comm s,← Real.rpow_add_one sp.ne']; congr 1; dsimp [z]; ring
      rw [← same]; ring
    have dd : d^(-z) ≤ 1/16974593 := by
      calc _ ≤ d^(-(3/4:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num [d]) (neg_le_neg threeQuarters)
        _ = _ := by
          rw [Real.rpow_neg dp.le, show d = (257:ℝ)^4 by norm_num [d],
            ← Real.rpow_natCast (257:ℝ) 4, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 257),
            show ((4:ℕ):ℝ)*(3/4) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          norm_num
    calc _ ≤ s*(1/(d*s))^z := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ha.le hp.le) ratio (by linarith)) sp.le
      _ = _ := eq
      _ ≤ _ := mul_le_mul (order_root_le_two hs) dd (Real.rpow_nonneg dp.le _) (by norm_num)
  change 1024*(Real.sqrt (s*a/h)+s*(a/h)^z) ≤ _
  linarith

theorem new_degree_parameters {n m j : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (mass : 1 ≤ (n:ℝ)^2*a) (size : (383897395288:ℝ)*(n:ℝ)^2*a*Real.log (2*n) ≤ m)
    (hj : 0 < j) (hk : j ≤ depth n) :
    j ≤ m ∧ 4 ≤ degreeOrder (depth n) j ∧
    1024*batchScale a (degreeOrder (depth n) j) (density n (m/j)) ≤ 1/64 := by
  let d := (4362470401:ℝ) -- 257^4
  let K := depth n
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have jr : 0 < (j:ℝ) := by exact_mod_cast hj
  have lg : 1 ≤ Real.log (2*n) := by
    have dim : (4:ℝ) ≤ 2*n := by exact_mod_cast (by omega : 4≤2*n)
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) dim
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have top : (K:ℝ) ≤ 11*Real.log (2*n) := by
    have h := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ)≤10) (by linarith : 0≤Real.log (2*n)))
    change (⌈10*Real.log (2*n)⌉₊:ℝ) ≤ _
    linarith
  have budget : 8*d*(n:ℝ)^2*a*K ≤ m := by
    refine le_trans (mul_le_mul_of_nonneg_left top (by dsimp [d]; positivity)) ?_
    dsimp [d]
    norm_num at size ⊢
    nlinarith only [size,mul_nonneg (mul_nonneg (sq_nonneg (n:ℝ)) ha.le) (by linarith : 0≤Real.log (2*n))]
  have big : 1 ≤ 8*d*(n:ℝ)^2*a := by
    norm_num [d]
    nlinarith only [mass]
  have fits : K ≤ m := by exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) K) big).trans budget
  have jm := hk.trans fits
  let b := m/j
  have bp : 0<b := Nat.div_pos jm hj
  have round : m ≤ 2*(j*b) := by
    have h := Nat.div_add_mod m j
    have hmod := Nat.mod_lt m hj
    have prod : j ≤ j*b := Nat.le_mul_of_pos_right _ bp
    change j*b + m%j=m at h
    omega
  have order : 4 ≤ degreeOrder K j := (le_div_iff₀ jr).mpr (by exact_mod_cast (Nat.mul_le_mul_left 4 hk))
  refine ⟨jm,order,batch_contraction ha order ?_⟩
  change d*a*(4*(K:ℝ)/j) ≤ (b:ℝ)/(n:ℝ)^2
  rw [le_div_iff₀ (sq_pos_of_pos np)]
  have compare : (m:ℝ) ≤ 2*((j:ℝ)*b) := by exact_mod_cast round
  field_simp
  linarith only [budget,compare]

end
end MatrixCompletion.Manuscript.Tighter

namespace MatrixCompletion.Manuscript.Tighter
open Finset Matrix Moments
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n r m k : ℕ} {M : Mat n n}
local notation "E" => Entry n n

open private order_ratio from GrowingRank.CertificateEvents

theorem new_Y_tail (S : CompactSVD M r) {μ : ℝ} (hn : 2≤n) (hr : 0<r) (hμ : 1≤μ)
    (upper : μ*r/n ≤ 1) (inc : Incoherent S μ) (mass : 1 ≤ (n:ℝ)^2*(μ*r/n))
    (size : (383897395288:ℝ)*(n:ℝ)^2*(μ*r/n)*Real.log (2*n) ≤ m) (hk : k+1 ≤ depth n) :
    (𝔼 w : Fin m → E,if (1/4:ℝ)^(k+1) < ‖tangentPerpProj S (Y S k w)‖ then (1:ℝ) else 0) ≤
      n*(1/16:ℝ)^(4*depth n) := by
  let a := μ*r/n
  let s := degreeOrder (depth n) (k+1)
  let B := 1024*batchScale a s (density n (m/(k+1)))
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨fits,hs,contract⟩ := new_degree_parameters hn ha mass size (Nat.succ_pos k) hk
  have hp := density_pos (by omega : 0<n) (Nat.div_pos fits (Nat.succ_pos k))
  have bn : 0≤B := by
    have sp : 0 < s := by change 4 ≤ s at hs; linarith
    dsimp [B,batchScale]; positivity
  change 4 ≤ s at hs
  have cap := (original_degree_moments S hn hr fits hμ upper inc hs).2
  have moment : (𝔼 w : Fin m → E,‖tangentPerpProj S (Y S k w)‖^s) ≤ (n:ℝ)*(((1/64:ℝ)^s)^(k+1)) :=
    cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg bn _) (Real.rpow_le_rpow bn contract (by linarith)) _) np.le)
  refine (finite_markov (fun w : Fin m → E => ‖tangentPerpProj S (Y S k w)‖) (fun _ => norm_nonneg _)
    (by positivity : 0<(1/4:ℝ)^(k+1)) (by linarith : 0 ≤ s)).trans ?_
  refine (div_le_div_of_nonneg_right moment (Real.rpow_nonneg (by positivity) s)).trans_eq ?_
  rw [mul_div_assoc,order_ratio (K:=depth n) (Nat.succ_pos k)]

theorem new_terminal_tail (S : CompactSVD M r) {μ : ℝ} (hn : 2≤n) (hr : 0<r) (hμ : 1≤μ)
    (upper : μ*r/n ≤ 1) (inc : Incoherent S μ) (mass : 1 ≤ (n:ℝ)^2*(μ*r/n))
    (size : (383897395288:ℝ)*(n:ℝ)^2*(μ*r/n)*Real.log (2*n) ≤ m) :
    (𝔼 w : Fin m → E,if (n:ℝ)⁻¹^3/8 < frobeniusNorm (W S (depth n) w) then (1:ℝ) else 0) ≤
      (2:ℝ)^12*n^14*(1/64:ℝ)^(4*depth n) := by
  let K := depth n
  let a := μ*r/n
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ha : 0<a := by dsimp [a]; positivity
  have pos : 0<K := Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1<2*n))))
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have hj' : K = j+1 := hj
  have hK : degreeOrder K K=4 := by dsimp [degreeOrder]; field_simp [show (K:ℝ)≠0 by exact_mod_cast pos.ne']
  obtain ⟨fits,_,small⟩ := new_degree_parameters hn ha mass size pos (le_refl K)
  change 1024*batchScale a (degreeOrder K K) (density n (m/K)) ≤ 1/64 at small
  rw [hK] at small
  have jfits : j+1 ≤ m := by rw [← hj']; exact fits
  have raw := (original_degree_moments S hn hr jfits hμ upper inc (by norm_num : (4:ℝ)≤4)).1
  change (𝔼 w : Fin m → E,(residualSize a 4 (W S (j+1) w))^(4:ℝ)) ≤
    ((1024*batchScale a 4 (density n (m/(j+1))))^(4:ℝ))^(j+1) at raw
  rw [← hj'] at raw
  norm_num only [Real.rpow_ofNat] at raw
  have hp := density_pos (by omega : 0<n) (Nat.div_pos fits pos)
  have bn : 0≤1024*batchScale a 4 (density n (m/K)) := by dsimp [batchScale]; positivity
  have cap := raw.trans (pow_le_pow_left₀ (pow_nonneg bn _) (pow_le_pow_left₀ bn small 4) K)
  rw [← pow_mul] at cap
  have frob := expect_le_expect (s:=univ) (fun w : Fin m → E => fun _ => frobenius_fourth (by omega : 0<n) ha upper (W S K w))
  rw [← mul_expect] at frob
  have mark := finite_markov (fun w : Fin m → E => frobeniusNorm (W S K w)) (fun _ => Real.sqrt_nonneg _)
    (by positivity : 0<(n:ℝ)⁻¹^3/8) (by norm_num : (0:ℝ)≤4)
  norm_num only [Real.rpow_ofNat] at mark
  refine mark.trans ((div_le_div_of_nonneg_right (frob.trans (mul_le_mul_of_nonneg_left cap (sq_nonneg _))) (by positivity)).trans_eq ?_)
  change _ = (2:ℝ)^12*n^14*(1/64:ℝ)^(4*K)
  field_simp
  ring

end
end MatrixCompletion.Manuscript.Tighter

namespace MatrixCompletion.Manuscript.Tighter
open Finset Matrix Moments
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n r m : ℕ} {M : Mat n n}
local notation "E" => Entry n n

theorem new_iid_failure (S : CompactSVD M r) {μ : ℝ} (hn : 2≤n) (hr : 0<r) (hμ : 1≤μ)
    (upper : μ*r/n≤1) (inc : Incoherent S μ) (size : newConstant*μ*n*r*Real.log (2*n) ≤ m) :
    iidMean (failure M) m ≤ (n:ℝ)⁻¹^3/2 := by
  let a := μ*r/n
  let K := depth n
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha : 0<a := by dsimp [a]; positivity
  have logp : 0 < Real.log (2*n) := Real.log_pos (by linarith)
  have kp : 0<K := Nat.ceil_pos.mpr (mul_pos (by norm_num) logp)
  have eq : (n:ℝ)^2*a = μ*r*n := by dsimp [a]; field_simp
  have mass : 1 ≤ (n:ℝ)^2*a := by
    rw [eq]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hμ rr) (by linarith)
  have rate : (383897395288:ℝ)*(n:ℝ)^2*a*Real.log (2*n) ≤ m := by
    calc _ = (383897395288:ℝ)*((n:ℝ)^2*a)*Real.log (2*n) := by ring
      _ = newConstant*μ*n*r*Real.log (2*n) := by
        rw [eq,show newConstant=(383897395288:ℝ) from rfl]; ring
      _ ≤ _ := size
  have fits := (new_degree_parameters hn ha mass rate kp (le_refl K)).1
  have mp : 0 < m := kp.trans_le fits
  let : NeZero m := ⟨mp.ne'⟩
  let risk (k : ℕ) (w : Fin m → E) : ℝ := if (1/4:ℝ)^(k+1) < ‖tangentPerpProj S (Y S k w)‖ then 1 else 0
  let last (w : Fin m → E) : ℝ := if (n:ℝ)⁻¹^3/8 < frobeniusNorm (W S K w) then 1 else 0
  let tangent (w : Fin m → E) : ℝ := if tangentBad S w then 1 else 0
  have nn k w : 0 ≤ risk k w := by dsimp [risk]; split <;> norm_num
  have nl w : 0 ≤ last w := by dsimp [last]; split <;> norm_num
  have nt w : 0 ≤ tangent w := by dsimp [tangent]; split <;> norm_num
  have point (w : Fin m → E) : failure M (observed w) ≤ (∑ k ∈ range K,risk k w)+last w+tangent w := by
    have sum0 : 0 ≤ ∑ k ∈ range K,risk k w := sum_nonneg fun k _ => nn k w
    by_cases recover : UniqueRecovery (observed w) M
    · rw [failure,ite_eq_left recover]
      linarith only [sum0,nl w,nt w]
    rw [failure,ite_eq_right recover]
    by_cases bad : ∃ k ∈ range K,(1/4:ℝ)^(k+1)<‖tangentPerpProj S (Y S k w)‖
    · obtain ⟨k,hk,h⟩ := bad
      have one := single_le_sum (f:=fun k => risk k w) (fun k _ => nn k w) hk
      change risk k w ≤ ∑ j ∈ range K,risk j w at one
      rw [show risk k w=1 from ite_eq_left h] at one
      linarith only [one,nl w,nt w]
    by_cases tail : (n:ℝ)⁻¹^3/8 < frobeniusNorm (W S K w)
    · rw [show last w=1 from ite_eq_left tail]
      linarith only [sum0,nt w]
    by_cases tang : tangentBad S w
    · rw [show tangent w=1 from ite_eq_left tang]
      linarith only [sum0,nl w]
    exact False.elim (recover (recovery_from_residual S w hn tang _ _ (approximate_support S K w)
      (approximate_interpolation S K w fits) (approximate_spectral S K w (fun k hk =>
        le_of_not_gt fun h => bad ⟨k,mem_range.mpr hk,h⟩)) (le_of_not_gt tail)))
  have all := expect_le_expect (s:=univ) (fun w _ => point w)
  simp only [expect_add_distrib,expect_sum_comm] at all
  have degrees : (∑ k ∈ range K,𝔼 w,risk k w) ≤ (K:ℝ)*n*(1/16:ℝ)^(4*K) := by
    calc _ ≤ ∑ _k ∈ range K,(n:ℝ)*(1/16:ℝ)^(4*K) := sum_le_sum fun k hk =>
            new_Y_tail S hn hr hμ upper inc mass rate (by simpa [Nat.succ_le_iff] using mem_range.mp hk)
      _ = _ := by simp [mul_assoc]
  have lastB : (𝔼 w,last w) ≤ (2:ℝ)^12*n^14*(1/64:ℝ)^(4*K) := new_terminal_tail S hn hr hμ upper inc mass rate
  have numeric := degree_failure_budget hn
  have simple : 96*(n:ℝ)^2*a*Real.log (2*n) ≤ m := by
    refine le_trans ?_ rate
    gcongr
    norm_num
  have tangB : (𝔼 w,tangent w) ≤ (n:ℝ)⁻¹^3/4 := tangent_failure_budget S hn mp ha inc simple
  change (K:ℝ)*n*(1/16:ℝ)^(4*K) + (2:ℝ)^12*n^14*(1/64:ℝ)^(4*K) ≤ _ at numeric
  change (𝔼 w : Fin m → E,failure M (observed w)) ≤ _
  linarith only [all,degrees,lastB,numeric,tangB]

end
end MatrixCompletion.Manuscript.Tighter

namespace MatrixCompletion.Manuscript.Tighter
open Finset Matrix
open scoped BigOperators Classical
noncomputable section
variable {n r : ℕ} {M : Mat n n}

private theorem new_fixed_failure (S : CompactSVD M r) {μ : ℝ} (hn : 2≤n) (hr : 0<r) (hμ : 1≤μ)
    (upper : μ*r/n≤1) (inc : Incoherent S μ) {m : ℕ} (fit : m≤n*n)
    (size : min ⌈newConstant*μ*n*r*Real.log (2*n)⌉₊ (n*n) ≤ m) :
    fixedMean (failure M) m ≤ (n:ℝ)⁻¹^3/2 := by
  let : NeZero n := ⟨by omega⟩
  rcases min_le_iff.mp size with low | full
  · have cmp := fixed_le_iid (failure_antitone M) (by simpa [Entry] using fit)
    exact cmp.trans (new_iid_failure S hn hr hμ upper inc (Nat.ceil_le.mp low))
  · have eq : m = Fintype.card (Entry n n) := by simpa [Entry] using Nat.le_antisymm fit full
    rw [eq,fixed_full]
    simp [failure,uniqueRecovery_univ]
    positivity

private theorem new_bernoulli (S : CompactSVD M r) {μ p : ℝ} (hn : 2≤n) (hr : 0<r) (hμ : 1≤μ)
    (upper : μ*r/n≤1) (inc : Incoherent S μ) (hp : 0≤p) (hp₁ : p≤1)
    (rate : min 1 (4*newConstant*μ*r*Real.log (2*n)/n)≤p) :
    1-(n:ℝ)⁻¹^3 ≤ successProbability p M := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  rcases min_le_iff.mp rate with full | sufficesP
  · have eq := le_antisymm hp₁ full
    rw [eq,successProbability,eventProbability_one _ (uniqueRecovery_univ M)]
    linarith [show 0≤(n:ℝ)⁻¹^3 by positivity]
  let u := newConstant*μ*n*r*Real.log (2*n)
  let expectedCount := ((n*n:ℕ):ℝ)*p
  let j := ⌈u⌉₊
  have lg : 1≤Real.log (2*n) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) (by exact_mod_cast (by omega : 4 ≤ 2*n) : (4:ℝ)≤2*n)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have prod : (1:ℝ) ≤ μ*(n:ℝ)*r := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hμ (by exact_mod_cast (by omega : 1≤n))) (by exact_mod_cast hr)
  have big : 12*Real.log (2*n) ≤ u := by
    have c : (12:ℝ) ≤ newConstant := by norm_num [newConstant]
    have h := mul_le_mul c prod (by norm_num) (by norm_num [newConstant])
    dsimp [u]
    nlinarith only [mul_le_mul_of_nonneg_right h (by linarith : 0≤Real.log (2*n))]
  have u1 : 1≤u := by linarith
  have cap : 4*u ≤ expectedCount := by
    have h := (div_le_iff₀ np).mp sufficesP
    have mult := mul_le_mul_of_nonneg_right h np.le
    dsimp [u,expectedCount]; push_cast; linarith only [mult]
  have threshold : (j:ℝ) ≤ expectedCount/2 := by
    have hj : (j:ℝ)<u+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have fits : j ≤ n*n := by
    have countBound : expectedCount ≤ ((n*n:ℕ):ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hp₁
    exact_mod_cast (show (j:ℝ) ≤ ((n*n:ℕ):ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) (n*n)])
  have fixed := new_fixed_failure S hn hr hμ upper inc fits
    (show min ⌈newConstant*μ*n*r*Real.log (2*n)⌉₊ (n*n) ≤ j from min_le_left ..)
  have count := binomial_half hp hp₁ threshold
  have expBound : Real.exp (-expectedCount/8) ≤ (n:ℝ)⁻¹^3/2 := by
    calc _ ≤ Real.exp (-(6*Real.log (2*n))) := Real.exp_le_exp.mpr (by linarith)
      _ = (2*(n:ℝ))⁻¹^6 := by
        rw [show (6:ℝ)*Real.log (2*n) = (6:ℕ)*Real.log (2*n) by norm_num,Real.exp_neg,Real.exp_nat_mul,
          Real.exp_log (by positivity),inv_pow]
      _ ≤ _ := by
        rw [inv_pow,inv_pow]; field_simp
        nlinarith [one_le_pow₀ (by exact_mod_cast (by omega : 1≤n) : (1:ℝ)≤n) (n:=3)]
  have bridge := bernoulli_via_fixed hp hp₁ (failure M) (fun A => by unfold failure; split <;> norm_num)
    (fun A => by unfold failure; split <;> norm_num) (failure_antitone M) j
  rw [bernoulli_failure] at bridge
  change _ ≤ Real.exp (-expectedCount/8) at count
  linarith only [bridge,fixed,count,expBound]

theorem recovery {n r : ℕ} {M : Mat n n} (S : CompactSVD M r) {μ : ℝ}
    (hn : 2≤n) (hr : 0<r) (inc : Incoherent S μ) (lower : (r:ℝ)/n ≤ μ*r/n) (upper : μ*r/n≤1) :
    (∀ m : ℕ, newConstant*μ*n*r*Real.log (2*n) ≤ m →
      1-(n:ℝ)⁻¹^3 ≤ iidMean (recovered M) m) ∧
    (∀ m : ℕ, m≤n*n → min ⌈newConstant*μ*n*r*Real.log (2*n)⌉₊ (n*n) ≤ m →
      1-(n:ℝ)⁻¹^3 ≤ fixedMean (recovered M) m) ∧
    (∀ p : ℝ, 0≤p → p≤1 → min 1 (4*newConstant*μ*r*Real.log (2*n)/n) ≤ p →
      1-(n:ℝ)⁻¹^3 ≤ successProbability p M) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hμ : 1≤μ := by have h := (div_le_div_iff_of_pos_right np).mp lower; nlinarith
  have nn : 0 ≤ (n:ℝ)⁻¹^3 := by positivity
  refine ⟨?_,?_,fun _ => new_bernoulli S hn hr hμ upper inc⟩
  · intro m size
    rw [iid_success_probability (by omega)]
    linarith only [new_iid_failure S hn hr hμ upper inc size,nn]
  · intro m fit size
    rw [fixed_success_probability fit]
    linarith only [new_fixed_failure S hn hr hμ upper inc fit size,nn]

end
end MatrixCompletion.Manuscript.Tighter

#print axioms MatrixCompletion.Manuscript.Tighter.recovery
#check MatrixCompletion.Manuscript.Tighter.recovery

open Lean

-- Follow the proof back to the new bound and the original single-batch estimate.
run_cmd do
  let root := ``MatrixCompletion.Manuscript.Tighter.recovery
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let used ← collectAxioms root
  unless used.all allowed.contains do throwError "Unexpected axioms {used}"
  let env ← getEnv
  let mut pending := #[root]
  let mut visited : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    if let some idx := env.getModuleIdxFor? name then
      unless Name.isPrefixOf `GrowingRank env.header.modules[idx.toNat]!.module do continue
    let some decl := env.find? name | throwError "Missing declaration {name}"
    for child in decl.getUsedConstantsAsSet do
      pending := pending.push child
  for name in #[``MatrixCompletion.Manuscript.Tighter.batch_contraction,
      ``MatrixCompletion.Manuscript.Tighter.new_degree_parameters,
      ``MatrixCompletion.Manuscript.Moments.batch_at_1024,
      ``MatrixCompletion.Manuscript.tangent_chernoff,
      ``MatrixCompletion.Manuscript.exact_certificate_unique] do
    unless visited.contains name do throwError "Missing dependency {name}"
  for name in #[``MatrixCompletion.Manuscript.degree_parameters,
      ``MatrixCompletion.Manuscript.original_iid_failure,
      ``MatrixCompletion.Manuscript.manuscript_theorem] do
    if visited.contains name then throwError "Unexpected dependency {name}"
  logInfo "Recovery uses the revised contraction and the original single-batch estimate."
