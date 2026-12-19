import Dirichlet
import Rankin
import Factor
import Cheb
import Moment

/- An explicit order bound by a multiplicative majorant for each least prime. -/
open Nat Finset
noncomputable section
namespace Erdos1073

def pool (p : ℕ) :=
  ((range p).biUnion fun n => (n ! + 1).primeFactors).filter (p ≤ ·)

theorem pool_spec {p q : ℕ} (h : q ∈ pool p) : p ≤ q ∧ q.Prime := by
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  obtain ⟨n,_,hn⟩ := mem_biUnion.mp hm
  exact ⟨hp, Nat.prime_of_mem_primeFactors hn⟩

theorem card_pool {p : ℕ} (hp : 2 ≤ p) : #(pool p) ≤ p^2 := by
  unfold pool
  apply (card_filter_le _ _).trans
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _n ∈ range p, p := by
      refine sum_le_sum fun n hn => ?_
      rcases Nat.eq_zero_or_pos n with rfl|hn'
      · have h0 := factorial_prime_count (n:=1) (by decide)
        rw [show (0 ! + 1) = (1 ! + 1) by rfl]
        exact h0.trans (by omega)
      · exact (factorial_prime_count hn').trans (mem_range.mp hn).le
    _ = _ := by simp [sq]

theorem pool_witness {u n q : ℕ} (hu : 1 < u) (h : u ∣ n ! + 1)
    (hq : q.Prime) (hd : q ∣ u) : q ∈ pool u.minFac :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨n,mem_range.mpr (Erdos1073Partial.lt_minFac (by omega) h),
    Nat.mem_primeFactors.mpr ⟨hq,hd.trans h,by omega⟩⟩,Nat.minFac_le_of_dvd hq.two_le hd⟩

theorem cover {α β : Type} [Nonempty β] [DecidableEq β] (a : Finset α) (b : Finset β)
    (f : α → ℝ) (g : β → ℝ) (h : β → α)
    (hn : ∀ z, 0 ≤ g z) (hc : ∀ x ∈ a, ∃ z ∈ b, h z = x ∧ f x ≤ g z) :
    ∑ x ∈ a, f x ≤ ∑ z ∈ b, g z := by
  choose! j hj he hw using hc
  have hi : Set.InjOn j (a : Set α) := by
    intro x hx y hy e
    exact (he x hx).symm.trans ((congrArg h e).trans (he y hy))
  calc
    _ ≤ ∑ x ∈ a, g (j x) := sum_le_sum hw
    _ = ∑ z ∈ a.image j, g z := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hj) (fun z _ _ => hn z)

def mid (x p : ℕ) := (range x).filter fun m => m ∈ factoredNumbers (pool p)
def ends (x p m : ℕ) := (pool p).filter fun q => q ≤ x / (p*m)
def weight (m q : ℕ) : ℝ := 1000 * (3/2:ℝ)^m.primeFactorsList.length * (Real.log q)^2

theorem sum_cover (x : ℕ) :
    ∑ u ∈ sectionOf Good x, (Real.log u)^2 ≤
      ∑ p ∈ x.primesLE, ∑ m ∈ mid x p, ∑ q ∈ ends x p m, weight m q := by
  let b : Finset (Σ _p : ℕ, Σ _m : ℕ, ℕ) := x.primesLE.sigma fun p =>
    (mid x p).sigma fun m => ends x p m
  let g := fun z : (Σ _p : ℕ, Σ _m : ℕ, ℕ) => weight z.2.1 z.2.2
  have eq : ∑ z ∈ b, g z =
      ∑ p ∈ x.primesLE, ∑ m ∈ mid x p, ∑ q ∈ ends x p m, weight m q := by
    unfold b g
    rw [sum_sigma]
    simp_rw [sum_sigma]
  rw [← eq]
  refine cover _ _ _ _ (fun z => z.1*z.2.1*z.2.2) (by intro z; unfold g weight; positivity) ?_
  intro u hu
  obtain ⟨hlt, h1, hn, n, hd⟩ := mem_section.mp hu
  obtain ⟨p,q,m,rfl,hp,hq,eu,hw⟩ := peel h1 hn
  have up : 0 < u := by omega
  have pd : u.minFac ∣ u := Nat.minFac_dvd u
  have md : m ∣ u := ⟨u.minFac*q,eu.trans (by ring)⟩
  have qd : q ∣ u := ⟨u.minFac*m,eu.trans (by ring)⟩
  have hp' := hp.pos
  have hm := Nat.pos_of_dvd_of_pos md up
  refine ⟨⟨u.minFac,m,q⟩,mem_sigma.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd up pd).trans hlt.le,hp⟩,mem_sigma.mpr ⟨?_,?_⟩⟩,eu.symm,hw⟩
  · exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd up md).trans_lt hlt),
      mem_factoredNumbers'.mpr fun r hr hrd => pool_witness h1 hd hr (hrd.trans md)⟩
  · refine mem_filter.mpr ⟨pool_witness h1 hd hq qd,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
    exact ((mul_comm _ _).trans eu.symm).le.trans hlt.le

theorem from_moment (x : ℕ) (hx : 2 ≤ x) (C : ℝ)
    (h : ∑ u ∈ sectionOf Good x, (Real.log u)^2 ≤ C * x * Real.log x) :
    (#(sectionOf Good x) : ℝ) ≤ (2 + 4*C) * x / Real.log x := by
  let A := sectionOf Good x
  let B := A.filter (fun n => x < n*n)
  have sub : A ⊆ Icc 1 x.sqrt ∪ B := by
    intro n hn
    by_cases h' : x < n*n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h'⟩)
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_section.mp hn).2.1.le,Nat.le_sqrt.mpr (by omega)⟩)
  have card : (#A:ℝ) ≤ (x.sqrt:ℝ) + #B := by
    have h' := (card_le_card sub).trans (card_union_le _ _)
    rw [Nat.card_Icc] at h'
    exact_mod_cast (show #A ≤ x.sqrt + #B by omega)
  have xx : 1 < (x:ℝ) := by exact_mod_cast hx
  have lp := Real.log_pos xx
  have high : (#B:ℝ) * (Real.log x)^2 ≤ 4 * (C * x * Real.log x) := by
    calc
      _ = ∑ _ ∈ B, (Real.log x)^2 := by simp
      _ ≤ ∑ u ∈ B, 4 * (Real.log u)^2 := by
        refine sum_le_sum fun u hu => ?_
        have hu' : (x:ℝ) < (u:ℝ)^2 := by
          rw [sq]; exact_mod_cast (mem_filter.mp hu).2
        have hh := Real.log_le_log (by linarith) hu'.le
        rw [Real.log_pow] at hh
        norm_num at hh
        nlinarith
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun u _ _ => sq_nonneg _)).trans h) (by norm_num)
  have small : (x.sqrt:ℝ) * Real.log x ≤ 2 * x := by
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hl := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by positivity)] at hl
    have hb : (x.sqrt:ℝ) ≤ Real.sqrt x := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      rw [sq]; exact_mod_cast Nat.sqrt_le x
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (x:ℝ))]
  have bh : (#B:ℝ) * Real.log x ≤ 4*C*x := by
    apply le_of_mul_le_mul_right _ lp
    linarith
  apply (le_div_iff₀ lp).mpr
  change (#A:ℝ) * _ ≤ _
  linarith [mul_le_mul_of_nonneg_right card lp.le]

theorem pool_sum {p : ℕ} (hp : 2 ≤ p) : (∑ q ∈ pool p, (1:ℝ) / q) ≤ 5 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  let A := (pool p).filter (fun q => q ≤ p^2)
  let B := (pool p).filter (fun q => ¬q ≤ p^2)
  have sa : (∑ q ∈ A, (1:ℝ)/q) ≤ 4 := by
    apply le_of_mul_le_mul_left _ (Real.log_pos hp1)
    rw [mul_sum]
    calc
      _ ≤ ∑ q ∈ A, Real.log q / q := by
        refine sum_le_sum fun q hq => ?_
        have pq := (pool_spec (mem_filter.mp hq).1).1
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (Real.log_le_log hp0 (by exact_mod_cast pq)) (by positivity)
      _ ≤ ∑ q ∈ (p^2).primesLE, Real.log q / q := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ =>
          div_nonneg (Real.log_natCast_nonneg _) (by positivity))
        intro q hq
        exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hq).2,(pool_spec (mem_filter.mp hq).1).2⟩
      _ ≤ 2 * Real.log (↑(p^2:ℕ)) := mertens _ (by nlinarith)
      _ = _ := by rw [Nat.cast_pow, Real.log_pow]; norm_num; ring
  have sb : (∑ q ∈ B, (1:ℝ)/q) ≤ 1 := by
    calc
      _ ≤ #B • ((1:ℝ)/(p:ℝ)^2) := by
        refine sum_le_card_nsmul _ _ _ ?_
        intro q hq
        have hlt : p^2 < q := lt_of_not_ge (mem_filter.mp hq).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlt.le)
      _ ≤ _ := by
        rw [nsmul_eq_mul,← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),one_mul]
        exact_mod_cast (show #B ≤ p^2 from (card_filter_le _ _).trans (card_pool hp))
  rw [← sum_filter_add_sum_filter_not (pool p) (fun q => q ≤ p^2)]
  exact (add_le_add sa sb).trans (by norm_num)

theorem ends_bound {p : ℕ} (hp : p.Prime) (x m : ℕ) :
    (∑ q ∈ ends x p m, weight m q) ≤
      (1000000 * x * (Real.log p / p)) * ((3/2:ℝ)^m.primeFactorsList.length / m) := by
  have hc := cap p (x/(p*m)) hp.two_le (ends x p m)
    (fun q hq => ⟨(pool_spec (mem_filter.mp hq).1).2,(mem_filter.mp hq).2⟩)
    ((card_filter_le _ _).trans (card_pool hp.two_le))
  unfold weight
  rw [← mul_sum]
  calc
    _ ≤ 1000 * (3/2:ℝ)^m.primeFactorsList.length * (1000 * ↑(x/(p*m)) * Real.log p) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 1000 * (3/2:ℝ)^m.primeFactorsList.length * (1000 * ((x:ℝ)/↑(p*m)) * Real.log p) := by
      have h := Real.log_natCast_nonneg p
      gcongr; exact Nat.cast_div_le
    _ = _ := by rw [Nat.cast_mul]; simp only [div_eq_mul_inv,mul_inv]; ring

theorem mid_bound {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (∑ m ∈ mid x p, ∑ q ∈ ends x p m, weight m q) ≤
        (1000000 * x * Real.exp 30) * (Real.log p / p) := by
  have h := moment (pool p) (mid x p) (fun _ h => (pool_spec h).2) (fun _ h => (mem_filter.mp h).2)
  have hh := h.trans (Real.exp_le_exp.mpr (show 6 * ∑ q ∈ pool p, (1:ℝ)/q ≤ 30 by
    linarith [pool_sum hp.two_le]))
  refine (sum_le_sum (s:=mid x p) (fun m _ => ends_bound hp x m)).trans ?_
  rw [← mul_sum]
  have hn := Real.log_natCast_nonneg p
  exact (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1000000 * x *
    (Real.log p / p))).trans_eq (by ring)

/-- The factorial divisibility count has order at most x/log x. -/
theorem global_upper (x : ℕ) (hx : 2 ≤ x) :
    (#(sectionOf Good x):ℝ) ≤ (2 + 8000000 * Real.exp 30) * x / Real.log x := by
  rw [show 8000000 * Real.exp 30 = 4 * (2000000 * Real.exp 30) by ring]
  apply from_moment x hx
  refine (sum_cover _).trans ?_
  refine (sum_le_sum (s:=x.primesLE) (fun p hp => mid_bound (Nat.mem_primesLE.mp hp).2 x)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mertens x (by omega)) (by positivity :
    (0:ℝ) ≤ 1000000 * x * Real.exp 30)).trans_eq (by ring)

#print axioms global_upper
end Erdos1073
