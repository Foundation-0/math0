import Gaps
import Rankin
import Incidence

/-!
Dyadic aggregate for visits to -1 and for semiprime divisors.
The block length H and prime scale P are integers, with 2 ≤ H ≤ P.
-/
open Nat Finset
namespace Average

def visits (p : ℕ) := (Ico 1 p).filter (fun n => p ∣ n ! + 1)
def block (P : ℕ) := (Ico P (2 * P)).filter Nat.Prime
def centers (a b p : ℕ) := (visits p).filter fun n =>
  a ≤ n ∧ p ∣ (n-a)! + 1 ∧ p ∣ (n+b)! + 1

theorem visit_data {p n : ℕ} (h : n ∈ visits p) : 1 ≤ n ∧ n < p ∧ p ∣ n ! + 1 := by
  simpa [visits,and_assoc] using h

theorem block_data {P p : ℕ} (h : p ∈ block P) : P ≤ p ∧ p < 2 * P ∧ p.Prime := by
  simpa [block,and_assoc] using h

theorem gap_bounds {H p i j : ℕ} (hh : 2 ≤ H)
    (hi : i ∈ visits p) (hj : j ∈ visits p) (hij : i < j)
    (hbin : i / H = j / H) : 2 ≤ j - i ∧ j - i ≤ H := by
  obtain ⟨hi1,hip,di⟩ := visit_data hi
  obtain ⟨-,hjp,dj⟩ := visit_data hj
  constructor
  · by_contra! h
    have h1 := Incidence.gap_dvd hij di dj
    rw [show j - i = 1 by omega] at h1
    have h2 : p ∣ i := by simpa [Nat.ascFactorial] using h1
    exact (not_le_of_gt hip) (Nat.le_of_dvd hi1 h2)
  · have e1 := Nat.mod_add_div i H
    have e2 := Nat.mod_add_div j H
    rw [hbin] at e1
    have hj' := Nat.mod_lt j (by omega : 0 < H)
    omega

/-- A set containing at most one hit per block. -/
theorem boundary_bound {H P p : ℕ} (hp : p < 2 * P) {T : Finset ℕ}
    (hs : T ⊆ visits p) (h : ∀ i ∈ T, ∀ j ∈ T, i < j → i / H ≠ j / H) :
    #T ≤ 2 * P / H + 1 := by
  refine le_trans ?_ (card_range (2 * P / H + 1)).le
  apply card_le_card_of_injOn (fun i => i / H)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (((visit_data (hs hi)).2.1.trans hp).le)))
  · intro i hi j hj e
    exact le_antisymm (le_of_not_gt (fun hji => h _ hj _ hi hji e.symm))
      (le_of_not_gt (fun hij => h _ hi _ hj hij e))

theorem per_prime {H P p : ℕ} (hh : 2 ≤ H) (hp : p < 2 * P) :
    #(visits p) ≤ 2 * (2 * P / H + 1) +
      ∑ a ∈ Icc 2 H, ∑ b ∈ Icc 2 H, #(centers a b p) := by
  let L := (visits p).filter fun n => ¬ ∃ i ∈ visits p, i < n ∧ i / H = n / H
  let R := (visits p).filter fun n => ¬ ∃ j ∈ visits p, n < j ∧ n / H = j / H
  have hL : #L ≤ 2 * P / H + 1 := by
    apply boundary_bound hp (filter_subset _ _)
    intro i hi j hj hij e
    exact (mem_filter.mp hj).2 ⟨i,(mem_filter.mp hi).1,hij,e⟩
  have hR : #R ≤ 2 * P / H + 1 := by
    apply boundary_bound hp (filter_subset _ _)
    intro i hi j hj hij e
    exact (mem_filter.mp hi).2 ⟨j,(mem_filter.mp hj).1,hij,e⟩
  let C := (Icc 2 H).biUnion (fun a => (Icc 2 H).biUnion (fun b => centers a b p))
  have sub : visits p ⊆ L ∪ R ∪ C := by
    intro n hn
    by_cases hl : ∃ i ∈ visits p, i < n ∧ i / H = n / H
    · by_cases hr : ∃ j ∈ visits p, n < j ∧ n / H = j / H
      · obtain ⟨i,hi,hin,ein⟩ := hl
        obtain ⟨j,hj,hnj,enj⟩ := hr
        refine mem_union_right _ (mem_biUnion.mpr ⟨n-i,mem_Icc.mpr
          (gap_bounds hh hi hn hin ein),mem_biUnion.mpr ⟨j-n,mem_Icc.mpr
          (gap_bounds hh hn hj hnj enj),mem_filter.mpr ⟨hn,by omega,?_,?_⟩⟩⟩)
        · rw [show n - (n-i) = i by omega]
          exact (visit_data hi).2.2
        · rw [show n + (j-n) = j by omega]
          exact (visit_data hj).2.2
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hr⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,hl⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact (card_union_le _ _).trans ((Nat.add_le_add hL hR).trans_eq (two_mul _).symm)
  · exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)


theorem fixed_gaps {P H a b : ℕ} (hhp : H ≤ P)
    (ha : a ∈ Icc 2 H) (hb : b ∈ Icc 2 H) :
    ∑ p ∈ block P, #(centers a b p) ≤ 10 * H^2 := by
  obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
  obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
  apply Gaps.sum_centers ha1 hb1 ha2 hb2
  · intro p hp
    obtain ⟨hl,-,hpr⟩ := block_data hp
    exact ⟨hpr, hhp.trans hl⟩
  · intro p _ n hn
    obtain ⟨h,h1,h2,h3⟩ := mem_filter.mp hn
    exact ⟨h1,h2,(visit_data h).2.2,h3⟩

def cost (P H : ℕ) := 2 * P * (2 * P / H + 1) + 10 * H^4

/-- The finite averaged resultant bound. -/
theorem total {P H : ℕ} (hh : 2 ≤ H) (hhp : H ≤ P) :
    ∑ p ∈ block P, #(visits p) ≤ cost P H := by
  have hc : #(block P) ≤ P := by
    unfold block
    exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  have hi : #(Icc 2 H) ≤ H := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ p ∈ block P, (2 * (2 * P / H + 1) +
      ∑ a ∈ Icc 2 H, ∑ b ∈ Icc 2 H, #(centers a b p)) :=
        sum_le_sum (fun _ hp => per_prime hh (block_data hp).2.1)
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply Nat.add_le_add
      · rw [sum_const,smul_eq_mul]
        exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)
      · rw [sum_comm]
        calc
          _ ≤ ∑ _a ∈ Icc 2 H, ∑ _b ∈ Icc 2 H, 10 * H^2 := by
            refine sum_le_sum fun a ha => ?_
            rw [sum_comm]
            exact sum_le_sum fun b hb => fixed_gaps hhp ha hb
          _ ≤ _ := by
            simp only [sum_const,smul_eq_mul]
            exact (Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hi)).trans_eq (by ring)

/-- Upper bound for every finite collection of qualifying products with
a prime factor in [P,2P). The other prime is unrestricted. -/
theorem semiprimes {P H : ℕ} (hh : 2 ≤ H) (hhp : H ≤ P) (U : Finset ℕ)
    (hU : ∀ u ∈ U, ∃ p q n : ℕ, p ∈ block P ∧ q.Prime ∧ u = p*q ∧ u ∣ n ! + 1) :
    #U ≤ 2 * P * cost P H := by
  let E := fun p n => ((n ! + 1).primeFactors).image (fun q => p * q)
  have sub : U ⊆ (block P).biUnion (fun p => (visits p).biUnion (E p)) := by
    intro u hu
    obtain ⟨p,q,n,hp,hq,rfl,hd⟩ := hU u hu
    have hp' := (block_data hp).2.2
    have hn : 0 < n := by
      by_contra! h
      have h2 := Nat.le_of_dvd (by positivity) hd
      rw [show n = 0 by omega,factorial_zero] at h2
      have h4 := Nat.mul_le_mul hp'.two_le hq.two_le
      omega
    have hpn : n < p := Erdos1073Partial.lt_of_prime_dvd hp' (dvd_mul_right _ _) hd
    have hvi : n ∈ visits p :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hpn⟩,(dvd_mul_right _ _).trans hd⟩
    refine mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨n,hvi,?_⟩⟩
    exact mem_image.mpr ⟨q,Nat.mem_primeFactors.mpr
      ⟨hq,(dvd_mul_left _ _).trans hd,by omega⟩,rfl⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left (2*P) (total hh hhp))
  rw [mul_sum]
  refine sum_le_sum fun p hp => card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro n hn
  have h := visit_data hn
  exact (card_image_le.trans (Erdos1073.factorial_prime_count h.1)).trans
    (h.2.1.trans (block_data hp).2.1).le


/-- A rounded choice of H = ceil(P^(2/5)), expressed entirely over integers. -/
theorem optimize {P : ℕ} (hp : 2 ≤ P) :
    ∃ H, 2 ≤ H ∧ H ≤ P ∧ (cost P H)^5 ≤ 256^5 * P^8 := by
  have hex : ∃ h : ℕ, P^2 ≤ h^5 :=
    ⟨P, Nat.pow_le_pow_right (by omega) (by decide)⟩
  let H := Nat.find hex
  have hh : P^2 ≤ H^5 := Nat.find_spec hex
  have hhp : H ≤ P := Nat.find_min' hex (Nat.pow_le_pow_right (by omega) (by decide))
  have hh2 : 2 ≤ H := by
    by_contra! he
    have h1 := Nat.pow_le_pow_left (show H ≤ 1 by omega) 5
    have h2 := Nat.pow_le_pow_left hp 2
    omega
  have h5 : H^5 ≤ 32 * P^2 := by
    have hmin : (H-1)^5 < P^2 :=
      lt_of_not_ge (Nat.find_min hex (show H-1 < H by omega))
    calc
      _ ≤ (2 * (H-1))^5 := Nat.pow_le_pow_left (by omega) _
      _ = 32 * (H-1)^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hmin.le
  have hp4 : P ≤ H^4 := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hq : 2 * P * (2*P/H) ≤ 4 * H^4 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    calc
      _ = 2 * P * (2*P/H*H) := mul_assoc _ _ _
      _ ≤ 2 * P * (2*P) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 4 * P^2 := by ring
      _ ≤ 4 * H^5 := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  have hcost : cost P H ≤ 16 * H^4 := by
    unfold cost
    rw [mul_add,mul_one]
    omega
  refine ⟨H,hh2,hhp,?_⟩
  calc
    _ ≤ (16 * H^4)^5 := Nat.pow_le_pow_left hcost _
    _ = 16^5 * (H^5)^4 := by ring
    _ ≤ 16^5 * (32*P^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _)
    _ = _ := by ring

theorem total_power {P : ℕ} (hp : 2 ≤ P) :
    (∑ p ∈ block P, #(visits p))^5 ≤ 256^5 * P^8 := by
  obtain ⟨H,hh,hhp,hcost⟩ := optimize hp
  exact (Nat.pow_le_pow_left (total hh hhp) 5).trans hcost

theorem semiprime_power {P : ℕ} (hp : 2 ≤ P) (U : Finset ℕ)
    (hU : ∀ u ∈ U, ∃ p q n : ℕ, p ∈ block P ∧ q.Prime ∧ u = p*q ∧ u ∣ n ! + 1) :
    #U^5 ≤ 512^5 * P^13 := by
  obtain ⟨H,hh,hhp,hcost⟩ := optimize hp
  calc
    _ ≤ (2 * P * cost P H)^5 := Nat.pow_le_pow_left (semiprimes hh hhp U hU) _
    _ = (2*P)^5 * (cost P H)^5 := mul_pow _ _ _
    _ ≤ (2*P)^5 * (256^5 * P^8) := Nat.mul_le_mul_left _ hcost
    _ = _ := by ring


/-- No upper bound on u is needed. The small factor can be either prime. -/
def bounded (Y u : ℕ) : Prop :=
  ∃ p q n : ℕ, p ≤ Y ∧ p.Prime ∧ q.Prime ∧ u = p*q ∧ u ∣ n ! + 1

/-- Global semiprime count to prime cutoff Y with exponent 13/5. -/
theorem global_semiprimes (Y : ℕ) (U : Finset ℕ) (hu : ∀ u ∈ U, bounded Y u) :
    #U^5 ≤ 1024^5 * Y^13 := by
  classical
  induction Y using Nat.strong_induction_on generalizing U with
  | h Y ih =>
    by_cases hy : 2 ≤ Y
    · let P := Y / 2 + 1
      let A := U.filter (bounded (Y/2))
      let B := U.filter fun u => ¬ bounded (Y/2) u
      have he : #A + #B = #U := card_filter_add_card_filter_not (bounded (Y/2))
      have hA : #A^5 ≤ 512^5 * Y^13 := by
        calc
          _ ≤ 1024^5 * (Y/2)^13 :=
            ih _ (by omega) A (fun _ h => (mem_filter.mp h).2)
          _ ≤ 512^5 * (2*(Y/2))^13 := by
            rw [mul_pow]
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (by decide)
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have hB : #B^5 ≤ 512^5 * Y^13 := by
        have hp : 2 ≤ P := by unfold P; omega
        refine (semiprime_power hp B ?_).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (show P ≤ Y by unfold P; omega) _))
        intro u hu'
        obtain ⟨hu1,hu2⟩ := mem_filter.mp hu'
        obtain ⟨p,q,n,hpy,hp',hq,heq,hd⟩ := hu u hu1
        have hlt : Y/2 < p := lt_of_not_ge
          (fun h => hu2 ⟨p,q,n,h,hp',hq,heq,hd⟩)
        exact ⟨p,q,n,mem_filter.mpr ⟨mem_Ico.mpr ⟨hlt,by unfold P; omega⟩,hp'⟩,hq,heq,hd⟩
      have hmax : (max #A #B)^5 ≤ 512^5 * Y^13 := by
        rcases le_total #A #B with h|h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      calc
        _ ≤ (2 * max #A #B)^5 := Nat.pow_le_pow_left (by omega) _
        _ = 2^5 * (max #A #B)^5 := mul_pow _ _ _
        _ ≤ 2^5 * (512^5 * Y^13) := Nat.mul_le_mul_left _ hmax
        _ = _ := by ring
    · have h0 : U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u h
        obtain ⟨p,_,_,hpy,hp,-⟩ := hu u h
        exact hy (hp.two_le.trans hpy)
      simp [h0]

#print axioms total
#print axioms semiprimes
#print axioms total_power
#print axioms semiprime_power
#print axioms global_semiprimes
end Average
