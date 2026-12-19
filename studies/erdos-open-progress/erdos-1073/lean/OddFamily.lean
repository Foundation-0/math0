import Erdos1073Partial

/-!
An odd-index family complementary to the even Wilson indices.
For odd j ≥ 5 use j if j!+1 is composite. Otherwise the prime p=j!+1
reflects j to p-1-j, at which p gives a proper divisor.
-/
open Nat Erdos1073Partial
namespace OddFamily

def reflect (j : ℕ) := (j !) - j
def index (j : ℕ) := if (j ! + 1).Prime then reflect j else j

theorem gt_self {j : ℕ} (h : 5 ≤ j) : j < reflect j := by
  have h1 : 3 ≤ (j - 1)! := le_trans (by decide : 3 ≤ 4 !) (Nat.factorial_le (by omega))
  have h2 : j ! = j * (j - 1)! := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using factorial_succ (j - 1)
  have h3 : j * 3 ≤ j ! := h2.symm ▸ Nat.mul_le_mul_left j h1
  unfold reflect
  omega

theorem reflect_lt {a b : ℕ} (ha : 5 ≤ a) (hab : a < b) : reflect a < reflect b := by
  have h1 : 2 ≤ a ! := le_trans (by decide : 2 ≤ 2 !) (Nat.factorial_le (by omega))
  have h2 : a ! ≤ (b - 1)! := factorial_le (by omega)
  have h3 : b ! = b * (b - 1)! := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using factorial_succ (b - 1)
  have h4 := Nat.mul_le_mul_left b h2
  have h5 : a ! + b ≤ b * a ! := by nlinarith
  unfold reflect
  omega

theorem reflects_prime {j : ℕ} (h : 5 ≤ j) (ho : Odd j) (hp : (j ! + 1).Prime) :
    j ! + 1 ∣ (reflect j)! + 1 ∧ ¬ ((reflect j)! + 1).Prime := by
  let p := j ! + 1
  have : Fact p.Prime := ⟨hp⟩
  have hsum : reflect j + j + 1 = p := by
    have := Nat.lt_factorial_self (show 3 ≤ j by omega)
    unfold p reflect
    omega
  have hj : (j ! : ZMod p) = -1 := by
    have h0 : ((j ! + 1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hr : ((reflect j)! : ZMod p) = -1 :=
    (reflection_iff hsum).mpr (hj.trans ho.neg_one_pow.symm)
  have hd : p ∣ (reflect j)! + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hr, neg_add_cancel]
  refine ⟨hd, fun hq => ?_⟩
  have hlt := (factorial_lt (show 0 < j by omega)).mpr (gt_self h)
  rcases hq.eq_one_or_self_of_dvd _ hd with h1|h1
  · exact hp.one_lt.ne' h1
  · unfold p at h1
    omega

theorem index_spec {j : ℕ} (h : 5 ≤ j) (ho : Odd j) :
    j ≤ index j ∧ index j ≤ j ! ∧ Odd (index j) ∧ ¬ ((index j)! + 1).Prime := by
  have hj := Nat.lt_factorial_self (show 3 ≤ j by omega)
  unfold index
  split_ifs with hp
  · refine ⟨(gt_self h).le, Nat.sub_le _ _, ?_, (reflects_prime h ho hp).2⟩
    have h2 : 2 ∣ j ! := Nat.dvd_factorial (by decide) (by omega)
    rw [Nat.odd_iff] at ho ⊢
    unfold reflect
    omega
  · exact ⟨le_rfl, hj.le, ho, hp⟩

theorem odd_infinite :
    {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ ∃ n : ℕ, Odd n ∧ u = n ! + 1}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hb⟩
  let j := 2 * B + 5
  obtain ⟨hle, -, ho, hn⟩ := index_spec (j := j) (by unfold j; omega)
    (by rw [Nat.odd_iff]; unfold j; omega)
  have hB : B + 5 ≤ j := by unfold j; omega
  have h1 := lt_factorial_self (n := index j) (by omega)
  have h2 := hb (show (index j)! + 1 ∈
      {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ ∃ n : ℕ, Odd n ∧ u = n ! + 1} from
      ⟨by omega, hn, index j, ho, rfl⟩)
  omega

theorem index_inj {a b J : ℕ} (ha : 5 ≤ a) (hb : 5 ≤ b) (haj : a ≤ J) (hbj : b ≤ J)
    (har : J < reflect a) (hbr : J < reflect b) (he : index a = index b) : a = b := by
  unfold index at he
  split_ifs at he
  · rcases lt_trichotomy a b with h|h|h
    · exact ((reflect_lt ha h).ne he).elim
    · exact h
    · exact ((reflect_lt hb h).ne he.symm).elim
  all_goals omega

theorem factorial_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a ! + 1 = b ! + 1) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := (factorial_lt ha).mpr h
    omega
  · exact h
  · have := (factorial_lt hb).mpr h
    omega

theorem combined_lower (x J : ℕ) (hJ : (J !)! + 1 < x) (I : Finset ℕ)
    (hI : ∀ j ∈ I, 5 ≤ j ∧ j ≤ J ∧ Odd j ∧ J < reflect j) :
    ((Finset.range x).filter (fun p => p.Prime ∧ 5 ≤ p ∧ (p - 1)! + 1 < x)).card + I.card ≤
      {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ (∃ n, u ∣ n ! + 1) ∧ u < x}.ncard := by
  set F := (Finset.range x).filter (fun p => p.Prime ∧ 5 ≤ p ∧ (p - 1)! + 1 < x)
  set S := {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ (∃ n, u ∣ n ! + 1) ∧ u < x}
  let W := F.image (fun p => (p - 1)! + 1)
  let O := I.image (fun j => (index j)! + 1)
  have hf : ∀ p ∈ F, p.Prime ∧ 5 ≤ p ∧ (p - 1)! + 1 < x :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hW : W.card = F.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb he
    have ha' := (hf a ha).2.1
    have hb' := (hf b hb).2.1
    have := factorial_inj (a := a - 1) (b := b - 1) (by omega) (by omega) he
    omega
  have hO : O.card = I.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb he
    obtain ⟨ha1,ha2,ha3,ha4⟩ := hI a ha
    obtain ⟨hb1,hb2,hb3,hb4⟩ := hI b hb
    have ia := (index_spec ha1 ha3).1
    have ib := (index_spec hb1 hb3).1
    exact index_inj ha1 hb1 ha2 hb2 ha4 hb4 (factorial_inj (by omega) (by omega) he)
  have hd : Disjoint W O := by
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hv
    obtain ⟨h1,h2,-⟩ := hf p hp
    obtain ⟨h3,-,h4,-⟩ := hI j hj
    obtain ⟨h5,-,h6,-⟩ := index_spec h3 h4
    have h7 := h1.odd_of_ne_two (by omega)
    have := factorial_inj (a := index j) (b := p - 1) (by omega) (by omega) he
    rw [Nat.odd_iff] at h6 h7
    omega
  have hs : (↑(W ∪ O) : Set ℕ) ⊆ S := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1,h2,h3⟩ := hf p hp
      obtain ⟨h4,h5,-⟩ := wilson_composite h1 h2
      exact ⟨by omega, h5, ⟨p-1, dvd_rfl⟩, h3⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1,h2,h3,-⟩ := hI j hj
      obtain ⟨h4,h5,-,h6⟩ := index_spec h1 h3
      have := factorial_le (h5.trans (factorial_le h2))
      have := factorial_pos (index j)
      exact ⟨by omega, h6, ⟨index j, dvd_rfl⟩, by omega⟩
  calc
    F.card + I.card = (W ∪ O).card := by rw [Finset.card_union_of_disjoint hd, hW, hO]
    _ = (↑(W ∪ O) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hs ((Set.finite_lt_nat x).subset (fun _ h => h.2.2.2))

#print axioms odd_infinite
#print axioms combined_lower

/-- Use the u-t odd inputs from 2t+1 to 2u-1. -/
theorem interval_lower (x t u : ℕ) (ht : 2 ≤ t)
    (hr : 2 * u - 1 < reflect (2 * t + 1)) (hx : ((2 * u - 1)!)! + 1 < x) :
    ((Finset.range x).filter (fun p => p.Prime ∧ 5 ≤ p ∧ (p - 1)! + 1 < x)).card + (u - t) ≤
      {v : ℕ | 1 < v ∧ ¬ v.Prime ∧ (∃ n, v ∣ n ! + 1) ∧ v < x}.ncard := by
  let I := (Finset.range (u - t)).image (fun k => 2 * (t + k) + 1)
  have hi : I.card = u - t := by
    unfold I
    rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro a _ b _ he
    dsimp only at he
    omega
  rw [← hi]
  apply combined_lower x (2 * u - 1) hx
  intro j hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
  rw [Finset.mem_range] at hk
  refine ⟨by omega, by omega, Nat.odd_iff.mpr (by omega), ?_⟩
  by_cases h : k = 0
  · simpa [h] using hr
  · exact hr.trans (reflect_lt (by omega) (by omega))

#print axioms interval_lower

/-- Products congruent to -1 modulo 3 have a prime factor in the same class. -/
theorem prime_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have hd := Nat.minFac_dvd m
    by_cases h2 : m.minFac % 3 = 2
    · exact ⟨_,hp,hd,h2⟩
    obtain ⟨k,hk⟩ := hd
    have h3 := hp.two_le
    have h4 : k < m := by
      have : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hk; omega)
      nlinarith
    have h5 : k % 3 = 2 := by
      conv at hm => lhs; arg 1; rw [hk]
      rw [Nat.mul_mod] at hm
      rcases (show m.minFac % 3 = 0 ∨ m.minFac % 3 = 1 by omega) with h|h <;>
        simp [h] at hm
      exact hm
    obtain ⟨p,ha,hb,hc⟩ := ih k h4 h5
    exact ⟨p,ha,hb.trans (by exact ⟨m.minFac, hk.trans (mul_comm _ _)⟩),hc⟩

/-- The even residue class 2 mod 6 gives infinitely many composite n!+1
where n+1 is composite as well. -/
theorem even_nonwilson (B : ℕ) : ∃ n : ℕ, B < n ∧ n % 6 = 2 ∧ ¬ (n+1).Prime ∧
    ¬ (n ! + 1).Prime ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ! + 1 ∧ p % 3 = 2 := by
  let j := 6 * ((B + 3)! + 1) + 2
  have hj : 8 ≤ j := by unfold j; omega
  have hj' : j % 6 = 2 := by unfold j; omega
  have hv : (B + 3)! + 1 < j := by unfold j; omega
  have hd : 3 ∣ j ! := Nat.dvd_factorial (by decide) (by omega)
  have hpos := factorial_pos j
  obtain ⟨p,hp,hpd,hp3⟩ := prime_mod_three (m := (j !) - 1) (by omega)
  have hp2 := hp.two_le
  have hpj : j < p := by
    by_contra! h
    have h1 := Nat.dvd_factorial hp.pos h
    have h2 : p ∣ 1 := by
      have := Nat.dvd_sub h1 hpd
      rwa [show (j !) - ((j !) - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  let n := p - 1 - j
  have hn : n + j + 1 = p := by unfold n; omega
  have : Fact p.Prime := ⟨hp⟩
  have hj1 : (j ! : ZMod p) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one] at hpd
    exact sub_eq_zero.mp hpd
  have hn1 : (n ! : ZMod p) = -1 :=
    (reflection_iff hn).mpr (hj1.trans (show Even j from Nat.even_iff.mpr (by omega)).neg_one_pow.symm)
  have hd' : p ∣ n ! + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hn1, neg_add_cancel]
  have hbig : B + 3 < n := by
    by_contra! h
    have := factorial_le h
    have := Nat.le_of_dvd (by omega : 0 < n ! + 1) hd'
    omega
  have he := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  refine ⟨n,by omega, by omega, ?_, ?_, p,hp,hd',hp3⟩
  · intro hn'
    rcases hn'.eq_one_or_self_of_dvd 3 (by omega) with h|h <;> omega
  · intro hn'
    have h3 : 3 ∣ n ! := Nat.dvd_factorial (by decide) (by omega)
    rcases hn'.eq_one_or_self_of_dvd p hd' with h|h <;> omega

#print axioms even_nonwilson

/-- A semiprime family with both primes congruent to 2 modulo 3.
The factors can coincide. -/
theorem even_pair (B : ℕ) : ∃ n p q : ℕ, B < n ∧ n % 6 = 2 ∧ ¬ (n+1).Prime ∧
    n < p ∧ n < q ∧ p.Prime ∧ q.Prime ∧ p % 3 = 2 ∧ q % 3 = 2 ∧ p*q ∣ n ! + 1 := by
  obtain ⟨n,hn,h6,hnp,_,p,hp,hd,h3⟩ := even_nonwilson (B+3)
  have hl := lt_of_prime_dvd hp hd (dvd_refl (n ! + 1))
  obtain ⟨k,hk⟩ := hd
  have hv : 3 ∣ n ! := Nat.dvd_factorial (by decide) (by omega)
  have hk3 : k % 3 = 2 := by
    have h1 : (p*k) % 3 = 1 := by rw [← hk]; omega
    rw [Nat.mul_mod, h3] at h1
    omega
  obtain ⟨q,hq,hqd,hq3⟩ := prime_mod_three hk3
  have hq' : q ∣ n ! + 1 := by rw [hk]; exact dvd_mul_of_dvd_right hqd p
  have hl' := lt_of_prime_dvd hq hq' (dvd_refl (n ! + 1))
  refine ⟨n,p,q,by omega,h6,hnp,hl,hl',hp,hq,h3,hq3,?_⟩
  rw [hk]
  exact mul_dvd_mul_left p hqd

#print axioms even_pair
end OddFamily
