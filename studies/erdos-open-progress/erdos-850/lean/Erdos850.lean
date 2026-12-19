import Init

/-!
Elementary obstructions for Erdős problem 850.
Only Lean's core library is needed. Positive pairs are ordered by size.
-/

namespace Erdos850

def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def Same (m n : Nat) : Prop :=
  ∀ p, Prime p → (p ∣ m ↔ p ∣ n)

def Triple (a b : Nat) : Prop :=
  0 < a ∧ a < b ∧ ∀ i, i < 3 → Same (a+i) (b+i)

def G (a b i : Nat) : Nat := Nat.gcd (a+i) (b+i)

theorem G_dvd_gap (a b i : Nat) : G a b i ∣ b - a := by
  rw [← Nat.add_sub_add_right b i a]
  exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

theorem lcm_dvd_gap (a b : Nat) :
    Nat.lcm (Nat.lcm (G a b 0) (G a b 1)) (G a b 2) ∣ b - a :=
  Nat.lcm_dvd (Nat.lcm_dvd (G_dvd_gap ..) (G_dvd_gap ..)) (G_dvd_gap ..)

/-- The sole possible overlap comes from the endpoints. -/
theorem G_product (a b : Nat) :
    G a b 0 * G a b 1 * G a b 2 ∣ Nat.gcd 2 b * (b - a) := by
  have h0 : G a b 0 ∣ b := Nat.gcd_dvd_right _ _
  have h1 : G a b 1 ∣ b+1 := Nat.gcd_dvd_right _ _
  have h2 : G a b 2 ∣ b+2 := Nat.gcd_dvd_right _ _
  have hc (n : Nat) : n.Coprime (n+1) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right, Nat.gcd_one_right]
  have h01 := Nat.Coprime.coprime_dvd_right h1
    (Nat.Coprime.coprime_dvd_left h0 (hc b))
  have h21 := Nat.Coprime.coprime_dvd_right h1
    (Nat.Coprime.coprime_dvd_left h2 (hc (b+1)).symm)
  have h02 : (Nat.lcm (G a b 0) (G a b 2)).Coprime (G a b 1) :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) (h01.mul_left h21)
  have hgap := h02.mul_dvd_of_dvd_of_dvd
    (Nat.lcm_dvd (G_dvd_gap a b 0) (G_dvd_gap a b 2)) (G_dvd_gap a b 1)
  have d0 := Nat.dvd_trans (Nat.gcd_dvd_left (G a b 0) (G a b 2)) h0
  have d2 := Nat.dvd_trans (Nat.gcd_dvd_right (G a b 0) (G a b 2)) h2
  have dc := Nat.dvd_sub d2 d0
  rw [Nat.add_sub_cancel_left] at dc
  rw [Nat.mul_right_comm, ← Nat.gcd_mul_lcm (G a b 0) (G a b 2), Nat.mul_assoc]
  exact Nat.mul_dvd_mul (Nat.dvd_gcd dc d0) hgap

private theorem two_coprime {n : Nat} (hn : n % 2 = 1) : Nat.Coprime 2 n := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec 2 n, hn, Nat.gcd_one_left]

private theorem cube_dvd {a b : Nat} (h : b ∣ a^3) : b ∣ (Nat.gcd a b)^3 := by
  rw [← Nat.pow_gcd_pow]
  exact Nat.dvd_gcd h (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..)

private theorem cube_basic {n g : Nat} (hg : 0 < g) (h : n ∣ g^3) : n ≤ g^3 :=
  Nat.le_of_dvd (Nat.pow_pos hg) h

private theorem cube_double {n g : Nat} (hg : 0 < g)
    (h : n ∣ g^3) (hne : n ≠ g^3) : 2*n ≤ g^3 := by
  obtain ⟨q,hq⟩ := h
  have pos : 0 < g^3 := Nat.pow_pos hg
  have hq2 : 2 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hq
      omega
    by_cases h1 : q = 1
    · rw [h1, Nat.mul_one] at hq
      omega
    omega
  rw [hq, Nat.mul_comm 2 n]
  exact Nat.mul_le_mul_left n hq2

private theorem cube_quadruple {n g : Nat} (hn : n % 4 = 2)
    (hg : 0 < g) (h : n ∣ g^3) : 4*n ≤ g^3 := by
  have h2 : 2 ∣ g^3 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega : n % 2 = 0)) h
  have even : 2 ∣ g := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_cases h1 : g % 2 = 1
    · have := ((two_coprime h1).pow_right 3).eq_one_of_dvd h2
      contradiction
    omega
  have h8 : 8 ∣ g^3 := by
    obtain ⟨r,hr⟩ := even
    rw [hr, Nat.mul_pow]
    exact Nat.dvd_mul_right 8 _
  obtain ⟨q,hq⟩ := h
  have pos : 0 < g^3 := Nat.pow_pos hg
  have hq4 : 4 ≤ q := by
    by_cases small : q < 4
    · have hcase : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl <;> omega
    omega
  rw [hq, Nat.mul_comm 4 n]
  exact Nat.mul_le_mul_left n hq4

private theorem no_succ_cubes {g k : Nat} (hg : 0 < g) : g^3 + 1 ≠ k^3 := by
  intro he
  by_cases h : k ≤ g
  · have := Nat.pow_le_pow_left h 3
    omega
  have hl := Nat.pow_le_pow_left (show g+1 ≤ k by omega) 3
  have id : (g+1)^3 = g^3 + 3*g^2 + 3*g + 1 := by grind
  omega

private theorem cube_pair {n g k : Nat} (hg : 0 < g) (hk : 0 < k)
    (h : n ∣ g^3) (j : n+1 ∣ k^3) : 2*(n*(n+1)) ≤ g^3*k^3 := by
  by_cases he : n = g^3
  · have hn : n+1 ≠ k^3 := by rw [he]; exact no_succ_cubes hg
    rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc]
    exact Nat.mul_le_mul (cube_basic hg h) (cube_double hk j hn)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (cube_double hg h he) (cube_basic hk j)

private theorem lower_bound {b g k m : Nat}
    (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (h0 : b ∣ g^3) (h1 : b+1 ∣ k^3) (h2 : b+2 ∣ m^3) :
    (Nat.gcd 2 b)^3 * (b*(b+1)*(b+2)) ≤ g^3*k^3*m^3 := by
  by_cases h : b % 2 = 1
  · rw [(two_coprime h).gcd_eq_one, Nat.one_pow, Nat.one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (cube_basic hg h0) (cube_basic hk h1))
      (cube_basic hm h2)
  have hb : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
  rw [Nat.gcd_eq_left hb]
  by_cases ht : b % 4 = 2
  · have he : 2^3 * (b*(b+1)*(b+2)) = (4*b)*(2*((b+1)*(b+2))) := by grind
    rw [he, Nat.mul_assoc (g^3)]
    exact Nat.mul_le_mul (cube_quadruple ht hg h0) (cube_pair hk hm h1 h2)
  have ht2 : (b+2) % 4 = 2 := by omega
  have he : 2^3 * (b*(b+1)*(b+2)) = (2*(b*(b+1)))*(4*(b+2)) := by grind
  rw [he]
  exact Nat.mul_le_mul (cube_pair hg hk h0 h1) (cube_quadruple ht2 hm h2)

/-- At some shift the larger number does not divide the smaller one's cube.
The conclusion holds even without a support hypothesis. -/
theorem cubic_exclusion {a b : Nat} (ha : 0 < a) (hab : a < b) :
    ∃ i, i < 3 ∧ ¬ (b+i ∣ (a+i)^3) := by
  by_cases h0 : b ∣ a^3
  case neg => exact ⟨0, by decide, h0⟩
  by_cases h1 : b+1 ∣ (a+1)^3
  case neg => exact ⟨1, by decide, h1⟩
  by_cases h2 : b+2 ∣ (a+2)^3
  case neg => exact ⟨2, by decide, h2⟩
  have hp (i) : 0 < G a b i := Nat.gcd_pos_of_pos_left _ (by omega)
  have hc : 0 < Nat.gcd 2 b := Nat.gcd_pos_of_pos_left _ (by decide)
  have hu := Nat.le_of_dvd (Nat.mul_pos hc (by omega : 0 < b-a)) (G_product a b)
  have ht := Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_left (by omega : b-a < b) hc)
  have hcub := Nat.pow_lt_pow_left ht (by decide : 3 ≠ 0)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hcub
  have hl := lower_bound (hp 0) (hp 1) (hp 2) (cube_dvd h0) (cube_dvd h1) (cube_dvd h2)
  have hprod : b^3 ≤ b*(b+1)*(b+2) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left b (by omega)) (by omega)
  exact False.elim (Nat.not_le_of_lt hcub (Nat.le_trans (Nat.mul_le_mul_left _ hprod) hl))

theorem exists_prime_divisor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n,h,Nat.dvd_refl n⟩
    apply Classical.byContradiction
    intro hf
    apply h
    refine ⟨hn,?_⟩
    intro d hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    by_cases he : d = n
    · exact Or.inr he
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
    exact (hf ⟨p,hp,Nat.dvd_trans hpd hd⟩).elim

theorem Prime.coprime {p n : Nat} (hp : Prime p) (h : ¬ p ∣ n) : p.Coprime n := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd hdn
  exact (hp.2 d hd).resolve_right (fun e => h (e ▸ hdn))

theorem Prime.dvd_mul {p m n : Nat} (hp : Prime p) (h : p ∣ m*n) : p ∣ m ∨ p ∣ n := by
  by_cases hm : p ∣ m
  · exact Or.inl hm
  exact Or.inr ((hp.coprime hm).dvd_of_dvd_mul_left h)

theorem support_power {a b : Nat} (hb : 0 < b)
    (h : ∀ p, Prime p → p ∣ b → p ∣ a) : ∃ k, 2^k ≤ b ∧ b ∣ a^k := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases he : b = 1
    · exact ⟨0,by simp [he],by simp [he]⟩
    obtain ⟨p,hp,hpb⟩ := exists_prime_divisor (by omega : 1 < b)
    have hp2 := hp.1
    have hpos := Nat.div_pos (Nat.le_of_dvd hb hpb) (by omega)
    obtain ⟨k,hk,hd⟩ := ih (b/p) (Nat.div_lt_self hb hp2) hpos
      (fun q hq hqb => h q hq (Nat.dvd_trans hqb (Nat.div_dvd_of_dvd hpb)))
    refine ⟨k+1,?_,?_⟩
    · rw [Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul hk hp2) (Nat.le_of_eq (Nat.div_mul_cancel hpb))
    · rw [Nat.pow_succ]
      have := Nat.mul_dvd_mul hd (h p hp hpb)
      rw [Nat.div_mul_cancel hpb] at this
      exact this

theorem Triple.gcd_and_power {a b : Nat} (h : Triple a b) (i : Nat) (hi : i < 3) :
    2 ≤ G a b i ∧ ∃ k, 2^k ≤ b+i ∧ b+i ∣ (a+i)^k := by
  obtain ⟨ha,hab,hs⟩ := h
  have ht (p) (hp : Prime p) := (hs i hi p hp).mpr
  obtain ⟨p,hp,hpb⟩ := exists_prime_divisor (by omega : 1 < b+i)
  have hg : p ∣ G a b i := Nat.dvd_gcd (ht p hp hpb) hpb
  have hpos : 0 < G a b i := Nat.gcd_pos_of_pos_right _ (by omega)
  exact ⟨Nat.le_trans hp.1 (Nat.le_of_dvd hpos hg), support_power (by omega) ht⟩

private theorem exact_power {p n : Nat} (hp : 1 < p) (hn : 0 < n) :
    ∃ k : Nat, p^k ∣ n ∧ ¬ p^(k+1) ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · have hpos := Nat.div_pos (Nat.le_of_dvd hn h) (by omega)
      obtain ⟨k,hk,hk'⟩ := ih (n/p) (Nat.div_lt_self hn hp) hpos
      refine ⟨k+1,?_,?_⟩
      · rw [Nat.pow_succ]
        have := Nat.mul_dvd_mul_right hk p
        rw [Nat.div_mul_cancel h] at this
        exact this
      · intro hd
        apply hk'
        apply Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p)
        rw [Nat.div_mul_cancel h, ← Nat.pow_succ]
        exact hd
    exact ⟨0,by simp,by simpa using h⟩

private theorem excess_prime {a b t : Nat} (ht : t ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (h : ¬ b ∣ a^t) : ∃ p k : Nat, Prime p ∧ p^k ∣ a ∧ ¬ p^(k+1) ∣ a ∧ p^(t*k+1) ∣ b := by
  let g := Nat.gcd b (a^t)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hb
  have gb : g ∣ b := Nat.gcd_dvd_left _ _
  have ga : g ∣ a^t := Nat.gcd_dvd_right _ _
  have gt : 1 < b/g := by
    have hpos := Nat.div_pos (Nat.le_of_dvd hb gb) gp
    by_cases he : b/g = 1
    · have heq := Nat.div_mul_cancel gb
      rw [he, Nat.one_mul] at heq
      exact (h (heq ▸ ga)).elim
    omega
  obtain ⟨p,hp,hpd⟩ := exists_prime_divisor gt
  have hc : (b/g).Coprime (a^t/g) := Nat.gcd_div_gcd_div_gcd_of_pos_left hb
  have hpc := Nat.Coprime.coprime_dvd_left hpd hc
  obtain ⟨k,hk,hk'⟩ := exact_power hp.1 ha
  have hg : p^(t*k) ∣ g := by
    apply (hpc.pow_left (t*k)).dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' ga, Nat.mul_comm t k, Nat.pow_mul]
    exact (Nat.pow_dvd_pow_iff ht).mpr hk
  refine ⟨p,k,hp,hk,hk',?_⟩
  have := Nat.mul_dvd_mul hg hpd
  rw [Nat.mul_div_cancel' gb] at this
  rw [Nat.pow_succ]
  exact this

def Jump (a b i t : Nat) : Prop :=
  ∃ p k : Nat, Prime p ∧ 1 ≤ k ∧ p^k ∣ a+i ∧
    ¬ p^(k+1) ∣ a+i ∧ p^(t*k+1) ∣ b+i

theorem Triple.jump_of_not_dvd {a b i t : Nat} (h : Triple a b) (hi : i < 3)
    (ht : t ≠ 0) (hc : ¬ b+i ∣ (a+i)^t) : Jump a b i t := by
  obtain ⟨ha,hab,hs⟩ := h
  obtain ⟨p,k,hp,hk,hk',hpb⟩ := excess_prime ht (by omega) (by omega) hc
  have hpbi : p ∣ b+i := by
    rw [Nat.pow_succ] at hpb
    exact Nat.dvd_trans (Nat.dvd_mul_left _ _) hpb
  have hpai := (hs i hi p hp).mpr hpbi
  have hpos : 1 ≤ k := by
    by_cases he : k = 0
    · rw [he, Nat.zero_add, Nat.pow_one] at hk'
      contradiction
    omega
  exact ⟨p,k,hp,hpos,hk,hk',hpb⟩

/-- A shared prime has multiplicity strictly more than tripled. -/
theorem Triple.valuation_jump {a b : Nat} (h : Triple a b) :
    ∃ i, i < 3 ∧ Jump a b i 3 := by
  obtain ⟨i,hi,hc⟩ := cubic_exclusion h.1 h.2.1
  exact ⟨i,hi,h.jump_of_not_dvd hi (by decide) hc⟩

open Classical in
noncomputable def primeLCM (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 =>
    if Prime (j+1) ∧ j+1 ∣ n then Nat.lcm (j+1) (primeLCM n j) else primeLCM n j

/-- The least common multiple of the distinct prime factors of n, used only for n > 0. -/
noncomputable def rad (n : Nat) : Nat := primeLCM n n

theorem primeLCM_dvd_iff (n j d : Nat) :
    primeLCM n j ∣ d ↔ ∀ p, p ≤ j → Prime p → p ∣ n → p ∣ d := by
  induction j with
  | zero =>
    rw [primeLCM]
    refine ⟨fun _ p hp hpr _ => ?_,fun _ => Nat.one_dvd _⟩
    have := hpr.1
    omega
  | succ j ih =>
    rw [primeLCM]
    split
    · rename_i h
      rw [Nat.lcm_dvd_iff, ih]
      constructor
      · rintro ⟨hd,ht⟩ p hp hpr hpn
        by_cases he : p = j+1
        · exact he ▸ hd
        exact ht p (by omega) hpr hpn
      intro hf
      exact ⟨hf (j+1) (by omega) h.1 h.2,fun p hp => hf p (by omega)⟩
    · rename_i h
      rw [ih]
      constructor
      · intro hf p hp hpr hpn
        by_cases he : p = j+1
        · subst p
          exact (h ⟨hpr,hpn⟩).elim
        exact hf p (by omega) hpr hpn
      intro hf p hp
      exact hf p (by omega)

theorem rad_dvd_iff {n d : Nat} (hn : 0 < n) :
    rad n ∣ d ↔ ∀ p, Prime p → p ∣ n → p ∣ d := by
  rw [rad,primeLCM_dvd_iff]
  exact ⟨fun h p hp hpn => h p (Nat.le_of_dvd hn hpn) hp hpn,fun h p _ => h p⟩

def block (n : Nat) : Nat := n * (n+1) * (n+2)

theorem Triple.rad_dvd_gap {a b : Nat} (h : Triple a b) : rad (block b) ∣ b-a := by
  obtain ⟨ha,hab,hs⟩ := h
  have hb : 0 < block b := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  apply (rad_dvd_iff hb).mpr
  intro p hp hpb
  have step (i : Nat) (hi : i < 3) (hd : p ∣ b+i) : p ∣ b-a :=
    Nat.dvd_trans (Nat.dvd_gcd ((hs i hi p hp).mpr hd) hd) (G_dvd_gap a b i)
  rcases hp.dvd_mul hpb with hl | hr
  · rcases hp.dvd_mul hl with h0 | h1
    · exact step 0 (by decide) h0
    exact step 1 (by decide) h1
  exact step 2 (by decide) hr

theorem Triple.rad_lt {a b : Nat} (h : Triple a b) : rad (block b) < b :=
  Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt h.2.1) h.rad_dvd_gap)
    (Nat.sub_lt (Nat.lt_trans h.1 h.2.1) h.1)

/-- Reduction to a finite larger-coordinate interval given a radical lower bound.
No lower bound is assumed globally in this file. -/
theorem Triple.below_threshold {a b B : Nat} (h : Triple a b)
    (bound : ∀ n, B ≤ n → n ≤ rad (block n)) : b < B :=
  Nat.lt_of_not_le (fun hB => Nat.not_le_of_lt h.rad_lt (bound b hB))


private theorem sq_dvd {a b : Nat} (h : b ∣ a^2) : b ∣ (Nat.gcd a b)^2 := by
  rw [← Nat.pow_gcd_pow]
  exact Nat.dvd_gcd h (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..)

private theorem pair_lt {a b i j : Nat} (ha : 0 < a)
    (h0 : b+i ∣ G a b i ^ 2) (h1 : b+j ∣ G a b j ^ 2) :
    b-a < G a b i * G a b j := by
  have hg (n) : 0 < G a b n := Nat.gcd_pos_of_pos_left _ (by omega)
  have l := Nat.le_of_dvd (Nat.pow_pos (hg i)) h0
  have r := Nat.le_of_dvd (Nat.pow_pos (hg j)) h1
  have bd : b^2 ≤ (G a b i * G a b j)^2 := by
    rw [Nat.mul_pow, Nat.pow_succ b, Nat.pow_one]
    exact Nat.mul_le_mul (by omega) (by omega)
  by_cases hb : b = 0
  · rw [show b-a = 0 by omega]
    exact Nat.mul_pos (hg i) (hg j)
  by_cases hc : G a b i * G a b j < b
  · exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left hc (by decide : 2 ≠ 0)) bd).elim
  omega

theorem adjacent_exclusion {a b : Nat} (ha : 0 < a) (hab : a < b) (i : Nat)
    (h0 : b+i ∣ (a+i)^2) (h1 : b+(i+1) ∣ (a+(i+1))^2) : False := by
  have hc : (b+i).Coprime (b+(i+1)) := by
    rw [← Nat.add_assoc, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right, Nat.gcd_one_right]
  have hcop : (G a b i).Coprime (G a b (i+1)) :=
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hc)
  have hd := hcop.mul_dvd_of_dvd_of_dvd (G_dvd_gap ..) (G_dvd_gap ..)
  have lt := pair_lt (i:=i) (j:=i+1) ha (sq_dvd h0) (sq_dvd h1)
  exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd (by omega) hd)

private theorem endpoints_prod {a b : Nat} (ha : 0 < a) (hab : a < b)
    (s0 : b ∣ G a b 0 ^ 2) (s2 : b+2 ∣ G a b 2 ^ 2) :
    2 ∣ b ∧ 2*(b-a) = G a b 0 * G a b 2 := by
  have hd := G_product a b
  rw [Nat.mul_right_comm] at hd
  have hu := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
  have hl := pair_lt (i:=0) (j:=2) ha s0 s2
  have he : 2 ∣ b := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_cases h : b % 2 = 1
    · rw [(two_coprime h).gcd_eq_one, Nat.one_mul] at hu
      exact (Nat.not_le_of_lt hl (Nat.le_of_dvd (by omega) hu)).elim
    omega
  rw [Nat.gcd_eq_left he] at hu
  exact ⟨he, Nat.eq_of_dvd_of_lt_two_mul (by omega) hu (by omega)⟩

private theorem endpoint_square {a b : Nat} (ha : 0 < a) (hab : a < b)
    (s0 : b ∣ G a b 0 ^ 2) (s2 : b+2 ∣ G a b 2 ^ 2)
    (hd : 2*(b-a) = G a b 0 * G a b 2) :
    b = G a b 0 ^ 2 ∨ b+2 = G a b 2 ^ 2 := by
  by_cases h0 : b = G a b 0 ^ 2
  · exact Or.inl h0
  by_cases h2 : b+2 = G a b 2 ^ 2
  · exact Or.inr h2
  have hg (n) : 0 < G a b n := Nat.gcd_pos_of_pos_left _ (by omega)
  have hl : 2*b ≤ G a b 0 ^ 2 := Nat.le_of_not_lt (fun h =>
    h0 (Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_of_gt (Nat.pow_pos (hg _))) s0 h).symm)
  have hr : 2*(b+2) ≤ G a b 2 ^ 2 := Nat.le_of_not_lt (fun h =>
    h2 (Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_of_gt (Nat.pow_pos (hg _))) s2 h).symm)
  have ht : (2*b)^2 ≤ (2*(b-a))^2 := by
    rw [hd,Nat.mul_pow (G a b 0),Nat.pow_succ (2*b),Nat.pow_one]
    exact Nat.mul_le_mul hl (by omega)
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left (by omega : 2*(b-a) < 2*b)
    (by decide : 2 ≠ 0)) ht).elim

private theorem bad_endpoint {a b i j : Nat} (h : Triple a b)
    (ij : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))
    (hb : 2 ∣ b) (hd : 2*(b-a) = G a b i * G a b j)
    (hsq : b+i = G a b i ^ 2) : False := by
  let u := G a b i
  let v := G a b j
  obtain ⟨ha,hab,hs⟩ := h
  change 2*(b-a) = u*v at hd
  change b+i = u^2 at hsq
  have hu : 0 < u := Nat.gcd_pos_of_pos_left _ (by omega)
  have hvb : v ∣ b+j := Nat.gcd_dvd_right _ _
  have hue : u % 2 = 0 := by
    by_cases h1 : u % 2 = 1
    · have hu2 : 2 ∣ u^2 := by rw [← hsq]; omega
      have := ((two_coprime h1).pow_right 2).eq_one_of_dvd hu2
      contradiction
    omega
  have hv4 : ¬ 4 ∣ v := by
    intro he
    have hvb4 := Nat.dvd_trans he hvb
    have hu2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero hue
    have hb4 : 4 ∣ b+i := by
      rw [hsq, Nat.pow_succ, Nat.pow_one]
      exact Nat.mul_dvd_mul hu2 hu2
    omega
  obtain ⟨q,hq⟩ := (show u ∣ a+i from Nat.gcd_dvd_left _ _)
  have hrel : 2*u = 2*q+v := by
    apply Nat.eq_of_mul_eq_mul_left hu
    calc
      u*(2*u) = 2*(u^2) := by grind
      _ = 2*(u*q)+u*v := by omega
      _ = u*(2*q+v) := by grind
  have hqo : q % 2 = 1 := by omega
  have hq1 : q = 1 := by
    by_cases hq2 : 1 < q
    · obtain ⟨p,hp,hpq⟩ := exists_prime_divisor hq2
      have hpa : p ∣ a+i := by
        rw [hq]
        exact Nat.dvd_trans hpq (Nat.dvd_mul_left _ _)
      have hpb := (hs i (by omega) p hp).mp hpa
      have hpu : p ∣ u := Nat.dvd_gcd hpa hpb
      have h2u := Nat.mul_dvd_mul_left 2 hpu
      have h2q := Nat.mul_dvd_mul_left 2 hpq
      rw [hrel] at h2u
      have hpv := (Nat.dvd_add_iff_right h2q).mpr h2u
      have hpbj := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left _ _) hpv) hvb
      have hp2 : p ∣ 2 := by
        rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · simpa using Nat.dvd_sub hpbj hpb
        · simpa using Nat.dvd_sub hpb hpbj
      have hp1 := Nat.gcd_eq_one_iff.mp (two_coprime hqo).gcd_eq_one p hp2 hpq
      have := hp.1
      omega
    omega
  rw [hq1, Nat.mul_one] at hq hrel
  rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨p,hp,hpa⟩ := exists_prime_divisor (by omega : 1 < a+1)
    have hpb := (hs 1 (by decide) p hp).mp hpa
    have hx := Nat.dvd_trans hpa (Nat.dvd_mul_right _ (a+1))
    have hy := Nat.dvd_trans hpa (Nat.dvd_mul_left _ 2)
    have hc : (a+1)*(a+1) = b+1+2*a := by
      rw [show b = a^2 by rw [show a = u by omega]; omega]
      grind
    rw [hc] at hx
    have hz := Nat.dvd_sub hy ((Nat.dvd_add_iff_right hpb).mpr hx)
    rw [show 2*(a+1)-2*a = 2 by omega] at hz
    have hp1 := Nat.gcd_eq_one_iff.mp
      (two_coprime (by omega : (a+1)%2 = 1)).gcd_eq_one p hz hpa
    have := hp.1
    omega
  · have hb4 : b % 4 = 2 := by
      have hu2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero hue
      have hu4 : 4 ∣ u^2 := by
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_dvd_mul hu2 hu2
      omega
    have hb2 : 1 < b/2 := by omega
    obtain ⟨p,hp,hpd⟩ := exists_prime_divisor hb2
    have hpb := Nat.dvd_trans hpd (Nat.div_dvd_of_dvd hb)
    have hpa := (hs 0 (by decide) p hp).mpr hpb
    have he : b+2 = a*(a+4)+4 := by
      rw [hsq, ← hq]
      grind
    have hx := Nat.dvd_trans hpa (Nat.dvd_mul_right _ (a+4))
    have hid : b = a*(a+4)+2 := by omega
    rw [hid] at hpb
    have hp2 := (Nat.dvd_add_iff_right hx).mpr hpb
    have hp1 := Nat.gcd_eq_one_iff.mp
      (two_coprime (by omega : (b/2)%2 = 1)).gcd_eq_one p hp2 hpd
    have := hp.1
    omega

theorem Triple.endpoints_exclusion {a b : Nat} (h : Triple a b)
    (h0 : b ∣ a^2) (h2 : b+2 ∣ (a+2)^2) : False := by
  have s0 := sq_dvd h0
  have s2 := sq_dvd h2
  obtain ⟨hb,hd⟩ := endpoints_prod h.1 h.2.1 s0 s2
  rcases endpoint_square h.1 h.2.1 s0 s2 hd with he | he
  · exact bad_endpoint (i:=0) (j:=2) h (by decide) hb hd he
  rw [Nat.mul_comm (G a b 0)] at hd
  exact bad_endpoint (i:=2) (j:=0) h (by decide) hb hd he

/-- At least two different shifts have a shared prime with multiplicity
strictly more than doubled. The primes need not be the same. -/
theorem Triple.two_jumps {a b : Nat} (h : Triple a b) :
    ∃ i j, i < j ∧ j < 3 ∧ Jump a b i 2 ∧ Jump a b j 2 := by
  have hb (i) (hi : i < 3) (hn : ¬ b+i ∣ (a+i)^2) := h.jump_of_not_dvd hi (by decide) hn
  by_cases h0 : b ∣ a^2
  · exact ⟨1,2,by decide,by decide,
      hb 1 (by decide) (adjacent_exclusion h.1 h.2.1 0 h0),
      hb 2 (by decide) (h.endpoints_exclusion h0)⟩
  by_cases h1 : b+1 ∣ (a+1)^2
  · exact ⟨0,2,by decide,by decide,hb 0 (by decide) h0,
      hb 2 (by decide) (adjacent_exclusion h.1 h.2.1 1 h1)⟩
  exact ⟨0,1,by decide,by decide,hb 0 (by decide) h0,hb 1 (by decide) h1⟩

end Erdos850
