import FiniteGroupsSylow.Perm

/-!
# Orders that exclude simplicity

General families: prime powers, `p q`, `p² q`, `p q r`, and `p ^ v * q` under a condition on the
powers of `p` modulo `q`. Then every composite order below 60 is excluded. Two tests settle most of
these orders. The number `n_p` divides the cofactor and is `1` modulo `p`, and `|G|` divides
`n_p !` when `G` is simple.
-/

namespace FiniteGroupsSylow

universe u

open Subgroup

/-- A simple group: nontrivial, and the only normal subgroups are the trivial ones. -/
def IsSimple (G : Type u) [Group G] : Prop :=
  (∃ g : G, g ≠ 1) ∧ ∀ N : Subgroup G, N.Normal → N = bot G ∨ N = top G

section General

variable {G : Type u} [Group G] [Fintype G]

theorem IsSimple.one_lt (h : IsSimple G) : 1 < size G := by
  obtain ⟨g, hg⟩ := h.1
  refine Nat.lt_of_le_of_ne (size_pos g) fun e => hg ?_
  exact (size_eq_one_iff 1).1 e.symm g

/-- A normal subgroup of a simple group has order `1` or `|G|`. -/
theorem IsSimple.order_normal (h : IsSimple G) {N : Subgroup G} (hN : N.Normal) :
    N.order = 1 ∨ N.order = size G :=
  (h.2 N hN).imp (fun e => by rw [e, order_bot]) fun e => by rw [e, order_top]

/-- A normal subgroup whose order is neither `1` nor `|G|` excludes simplicity. -/
theorem not_simple_of_normal {N : Subgroup G} (hN : N.Normal) (h1 : N.order ≠ 1)
    (h2 : N.order ≠ size G) : ¬ IsSimple G := fun h => (h.order_normal hN).elim h1 h2

/-- **Groups of prime order are simple.** -/
theorem simple_of_prime (h : IsPrime (size G)) : IsSimple G :=
  ⟨exists_ne_one h.1, fun N _ => (h.2 _ N.order_dvd).imp eq_bot_of_order eq_top_of_order⟩

/-- A simple abelian group has prime order. -/
theorem IsSimple.prime_of_abelian (h : IsSimple G) (ha : IsAbelian G) : IsPrime (size G) := by
  obtain ⟨p, hp, hd⟩ := exists_prime_dvd h.one_lt
  obtain ⟨g, hg⟩ := cauchy hp hd
  rcases h.order_normal (normal_of_abelian ha (powers g)) with h1 | h1 <;> rw [order_powers, hg] at h1
  · exact absurd hp.1 (by omega)
  · exact h1 ▸ hp

/-- **Prime powers.** A group of order `p ^ k` with `k ≥ 2` is not simple. -/
theorem not_simple_prime_pow {p k : Nat} (hp : IsPrime p) (hk : 2 ≤ k) (h : size G = p ^ k) :
    ¬ IsSimple G := by
  intro hs
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := one_lt_order_center hp h
  have hc := (hs.2 _ normal_center).resolve_left fun e => by rw [e, order_bot] at h1; omega
  have ha : IsAbelian G := fun a b => by
    have : (center G).mem a := hc ▸ trivial
    exact this b
  have h2 := hs.prime_of_abelian ha
  rcases h2.2 p (h ▸ ⟨p ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩) with h3 | h3
  · exact absurd hp.1 (by omega)
  · rw [h] at h3
    have := (Nat.pow_right_inj hp.1).1 ((Nat.pow_one p).trans h3)
    omega

/-- In a simple group whose order has two prime divisors, `n_p ≠ 1`. -/
theorem IsSimple.sylowCount_ne_one (h : IsSimple G) {p q : Nat} (hp : IsPrime p) (hd : p ∣ size G)
    (hq : IsPrime q) (hqp : q ≠ p) (hdq : q ∣ size G) : sylowCount p G ≠ 1 := by
  intro h1
  obtain ⟨P, hP⟩ := exists_sylow hp G
  have hn := (sylow_three_unique hp hP).1 h1
  obtain ⟨v, m, e, hm, ho⟩ := hP
  rcases h.order_normal hn with h2 | h2
  · rw [← ho, h2, Nat.one_mul] at e
    exact hm (e ▸ hd)
  · rw [ho] at h2
    have h3 := hq.dvd_of_dvd_pow (h2 ▸ hdq)
    exact (hp.2 q h3).elim (fun h4 => absurd hq.1 (by omega)) hqp

/-- A proper subgroup of a simple group has an index `k` with `|G| ∣ k!`. -/
theorem IsSimple.dvd_factorial_index (h : IsSimple G) {H : Subgroup G} (hH : H.index ≠ 1) :
    size G ∣ factorial H.index := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨N, h1, h2, h3⟩ := exists_normal_of_not_dvd H hn
  have h4 := (h.2 N h1).resolve_left h3
  refine hH ?_
  have h5 : H = top G := le_antisymm (fun _ _ => trivial) (h4 ▸ h2)
  have h6 := H.lagrange
  have h7 : H.order = size G := h5 ▸ order_top
  rw [h7] at h6
  exact Nat.eq_of_mul_eq_mul_left (size_pos (1 : G)) (h6.trans (Nat.mul_one _).symm)

theorem IsSimple.dvd_factorial_sylowCount (h : IsSimple G) {p : Nat} (hp : IsPrime p)
    (h1 : sylowCount p G ≠ 1) : size G ∣ factorial (sylowCount p G) := by
  obtain ⟨P, hP⟩ := exists_sylow hp G
  rw [sylowCount_eq_index hp hP] at h1 ⊢
  exact h.dvd_factorial_index h1

theorem sylowCount_dvd_size {p : Nat} (hp : IsPrime p) : sylowCount p G ∣ size G := by
  obtain ⟨P, hP⟩ := exists_sylow hp G
  exact ⟨_, (sylowCount_mul_normalizer hp hP).symm⟩

/-- **The Sylow test.** Let two different primes divide `n`. When no `d > 1` has `d ∣ n`,
`d ≡ 1 mod p` and `n ∣ d!`, no group of order `n` is simple. -/
theorem not_simple_of_no_candidate {n p q : Nat} (hp : IsPrime p) (hd : p ∣ n) (hq : IsPrime q)
    (hqp : q ≠ p) (hdq : q ∣ n) (h : ∀ d, d < n + 1 → d ∣ n → d % p = 1 → n ∣ factorial d → d = 1)
    (hG : size G = n) : ¬ IsSimple G := by
  subst hG
  intro hs
  have h1 := hs.sylowCount_ne_one hp hd hq hqp hdq
  have h2 := sylowCount_dvd_size (G := G) hp
  exact h1 (h _ (Nat.lt_succ_of_le (Nat.le_of_dvd (size_pos (1 : G)) h2)) h2 (sylow_three_mod hp)
    (hs.dvd_factorial_sylowCount hp h1))

/-! ## Counting elements of prime order -/

/-- When `p` divides `|G|` once, there are `n_p * (p - 1)` elements of order `p`. -/
theorem card_orderOf_eq {p m : Nat} (hp : IsPrime p) (h : size G = p * m) (hm : ¬ p ∣ m) :
    card (fun g : G => orderOf g = p) = (p - 1) * sylowCount p G := by
  have h' : size G = p ^ 1 * m := by rw [Nat.pow_one, h]
  have h1 : ∀ g : G, orderOf g = p ↔ IsSylow p (powers g) := fun g => by
    constructor
    · intro hg; exact ⟨1, m, h', hm, by rw [order_powers, hg, Nat.pow_one]⟩
    · intro hg; have := hg.order_eq hp h' hm; rwa [order_powers, Nat.pow_one] at this
  rw [card_congr h1]
  refine card_preimage powers _ _ fun P hP => ?_
  have hPo : P.order = p := by rw [hP.order_eq hp h' hm, Nat.pow_one]
  have h2 := card_erase (s := P.mem) (a := 1) P.one_mem
  rw [show card P.mem = p from hPo] at h2
  rw [show p - 1 = card (fun x => P.mem x ∧ x ≠ 1) by omega]
  refine card_congr fun g => ⟨?_, fun ⟨hg, h1⟩ => ?_⟩
  · rintro rfl
    refine ⟨mem_powers g, ?_⟩
    rintro rfl
    rw [order_powers, orderOf_eq_one.2 rfl] at hPo
    exact absurd hp.1 (by omega)
  · refine eq_of_order_le (powers_le hg) ?_
    rw [order_powers, hPo]
    have h4 := orderOf_dvd_order hg
    rw [hPo] at h4
    exact Nat.le_of_eq ((hp.2 _ h4).resolve_left fun h5 => h1 (orderOf_eq_one.1 h5)).symm

/-- **The counting argument.** Let `|G| = p ^ v * q` with `n_q = p ^ v`. The elements that do not
have order `q` are then just enough for one Sylow `p`-subgroup, so `n_p = 1`. -/
theorem sylowCount_eq_one_of_full {p q v : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q)
    (h : size G = p ^ v * q) (hn : sylowCount q G = p ^ v) : sylowCount p G = 1 := by
  have h1 : ¬ q ∣ p ^ v := fun hd =>
    (hp.2 q (hq.dvd_of_dvd_pow hd)).elim (fun e => absurd hq.1 (by omega)) fun e => hpq e.symm
  have h2 : ¬ p ∣ q := fun hd => (hq.2 p hd).elim (fun e => absurd hp.1 (by omega)) hpq
  have h3 := card_orderOf_eq hq (h.trans (Nat.mul_comm _ _)) h1
  have h4 := card_compl fun g : G => orderOf g = q
  have h5 : card (fun g : G => ¬ orderOf g = q) = p ^ v := by
    rw [h3, hn, h, Nat.mul_comm (p ^ v)] at h4
    obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by have := hq.1; omega⟩
    rw [Nat.succ_mul, Nat.add_sub_cancel] at h4
    omega
  have h6 : ∀ P : Subgroup G, IsSylow p P → ∀ g, P.mem g ↔ ¬ orderOf g = q := by
    intro P hP
    have ho := hP.order_eq hp h h2
    have hle : ∀ g, P.mem g → ¬ orderOf g = q := fun g hg e => h1 (by
      rw [← ho, ← e]; exact orderOf_dvd_order hg)
    exact fun g => ⟨hle g, eq_of_card_le hle (by rw [h5]; exact Nat.le_of_eq ho.symm) g⟩
  obtain ⟨P, hP⟩ := exists_sylow hp G
  rw [← card_eq_one P]
  exact card_congr fun Q => ⟨fun hQ => Subgroup.ext fun g => (h6 Q hQ g).trans (h6 P hP g).symm,
    by rintro rfl; exact hP⟩

/-! ## Families of orders -/

theorem dvd_two_primes {p q d : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : d ∣ p * q) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  by_cases hd : p ∣ d
  · obtain ⟨e, rfl⟩ := hd
    rcases hq.2 e (Nat.dvd_of_mul_dvd_mul_left hp.pos h) with rfl | rfl <;> simp
  · rcases hq.2 d ((hp.coprime hd).symm.dvd_of_dvd_mul_left h) with rfl | rfl <;> simp

theorem not_dvd_of_prime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ≠ q) : ¬ p ∣ q :=
  fun hd => (hq.2 p hd).elim (fun e => absurd hp.1 (by omega)) h

/-- **Order `p q`** with `p < q`: the Sylow `q`-subgroup is normal. -/
theorem sylowCount_pq {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hlt : p < q)
    (h : size G = p * q) : sylowCount q G = 1 := by
  have h1 := sylow_three_dvd (v := 1) hq (by rw [Nat.pow_one, h, Nat.mul_comm])
    (not_dvd_of_prime_ne hq hp (by omega))
  refine (hp.2 _ h1).resolve_right fun e => ?_
  have h2 := sylow_three_mod (G := G) hq
  rw [e, Nat.mod_eq_of_lt hlt] at h2
  exact absurd hp.1 (by omega)

theorem not_simple_pq {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (h : size G = p * q) : ¬ IsSimple G := by
  have key : ∀ {p q : Nat}, IsPrime p → IsPrime q → p < q → size G = p * q → ¬ IsSimple G :=
    fun hp hq hlt h hs => hs.sylowCount_ne_one hq (h ▸ Nat.dvd_mul_left _ _) hp (by omega)
      (h ▸ Nat.dvd_mul_right _ _) (sylowCount_pq hp hq hlt h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key hp hq hlt h
  · exact key hq hp hlt (h.trans (Nat.mul_comm _ _))

/-- **Order `p ^ v * q`** when none of `p, p², …, p ^ (v - 1)` is `1` modulo `q`: some Sylow
subgroup is normal, and the group is not simple. -/
theorem not_simple_pow_mul {p q v : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) (hv : 1 ≤ v)
    (hmod : ∀ j, 0 < j → j < v → p ^ j % q ≠ 1) (h : size G = p ^ v * q) : ¬ IsSimple G := by
  intro hs
  have hdp : p ∣ size G := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    exact ⟨p ^ w * q, by rw [h, Nat.pow_succ]; ac_rfl⟩
  have hdq : q ∣ size G := h ▸ Nat.dvd_mul_left _ _
  have h1 : ¬ q ∣ p ^ v := fun hd => not_dvd_of_prime_ne hq hp hne.symm (hq.dvd_of_dvd_pow hd)
  have h2 := sylow_three_dvd (v := 1) hq (by rw [Nat.pow_one, h, Nat.mul_comm]) h1
  obtain ⟨j, hj, e⟩ := hp.dvd_pow h2
  have h3 := sylow_three_mod (G := G) hq
  have h4 : j ≠ 0 := by
    rintro rfl
    exact hs.sylowCount_ne_one hq hdq hp hne hdp e
  have h5 : j = v := by
    refine Classical.byContradiction fun hjv => ?_
    exact hmod j (by omega) (by omega) (e ▸ h3)
  exact hs.sylowCount_ne_one hp hdp hq hne.symm hdq
    (sylowCount_eq_one_of_full hp hq hne h (by rw [e, h5]))

/-- **Order `p² q`** for different primes, in either size order: not simple. -/
theorem not_simple_p2q {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (h : size G = p ^ 2 * q) : ¬ IsSimple G := by
  by_cases hlt : p < q
  · refine not_simple_pow_mul hp hq hne (by omega) (fun j h0 h2 => ?_) h
    obtain rfl : j = 1 := by omega
    rw [Nat.pow_one, Nat.mod_eq_of_lt hlt]
    have := hp.1; omega
  · intro hs
    refine hs.sylowCount_ne_one hp ⟨p * q, by rw [h, Nat.pow_two, Nat.mul_assoc]⟩ hq hne.symm
      (h ▸ Nat.dvd_mul_left _ _) ?_
    have h1 := sylow_three_dvd hp h (not_dvd_of_prime_ne hp hq hne)
    refine (hq.2 _ h1).resolve_right fun e => ?_
    have h2 := sylow_three_mod (G := G) hp
    rw [e, Nat.mod_eq_of_lt (by omega)] at h2
    exact absurd hq.1 (by omega)

/-- **Order `p q r`** for three different primes: not simple. If no Sylow subgroup were normal, the
elements of orders `p`, `q`, `r` would be more than `p q r`. -/
theorem not_simple_pqr {p q r : Nat} (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hpq : p < q)
    (hqr : q < r) (h : size G = p * q * r) : ¬ IsSimple G := by
  intro hs
  have two : ∀ {a b : Nat}, IsPrime a → IsPrime b → ∀ {c}, IsPrime c → c ≠ a → c ≠ b → ¬ c ∣ a * b :=
    fun ha hb _ hc h1 h2 hd => (hc.dvd_mul hd).elim (not_dvd_of_prime_ne hc ha h1)
      (not_dvd_of_prime_ne hc hb h2)
  have ep : size G = p * (q * r) := by rw [h, Nat.mul_assoc]
  have eq : size G = q * (p * r) := by rw [h]; ac_rfl
  have er : size G = r * (p * q) := by rw [h]; ac_rfl
  have np := two hq hr hp (by omega) (by omega)
  have nq := two hp hr hq (by omega) (by omega)
  have nr := two hp hq hr (by omega) (by omega)
  have hdp : p ∣ size G := ⟨_, ep⟩
  have hdq : q ∣ size G := ⟨_, eq⟩
  have hdr : r ∣ size G := ⟨_, er⟩
  have small : ∀ {c d : Nat}, 2 ≤ c → c < d → c % d ≠ 1 := fun h1 h2 => by
    rw [Nat.mod_eq_of_lt h2]; omega
  have p2 := hp.1
  have cr : sylowCount r G = p * q := by
    have h1 := sylow_three_dvd (v := 1) hr (by rw [Nat.pow_one, er]) nr
    have h2 := sylow_three_mod (G := G) hr
    rcases dvd_two_primes hp hq h1 with e | e | e | e
    · exact absurd e (hs.sylowCount_ne_one hr hdr hp (by omega) hdp)
    · exact absurd (e ▸ h2) (small (by omega) (by omega))
    · exact absurd (e ▸ h2) (small (by omega) (by omega))
    · exact e
  have cq : r ≤ sylowCount q G := by
    have h1 := sylow_three_dvd (v := 1) hq (by rw [Nat.pow_one, eq]) nq
    have h2 := sylow_three_mod (G := G) hq
    rcases dvd_two_primes hp hr h1 with e | e | e | e
    · exact absurd e (hs.sylowCount_ne_one hq hdq hp (by omega) hdp)
    · exact absurd (e ▸ h2) (small (by omega) (by omega))
    · omega
    · rw [e]; exact Nat.le_mul_of_pos_left _ hp.pos
  have cp : q ≤ sylowCount p G := by
    have h1 := sylow_three_dvd (v := 1) hp (by rw [Nat.pow_one, ep]) np
    rcases dvd_two_primes hq hr h1 with e | e | e | e
    · exact absurd e (hs.sylowCount_ne_one hp hdp hq (by omega) hdq)
    · omega
    · omega
    · rw [e]; exact Nat.le_mul_of_pos_right _ hr.pos
  have kp := card_orderOf_eq hp ep np
  have kq := card_orderOf_eq hq eq nq
  have kr := card_orderOf_eq hr er nr
  rw [cr] at kr
  have mp : (p - 1) * q ≤ card fun g : G => orderOf g = p := kp ▸ Nat.mul_le_mul_left _ cp
  have mq : (q - 1) * r ≤ card fun g : G => orderOf g = q := kq ▸ Nat.mul_le_mul_left _ cq
  have t1 := card_or_disjoint (s := fun g : G => orderOf g = p) (t := fun g => orderOf g = q)
    fun g h1 h2 => by omega
  have t2 := card_or_disjoint (s := fun g : G => orderOf g = p ∨ orderOf g = q)
    (t := fun g => orderOf g = r) fun g h1 h2 => by omega
  have t3 := card_le_size fun g : G => (orderOf g = p ∨ orderOf g = q) ∨ orderOf g = r
  rw [t2, t1, kr, er] at t3
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at mp mq t3
  rw [Nat.succ_mul c, Nat.succ_mul a] at t3
  have h9 : 2 * b ≤ b * (c + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

end General

/-! ## Every composite order below 60 -/

/-- The test of `not_simple_of_no_candidate` for the pair of primes `p`, `q`. -/
def sylowTest (n p q : Nat) : Bool :=
  decide (IsPrime p) && decide (p ∣ n) && decide (IsPrime q) && decide (q ≠ p) && decide (q ∣ n) &&
    (List.range (n + 1)).all fun d =>
      !(decide (d ∣ n) && d % p == 1 && decide (n ∣ factorial d)) || d == 1

theorem not_simple_of_sylowTest {G : Type u} [Group G] [Fintype G] {n p q : Nat}
    (h : sylowTest n p q = true) (hG : size G = n) : ¬ IsSimple G := by
  simp only [sylowTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine not_simple_of_no_candidate h1 h2 h3 h4 h5 (fun d hd h7 h8 h9 => ?_) hG
  rcases h6 d hd with ((h | h) | h) | h
  · exact absurd h7 h
  · exact absurd h8 h
  · exact absurd h9 h
  · exact h

/-- Below 60 every composite number is a prime power, passes the Sylow test for some prime, or is
`30` or `56`. -/
theorem composite_below_60 : ∀ n, n < 60 → 2 ≤ n → ¬ IsPrime n → n = 30 ∨ n = 56 ∨
    (∃ p, p < 8 ∧ IsPrime p ∧ ∃ k, k < 6 ∧ n = p ^ (k + 2)) ∨
    ∃ p, p < 60 ∧ ∃ q, q < 60 ∧ sylowTest n p q = true := by
  decide +kernel

/-- `30` and `56` fail the Sylow test for all primes, so they need the counting argument. -/
theorem counting_needed : ∀ p, p < 60 → ∀ q, q < 60 → sylowTest 30 p q = false ∧ sylowTest 56 p q = false := by
  decide +kernel

/-- **No group of composite order below 60 is simple.** -/
theorem not_simple_below_60 {G : Type u} [Group G] [Fintype G] (h2 : 2 ≤ size G) (h60 : size G < 60)
    (hc : ¬ IsPrime (size G)) : ¬ IsSimple G := by
  rcases composite_below_60 _ h60 h2 hc with h | h | ⟨p, _, hp, k, _, h⟩ | ⟨p, _, q, _, h⟩
  · exact not_simple_pqr (p := 2) (q := 3) (r := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) h
  · refine not_simple_pow_mul (p := 2) (q := 7) (v := 3) (by decide) (by decide) (by decide)
      (by decide) (fun j h0 h3 => ?_) h
    match j, h0, h3 with
    | 1, _, _ => decide
    | 2, _, _ => decide
  · exact not_simple_prime_pow hp (by omega) h
  · exact not_simple_of_sylowTest h rfl

/-- A simple group of order below 60 has prime order and is cyclic. -/
theorem simple_below_60 {G : Type u} [Group G] [Fintype G] (h : IsSimple G) (h60 : size G < 60) :
    IsPrime (size G) ∧ IsCyclic G := by
  have hp : IsPrime (size G) := Classical.byContradiction fun hc => not_simple_below_60 h.one_lt h60 hc h
  exact ⟨hp, isCyclic_of_prime hp⟩

/-- **A simple group that is not abelian has at least 60 elements.** -/
theorem sixty_le_of_simple_nonabelian {G : Type u} [Group G] [Fintype G] (h : IsSimple G)
    (ha : ¬ IsAbelian G) : 60 ≤ size G :=
  Nat.not_lt.1 fun hlt => ha (simple_below_60 h hlt).2.abelian

end FiniteGroupsSylow
