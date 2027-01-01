/-!
# Elementary arithmetic from first principles

Primes, congruences, products over residues, Fermat, Wilson and the pairing lemma that
drives Euler's criterion. Only the built-in `Init` library is used.
-/

namespace DiophantineReciprocity

/-! ## Squares of integers -/

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  have := Int.natAbs_mul_self' a
  have := Int.mul_nonneg (Int.natCast_nonneg a.natAbs) (Int.natCast_nonneg a.natAbs)
  omega

theorem int_sq_pos {a : Int} (h : a ≠ 0) : 1 ≤ a * a := by
  have h1 := int_sq_nonneg a
  have h2 : a * a ≠ 0 := fun h2 => (Int.mul_eq_zero.mp h2).elim h h
  omega

theorem sq_mod_four (a : Int) : a * a % 4 = 0 ∨ a * a % 4 = 1 := by
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Int.mul_emod, h]

/-! ## Primes and Euclid's lemma -/

/-- A natural number is prime when it is at least two and has only the trivial divisors. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

theorem Prime.two_le {p : Nat} (h : Prime p) : 2 ≤ p := h.1

theorem Prime.pos {p : Nat} (h : Prime p) : 0 < p := by have := h.1; omega

/-- A prime is coprime to every number it does not divide. -/
theorem Prime.coprime_of_not_dvd {p a : Nat} (h : Prime p) (hn : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rcases h.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) hn

/-- **Euclid's lemma** for natural numbers. -/
theorem euclid_lemma {p a b : Nat} (h : Prime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((h.coprime_of_not_dvd ha).dvd_of_dvd_mul_left hd)

/-- **Euclid's lemma** for integers. -/
theorem euclid_lemma_int {p : Nat} {a b : Int} (h : Prime p) (hd : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have h1 : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hd
  rcases euclid_lemma h h1 with h2 | h2
  · exact Or.inl (Int.ofNat_dvd_left.mpr h2)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h2)

theorem Prime.dvd_of_dvd_sq {p : Nat} {a : Int} (h : Prime p) (hd : (p : Int) ∣ a * a) :
    (p : Int) ∣ a := (euclid_lemma_int h hd).elim id id

/-- Every number above one has a prime divisor. -/
theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n
    · obtain ⟨m, hm, h1, h2⟩ := h
      have hle := Nat.le_of_dvd (by omega) hm
      have h0 : m ≠ 0 := by
        intro h0; subst h0; have := Nat.eq_zero_of_zero_dvd hm; omega
      obtain ⟨p, hp, hpm⟩ := ih m (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpm hm⟩
    · refine ⟨n, ⟨hn, fun m hm => ?_⟩, Nat.dvd_refl n⟩
      by_cases h1 : m = 1
      · exact Or.inl h1
      · by_cases h2 : m = n
        · exact Or.inr h2
        · exact absurd ⟨m, hm, h1, h2⟩ h

/-- Trial division: no `k` with `2 ≤ k ≤ s` divides `p`. -/
def noDivisorUpTo (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | s + 2 => p % (s + 2) != 0 && noDivisorUpTo p (s + 1)

theorem noDivisorUpTo_spec (p s : Nat) (h : noDivisorUpTo p s = true) :
    ∀ k, 2 ≤ k → k ≤ s → ¬ k ∣ p := by
  induction s with
  | zero => intro k h2 h3; omega
  | succ s ih =>
    match s, ih, h with
    | 0, _, _ => intro k h2 h3; omega
    | s + 1, ih, h =>
      simp only [noDivisorUpTo, Bool.and_eq_true, bne_iff_ne] at h
      intro k h2 h3 hd
      by_cases hk : k = s + 2
      · subst hk; exact h.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih h.2 k h2 (by omega) hd

/-- Trial division up to a bound `s` with `p < (s+1)²` certifies primality. -/
theorem prime_of_trial {p s : Nat} (h2 : 2 ≤ p) (hs : p < (s + 1) * (s + 1))
    (h : noDivisorUpTo p s = true) : Prime p := by
  refine ⟨h2, fun m hm => ?_⟩
  by_cases h1 : m = 1
  · exact Or.inl h1
  · refine Or.inr ?_
    obtain ⟨c, hc⟩ := hm
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hc; omega
    have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; omega
    have hms : ¬ m ≤ s := fun hle =>
      noDivisorUpTo_spec p s h m (by omega) hle ⟨c, hc⟩
    by_cases hc1 : c = 1
    · subst hc1; omega
    · exfalso
      have hcs : ¬ c ≤ s := fun hle =>
        noDivisorUpTo_spec p s h c (by omega) hle ⟨m, by rw [hc, Nat.mul_comm]⟩
      have : (s + 1) * (s + 1) ≤ m * c := Nat.mul_le_mul (by omega) (by omega)
      omega

/-! ## Congruences -/

/-- `a ≡ b (mod n)` for integers. -/
def Cong (n a b : Int) : Prop := n ∣ a - b

theorem Cong.refl (n a : Int) : Cong n a a := ⟨0, by omega⟩

theorem Cong.of_eq {n a b : Int} (h : a = b) : Cong n a b := h ▸ Cong.refl n a

theorem Cong.symm {n a b : Int} (h : Cong n a b) : Cong n b a := by
  obtain ⟨c, hc⟩ := h; exact ⟨-c, by grind⟩

theorem Cong.trans {n a b c : Int} (h : Cong n a b) (h' : Cong n b c) : Cong n a c := by
  obtain ⟨u, hu⟩ := h; obtain ⟨v, hv⟩ := h'; exact ⟨u + v, by grind⟩

theorem Cong.mul {n a b c d : Int} (h : Cong n a b) (h' : Cong n c d) :
    Cong n (a * c) (b * d) := by
  obtain ⟨u, hu⟩ := h; obtain ⟨v, hv⟩ := h'; exact ⟨u * c + b * v, by grind⟩

theorem Cong.add {n a b c d : Int} (h : Cong n a b) (h' : Cong n c d) :
    Cong n (a + c) (b + d) := by
  obtain ⟨u, hu⟩ := h; obtain ⟨v, hv⟩ := h'; exact ⟨u + v, by grind⟩

theorem Cong.pow {n a b : Int} (h : Cong n a b) (k : Nat) : Cong n (a ^ k) (b ^ k) := by
  induction k with
  | zero => rw [Int.pow_zero, Int.pow_zero]; exact Cong.refl _ _
  | succ k ih => rw [Int.pow_succ, Int.pow_succ]; exact ih.mul h

theorem Cong.dvd_iff {n a b : Int} (h : Cong n a b) : n ∣ a ↔ n ∣ b := by
  obtain ⟨c, hc⟩ := h
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u - c, by grind⟩
  · rintro ⟨u, hu⟩; exact ⟨u + c, by grind⟩

/-- A number is congruent to its remainder. -/
theorem cong_natCast_mod (a p : Nat) : Cong p ((a % p : Nat) : Int) a := by
  refine ⟨-((a / p : Nat) : Int), ?_⟩
  have h : ((p * (a / p) + a % p : Nat) : Int) = (a : Int) := by rw [Nat.div_add_mod]
  rw [Int.natCast_add, Int.natCast_mul] at h
  grind

theorem cong_emod (a p : Int) : Cong p (a % p) a :=
  ⟨-(a / p), by have := Int.mul_ediv_add_emod a p; grind⟩

/-- A factor prime to `p` can be cancelled from a congruence. -/
theorem Cong.cancel {p : Nat} {c a b : Int} (hp : Prime p) (hc : ¬ (p : Int) ∣ c)
    (h : Cong p (c * a) (c * b)) : Cong p a b := by
  have h1 : (p : Int) ∣ c * (a - b) := by
    obtain ⟨u, hu⟩ := h; exact ⟨u, by grind⟩
  exact (euclid_lemma_int hp h1).resolve_left hc

/-- Two integers closer than `n` that are congruent mod `n` are equal. -/
theorem Cong.eq_of_close {n a b : Int} (h : Cong n a b) (h1 : a - b < n) (h2 : b - a < n) :
    a = b := by
  obtain ⟨c, hc⟩ := h
  have hn : 0 < n := by omega
  have hc0 : c = 0 := by
    by_cases h3 : 1 ≤ c
    · have := Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt hn); omega
    · by_cases h4 : c ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left h4 (Int.le_of_lt hn); omega
      · omega
  subst hc0; omega

/-! ## Lists of residues -/

/-- The list `[n, n-1, ..., 1]`. -/
def upto : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: upto n

theorem mem_upto {n k : Nat} : k ∈ upto n ↔ 1 ≤ k ∧ k ≤ n := by
  induction n with
  | zero => simp [upto]; omega
  | succ n ih => simp only [upto, List.mem_cons, ih]; omega

theorem nodup_upto (n : Nat) : (upto n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨fun h => ?_, ih⟩
    have := (mem_upto.mp h).2; omega

theorem length_upto (n : Nat) : (upto n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [upto, ih]

/-- A list without repetition that fits inside another and is at least as long is a
rearrangement of it. -/
theorem perm_of_nodup_subset {l m : List Nat} (hl : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ m) (hlen : m.length ≤ l.length) : l.Perm m := by
  induction l generalizing m with
  | nil =>
    have : m = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst this; exact List.Perm.refl _
  | cons a l ih =>
    have ha : a ∈ m := hs a (by simp)
    have hnd := List.nodup_cons.mp hl
    have hp := List.perm_cons_erase ha
    refine List.Perm.trans (List.Perm.cons a (ih hnd.2 (fun x hx => ?_) ?_)) hp.symm
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hs x (by simp [hx]))
    · have := hp.length_eq
      simp only [List.length_cons] at this hlen
      omega

/-- An injective self-map of a list without repetition rearranges it. -/
theorem perm_map_self {l : List Nat} (hl : l.Nodup) (f : Nat → Nat)
    (hm : ∀ x ∈ l, f x ∈ l) (hi : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Perm l := by
  refine perm_of_nodup_subset ?_ ?_ (by simp)
  · clear hm
    induction l with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      have hnd := List.nodup_cons.mp hl
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun h => ?_, ih hnd.2 fun x hx y hy =>
        hi x (by simp [hx]) y (by simp [hy])⟩
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp h
      have := hi b (by simp [hb]) a (by simp) hab
      exact hnd.1 (this ▸ hb)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
    exact hxy ▸ hm y hy

/-- Product of an integer-valued function over a list. -/
def prodOver (f : Nat → Int) : List Nat → Int
  | [] => 1
  | a :: l => f a * prodOver f l

theorem prodOver_perm (f : Nat → Int) {l m : List Nat} (h : l.Perm m) :
    prodOver f l = prodOver f m := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [prodOver, ih]
  | swap a b l => simp only [prodOver]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodOver_map (f : Nat → Int) (g : Nat → Nat) (l : List Nat) :
    prodOver f (l.map g) = prodOver (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, prodOver, ih]

theorem prodOver_mul (f g : Nat → Int) (l : List Nat) :
    prodOver (fun x => f x * g x) l = prodOver f l * prodOver g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [prodOver, ih]; grind

theorem prodOver_const (c : Int) (l : List Nat) :
    prodOver (fun _ => c) l = c ^ l.length := by
  induction l with
  | nil => exact (Int.pow_zero c).symm
  | cons a l ih => simp only [prodOver, ih, List.length_cons, Int.pow_succ]; grind

theorem prodOver_cong {n : Int} {f g : Nat → Int} {l : List Nat}
    (h : ∀ x ∈ l, Cong n (f x) (g x)) : Cong n (prodOver f l) (prodOver g l) := by
  induction l with
  | nil => exact Cong.refl _ _
  | cons a l ih =>
    exact (h a (by simp)).mul (ih fun x hx => h x (by simp [hx]))

theorem not_dvd_prodOver {p : Nat} (hp : Prime p) {f : Nat → Int} {l : List Nat}
    (h : ∀ x ∈ l, ¬ (p : Int) ∣ f x) : ¬ (p : Int) ∣ prodOver f l := by
  induction l with
  | nil =>
    intro hd
    have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa [prodOver] using hd)
    have := Nat.le_of_dvd (by omega) h1
    have := hp.two_le; omega
  | cons a l ih =>
    intro hd
    rcases euclid_lemma_int hp hd with h1 | h1
    · exact h a (by simp) h1
    · exact ih (fun x hx => h x (by simp [hx])) h1

/-- The factorial as an integer product. -/
def fact (n : Nat) : Int := prodOver (fun k => (k : Int)) (upto n)

theorem fact_zero : fact 0 = 1 := rfl

theorem fact_succ (n : Nat) : fact (n + 1) = ((n + 1 : Nat) : Int) * fact n := rfl

theorem not_dvd_of_lt {p k : Nat} (h1 : 1 ≤ k) (h2 : k < p) : ¬ (p : Int) ∣ (k : Int) := by
  intro h
  have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega

theorem not_dvd_fact {p n : Nat} (hp : Prime p) (h : n < p) : ¬ (p : Int) ∣ fact n :=
  not_dvd_prodOver hp fun x hx => by
    have := mem_upto.mp hx; exact not_dvd_of_lt this.1 (by omega)

/-! ## Reduction of an integer to a residue -/

/-- The remainder of an integer modulo `p`, as a natural number. -/
def residue (p : Nat) (a : Int) : Nat := (a % (p : Int)).toNat

theorem residue_cong {p : Nat} (hp : 0 < p) (a : Int) : Cong p (residue p a : Int) a := by
  have h : ((residue p a : Nat) : Int) = a % (p : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [h]; exact cong_emod a p

theorem residue_lt {p : Nat} (hp : 0 < p) (a : Int) : residue p a < p := by
  have h1 := Int.emod_lt_of_pos a (show (0 : Int) < p by omega)
  have h2 := Int.emod_nonneg a (show (p : Int) ≠ 0 by omega)
  unfold residue; omega

theorem residue_pos {p : Nat} (hp : 0 < p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    1 ≤ residue p a := by
  by_cases h : residue p a = 0
  · have h1 := residue_cong hp a
    rw [h] at h1
    exact absurd ((h1.dvd_iff).mp ⟨0, by simp⟩) ha
  · omega

theorem residue_eq_of_cong {p x y : Nat} (hx : x < p) (hy : y < p)
    (h : Cong p (x : Int) y) : x = y := by
  have := h.eq_of_close (by omega) (by omega); omega

/-! ## Fermat's little theorem and inverses -/

theorem mul_residue_perm {p : Nat} (hp : Prime p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    ((upto (p - 1)).map fun k : Nat => residue p (a * (k : Int))).Perm (upto (p - 1)) := by
  have hp0 := hp.pos
  have hk : ∀ k ∈ upto (p - 1), ¬ (p : Int) ∣ (k : Int) := fun k hk => by
    have := mem_upto.mp hk; exact not_dvd_of_lt this.1 (by omega)
  refine perm_map_self (nodup_upto _) _ (fun x hx => ?_) (fun x hx y hy h => ?_)
  · have h1 := residue_lt hp0 (a * x)
    have h2 := residue_pos hp0 (a := a * x) fun h =>
      (euclid_lemma_int hp h).elim ha (hk x hx)
    exact mem_upto.mpr ⟨h2, by omega⟩
  · have h1 : Cong p (a * x) (a * y) :=
      (residue_cong hp0 _).symm.trans ((Cong.of_eq (by rw [h])).trans (residue_cong hp0 _))
    have hx' := mem_upto.mp hx
    have hy' := mem_upto.mp hy
    exact residue_eq_of_cong (by omega) (by omega) (h1.cancel hp ha)

/-- **Fermat's little theorem.** -/
theorem fermat_little {p : Nat} (hp : Prime p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    Cong p (a ^ (p - 1)) 1 := by
  have h1 : Cong p (prodOver (fun k => a * (k : Int)) (upto (p - 1))) (fact (p - 1)) := by
    have h2 := prodOver_perm (fun k => (k : Int)) (mul_residue_perm hp ha)
    rw [prodOver_map] at h2
    exact (prodOver_cong fun x _ => (residue_cong hp.pos (a * x)).symm).trans (Cong.of_eq h2)
  rw [prodOver_mul, prodOver_const, length_upto] at h1
  refine Cong.cancel hp (not_dvd_fact hp (n := p - 1) (by have := hp.pos; omega)) ?_
  exact (Cong.of_eq (Int.mul_comm _ _)).trans (h1.trans (Cong.of_eq (Int.mul_one _).symm))

/-- **Bezout's identity**, with coefficients from the extended Euclidean algorithm. -/
theorem bezout (a b : Nat) : ∃ u v : Int, u * a + v * b = (Nat.gcd a b : Nat) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by simp⟩
  | H1 a b _ ih =>
    obtain ⟨u, v, h⟩ := ih
    refine ⟨v - u * ((b / a : Nat) : Int), u, ?_⟩
    rw [Nat.gcd_rec a b, ← h]
    have h1 : ((a * (b / a) + b % a : Nat) : Int) = (b : Int) := by rw [Nat.div_add_mod]
    rw [Int.natCast_add, Int.natCast_mul] at h1
    grind

/-- Every residue prime to `p` has an inverse modulo `p`. -/
theorem exists_inverse {p : Nat} (hp : Prime p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    ∃ b : Int, Cong p (a * b) 1 := by
  refine ⟨a ^ (p - 2), ?_⟩
  have h := fermat_little hp ha
  have h1 : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
  rw [h1, Int.pow_succ] at h
  exact (Cong.of_eq (Int.mul_comm _ _)).trans h

/-! ## The pairing lemma, Wilson's theorem -/

/-- If a list without repetition is closed under a fixed-point-free involution `σ` with
`x * σ x ≡ c`, its product is `c` to the power half its length. -/
theorem prod_of_pairing {n c : Int} (σ : Nat → Nat) (k : Nat) (l : List Nat)
    (hk : l.length ≤ k) (hl : l.Nodup) (hm : ∀ x ∈ l, σ x ∈ l) (hi : ∀ x ∈ l, σ (σ x) = x)
    (hf : ∀ x ∈ l, σ x ≠ x) (hc : ∀ x ∈ l, Cong n ((x : Int) * (σ x : Int)) c) :
    ∃ m, l.length = 2 * m ∧ Cong n (prodOver (fun x => (x : Int)) l) (c ^ m) := by
  induction k generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; exact ⟨0, rfl, Cong.of_eq (Int.pow_zero c).symm⟩
  | succ k ih =>
    match l, hk, hl, hm, hi, hf, hc with
    | [], _, _, _, _, _, _ => exact ⟨0, rfl, Cong.of_eq (Int.pow_zero c).symm⟩
    | x :: t, hk, hl, hm, hi, hf, hc =>
      have hnd := List.nodup_cons.mp hl
      have hx : x ∈ x :: t := by simp
      have hσ : σ x ∈ t := by
        rcases List.mem_cons.mp (hm x hx) with h | h
        · exact absurd h (hf x hx)
        · exact h
      have hp := List.perm_cons_erase hσ
      have hlen := hp.length_eq
      simp only [List.length_cons] at hlen hk
      have hmem : ∀ y ∈ t.erase (σ x), y ∈ t := fun y hy => List.mem_of_mem_erase hy
      obtain ⟨m, hm1, hm2⟩ := ih (t.erase (σ x)) (by omega) (hnd.2.erase _)
        (fun y hy => by
          have hyt := hmem y hy
          have hyl : y ∈ x :: t := by simp [hyt]
          have hne : y ≠ σ x := ((hnd.2.mem_erase_iff).mp hy).1
          have h1 : σ y ≠ σ x := fun h => by
            have h2 := hi y hyl; rw [h, hi x hx] at h2
            exact hnd.1 (h2 ▸ hyt)
          have h3 : σ y ≠ x := fun h => by
            have h2 := hi y hyl; rw [h] at h2; exact hne h2.symm
          rcases List.mem_cons.mp (hm y hyl) with h | h
          · exact absurd h h3
          · exact (List.mem_erase_of_ne h1).mpr h)
        (fun y hy => hi y (by simp [hmem y hy])) (fun y hy => hf y (by simp [hmem y hy]))
        (fun y hy => hc y (by simp [hmem y hy]))
      refine ⟨m + 1, by simp only [List.length_cons]; omega, ?_⟩
      have h1 : prodOver (fun x => (x : Int)) (x :: t) =
          ((x : Int) * (σ x : Int)) * prodOver (fun x => (x : Int)) (t.erase (σ x)) := by
        rw [prodOver, prodOver_perm _ hp, prodOver, Int.mul_assoc]
      rw [h1, Int.pow_succ]
      exact ((hc x hx).mul hm2).trans (Cong.of_eq (Int.mul_comm _ _))

/-- The partner of `k` with product `a` modulo `p`. -/
def partner (p : Nat) (a : Int) (k : Nat) : Nat := residue p (a * (k : Int) ^ (p - 2))

theorem partner_spec {p : Nat} (hp : Prime p) (a : Int) {k : Nat} (h1 : 1 ≤ k) (h2 : k < p) :
    Cong p ((k : Int) * (partner p a k : Int)) a := by
  have h := fermat_little hp (not_dvd_of_lt h1 h2)
  have h3 : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
  rw [h3, Int.pow_succ] at h
  have h4 := (Cong.refl p (k : Int)).mul (residue_cong hp.pos (a * (k : Int) ^ (p - 2)))
  refine h4.trans ?_
  have h5 := (Cong.refl p a).mul h
  exact (Cong.of_eq (by grind)).trans (h5.trans (Cong.of_eq (Int.mul_one _)))

theorem partner_range {p : Nat} (hp : Prime p) {a : Int} (ha : ¬ (p : Int) ∣ a) {k : Nat}
    (h1 : 1 ≤ k) (h2 : k < p) : 1 ≤ partner p a k ∧ partner p a k < p := by
  refine ⟨?_, residue_lt hp.pos _⟩
  by_cases h : partner p a k = 0
  · have h3 := partner_spec hp a h1 h2
    rw [h] at h3
    exact absurd ((h3.dvd_iff).mp ⟨0, by simp⟩) ha
  · omega

theorem partner_partner {p : Nat} (hp : Prime p) {a : Int} (ha : ¬ (p : Int) ∣ a) {k : Nat}
    (h1 : 1 ≤ k) (h2 : k < p) : partner p a (partner p a k) = k := by
  have hr := partner_range hp ha h1 h2
  have h3 := partner_spec hp a hr.1 hr.2
  have h4 := partner_spec hp a h1 h2
  have h5 := (h3.trans h4.symm).trans (Cong.of_eq (Int.mul_comm _ _))
  exact residue_eq_of_cong (partner_range hp ha hr.1 hr.2).2 h2
    (h5.cancel hp (not_dvd_of_lt hr.1 hr.2))

/-- The only square roots of one modulo a prime are `1` and `-1`. -/
theorem sq_eq_one {p : Nat} (hp : Prime p) {x : Int} (h : Cong p (x * x) 1) :
    Cong p x 1 ∨ Cong p x (-1) := by
  have h1 : (p : Int) ∣ (x - 1) * (x + 1) := by
    obtain ⟨c, hc⟩ := h; exact ⟨c, by grind⟩
  rcases euclid_lemma_int hp h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (by obtain ⟨c, hc⟩ := h2; exact ⟨c, by omega⟩)

/-- **Wilson's theorem**: `(p-1)! ≡ -1 (mod p)`. -/
theorem wilson {p : Nat} (hp : Prime p) : Cong p (fact (p - 1)) (-1) := by
  by_cases h2 : p = 2
  · subst h2; exact ⟨1, by decide⟩
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have h1n : ¬ (p : Int) ∣ 1 := not_dvd_of_lt (k := 1) (by omega) (by omega)
    have hmem : ∀ x, x ∈ (upto (p - 2)).erase 1 ↔ x ≠ 1 ∧ 1 ≤ x ∧ x ≤ p - 2 := fun x => by
      rw [(nodup_upto _).mem_erase_iff, mem_upto]
    have hedge : ∀ x : Nat, 1 ≤ x → x < p → Cong p ((x : Int) * x) 1 → x = 1 ∨ x = p - 1 := by
      intro x hx1 hx2 hx
      rcases sq_eq_one hp hx with h | h
      · exact Or.inl (residue_eq_of_cong hx2 (by omega) h)
      · refine Or.inr (residue_eq_of_cong hx2 (by omega) (h.trans ⟨-1, ?_⟩))
        omega
    obtain ⟨m, -, hm⟩ := prod_of_pairing (n := (p : Int)) (c := 1) (partner p 1) _
      ((upto (p - 2)).erase 1) (Nat.le_refl _) ((nodup_upto _).erase _)
      (fun x hx => by
        obtain ⟨hx0, hx1, hx2⟩ := (hmem x).mp hx
        have hr := partner_range hp h1n hx1 (by omega)
        have hs := partner_spec hp 1 hx1 (show x < p by omega)
        refine (hmem _).mpr ⟨fun h => ?_, hr.1, ?_⟩
        · rw [h] at hs
          exact hx0 (residue_eq_of_cong (by omega) (by omega)
            ((Cong.of_eq (Int.mul_one _).symm).trans hs))
        · by_cases h : partner p 1 x = p - 1
          · exfalso
            have h4 : Cong p ((x : Int) * ((p - 1 : Nat) : Int)) (-(x : Int)) :=
              ⟨x, by have : ((p - 1 : Nat) : Int) = p - 1 := by omega
                     rw [this]; grind⟩
            rw [h] at hs
            obtain ⟨c, hc⟩ := h4.symm.trans hs
            have h5 : Cong p (x : Int) ((p - 1 : Nat) : Int) := ⟨-c - 1, by
              have : ((p - 1 : Nat) : Int) = p - 1 := by omega
              rw [this]; grind⟩
            have := residue_eq_of_cong (by omega) (by omega) h5; omega
          · omega)
      (fun x hx => by
        obtain ⟨_, hx1, hx2⟩ := (hmem x).mp hx
        exact partner_partner hp h1n hx1 (by omega))
      (fun x hx h => by
        obtain ⟨hx0, hx1, hx2⟩ := (hmem x).mp hx
        have hs := partner_spec hp 1 hx1 (show x < p by omega)
        rw [h] at hs
        rcases hedge x hx1 (by omega) hs with h' | h' <;> omega)
      (fun x hx => by
        obtain ⟨_, hx1, hx2⟩ := (hmem x).mp hx
        exact partner_spec hp 1 hx1 (by omega))
    rw [Int.one_pow] at hm
    have h4 : fact (p - 1) = ((p - 1 : Nat) : Int) * fact (p - 2) := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, fact_succ]
    have h5 : fact (p - 2) = prodOver (fun x => (x : Int)) ((upto (p - 2)).erase 1) := by
      have h6 : 1 ∈ upto (p - 2) := mem_upto.mpr ⟨by omega, by omega⟩
      rw [fact, prodOver_perm _ (List.perm_cons_erase h6), prodOver]; simp
    rw [h4, h5]
    refine ((Cong.refl _ _).mul hm).trans ⟨1, by omega⟩

/-- A least witness exists for every satisfiable property of natural numbers. -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hP⟩ := h; exact ih m hm hP
    · exact ⟨n, hn, fun m hm hP => h ⟨m, hm, hP⟩⟩

end DiophantineReciprocity
