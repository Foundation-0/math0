import DiophantineReciprocity.Arithmetic

/-!
# The law of quadratic reciprocity

Euler's criterion, Gauss's lemma, both supplementary laws, Eisenstein's lattice count and
the full reciprocity law for distinct odd primes.
-/

namespace DiophantineReciprocity

/-! ## Signs -/

theorem neg_one_pow_even {n : Nat} (h : n % 2 = 0) : (-1 : Int) ^ n = 1 := by
  have : n = 2 * (n / 2) := by omega
  rw [this, Int.pow_mul]
  exact Int.one_pow

theorem neg_one_pow_odd {n : Nat} (h : n % 2 = 1) : (-1 : Int) ^ n = -1 := by
  have : n = 2 * (n / 2) + 1 := by omega
  rw [this, Int.pow_succ, neg_one_pow_even (by omega)]; rfl

theorem neg_one_pow_cases (n : Nat) : (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact Or.inl (neg_one_pow_even h)
  · exact Or.inr (neg_one_pow_odd h)

theorem neg_one_pow_congr {m n : Nat} (h : (m + n) % 2 = 0) : (-1 : Int) ^ m = (-1) ^ n := by
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1
  · rw [neg_one_pow_even h1, neg_one_pow_even (by omega)]
  · rw [neg_one_pow_odd h1, neg_one_pow_odd (by omega)]

theorem neg_one_pow_eq_one_iff (n : Nat) : (-1 : Int) ^ n = 1 ↔ n % 2 = 0 := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one n with h1 | h1
    · exact h1
    · rw [neg_one_pow_odd h1] at h; exact absurd h (by decide)
  · exact neg_one_pow_even

theorem odd_of_prime {p : Nat} (hp : Prime p) (h2 : p ≠ 2) : p % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  · exact h

/-! ## The Legendre symbol -/

/-- The Legendre symbol: `0` if `p ∣ a`, `1` if `a` is a nonzero square mod `p`, and `-1`
otherwise. It is defined by direct search, not by a formula. -/
def legendre (a : Int) (p : Nat) : Int :=
  if a % (p : Int) = 0 then 0
  else if (List.range p).any (fun x => ((x : Int) * x - a) % (p : Int) == 0) then 1 else -1

theorem legendre_eq_zero_iff (a : Int) (p : Nat) : legendre a p = 0 ↔ (p : Int) ∣ a := by
  unfold legendre
  constructor
  · intro h
    by_cases h0 : a % (p : Int) = 0
    · exact Int.dvd_of_emod_eq_zero h0
    · simp only [h0, ↓reduceIte] at h
      split at h <;> omega
  · intro h
    simp only [Int.emod_eq_zero_of_dvd h, ↓reduceIte]

/-- For `a` prime to `p`, the symbol is `1` exactly when `a` is a square modulo `p`. -/
theorem legendre_eq_one_iff {p : Nat} (hp : 0 < p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    legendre a p = 1 ↔ ∃ x : Int, Cong p (x * x) a := by
  have h0 : ¬ a % (p : Int) = 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
  unfold legendre
  simp only [h0, ↓reduceIte]
  constructor
  · intro h
    split at h
    · rename_i h1
      obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h1
      exact ⟨x, Int.dvd_of_emod_eq_zero (by simpa using hx)⟩
    · omega
  · rintro ⟨x, hx⟩
    have h1 : (List.range p).any (fun x => ((x : Int) * x - a) % (p : Int) == 0) = true := by
      refine List.any_eq_true.mpr ⟨residue p x, List.mem_range.mpr (residue_lt hp x), ?_⟩
      have h2 := ((residue_cong hp x).mul (residue_cong hp x)).trans hx
      simpa using Int.emod_eq_zero_of_dvd h2
    simp only [h1, ↓reduceIte]

theorem legendre_cases {p : Nat} {a : Int} (ha : ¬ (p : Int) ∣ a) :
    legendre a p = 1 ∨ legendre a p = -1 := by
  have h0 : ¬ a % (p : Int) = 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
  unfold legendre
  simp only [h0, ↓reduceIte]
  split <;> simp

theorem legendre_mul_self {p : Nat} {a : Int} (ha : ¬ (p : Int) ∣ a) :
    legendre a p * legendre a p = 1 := by
  rcases legendre_cases ha with h | h <;> rw [h] <;> rfl

theorem legendre_bounds (a : Int) (p : Nat) : -1 ≤ legendre a p ∧ legendre a p ≤ 1 := by
  by_cases h : (p : Int) ∣ a
  · rw [(legendre_eq_zero_iff a p).mpr h]; decide
  · rcases legendre_cases h with h | h <;> rw [h] <;> decide

/-- **Euler's criterion**: `a^((p-1)/2) ≡ (a/p) (mod p)` for every odd prime `p`. -/
theorem euler_criterion {p : Nat} (hp : Prime p) (h2 : p ≠ 2) (a : Int) :
    Cong p (a ^ ((p - 1) / 2)) (legendre a p) := by
  have hodd := odd_of_prime hp h2
  have hp2 := hp.two_le
  by_cases ha : (p : Int) ∣ a
  · rw [(legendre_eq_zero_iff a p).mpr ha]
    have h1 : (p - 1) / 2 = ((p - 1) / 2 - 1) + 1 := by omega
    rw [h1, Int.pow_succ]
    obtain ⟨c, hc⟩ := ha
    exact ⟨a ^ ((p - 1) / 2 - 1) * c, by rw [hc]; grind⟩
  · by_cases hs : ∃ x : Int, Cong p (x * x) a
    · rw [(legendre_eq_one_iff hp.pos ha).mpr hs]
      obtain ⟨x, hx⟩ := hs
      have hxp : ¬ (p : Int) ∣ x := fun h => ha (hx.dvd_iff.mp (Int.dvd_mul_of_dvd_left h))
      have h1 := fermat_little hp hxp
      have h3 : p - 1 = 2 * ((p - 1) / 2) := by omega
      rw [h3, Int.pow_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul] at h1
      exact (hx.symm.pow _).trans h1
    · have hl : legendre a p = -1 := by
        rcases legendre_cases ha with h | h
        · exact absurd ((legendre_eq_one_iff hp.pos ha).mp h) hs
        · exact h
      rw [hl]
      have hr : ∀ x ∈ upto (p - 1), 1 ≤ x ∧ x < p := fun x hx => by
        have := mem_upto.mp hx; omega
      obtain ⟨m, hm1, hm2⟩ := prod_of_pairing (n := (p : Int)) (c := a) (partner p a) _
        (upto (p - 1)) (Nat.le_refl _) (nodup_upto _)
        (fun x hx => by
          have h := partner_range hp ha (hr x hx).1 (hr x hx).2
          exact mem_upto.mpr ⟨h.1, by omega⟩)
        (fun x hx => partner_partner hp ha (hr x hx).1 (hr x hx).2)
        (fun x hx h => hs ⟨x, by
          have h3 := partner_spec hp a (hr x hx).1 (hr x hx).2
          rw [h] at h3; exact h3⟩)
        (fun x hx => partner_spec hp a (hr x hx).1 (hr x hx).2)
      rw [length_upto] at hm1
      have h3 : (p - 1) / 2 = m := by omega
      rw [h3]
      exact hm2.symm.trans (wilson hp)

/-- Two values in `{-1, 0, 1}` that agree modulo an odd prime are equal. -/
theorem eq_of_cong_small {p : Nat} (hp : 3 ≤ p) {a b : Int} (h : Cong p a b)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) : a = b :=
  h.eq_of_close (by omega) (by omega)

theorem three_le_of_odd_prime {p : Nat} (hp : Prime p) (h2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le; omega

/-- The Legendre symbol is multiplicative. -/
theorem legendre_mul {p : Nat} (hp : Prime p) (h2 : p ≠ 2) (a b : Int) :
    legendre (a * b) p = legendre a p * legendre b p := by
  have h := ((euler_criterion hp h2 (a * b)).symm.trans
    (Cong.of_eq (Int.mul_pow))).trans ((euler_criterion hp h2 a).mul (euler_criterion hp h2 b))
  refine eq_of_cong_small (three_le_of_odd_prime hp h2) h (legendre_bounds _ _) ?_
  by_cases ha : (p : Int) ∣ a
  · rw [(legendre_eq_zero_iff a p).mpr ha]; simp
  · by_cases hb : (p : Int) ∣ b
    · rw [(legendre_eq_zero_iff b p).mpr hb]; simp
    · rcases legendre_cases ha with h | h <;> rcases legendre_cases hb with h' | h' <;>
        rw [h, h'] <;> decide

/-- The Legendre symbol depends only on the residue class. -/
theorem legendre_congr {p : Nat} (hp : Prime p) (h2 : p ≠ 2) {a b : Int} (h : Cong p a b) :
    legendre a p = legendre b p :=
  eq_of_cong_small (three_le_of_odd_prime hp h2)
    (((euler_criterion hp h2 a).symm.trans (h.pow _)).trans (euler_criterion hp h2 b))
    (legendre_bounds _ _) (legendre_bounds _ _)

/-! ## The first supplementary law -/

/-- **First supplementary law**: `(-1/p) = (-1)^((p-1)/2)`. -/
theorem first_supplementary {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    legendre (-1) p = (-1) ^ ((p - 1) / 2) := by
  refine eq_of_cong_small (three_le_of_odd_prime hp h2) (euler_criterion hp h2 (-1)).symm
    (legendre_bounds _ _) ?_
  rcases neg_one_pow_cases ((p - 1) / 2) with h | h <;> rw [h] <;> decide

theorem not_dvd_neg_one {p : Nat} (hp : Prime p) : ¬ (p : Int) ∣ -1 := by
  intro h
  have h1 : p ∣ 1 := by simpa using Int.ofNat_dvd_left.mp h
  have := Nat.le_of_dvd (by omega) h1
  have := hp.two_le; omega

/-- `-1` is a square modulo an odd prime `p` exactly when `p ≡ 1 (mod 4)`. -/
theorem neg_one_square_iff {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    (∃ x : Int, Cong p (x * x) (-1)) ↔ p % 4 = 1 := by
  have hodd := odd_of_prime hp h2
  rw [← legendre_eq_one_iff hp.pos (not_dvd_neg_one hp), first_supplementary hp h2,
    neg_one_pow_eq_one_iff]
  omega

/-! ## Gauss's lemma -/

/-- Sum of a natural-valued function over a list. -/
def sumOver (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => f a + sumOver f l

theorem sumOver_perm (f : Nat → Nat) {l m : List Nat} (h : l.Perm m) :
    sumOver f l = sumOver f m := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sumOver, ih]
  | swap a b l => simp only [sumOver]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumOver_map (f g : Nat → Nat) (l : List Nat) :
    sumOver f (l.map g) = sumOver (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, sumOver, ih]

theorem sumOver_add (f g : Nat → Nat) (l : List Nat) :
    sumOver (fun x => f x + g x) l = sumOver f l + sumOver g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumOver, ih]; omega

theorem sumOver_mul (c : Nat) (f : Nat → Nat) (l : List Nat) :
    sumOver (fun x => c * f x) l = c * sumOver f l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumOver, ih, Nat.mul_add]

theorem sumOver_const (c : Nat) (l : List Nat) : sumOver (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [sumOver]
  | cons a l ih => simp only [sumOver, ih, List.length_cons, Nat.succ_mul]; omega

theorem sumOver_congr {f g : Nat → Nat} {l : List Nat} (h : ∀ x ∈ l, f x = g x) :
    sumOver f l = sumOver g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumOver, h a (by simp), ih fun x hx => h x (by simp [hx])]

theorem sumOver_even {f : Nat → Nat} {l : List Nat} (h : ∀ x ∈ l, f x % 2 = 0) :
    sumOver f l % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [sumOver]; omega

/-- Exchange of the order of summation. -/
theorem sumOver_comm (f : Nat → Nat → Nat) (l m : List Nat) :
    sumOver (fun x => sumOver (fun y => f x y) m) l =
      sumOver (fun y => sumOver (fun x => f x y) l) m := by
  induction l with
  | nil => simp only [sumOver]; rw [sumOver_const]; simp
  | cons a l ih => simp only [sumOver, ih, sumOver_add]

/-- `1` when the residue of `a k` lies in the upper half, `0` otherwise. -/
def flip (p : Nat) (a : Int) (k : Nat) : Nat :=
  if residue p (a * k) ≤ (p - 1) / 2 then 0 else 1

/-- Absolute value of the residue of `a k` closest to zero. -/
def absResidue (p : Nat) (a : Int) (k : Nat) : Nat :=
  if residue p (a * k) ≤ (p - 1) / 2 then residue p (a * k) else p - residue p (a * k)

theorem flip_spec {p : Nat} (hp : 0 < p) (a : Int) (k : Nat) :
    Cong p (a * k) ((-1) ^ flip p a k * (absResidue p a k : Int)) := by
  have h1 := residue_cong hp (a * k)
  have h2 := residue_lt hp (a * k)
  unfold flip absResidue
  split
  · rw [Int.pow_zero, Int.one_mul]; exact h1.symm
  · refine h1.symm.trans ⟨1, ?_⟩
    have : ((p - residue p (a * k) : Nat) : Int) = p - residue p (a * k) := by omega
    rw [this, Int.pow_succ, Int.pow_zero]; omega

theorem half_range {p : Nat} (hp : Prime p) (h2 : p ≠ 2) {k : Nat}
    (hk : k ∈ upto ((p - 1) / 2)) : 1 ≤ k ∧ 2 * k < p := by
  have := mem_upto.mp hk; have := odd_of_prime hp h2; omega

theorem absResidue_perm {p : Nat} (hp : Prime p) (h2 : p ≠ 2) {a : Int}
    (ha : ¬ (p : Int) ∣ a) :
    ((upto ((p - 1) / 2)).map (absResidue p a)).Perm (upto ((p - 1) / 2)) := by
  have hodd := odd_of_prime hp h2
  refine perm_map_self (nodup_upto _) _ (fun x hx => ?_) (fun x hx y hy h => ?_)
  · have hx' := half_range hp h2 hx
    have h1 := residue_lt hp.pos (a * x)
    have h3 := residue_pos hp.pos (a := a * x) fun h =>
      (euclid_lemma_int hp h).elim ha (not_dvd_of_lt hx'.1 (by omega))
    refine mem_upto.mpr ?_
    unfold absResidue; split <;> omega
  · have hx' := half_range hp h2 hx
    have hy' := half_range hp h2 hy
    have h1 := flip_spec hp.pos a x
    have h3 := flip_spec hp.pos a y
    rw [h] at h1
    have key : Cong p (a * x) (a * y) ∨ Cong p (a * x) (a * (-(y : Int))) := by
      have hneg : ∀ s t : Int, Cong p t (s * (absResidue p a y : Int)) →
          Cong p (a * x) (-s * (absResidue p a y : Int)) → Cong p (a * x) (-t) := by
        intro s t ht hs
        obtain ⟨u, hu⟩ := ht; obtain ⟨v, hv⟩ := hs
        exact ⟨v + u, by grind⟩
      rcases neg_one_pow_cases (flip p a x) with hs | hs <;>
        rcases neg_one_pow_cases (flip p a y) with ht | ht <;> rw [hs] at h1 <;> rw [ht] at h3
      · exact Or.inl (h1.trans h3.symm)
      · exact Or.inr ((hneg (-1) _ h3 (by simpa using h1)).trans (Cong.of_eq (by grind)))
      · exact Or.inr ((hneg 1 _ h3 h1).trans (Cong.of_eq (by grind)))
      · exact Or.inl (h1.trans h3.symm)
    rcases key with h4 | h4
    · exact residue_eq_of_cong (by omega) (by omega) (h4.cancel hp ha)
    · exfalso
      have h5 := h4.cancel hp ha
      have h6 : (p : Int) ∣ ((x + y : Nat) : Int) := by
        obtain ⟨c, hc⟩ := h5; exact ⟨c, by omega⟩
      exact not_dvd_of_lt (by omega) (by omega) h6

/-- Number of sign flips in Gauss's lemma. -/
def flipCount (p : Nat) (a : Int) : Nat := sumOver (flip p a) (upto ((p - 1) / 2))

theorem prodOver_sign (f : Nat → Nat) (l : List Nat) :
    prodOver (fun x => (-1) ^ f x) l = (-1) ^ sumOver f l := by
  induction l with
  | nil => exact (Int.pow_zero _).symm
  | cons a l ih => simp only [prodOver, sumOver, ih, Int.pow_add]

/-- **Gauss's lemma**: `(a/p) = (-1)^μ`, where `μ` counts the `k ≤ (p-1)/2` whose multiple
`a k` has its residue in the upper half. -/
theorem gauss_lemma {p : Nat} (hp : Prime p) (h2 : p ≠ 2) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    legendre a p = (-1) ^ flipCount p a := by
  have hodd := odd_of_prime hp h2
  have h1 := prodOver_cong (n := (p : Int)) (l := upto ((p - 1) / 2))
    (fun x _ => flip_spec hp.pos a x)
  rw [prodOver_mul, prodOver_mul, prodOver_const, length_upto, prodOver_sign,
    ← prodOver_map (fun x => (x : Int)) (absResidue p a), prodOver_perm _ (absResidue_perm hp h2 ha)] at h1
  have h3 : Cong p (a ^ ((p - 1) / 2)) ((-1) ^ flipCount p a) := by
    refine Cong.cancel hp (not_dvd_fact hp (n := (p - 1) / 2) (by omega)) ?_
    exact (Cong.of_eq (Int.mul_comm _ _)).trans (h1.trans (Cong.of_eq (Int.mul_comm _ _)))
  refine eq_of_cong_small (three_le_of_odd_prime hp h2)
    ((euler_criterion hp h2 a).symm.trans h3) (legendre_bounds _ _) ?_
  rcases neg_one_pow_cases (flipCount p a) with h | h <;> rw [h] <;> decide

/-! ## Parity of the flip count -/

/-- Eisenstein's sum of integer parts `∑ ⌊a k / p⌋` over `1 ≤ k ≤ (p-1)/2`. -/
def eisensteinSum (p a : Nat) : Nat := sumOver (fun k => a * k / p) (upto ((p - 1) / 2))

theorem residue_natCast (p a : Nat) : residue p (a : Int) = a % p := by
  unfold residue; rw [← Int.natCast_emod]; rfl

theorem parity_term {p : Nat} (hodd : p % 2 = 1) (a k : Nat) :
    (a * k + (a * k / p + (absResidue p (a : Int) k + flip p (a : Int) k))) % 2 = 0 := by
  have h1 : residue p ((a : Int) * (k : Int)) = a * k % p := by
    rw [← Int.natCast_mul, residue_natCast]
  have h2 := Nat.div_add_mod (a * k) p
  have h3 := Nat.mod_lt (a * k) (show 0 < p by omega)
  have h4 : (p * (a * k / p)) % 2 = (a * k / p) % 2 := by
    rw [Nat.mul_mod, hodd]; simp
  unfold absResidue flip
  rw [h1]
  split <;> omega

theorem parity_sum {p : Nat} (hp : Prime p) (h2 : p ≠ 2) {a : Nat} (ha : ¬ (p : Int) ∣ (a : Int)) :
    (a * sumOver (fun k => k) (upto ((p - 1) / 2)) +
      (eisensteinSum p a + (sumOver (fun k => k) (upto ((p - 1) / 2)) + flipCount p a))) % 2
      = 0 := by
  have h1 := sumOver_even (l := upto ((p - 1) / 2))
    fun k _ => parity_term (odd_of_prime hp h2) a k
  rw [sumOver_add, sumOver_add, sumOver_add, sumOver_mul,
    ← sumOver_map (fun k => k) (absResidue p a), sumOver_perm _ (absResidue_perm hp h2 ha)] at h1
  exact h1

/-- **Eisenstein's form of Gauss's lemma** for an odd multiplier. -/
theorem eisenstein_lemma {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ (p : Int) ∣ (a : Int))
    (hodd : a % 2 = 1) : legendre a p = (-1) ^ eisensteinSum p a := by
  rw [gauss_lemma hp h2 ha]
  refine neg_one_pow_congr ?_
  have h := parity_sum hp h2 ha
  have h1 : (a * sumOver (fun k => k) (upto ((p - 1) / 2))) % 2 =
      sumOver (fun k => k) (upto ((p - 1) / 2)) % 2 := by rw [Nat.mul_mod, hodd]; simp
  omega

/-! ## The second supplementary law -/

theorem two_mul_sum_upto (n : Nat) : 2 * sumOver (fun k => k) (upto n) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upto, sumOver]; grind

theorem sum_upto_half {p : Nat} (hodd : p % 2 = 1) :
    sumOver (fun k => k) (upto ((p - 1) / 2)) = (p * p - 1) / 8 := by
  have h := two_mul_sum_upto ((p - 1) / 2)
  have h1 : p = 2 * ((p - 1) / 2) + 1 := by omega
  have h2 : p * p = 4 * ((p - 1) / 2 * ((p - 1) / 2 + 1)) + 1 := by
    rw [← h]
    have : ∀ n, 2 * sumOver (fun k => k) (upto n) = n * (n + 1) := two_mul_sum_upto
    rw [this]; generalize (p - 1) / 2 = m at h1; subst h1; grind
  omega

/-- **Second supplementary law**: `(2/p) = (-1)^((p²-1)/8)`. -/
theorem second_supplementary {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    legendre 2 p = (-1) ^ ((p * p - 1) / 8) := by
  have hodd := odd_of_prime hp h2
  have h3 := three_le_of_odd_prime hp h2
  have ha : ¬ (p : Int) ∣ ((2 : Nat) : Int) := not_dvd_of_lt (by omega) (by omega)
  have h0 : eisensteinSum p 2 = 0 := by
    unfold eisensteinSum
    rw [sumOver_congr (g := fun _ => 0) fun k hk => by
      have := half_range hp h2 hk; exact Nat.div_eq_of_lt this.2]
    rw [sumOver_const]; rfl
  have h := parity_sum hp h2 ha
  rw [h0] at h
  rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, gauss_lemma hp h2 ha, ← sum_upto_half hodd]
  exact neg_one_pow_congr (by omega)

/-- `2` is a square modulo an odd prime exactly when `p ≡ ±1 (mod 8)`. -/
theorem two_square_iff {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    (∃ x : Int, Cong p (x * x) 2) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have hodd := odd_of_prime hp h2
  have h3 := three_le_of_odd_prime hp h2
  have ha : ¬ (p : Int) ∣ (2 : Int) := not_dvd_of_lt (k := 2) (by omega) (by omega)
  rw [← legendre_eq_one_iff hp.pos ha, second_supplementary hp h2, neg_one_pow_eq_one_iff]
  have hc : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hq : ∀ r, p % 8 = r →
      p * p = 16 * (4 * (p / 8 * (p / 8)) + r * (p / 8)) + r * r := by
    intro r hr
    have h1 : p = 8 * (p / 8) + r := by omega
    generalize p / 8 = t at h1 ⊢; subst h1; grind
  rcases hc with h | h | h | h <;> have h5 := hq _ h <;> omega

/-! ## The lattice count -/

theorem count_below (M n : Nat) (h : M ≤ n) :
    sumOver (fun j => if j ≤ M then 1 else 0) (upto n) = M := by
  induction n with
  | zero => have : M = 0 := by omega
            subst this; rfl
  | succ n ih =>
    simp only [upto, sumOver]
    by_cases h1 : M = n + 1
    · subst h1
      rw [sumOver_congr (g := fun _ => 1) fun j hj => by
        have := (mem_upto.mp hj).2
        simp only [show j ≤ n + 1 by omega, ↓reduceIte]]
      rw [sumOver_const, length_upto]; simp; omega
    · rw [ih (by omega)]
      simp only [show ¬ n + 1 ≤ M by omega, ↓reduceIte]; omega

/-- The integer part `⌊q k / p⌋` counts the lattice points below the diagonal in column `k`. -/
theorem floor_eq_count {p q k : Nat} (hp : 0 < p) (hodd : q % 2 = 1) (hk : 2 * k < p) :
    q * k / p = sumOver (fun j => if j * p ≤ q * k then 1 else 0) (upto ((q - 1) / 2)) := by
  have h1 : q * k / p ≤ (q - 1) / 2 := by
    have h2 : q * k / p * p ≤ q * k := Nat.div_mul_le_self _ _
    by_cases h3 : q * k / p ≤ (q - 1) / 2
    · exact h3
    · exfalso
      have h4 : q ≤ 2 * (q * k / p) := by omega
      have h5 : q * p ≤ 2 * (q * k / p) * p := Nat.mul_le_mul_right p h4
      have h6 : q * (2 * k) < q * p := Nat.mul_lt_mul_of_pos_left hk (by omega)
      have h7 : 2 * (q * k / p) * p = 2 * (q * k / p * p) := Nat.mul_assoc _ _ _
      have h8 : q * (2 * k) = 2 * (q * k) := by grind
      omega
  rw [← count_below (q * k / p) ((q - 1) / 2) h1]
  refine sumOver_congr fun j _ => ?_
  simp only [Nat.le_div_iff_mul_le hp]

/-- **Eisenstein's lattice count**: the two sums of integer parts fill the rectangle. -/
theorem lattice_count {p q : Nat} (hp : Prime p) (hq : Prime q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hne : p ≠ q) :
    eisensteinSum p q + eisensteinSum q p = (p - 1) / 2 * ((q - 1) / 2) := by
  have hpo := odd_of_prime hp hp2
  have hqo := odd_of_prime hq hq2
  unfold eisensteinSum
  rw [sumOver_congr fun k hk => floor_eq_count hp.pos hqo (half_range hp hp2 hk).2,
    sumOver_congr (l := upto ((q - 1) / 2))
      fun j hj => floor_eq_count hq.pos hpo (half_range hq hq2 hj).2,
    sumOver_comm (fun j k => if k * q ≤ p * j then 1 else 0), ← sumOver_add]
  rw [sumOver_congr (g := fun _ => (q - 1) / 2), sumOver_const, length_upto]
  intro k hk
  rw [← sumOver_add, sumOver_congr (g := fun _ => 1), sumOver_const, length_upto, Nat.mul_one]
  intro j hj
  have hk' := half_range hp hp2 hk
  have hj' := half_range hq hq2 hj
  have hn : j * p ≠ q * k := by
    intro h
    rcases euclid_lemma hp (show p ∣ q * k from ⟨j, by rw [← h, Nat.mul_comm]⟩) with h1 | h1
    · rcases hq.2 p h1 with h2 | h2
      · have := hp.two_le; omega
      · exact hne h2
    · have := Nat.le_of_dvd (by omega) h1; omega
  have e1 : k * q = q * k := Nat.mul_comm _ _
  have e2 : p * j = j * p := Nat.mul_comm _ _
  rw [e1, e2]
  by_cases h : j * p ≤ q * k
  · simp only [h, show ¬ q * k ≤ j * p by omega, ↓reduceIte]
  · simp only [h, show q * k ≤ j * p by omega, ↓reduceIte]

theorem not_dvd_prime {p q : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) :
    ¬ (p : Int) ∣ (q : Int) := by
  intro h
  rcases hq.2 p (Int.natCast_dvd_natCast.mp h) with h1 | h1
  · have := hp.two_le; omega
  · exact hne h1

/-- **The law of quadratic reciprocity** for all distinct odd primes. -/
theorem quadratic_reciprocity {p q : Nat} (hp : Prime p) (hq : Prime q) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hne : p ≠ q) :
    legendre p q * legendre q p = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  rw [eisenstein_lemma hq hq2 (not_dvd_prime hq hp (Ne.symm hne)) (odd_of_prime hp hp2),
    eisenstein_lemma hp hp2 (not_dvd_prime hp hq hne) (odd_of_prime hq hq2), ← Int.pow_add,
    ← lattice_count hp hq hp2 hq2 hne, Nat.add_comm]

/-- If one of the primes is `1 (mod 4)` the two symbols agree. -/
theorem reciprocity_of_one_mod_four {p q : Nat} (hp : Prime p) (hq : Prime q) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hne : p ≠ q) (h : p % 4 = 1 ∨ q % 4 = 1) : legendre p q = legendre q p := by
  have h1 := quadratic_reciprocity hp hq hp2 hq2 hne
  rw [neg_one_pow_even (by
    rcases h with h | h
    · rw [Nat.mul_mod, show (p - 1) / 2 % 2 = 0 by omega]; simp
    · rw [Nat.mul_mod, show (q - 1) / 2 % 2 = 0 by omega]; simp)] at h1
  rcases legendre_cases (not_dvd_prime hq hp (Ne.symm hne)) with h2 | h2 <;>
    rcases legendre_cases (not_dvd_prime hp hq hne) with h3 | h3 <;>
    rw [h2, h3] at h1 ⊢ <;> exact absurd h1 (by decide)

/-- If both primes are `3 (mod 4)` the two symbols are opposite. -/
theorem reciprocity_of_three_mod_four {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) (h3 : p % 4 = 3) (h3' : q % 4 = 3) : legendre p q = -legendre q p := by
  have h1 := quadratic_reciprocity hp hq (by omega) (by omega) hne
  rw [neg_one_pow_odd (by
    rw [Nat.mul_mod, show (p - 1) / 2 % 2 = 1 by omega, show (q - 1) / 2 % 2 = 1 by omega])] at h1
  rcases legendre_cases (not_dvd_prime hq hp (Ne.symm hne)) with h2 | h2 <;>
    rcases legendre_cases (not_dvd_prime hp hq hne) with h4 | h4 <;>
    rw [h2, h4] at h1 ⊢ <;> first | rfl | exact absurd h1 (by decide)

/-! ## The symbol of -3 -/

theorem prime_three : Prime 3 := prime_of_trial (s := 1) (by decide) (by decide) rfl

theorem legendre_mod_three (p : Nat) (hp : Prime p) (h3 : p ≠ 3) :
    legendre p 3 = 1 ↔ p % 3 = 1 := by
  have hc : p % 3 = 1 ∨ p % 3 = 2 := by
    have h1 := not_dvd_prime prime_three hp (Ne.symm h3)
    have : p % 3 ≠ 0 := fun h => h1 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
    omega
  have h1 := legendre_congr prime_three (by decide) (cong_natCast_mod p 3).symm
  rw [h1]
  rcases hc with h | h <;> rw [h] <;> decide

/-- `(-3/p) = 1` exactly when `p ≡ 1 (mod 3)`, for every prime `p` other than `2` and `3`. -/
theorem legendre_neg_three {p : Nat} (hp : Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    legendre (-3) p = 1 ↔ p % 3 = 1 := by
  have h1 : legendre (-3) p = legendre (-1) p * legendre 3 p := by
    rw [← legendre_mul hp h2]; rfl
  have h4 := quadratic_reciprocity hp prime_three h2 (by decide) h3
  have h5 := legendre_mul_self (not_dvd_prime prime_three hp (Ne.symm h3))
  rw [show (p - 1) / 2 * ((3 - 1) / 2) = (p - 1) / 2 by simp] at h4
  have h6 : legendre (-3) p = legendre p 3 := by
    rw [h1, first_supplementary hp h2, ← h4, Int.mul_assoc]
    have h7 := legendre_mul_self (not_dvd_prime hp prime_three h3)
    rw [show ((3 : Nat) : Int) = 3 from rfl] at h7 ⊢
    rw [h7, Int.mul_one]
  rw [h6]; exact legendre_mod_three p hp h3

/-- `-3` is a square modulo a prime `p > 3` exactly when `p ≡ 1 (mod 3)`. -/
theorem neg_three_square_iff {p : Nat} (hp : Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    (∃ x : Int, Cong p (x * x) (-3)) ↔ p % 3 = 1 := by
  have hn : ¬ (p : Int) ∣ -3 := fun h =>
    not_dvd_prime hp prime_three h3 (Int.dvd_neg.mp h)
  rw [← legendre_eq_one_iff hp.pos hn, legendre_neg_three hp h2 h3]

end DiophantineReciprocity
