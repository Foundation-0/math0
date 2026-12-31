import A380592Congruence.Pattern

/-!
# Arithmetic modulo a prime

Euclid's lemma, Fermat's little theorem, `choose (p - 1) h ≡ (-1) ^ h` and the geometric sum.
Fermat's theorem is another application of the orbit argument.
-/

namespace A380592

/-! ## Euclid's lemma -/

theorem dvd_of_dvd_small_mul {p n : Nat} (hp : Prime p) :
    ∀ N d, d ≤ N → 0 < d → d < p → p ∣ d * n → p ∣ n
  | 0, d, hN, hd, _, _ => absurd (Nat.lt_of_lt_of_le hd hN) (Nat.lt_irrefl 0)
  | N + 1, d, hN, hd, hdp, hx => by
    by_cases h1 : d = 1
    · subst h1; rwa [Nat.one_mul] at hx
    · have hr : p % d ≠ 0 := fun e => by
        rcases hp.2 d (Nat.dvd_of_mod_eq_zero e) with e | e
        · exact h1 e
        · exact absurd (e ▸ hdp) (Nat.lt_irrefl _)
      have hlt := Nat.mod_lt p hd
      refine dvd_of_dvd_small_mul hp N (p % d) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN))
        (Nat.pos_of_ne_zero hr) (Nat.lt_trans hlt hdp) ?_
      have h2 : p ∣ d * (p / d) * n := by
        rw [Nat.mul_right_comm]; exact Nat.dvd_trans hx (Nat.dvd_mul_right _ _)
      refine (Nat.dvd_add_right h2).mp ?_
      rw [← Nat.add_mul, Nat.add_comm, Nat.mod_add_div]
      exact Nat.dvd_mul_right _ _

/-- **Euclid's lemma.** -/
theorem dvd_or_dvd {p m n : Nat} (hp : Prime p) (h : p ∣ m * n) : p ∣ m ∨ p ∣ n := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le Nat.two_pos hp.1
  by_cases h0 : m % p = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h0)
  · refine Or.inr (dvd_of_dvd_small_mul hp _ (m % p) (Nat.le_refl _) (Nat.pos_of_ne_zero h0)
      (Nat.mod_lt m hp0) ?_)
    have h2 : p ∣ p * (m / p) * n := by rw [Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
    refine (Nat.dvd_add_right h2).mp ?_
    rw [← Nat.add_mul, Nat.add_comm, Nat.mod_add_div]
    exact h

theorem int_dvd_or_dvd {p : Nat} (hp : Prime p) {x y : Int} (h : (p : Int) ∣ x * y) :
    (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h'
  refine (dvd_or_dvd hp h').imp (fun h => ?_) fun h => ?_ <;>
    exact Int.natAbs_dvd_natAbs.mp (by rwa [Int.natAbs_natCast])

/-! ## Congruence of integers -/

/-- `x` and `y` differ by a multiple of `p`. -/
def Cong (p : Nat) (x y : Int) : Prop := ∃ c : Int, x = y + p * c

namespace Cong
variable {p : Nat} {x y z u v : Int}

theorem refl (x : Int) : Cong p x x := ⟨0, by rw [Int.mul_zero, Int.add_zero]⟩

theorem trans (h : Cong p x y) (g : Cong p y z) : Cong p x z := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := g
  exact ⟨d + c, by rw [Int.mul_add, Int.add_assoc]⟩

theorem symm (h : Cong p x y) : Cong p y x := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨-c, by rw [Int.mul_neg, Int.add_neg_cancel_right]⟩

theorem add (h : Cong p x y) (g : Cong p u v) : Cong p (x + u) (y + v) := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := g
  exact ⟨c + d, by rw [Int.mul_add]; simp only [Int.add_assoc, Int.add_left_comm]⟩

theorem mul_left (z : Int) (h : Cong p x y) : Cong p (z * x) (z * y) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨z * c, by rw [Int.mul_add, Int.mul_left_comm]⟩

theorem mul_right (z : Int) (h : Cong p x y) : Cong p (x * z) (y * z) := by
  rw [Int.mul_comm x, Int.mul_comm y]; exact mul_left z h

theorem mul (h : Cong p x y) (g : Cong p u v) : Cong p (x * u) (y * v) :=
  (mul_right u h).trans (mul_left y g)

theorem pow (h : Cong p x y) : ∀ n : Nat, Cong p (x ^ n) (y ^ n)
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; exact refl 1
  | n + 1 => by rw [Int.pow_succ, Int.pow_succ]; exact mul (pow h n) h

theorem self_zero : Cong p p 0 := ⟨1, by rw [Int.mul_one, Int.zero_add]⟩

theorem dvd (h : Cong p x y) : (p : Int) ∣ x - y := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by rw [Int.add_comm, Int.add_sub_cancel]⟩

theorem of_dvd (h : (p : Int) ∣ x - y) : Cong p x y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [← hc, Int.add_comm, Int.sub_add_cancel]⟩

theorem of_eq_add {m n c : Nat} (h : m = n + p * c) : Cong p m n :=
  ⟨c, by rw [h, Int.natCast_add, Int.natCast_mul]⟩

theorem nat_mod {m n : Nat} (h : Cong p m n) : m % p = n % p := by
  obtain ⟨c, hc⟩ := h
  refine Int.ofNat.inj ?_
  show ((m % p : Nat) : Int) = ((n % p : Nat) : Int)
  rw [Int.natCast_emod, Int.natCast_emod, hc, Int.add_mul_emod_self_left]

end Cong

/-! ## Fermat's little theorem by rotation -/

/-- `c ^ p` is congruent to `c`: rotate the maps from a cycle of `p` places to `c` letters. -/
theorem fermat {q : Nat} (hp : Prime (q + 1)) (c : Nat) :
    ∃ m, c ^ (q + 1) = c + (q + 1) * m := by
  let f : (Fin (q + 1) → Fin c) → Fin (q + 1) → Fin c := fun D i => D (step i)
  have hf : ∀ m D i, iter f m D i = D (iter step m i) := fun m => by
    induction m with
    | zero => exact fun _ _ => rfl
    | succ m ih =>
      intro D i
      show iter f m D (step i) = _
      rw [ih]
      exact congrArg D (iter_add step 1 i m).symm
  obtain ⟨m, hm⟩ := fixed_congr hp f fun D => funext fun i => by rw [hf, iter_step_period]
  refine ⟨m, ?_⟩
  have e : card {D : Fin (q + 1) → Fin c // f D = D} = card (Fin c) :=
    card_congr (fun D => D.1 0) (fun x => ⟨fun _ => x, rfl⟩)
      (fun D => Subtype.ext (funext fun i => by
        show D.1 0 = D.1 i
        have := hf i.val D.1 0
        rwa [iter_fixed f D.2, iter_step_zero] at this))
      (fun _ => rfl)
  rwa [card_fun, card_fin, card_fin, e, card_fin] at hm

/-- Fermat's theorem for the integers `(-2) ^ k`. -/
theorem fermat_neg_two {q : Nat} (hp : Prime (q + 1)) (k : Nat) :
    Cong (q + 1) (((-2 : Int) ^ k) ^ (q + 1)) ((-2) ^ k) := by
  -- `-2` is congruent to the natural number `2 q`
  have h2 : Cong (q + 1) (-2) ((2 * q : Nat) : Int) := ⟨-2, by
    rw [Int.natCast_mul, Int.natCast_add, Int.mul_neg, Int.add_mul, Int.mul_comm (q : Int)]
    show (-2 : Int) = 2 * (q : Int) + -(2 * (q : Int) + 2)
    rw [Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]⟩
  have hk : Cong (q + 1) ((-2) ^ k) (((2 * q) ^ k : Nat) : Int) := by
    rw [Int.natCast_pow]; exact h2.pow k
  obtain ⟨m, hm⟩ := fermat hp ((2 * q) ^ k)
  refine (hk.pow (q + 1)).trans (Cong.trans ?_ hk.symm)
  rw [← Int.natCast_pow]
  exact Cong.of_eq_add hm

/-! ## Binomial coefficients modulo a prime -/

theorem prime_dvd_choose {q : Nat} (hp : Prime (q + 1)) {h : Nat} (hh : h < q) :
    q + 1 ∣ choose (q + 1) (h + 1) := by
  refine (dvd_or_dvd hp (m := h + 1) ?_).resolve_left fun hd => ?_
  · rw [choose_absorb]; exact Nat.dvd_mul_right _ _
  · exact absurd (Nat.le_of_dvd (Nat.succ_pos h) hd) (Nat.not_le.mpr (Nat.succ_lt_succ hh))

/-- `choose (p - 1) h` is congruent to `(-1) ^ h`. -/
theorem choose_cong {q : Nat} (hp : Prime (q + 1)) : ∀ h, h ≤ q →
    Cong (q + 1) (choose q h) ((-1) ^ h)
  | 0, _ => by rw [choose_zero_right, Int.pow_zero]; exact Cong.refl 1
  | h + 1, hh => by
    obtain ⟨c, hc⟩ := prime_dvd_choose hp hh
    obtain ⟨d, hd⟩ := choose_cong hp h (Nat.le_of_lt hh)
    refine ⟨c - d, ?_⟩
    have h1 : (choose q h : Int) + choose q (h + 1) = ((q + 1 : Nat) : Int) * c := by
      rw [← Int.natCast_add, ← Int.natCast_mul]; exact congrArg _ hc
    have h2 : (choose q (h + 1) : Int) = ((q + 1 : Nat) : Int) * c - choose q h := by
      rw [← h1, Int.add_comm, Int.add_sub_cancel]
    rw [h2, hd, Int.pow_succ, Int.mul_neg, Int.mul_one, Int.mul_sub, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.neg_add, Int.add_left_comm]

/-- The number of patterns of weight `h` is congruent to `(-2) ^ h`. -/
theorem pattern_cong {q : Nat} (hp : Prime (q + 1)) {h : Nat} (hh : h ≤ q) :
    Cong (q + 1) ((2 ^ h * choose q h : Nat) : Int) ((-2) ^ h) := by
  rw [Int.natCast_mul, Int.natCast_pow, show (-2 : Int) = 2 * -1 from rfl, Int.mul_pow]
  exact (choose_cong hp h hh).mul_left _

/-! ## The geometric sum -/

/-- `1 + r + ... + r ^ (n - 1)`. -/
def geom (r : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 + r * geom r n

theorem geom_mul (r : Int) : ∀ n, (r - 1) * geom r n = r ^ n - 1
  | 0 => by rw [Int.pow_zero]; exact Int.mul_zero _
  | n + 1 => by
    show (r - 1) * (1 + r * geom r n) = _
    rw [Int.mul_add, Int.mul_left_comm, geom_mul r n, Int.mul_one, Int.mul_sub, Int.mul_one,
      Int.pow_succ, Int.mul_comm r, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.add_comm r, Int.add_comm _ (-r), Int.add_assoc, ← Int.add_assoc r, Int.add_right_neg,
      Int.zero_add, Int.add_comm]

theorem geom_one {p : Nat} {r : Int} (h : Cong p r 1) : ∀ n : Nat, Cong p (geom r n) n
  | 0 => Cong.refl 0
  | n + 1 => by
    have := (Cong.refl (p := p) 1).add (h.mul (geom_one h n))
    rwa [Int.one_mul, Int.add_comm 1 (n : Int)] at this

theorem sum_cong_geom {p : Nat} (r : Int) : ∀ (n : Nat) (t : Int) (f : Fin n → Nat),
    (∀ i : Fin n, Cong p (f i) (t * r ^ i.val)) → Cong p (sum f) (t * geom r n)
  | 0, t, _, _ => by show Cong p 0 (t * 0); rw [Int.mul_zero]; exact Cong.refl 0
  | n + 1, t, f, h => by
    rw [sum_fin_succ, Int.natCast_add]
    show Cong p _ (t * (1 + r * geom r n))
    rw [Int.mul_add, ← Int.mul_assoc]
    have h0 := h 0
    rw [show ((0 : Fin (n + 1)).val) = 0 from rfl, Int.pow_zero] at h0
    refine h0.add (sum_cong_geom r n (t * r) (fun i => f i.succ) fun i => ?_)
    have := h i.succ
    rwa [Fin.val_succ, Int.pow_succ, Int.mul_comm (r ^ i.val), ← Int.mul_assoc] at this

/-- The geometric sum over a full period: zero when the ratio is one modulo `p`, and one
otherwise. -/
theorem geom_period {p : Nat} (hp : Prime p) {r : Int} (hr : Cong p (r ^ p) r) :
    ((p : Int) ∣ r - 1 → Cong p (geom r p) 0) ∧ (¬ (p : Int) ∣ r - 1 → Cong p (geom r p) 1) := by
  constructor
  · intro h
    exact (geom_one (Cong.of_dvd h) p).trans Cong.self_zero
  · intro h
    refine Cong.of_dvd ((int_dvd_or_dvd hp (x := r - 1) ?_).resolve_left h)
    rw [Int.mul_sub, geom_mul, Int.mul_one]
    have := hr.dvd
    have e : r ^ p - 1 - (r - 1) = r ^ p - r := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
        Int.add_comm (-r), Int.add_assoc, ← Int.add_assoc (-1) 1]
      rw [show (-1 : Int) + 1 = 0 from rfl, Int.zero_add, Int.sub_eq_add_neg]
    rwa [e]

end A380592
