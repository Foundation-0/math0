/-
  Odd-prime period law for `F(x) = x + p (a₀ + c (x - x^p) + p P(x))`.

  Pure `Init` (no imports), Lean 4.36.0.

  * `fermat`: `p ∣ x^p - x` (binomial theorem and `p ∣ C(p,i)` proved here).
  * `shift_law`: `F^[p^k](x) ≡ x + p^(k+1) a₀ (mod p^(k+2))` for every odd prime `p`,
    every `a₀, c ∈ ℤ` and every `P ∈ ℤ[x]`.
  * `orbit_valuation`: `v_p(F^[t](x) - x) = 1 + v_p(t)` when `p ∤ a₀`.
  * `period_law`: each coset `x + pℤ` is a single `F`-cycle of length `p^(k-1)` modulo `p^k`,
    with no hypothesis on `c`.
  * `G_increment_unit_iff`: the divided difference of `G = a₀ + c (x - x^p)` on `p`-adically
    small steps is a unit exactly when `p ∤ c`.
-/
namespace PadicPeriodLaw

/-! ### Finite sums and pigeonhole (local copies; the module is self-contained) -/

def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_sub (f g : Nat → Int) (k : Nat) :
    sumTo (fun i => f i - g i) k = sumTo f k - sumTo g k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih]; omega

theorem sumTo_add (f g : Nat → Int) (k : Nat) :
    sumTo (fun i => f i + g i) k = sumTo f k + sumTo g k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih]; omega

theorem sumTo_mul (c : Int) (f : Nat → Int) (k : Nat) :
    sumTo (fun i => c * f i) k = c * sumTo f k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih, Int.mul_add]

theorem sumTo_congr (f g : Nat → Int) (k : Nat) (h : ∀ i, i < k → f i = g i) :
    sumTo f k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumTo_dvd (m : Int) (f : Nat → Int) (k : Nat) (h : ∀ i, i < k → m ∣ f i) :
    m ∣ sumTo f k := by
  induction k with
  | zero => exact Int.dvd_zero m
  | succ k ih => exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumTo_single (u : Nat) (v : Int) (k : Nat) :
    sumTo (fun i => if i = u then v else 0) k = if u < k then v else 0 := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo, ih]
    by_cases h1 : u < k
    · have : k ≠ u := by omega
      simp [h1, this, show u < k + 1 by omega]
    · by_cases h2 : k = u
      · subst h2; simp
      · simp [h1, h2, show ¬ u < k + 1 by omega]

/-- `sumTo f (k+1) = f 0 + ∑_{i<k} f (i+1)` -/
theorem sumTo_shift (f : Nat → Int) (k : Nat) :
    sumTo f (k + 1) = f 0 + sumTo (fun i => f (i + 1)) k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo] at ih ⊢; rw [ih]; omega

theorem pigeon : ∀ (B A : Nat) (f : Nat → Nat), B < A → (∀ x, x < A → f x < B) →
    ∃ x y, x < y ∧ y < A ∧ f x = f y := by
  intro B
  induction B with
  | zero => intro A f hA hf; have := hf 0 (by omega); omega
  | succ B ih =>
    intro A f hA hf
    by_cases hc : ∃ x, x < A - 1 ∧ f x = f (A - 1)
    · obtain ⟨x, hx, hfx⟩ := hc
      exact ⟨x, A - 1, hx, by omega, hfx⟩
    · have hne : ∀ x, x < A - 1 → f x ≠ f (A - 1) := fun x hx he => hc ⟨x, hx, he⟩
      have hv := hf (A - 1) (by omega)
      let g : Nat → Nat := fun x => if f x < f (A - 1) then f x else f x - 1
      have hg : ∀ x, x < A - 1 → g x < B := by
        intro x hx
        have h1 := hf x (by omega)
        have h2 := hne x hx
        simp only [g]; split <;> omega
      obtain ⟨x, y, hxy, hy, hgxy⟩ := ih (A - 1) g (by omega) hg
      refine ⟨x, y, hxy, by omega, ?_⟩
      have h1 := hne x (by omega)
      have h2 := hne y hy
      simp only [g] at hgxy
      split at hgxy <;> split at hgxy <;> omega

/-! ### Primes and Euclid's lemma -/

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem coprime_of_not_dvd (p a : Nat) (hp : IsPrime p) (h : ¬ p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) h

theorem euclid (p a b : Nat) (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((coprime_of_not_dvd p a hp ha).dvd_of_dvd_mul_left h)

theorem euclid_int (p : Nat) (a b : Int) (hp : IsPrime p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have h' : p ∣ a.natAbs * b.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h; rw [Int.natAbs_mul] at this; simpa using this
  rcases euclid p _ _ hp h' with h1 | h1
  · exact Or.inl (Int.natAbs_dvd_natAbs.mp (by simpa using h1))
  · exact Or.inr (Int.natAbs_dvd_natAbs.mp (by simpa using h1))

/-! ### Binomial coefficients and Fermat's little theorem -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero (n : Nat) : ∀ k, n < k → choose n k = 0 := by
  induction n with
  | zero => intro k hk; rcases k with _ | k; omega; rfl
  | succ n ih =>
    intro k hk; rcases k with _ | k; omega
    simp only [choose]; rw [ih k (by omega), ih (k + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [choose]; rw [ih, choose_eq_zero n (n + 1) (by omega)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [choose]; rw [ih]; omega

/-- `(n+1) C(n,k) = (k+1) C(n+1,k+1)` -/
theorem succ_mul_choose (n : Nat) : ∀ k, (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1) := by
  induction n with
  | zero =>
    intro k; rcases k with _ | k
    · rfl
    · simp [choose]
  | succ n ih =>
    intro k; rcases k with _ | k
    · have := choose_one (n + 1 + 1)
      simp only [Nat.zero_add] at this ⊢; rw [this]; simp [choose]
    · have h1 := ih k
      have h2 := ih (k + 1)
      have e1 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      have e2 : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
      rw [e1, e2]
      have e3 : choose (n + 1) (k + 2) = choose n (k + 1) + choose n (k + 2) := rfl
      rw [e3] at h2 ⊢
      rw [e1] at h1
      grind

theorem prime_dvd_choose (p i : Nat) (hp : IsPrime p) (h0 : 0 < i) (hi : i < p) : p ∣ choose p i := by
  have e := succ_mul_choose (p - 1) (i - 1)
  rw [show p - 1 + 1 = p by have := hp.1; omega, show i - 1 + 1 = i by omega] at e
  have hd : p ∣ i * choose p i := ⟨choose (p - 1) (i - 1), e.symm⟩
  rcases euclid p i _ hp hd with h | h
  · exact absurd (Nat.le_of_dvd h0 h) (by omega)
  · exact h

theorem binom (x : Int) (n : Nat) :
    (x + 1) ^ n = sumTo (fun i => (choose n i : Int) * x ^ i) (n + 1) := by
  induction n with
  | zero => simp [sumTo, choose]
  | succ n ih =>
    let T := sumTo (fun i => (choose n (i + 1) : Int) * x ^ (i + 1)) n
    have hSn : sumTo (fun i => (choose n i : Int) * x ^ i) (n + 1) = 1 + T := by
      rw [sumTo_shift]; simp [choose, T]
    have hT : sumTo (fun i => (choose n (i + 1) : Int) * x ^ (i + 1)) (n + 1) = T := by
      simp only [sumTo, T]; rw [choose_eq_zero n (n + 1) (by omega)]; simp
    have hS1 : sumTo (fun i => (choose (n + 1) i : Int) * x ^ i) (n + 1 + 1) =
        1 + x * sumTo (fun i => (choose n i : Int) * x ^ i) (n + 1) + T := by
      rw [sumTo_shift]
      rw [sumTo_congr _ (fun i => x * ((choose n i : Int) * x ^ i) +
        (choose n (i + 1) : Int) * x ^ (i + 1)) (n + 1)
        (fun i _ => by simp only [choose]; push_cast; rw [Int.pow_succ]; grind)]
      rw [sumTo_add, sumTo_mul, hT]; simp [choose]; omega
    rw [hS1, Int.pow_succ, ih, hSn]; grind

theorem pow_sub_pow_dvd (m a b : Int) (h : m ∣ a - b) : ∀ n : Nat, m ∣ a ^ n - b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by
      rw [Int.pow_succ, Int.pow_succ]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_trans ih (Int.dvd_mul_left _ _)) (Int.dvd_trans h (Int.dvd_mul_left _ _))

/-- **Fermat's little theorem**: `p ∣ x^p - x` for every prime `p` and every integer `x`. -/
theorem fermat (p : Nat) (hp : IsPrime p) (x : Int) : (p : Int) ∣ x ^ p - x := by
  have step : ∀ y : Int, (p : Int) ∣ (y + 1) ^ p - y ^ p - 1 := by
    intro y
    rw [binom]
    have e : sumTo (fun i => (choose p i : Int) * y ^ i) (p + 1) - y ^ p - 1 =
        sumTo (fun i => (choose p i : Int) * y ^ i - ((if i = 0 then 1 else 0) +
          (if i = p then y ^ p else 0))) (p + 1) := by
      rw [sumTo_sub, sumTo_add, sumTo_single, sumTo_single]; simp; omega
    rw [e]
    apply sumTo_dvd; intro i hi
    by_cases h0 : i = 0
    · subst h0; have : (0 : Nat) ≠ p := by have := hp.1; omega
      simp [choose, this]
    · by_cases hpi : i = p
      · subst hpi; simp [choose_self, h0]
      · simp only [h0, hpi, ite_false, Int.add_zero, Int.sub_zero]
        exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (prime_dvd_choose p i hp (by omega) (by omega)))
          (Int.dvd_mul_right _ _)
  have nat_case : ∀ n : Nat, (p : Int) ∣ (n : Int) ^ p - n := by
    intro n
    induction n with
    | zero => simp [Int.zero_pow (show p ≠ 0 by have := hp.1; omega)]
    | succ n ih =>
      have := Int.dvd_add (step n) ih
      push_cast
      have e : ((n : Int) + 1) ^ p - (n + 1) = ((n : Int) + 1) ^ p - n ^ p - 1 + ((n : Int) ^ p - n) := by
        omega
      rw [e]; exact this
  have hpos : (0 : Int) < p := by have := hp.1; omega
  have hr := Int.emod_nonneg x (b := (p : Int)) (by omega)
  have hxr : (p : Int) ∣ x - ((x % p).toNat : Int) := by
    rw [Int.toNat_of_nonneg hr]; exact ⟨x / p, by have := Int.emod_def x p; omega⟩
  have := Int.dvd_add (Int.dvd_add (pow_sub_pow_dvd _ _ _ hxr p) (nat_case (x % p).toNat))
    (Int.dvd_neg.mpr hxr)
  have e : x ^ p - (((x % ↑p).toNat : Nat) : Int) ^ p + ((((x % ↑p).toNat : Nat) : Int) ^ p -
      (((x % ↑p).toNat : Nat) : Int)) + -(x - (((x % ↑p).toNat : Nat) : Int)) = x ^ p - x := by omega
  rwa [e] at this

/-! ### Second-order expansions -/

/-- `p h² ∣ T (y+h) - T y - h T'(y)` for all `y, h`: a first-order expansion whose
remainder carries an extra factor `p`. -/
def SDiff (p : Int) (T T' : Int → Int) : Prop :=
  ∀ y h : Int, p * h ^ 2 ∣ T (y + h) - T y - h * T' y

theorem sdiff_id (p : Int) : SDiff p (fun y => y) (fun _ => 1) := by
  intro y h; exact ⟨0, by grind⟩

theorem sdiff_comp (p : Int) (T T' S S' : Int → Int) (hT : SDiff p T T') (hS : SDiff p S S') :
    SDiff p (fun y => T (S y)) (fun y => S' y * T' (S y)) := by
  intro y h
  obtain ⟨u, hu⟩ := hS y h
  obtain ⟨v, hv⟩ := hT (S y) (S (y + h) - S y)
  rw [show S y + (S (y + h) - S y) = S (y + h) by omega] at hv
  have hd : S (y + h) - S y = h * S' y + p * h ^ 2 * u := by omega
  rw [hd] at hv
  exact ⟨v * (S' y + p * h * u) ^ 2 + u * T' (S y), by grind⟩

theorem pow_expand (y h : Int) : ∀ m : Nat, ∃ w : Int,
    (y + h) ^ (m + 1) = y ^ (m + 1) + h * (((m + 1 : Nat) : Int) * y ^ m) + h ^ 2 * w := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp; grind⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨((m + 1 : Nat) : Int) * y ^ m + w * y + h * w, ?_⟩
    rw [Int.pow_succ (y + h), hw, Int.pow_succ y (m + 1), Int.pow_succ y m]
    push_cast; grind

/-- polynomial evaluation (coefficients from the constant term up) -/
def peval : List Int → Int → Int
  | [], _ => 0
  | a :: l, x => a + x * peval l x

/-- evaluation of the formal derivative -/
def pder : List Int → Int → Int
  | [], _ => 0
  | _ :: l, x => peval l x + x * pder l x

theorem poly_expand (y h : Int) : ∀ P : List Int, ∃ z : Int,
    peval P (y + h) = peval P y + h * pder P y + h ^ 2 * z := by
  intro P
  induction P with
  | nil => exact ⟨0, by simp [peval, pder]⟩
  | cons a l ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨pder l y + y * z + h * z, ?_⟩
    simp only [peval, pder]; rw [hz]; grind

/-! ### The odd-prime map `F(x) = x + p (a₀ + c (x - x^p) + p P(x))` -/

def F (p : Nat) (a0 c : Int) (P : List Int) (x : Int) : Int :=
  x + p * (a0 + c * (x - x ^ p) + p * peval P x)

def F' (p : Nat) (c : Int) (P : List Int) (y : Int) : Int :=
  1 + p * (c * (1 - p * y ^ (p - 1)) + p * pder P y)

theorem sdiff_F (p : Nat) (hp : 1 ≤ p) (a0 c : Int) (P : List Int) :
    SDiff p (F p a0 c P) (F' p c P) := by
  intro y h
  obtain ⟨w, hw⟩ := pow_expand y h (p - 1)
  obtain ⟨z, hz⟩ := poly_expand y h P
  rw [show p - 1 + 1 = p by omega] at hw
  refine ⟨p * z - c * w, ?_⟩
  simp only [F, F']; rw [hw, hz]; grind

def iter (f : Int → Int) : Nat → Int → Int
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_add (f : Int → Int) (a b : Nat) (x : Int) : iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp [iter]
  | succ a ih => rw [Nat.add_right_comm]; simp only [iter, ih]

theorem iter_mul (f : Int → Int) (a b : Nat) (x : Int) : iter f (a * b) x = iter (iter f a) b x := by
  induction b with
  | zero => simp [iter]
  | succ b ih => rw [Nat.mul_succ, Nat.add_comm, iter_add, ih]; rfl

theorem sdiff_iter (p : Nat) (hp : 1 ≤ p) (a0 c : Int) (P : List Int) : ∀ n : Nat,
    ∃ D : Int → Int, SDiff p (iter (F p a0 c P) n) D ∧ ∀ y, (p : Int) ∣ D y - 1 := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => 1, sdiff_id p, fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨D, hD, hD1⟩ := ih
    refine ⟨fun y => D y * F' p c P (iter (F p a0 c P) n y),
      by have := sdiff_comp p (F p a0 c P) (F' p c P) (iter (F p a0 c P) n) D (sdiff_F p hp a0 c P) hD
         exact this, ?_⟩
    intro y
    obtain ⟨t, ht⟩ := hD1 y
    refine ⟨t * F' p c P (iter (F p a0 c P) n y) +
      (c * (1 - p * (iter (F p a0 c P) n y) ^ (p - 1)) + p * pder P (iter (F p a0 c P) n y)), ?_⟩
    simp only [F']; grind

/-! ### The exact shift law -/

def tri : Nat → Int
  | 0 => 0
  | i + 1 => tri i + i

theorem tri_two (i : Nat) : 2 * tri i = (i : Int) * ((i : Int) - 1) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [tri]; push_cast; grind

/-- One `p`-fold step: if `T y ≡ y + p^(k+1) a₀ (mod p^(k+2))` for all `y`, `T` has a strong
expansion and `T' ≡ 1 (mod p)`, then `T^[p] x ≡ x + p^(k+2) a₀ (mod p^(k+3))` (`p` odd). -/
theorem step (p : Nat) (r : Nat) (hpr : p = 2 * r + 1) (T T' : Int → Int) (hT : SDiff p T T')
    (hT' : ∀ y, (p : Int) ∣ T' y - 1) (a0 : Int) (k : Nat)
    (hshift : ∀ y, (p : Int) ^ (k + 2) ∣ T y - y - (p : Int) ^ (k + 1) * a0) :
    ∀ x, (p : Int) ^ (k + 3) ∣ iter T p x - x - (p : Int) ^ (k + 2) * a0 := by
  intro x
  obtain ⟨Q, hQ⟩ : ∃ Q : Int, Q = (p : Int) ^ k := ⟨_, rfl⟩
  have e1 : (p : Int) ^ (k + 1) = Q * p := by rw [hQ]; exact Int.pow_succ _ _
  have e2 : (p : Int) ^ (k + 2) = Q * p * p := by rw [Int.pow_succ, e1]
  have e3 : (p : Int) ^ (k + 3) = Q * p * p * p := by rw [Int.pow_succ, e2]
  obtain ⟨τ, hτ⟩ := hT' x
  obtain ⟨e0, he0⟩ := hshift x
  rw [e1, e2] at he0
  have claim : ∀ i : Nat, ∃ s : Int, iter T i x = x + Q * p * ((i : Int) * a0 + p * s) ∧
      (Q * p * p * p) ∣ iter T i x - x - (i : Int) * (T x - x) - Q * p * p * τ * a0 * tri i := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp [iter], by simp [iter, tri]⟩
    | succ i ih =>
      obtain ⟨s, hs, hdiv⟩ := ih
      obtain ⟨e, he⟩ := hshift (iter T i x)
      rw [e1, e2] at he
      obtain ⟨v, hv⟩ := hT x (Q * p * ((i : Int) * a0 + p * s))
      rw [← hs] at hv
      refine ⟨s + e, ?_, ?_⟩
      · simp only [iter]; push_cast
        generalize iter T i x = Y at *
        generalize T Y = TY at *
        subst hs
        clear hT hT' hshift hpr hQ e1 e2 e3 he0 hv
        grind
      · obtain ⟨t, ht⟩ := hdiv
        refine ⟨t + τ * s + Q * v * ((i : Int) * a0 + p * s) ^ 2, ?_⟩
        simp only [iter, tri]; push_cast
        generalize iter T i x = Y at *
        generalize T Y = TY at *
        generalize T x = Tx at *
        generalize T' x = T'x at *
        generalize tri i = ti at *
        subst hs
        clear hT hT' hshift hpr hQ e1 e2 e3 he0 he
        have hT'x : T'x = 1 + (p : Int) * τ := by omega
        subst hT'x
        generalize hh : Q * ↑p * (↑i * a0 + ↑p * s) = h at *
        have hTY : TY = Tx + h * (1 + (p : Int) * τ) + (p : Int) * h ^ 2 * v := by omega
        subst hTY
        have key : (Tx + h * (1 + ↑p * τ) + ↑p * h ^ 2 * v - x - (↑i + 1) * (Tx - x) -
            Q * ↑p * ↑p * τ * a0 * (ti + ↑i)) -
            (Q * ↑p * ↑p * ↑p * (t + τ * s + Q * v * (↑i * a0 + ↑p * s) ^ 2)) =
            (x + h - x - ↑i * (Tx - x) - Q * ↑p * ↑p * τ * a0 * ti - Q * ↑p * ↑p * ↑p * t) +
            (h * (↑p * τ) - Q * ↑p * ↑p * τ * (↑i * a0 + ↑p * s)) +
            (↑p * h ^ 2 * v - Q * ↑p * ↑p * ↑p * Q * v * (↑i * a0 + ↑p * s) ^ 2) := by grind
        have k2 : h * (↑p * τ) - Q * ↑p * ↑p * τ * (↑i * a0 + ↑p * s) = 0 := by rw [← hh]; grind
        have k3 : ↑p * h ^ 2 * v - Q * ↑p * ↑p * ↑p * Q * v * (↑i * a0 + ↑p * s) ^ 2 = 0 := by
          rw [← hh]; grind
        rw [k2, k3] at key
        omega
  obtain ⟨s, -, t, ht⟩ := claim p
  have htri : tri p = (p : Int) * r := by
    have h2 := tri_two p; rw [hpr] at h2 ⊢; push_cast at h2 ⊢
    have h3 : ((2 : Int) * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by grind
    rw [h3] at h2; omega
  rw [e3, e2]
  refine ⟨t + e0 + τ * a0 * r, ?_⟩
  rw [htri] at ht
  generalize iter T p x = Y at *
  generalize T x = Tx at *
  clear hT hT' hshift hQ e1 e2 e3 hτ
  grind

/-! ### The shift law, the valuation orbit law, and the period -/

theorem odd_half (p : Nat) (hodd : p % 2 = 1) : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩

/-- **Exact shift law.** For every odd prime `p`, *every* `a₀, c ∈ ℤ` and every `P ∈ ℤ[x]`:
`F^[p^k](x) ≡ x + p^(k+1) a₀ (mod p^(k+2))`. -/
theorem shift_law (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (a0 c : Int) (P : List Int) :
    ∀ k : Nat, ∀ x : Int,
      (p : Int) ^ (k + 2) ∣ iter (F p a0 c P) (p ^ k) x - x - (p : Int) ^ (k + 1) * a0 := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  obtain ⟨r, hr⟩ := odd_half p hodd
  intro k
  induction k with
  | zero =>
    intro x
    obtain ⟨w, hw⟩ := fermat p hp x
    refine ⟨-(c * w) + peval P x, ?_⟩
    simp only [Nat.pow_zero, iter, F]; grind
  | succ k ih =>
    intro x
    obtain ⟨D, hD, hD1⟩ := sdiff_iter p hp1 a0 c P (p ^ k)
    rw [Nat.pow_succ, iter_mul]
    exact step p r hr _ D hD hD1 a0 k ih x

theorem iter_dvd_self (p : Nat) (a0 c : Int) (P : List Int) :
    ∀ t x, (p : Int) ∣ iter (F p a0 c P) t x - x := by
  intro t x
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    simp only [iter]
    generalize iter (F p a0 c P) t x = z at *
    have h1 : (p : Int) ∣ F p a0 c P z - z :=
      ⟨a0 + c * (z - z ^ p) + p * peval P z, by simp only [F]; omega⟩
    have e : F p a0 c P z - x = (F p a0 c P z - z) + (z - x) := by omega
    rw [e]; exact Int.dvd_add h1 ih

/-- **Valuation orbit law.** If `p ∤ a₀` then `v_p(F^[t](x) - x) = 1 + v_p(t)` for every
`t ≥ 1`: writing `t = p^j u` with `p ∤ u`, `p^(j+1)` divides `F^[t](x) - x` and `p^(j+2)` does not. -/
theorem orbit_valuation (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (a0 c : Int) (P : List Int)
    (ha0 : ¬ (p : Int) ∣ a0) (j u : Nat) (hu : ¬ p ∣ u) (x : Int) :
    (p : Int) ^ (j + 1) ∣ iter (F p a0 c P) (p ^ j * u) x - x ∧
      ¬ (p : Int) ^ (j + 2) ∣ iter (F p a0 c P) (p ^ j * u) x - x := by
  let T := iter (F p a0 c P) (p ^ j)
  have hT := shift_law p hp hodd a0 c P j
  have hit : ∀ n y, (p : Int) ^ (j + 2) ∣ iter T n y - y - (n : Int) * ((p : Int) ^ (j + 1) * a0) := by
    intro n y
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have := Int.dvd_add (hT (iter T n y)) ih
      simp only [iter]; push_cast
      have e : T (iter T n y) - y - ((n : Int) + 1) * ((p : Int) ^ (j + 1) * a0) =
          T (iter T n y) - iter T n y - (p : Int) ^ (j + 1) * a0 +
            (iter T n y - y - (n : Int) * ((p : Int) ^ (j + 1) * a0)) := by grind
      rw [e]; exact this
  rw [iter_mul]
  obtain ⟨s, hs⟩ := hit u x
  have e2 : (p : Int) ^ (j + 2) = (p : Int) ^ (j + 1) * p := Int.pow_succ _ _
  have hpj : (p : Int) ^ (j + 1) ≠ 0 := Int.pow_ne_zero (by have := hp.1; omega)
  constructor
  · exact ⟨(u : Int) * a0 + p * s, by rw [e2] at hs; grind⟩
  · intro hd
    obtain ⟨m, hm⟩ := hd
    have : (p : Int) ^ (j + 1) * p ∣ (p : Int) ^ (j + 1) * ((u : Int) * a0) :=
      ⟨m - s, by rw [e2] at hs hm; grind⟩
    have := Int.dvd_of_mul_dvd_mul_left hpj this
    rcases euclid_int p _ _ hp this with h | h
    · exact hu (Int.natCast_dvd_natCast.mp h)
    · exact ha0 h

theorem decompose (p : Nat) (hp : 2 ≤ p) : ∀ N t, t ≤ N → 0 < t → ∃ j u, t = p ^ j * u ∧ ¬ p ∣ u := by
  intro N
  induction N with
  | zero => intro t h1 h2; omega
  | succ N ih =>
    intro t h1 h2
    by_cases hd : p ∣ t
    · obtain ⟨t', rfl⟩ := hd
      have ht' : 0 < t' := by
        rcases Nat.eq_zero_or_pos t' with h | h
        · subst h; simp at h2
        · exact h
      have : t' < p * t' := by have := Nat.mul_le_mul_right t' hp; omega
      obtain ⟨j, u, hju, hu⟩ := ih t' (by omega) ht'
      exact ⟨j + 1, u, by rw [hju, Nat.pow_succ']; rw [Nat.mul_assoc], hu⟩
    · exact ⟨0, t, by simp, hd⟩

/-- **Exact period.** For `k ≥ 1` the orbit of every `x` modulo `p^k` returns after `p^(k-1)` steps
and not before. -/
theorem period_exact (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (a0 c : Int) (P : List Int)
    (ha0 : ¬ (p : Int) ∣ a0) (k : Nat) (hk : 1 ≤ k) (x : Int) :
    (p : Int) ^ k ∣ iter (F p a0 c P) (p ^ (k - 1)) x - x ∧
      ∀ t, 0 < t → t < p ^ (k - 1) → ¬ (p : Int) ^ k ∣ iter (F p a0 c P) t x - x := by
  have hp2 := hp.1
  constructor
  · obtain ⟨m, hm⟩ := shift_law p hp hodd a0 c P (k - 1) x
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hm
    exact ⟨p * m + a0, by rw [Int.pow_succ] at hm; grind⟩
  · intro t ht0 htk hd
    obtain ⟨j, u, rfl, hu⟩ := decompose p hp2 t t (Nat.le_refl _) ht0
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at ht0
      · exact h
    have hjk : j + 2 ≤ k := by
      apply Classical.byContradiction; intro hc
      have : p ^ (k - 1) ≤ p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have : p ^ j ≤ p ^ j * u := Nat.le_mul_of_pos_right _ hu0
      omega
    have h3 : (p : Int) ^ (j + 2) ∣ (p : Int) ^ k := by
      have := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hjk); push_cast at this; exact this
    exact (orbit_valuation p hp hodd a0 c P ha0 j u hu x).2 (Int.dvd_trans h3 hd)

/-- **Single cycle per coset.** For `k ≥ 1` the orbit of `x` meets every residue modulo `p^k`
of the coset `x + pℤ` within its first `p^(k-1)` steps. -/
theorem coset_cycle (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (a0 c : Int) (P : List Int)
    (ha0 : ¬ (p : Int) ∣ a0) (k : Nat) (hk : 1 ≤ k) (x y : Int) (hxy : (p : Int) ∣ y - x) :
    ∃ t, t < p ^ (k - 1) ∧ (p : Int) ^ k ∣ iter (F p a0 c P) t x - y := by
  have hp2 := hp.1
  let N := p ^ (k - 1)
  have hN : 0 < N := Nat.pow_pos (by omega)
  have hpk : (p : Int) ^ k = (p : Int) * (N : Int) := by
    simp only [N]; push_cast; rw [← Int.pow_succ', show k - 1 + 1 = k by omega]
  let e : Nat → Int := fun t => (iter (F p a0 c P) t x - x) / p
  have he : ∀ t, (p : Int) * e t = iter (F p a0 c P) t x - x :=
    fun t => Int.mul_ediv_cancel' (iter_dvd_self p a0 c P t x)
  let φ : Nat → Nat := fun t => (e t % (N : Int)).toNat
  have hφ : ∀ t, φ t < N ∧ ((φ t : Nat) : Int) = e t % (N : Int) := by
    intro t
    have h1 := Int.emod_nonneg (e t) (b := (N : Int)) (by omega)
    have h2 := Int.emod_lt_of_pos (e t) (b := (N : Int)) (by omega)
    exact ⟨by simp only [φ]; omega, Int.toNat_of_nonneg h1⟩
  have inj : ∀ s t, s < t → t < N → φ s ≠ φ t := by
    intro s t hst htN heq
    have h1 := (hφ s).2
    have h2 := (hφ t).2
    rw [heq] at h1
    have hdN : (N : Int) ∣ e t - e s :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h2.symm.trans h1))
    have hdk : (p : Int) ^ k ∣ iter (F p a0 c P) (t - s) (iter (F p a0 c P) s x) -
        iter (F p a0 c P) s x := by
      rw [← iter_add, show t - s + s = t by omega, hpk]
      have := Int.mul_dvd_mul_left (p : Int) hdN
      rw [Int.mul_sub, he, he] at this
      have e3 : iter (F p a0 c P) t x - x - (iter (F p a0 c P) s x - x) =
          iter (F p a0 c P) t x - iter (F p a0 c P) s x := by omega
      rwa [e3] at this
    exact (period_exact p hp hodd a0 c P ha0 k hk _).2 (t - s) (by omega) (by simp only [N] at htN; omega) hdk
  obtain ⟨w, hw⟩ := hxy
  let v : Nat := (w % (N : Int)).toNat
  have hv1 := Int.emod_nonneg w (b := (N : Int)) (by omega)
  have hv2 := Int.emod_lt_of_pos w (b := (N : Int)) (by omega)
  have hvN : v < N := by simp only [v]; omega
  have hit : ∃ t, t < N ∧ φ t = v := by
    apply Classical.byContradiction; intro hno
    have hne : ∀ t, t < N → φ t ≠ v := fun t ht he' => hno ⟨t, ht, he'⟩
    let ψ : Nat → Nat := fun t => if φ t < v then φ t else φ t - 1
    have hψ : ∀ t, t < N → ψ t < N - 1 := by
      intro t ht; have := (hφ t).1; have := hne t ht; simp only [ψ]; split <;> omega
    obtain ⟨s, t, hst, ht, hψst⟩ := pigeon (N - 1) N ψ (by omega) hψ
    have a1 := hne s (by omega)
    have a2 := hne t ht
    apply inj s t hst ht
    simp only [ψ] at hψst; split at hψst <;> split at hψst <;> omega
  obtain ⟨t, htN, hφt⟩ := hit
  refine ⟨t, htN, ?_⟩
  have h1 := (hφ t).2
  rw [hφt] at h1
  have h2 : ((v : Nat) : Int) = w % (N : Int) := Int.toNat_of_nonneg hv1
  have hdN : (N : Int) ∣ e t - w :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h1.symm.trans h2))
  rw [hpk]
  have := Int.mul_dvd_mul_left (p : Int) hdN
  rw [Int.mul_sub, he, ← hw] at this
  have e3 : iter (F p a0 c P) t x - x - (y - x) = iter (F p a0 c P) t x - y := by omega
  rwa [e3] at this

/-- **Odd-prime period law (resolves the `p ∣ c` question).** For every odd prime `p`, every
`a₀` with `p ∤ a₀`, *every* `c ∈ ℤ` (including `p ∣ c`) and every `P ∈ ℤ[x]`, the map
`F(x) = x + p (a₀ + c (x - x^p) + p P(x))` permutes each coset `x + pℤ` modulo `p^k` (`k ≥ 1`) as a
single cycle of length exactly `p^(k-1)`. -/
theorem period_law (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (a0 c : Int) (P : List Int)
    (ha0 : ¬ (p : Int) ∣ a0) (k : Nat) (hk : 1 ≤ k) (x : Int) :
    (∀ t, (p : Int) ∣ iter (F p a0 c P) t x - x) ∧
    (p : Int) ^ k ∣ iter (F p a0 c P) (p ^ (k - 1)) x - x ∧
    (∀ t, 0 < t → t < p ^ (k - 1) → ¬ (p : Int) ^ k ∣ iter (F p a0 c P) t x - x) ∧
    (∀ y, (p : Int) ∣ y - x → ∃ t, t < p ^ (k - 1) ∧ (p : Int) ^ k ∣ iter (F p a0 c P) t x - y) :=
  ⟨fun t => iter_dvd_self p a0 c P t x, (period_exact p hp hodd a0 c P ha0 k hk x).1,
    (period_exact p hp hodd a0 c P ha0 k hk x).2,
    fun y hy => coset_cycle p hp hodd a0 c P ha0 k hk x y hy⟩

/-- `F(x) ≡ x + p a₀ (mod p²)` for every `c` — the Fermat step. -/
theorem F_mod_p2 (p : Nat) (hp : IsPrime p) (a0 c : Int) (P : List Int) (x : Int) :
    (p : Int) ^ 2 ∣ F p a0 c P x - x - p * a0 := by
  obtain ⟨w, hw⟩ := fermat p hp x
  exact ⟨-(c * w) + peval P x, by simp only [F]; grind⟩

/-- **Difference-quotient law.** For every `c` and every step `h`,
`F(x+h) ≡ F(x) + h (mod p h)`; in particular `(F(x+p^k) - F(x))/p^k ≡ 1 (mod p)`. -/
theorem F_increment (p : Nat) (hp : 1 ≤ p) (a0 c : Int) (P : List Int) (x h : Int) :
    (p : Int) * h ∣ F p a0 c P (x + h) - F p a0 c P x - h := by
  obtain ⟨v, hv⟩ := sdiff_F p hp a0 c P x h
  refine ⟨h * v + (c * (1 - p * x ^ (p - 1)) + p * pder P x), ?_⟩
  simp only [F'] at hv; grind

/-! ### Where `p ∤ c` does matter: the unit divided difference of `G` -/

/-- `G(x) = a₀ + c (x - x^p)`, so that `F(x) = x + p G(x) + p² P(x)`. -/
def G (p : Nat) (a0 c : Int) (x : Int) : Int := a0 + c * (x - x ^ p)

theorem F_eq (p : Nat) (a0 c : Int) (P : List Int) (x : Int) :
    F p a0 c P x = x + p * G p a0 c x + (p : Int) ^ 2 * peval P x := by
  simp only [F, G]; grind

/-- On `p`-adically small steps `h` (`p ∣ h`), `G(y+h) - G(y) ≡ c h (mod p h)`. -/
theorem G_increment (p : Nat) (hp : 1 ≤ p) (a0 c y h : Int) (hph : (p : Int) ∣ h) :
    (p : Int) * h ∣ G p a0 c (y + h) - G p a0 c y - c * h := by
  obtain ⟨w, hw⟩ := pow_expand y h (p - 1)
  rw [show p - 1 + 1 = p by omega] at hw
  obtain ⟨q, hq⟩ := hph
  refine ⟨-(c * (y ^ (p - 1) + q * w)), ?_⟩
  simp only [G]; rw [hw]; push_cast; rw [hq]; grind

/-- Hence the divided difference of `G` along `p`-adically small steps is a `p`-adic unit exactly
when `p ∤ c`: this is the hypothesis that sharp determinant/Vandermonde valuations need, and
it plays no role in the period law above. -/
theorem G_increment_unit_iff (p : Nat) (hp : 1 ≤ p) (a0 c y h : Int) (hph : (p : Int) ∣ h)
    (hh : h ≠ 0) : (p : Int) * h ∣ G p a0 c (y + h) - G p a0 c y ↔ (p : Int) ∣ c := by
  obtain ⟨m, hm⟩ := G_increment p hp a0 c y h hph
  have e : G p a0 c (y + h) - G p a0 c y = h * c + h * (p * m) := by grind
  rw [e]
  constructor
  · intro hd
    have := Int.dvd_sub hd (show (p : Int) * h ∣ h * (p * m) from ⟨m, by grind⟩)
    rw [show h * c + h * (↑p * m) - h * (↑p * m) = h * c by omega, Int.mul_comm (p : Int) h] at this
    exact Int.dvd_of_mul_dvd_mul_left hh this
  · intro hd
    obtain ⟨q, hq⟩ := hd
    exact ⟨q + m, by rw [hq]; grind⟩

end PadicPeriodLaw
