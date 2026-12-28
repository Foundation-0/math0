/-!
# Basic definitions

Field elements of `𝔽_p` are modelled by integers, congruence by divisibility.
A vector is a map `Nat → Int` (only coordinates below the dimension matter), a
`Δ`-tuple of vectors is a map `Nat → Nat → Int` (term index, coordinate), and an
order-3 tensor is a map `Nat → Nat → Nat → Int`.
-/

namespace WittCarryDualSieve

/-- `ssum f n = f 0 + ... + f (n - 1)`. -/
def ssum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => ssum f n + f n

@[simp] theorem ssum_zero (f : Nat → Int) : ssum f 0 = 0 := rfl

@[simp] theorem ssum_succ (f : Nat → Int) (n : Nat) : ssum f (n + 1) = ssum f n + f n := rfl

theorem ssum_add (f g : Nat → Int) (n : Nat) :
    ssum (fun s => f s + g s) n = ssum f n + ssum g n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [ssum_succ, ih]; grind

theorem ssum_sub (f g : Nat → Int) (n : Nat) :
    ssum (fun s => f s - g s) n = ssum f n - ssum g n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [ssum_succ, ih]; grind

theorem ssum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    ssum (fun s => c * f s) n = c * ssum f n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [ssum_succ, ih]; grind

theorem ssum_const_zero (n : Nat) : ssum (fun _ => 0) n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp only [ssum_succ, ih]; grind

theorem ssum_congr {f g : Nat → Int} {n : Nat} (h : ∀ s, s < n → f s = g s) :
    ssum f n = ssum g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ssum_succ]
    rw [ih (fun s hs => h s (by omega)), h n (by omega)]

theorem ssum_dvd {d : Int} {f : Nat → Int} {n : Nat} (h : ∀ s, s < n → d ∣ f s) :
    d ∣ ssum f n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    simp only [ssum_succ]
    exact Int.dvd_add (ih (fun s hs => h s (by omega))) (h n (by omega))

theorem ssum_dvd_sub {d : Int} {f g : Nat → Int} {n : Nat}
    (h : ∀ s, s < n → d ∣ f s - g s) : d ∣ ssum f n - ssum g n := by
  rw [← ssum_sub]; exact ssum_dvd h

/-- A sum with a single nonzero term. -/
theorem ssum_single (f : Nat → Int) (s0 n : Nat) (h : s0 < n) :
    ssum (fun s => if s = s0 then f s else 0) n = f s0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ssum_succ]
    by_cases hn : s0 < n
    · rw [ih hn]
      have : n ≠ s0 := by omega
      simp [this]
    · have e : s0 = n := by omega
      subst e
      have : ssum (fun s => if s = s0 then f s else 0) s0 = 0 := by
        rw [ssum_congr (g := fun _ => 0) (fun s hs => by simp; omega)]
        exact ssum_const_zero s0
      simp [this]

/-- Fubini for finite sums. -/
theorem ssum_comm (f : Nat → Nat → Int) (m n : Nat) :
    ssum (fun a => ssum (fun b => f a b) n) m = ssum (fun b => ssum (fun a => f a b) m) n := by
  induction m with
  | zero => simp [ssum_const_zero]
  | succ m ih =>
    simp only [ssum_succ]
    rw [ih, ← ssum_add]

/-- A sum of `n` copies after `Δ` terms. -/
theorem ssum_append_const (f : Nat → Int) (c : Int) (Δ n : Nat) :
    ssum (fun s => if s < Δ then f s else c) (Δ + n) = ssum f Δ + n * c := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    rw [ssum_congr (g := f) (fun s hs => by simp [hs])]
    simp
  | succ n ih =>
    rw [show Δ + (n + 1) = (Δ + n) + 1 by omega, ssum_succ, ih]
    have : ¬ (Δ + n < Δ) := by omega
    simp only [this, ite_false]
    grind

/-! ## Primes and inverses modulo `p` -/

/-- Euclid primality: `p > 1` and `p ∣ x y → p ∣ x ∨ p ∣ y`. -/
def EuclidPrime (p : Int) : Prop := 1 < p ∧ ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y

theorem EuclidPrime.ne_zero {p : Int} (hp : EuclidPrime p) : p ≠ 0 := by
  have := hp.1; omega

/-- A product of two units modulo `p` is a unit. -/
theorem EuclidPrime.not_dvd_mul {p : Int} (hp : EuclidPrime p) {x y : Int}
    (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) : ¬ p ∣ x * y := by
  intro h
  rcases hp.2 x y h with h' | h'
  · exact hx h'
  · exact hy h'

/-- Every unit modulo a prime has an inverse (Bezout through `Nat.extendedGcd`). -/
theorem EuclidPrime.inv {p : Int} (hp : EuclidPrime p) {x : Int} (hx : ¬ p ∣ x) :
    ∃ y : Int, p ∣ x * y - 1 := by
  have hp0 := hp.ne_zero
  have hp1 := hp.1
  let g : Nat := Nat.gcd x.natAbs p.natAbs
  have hgp : (g : Int) ∣ p := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hgx : (g : Int) ∣ x := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hg1 : (g : Int) = 1 := by
    obtain ⟨e, he⟩ := hgp
    rcases hp.2 g e (by rw [← he]; exact Int.dvd_refl p) with h | h
    · exact absurd (Int.dvd_trans h hgx) hx
    · obtain ⟨f, hf⟩ := h
      have h1 : p * ((g : Int) * f) = p * 1 := by rw [he, hf]; grind
      have h2 : (g : Int) * f = 1 := Int.eq_of_mul_eq_mul_left hp0 h1
      exact Int.eq_one_of_mul_eq_one_right (by omega) h2
  have hb := Nat.extendedGcd_bezout x.natAbs p.natAbs
  have hb' : (1 : Int) = (x.natAbs : Int) * (Nat.extendedGcd x.natAbs p.natAbs).coeffA
      + (p.natAbs : Int) * (Nat.extendedGcd x.natAbs p.natAbs).coeffB := by
    rw [← hb]; exact hg1.symm
  have hpabs : (p.natAbs : Int) = p := Int.natAbs_of_nonneg (by omega)
  rw [hpabs] at hb'
  rcases Int.natAbs_eq x with hxa | hxa
  · refine ⟨(Nat.extendedGcd x.natAbs p.natAbs).coeffA,
      ⟨-(Nat.extendedGcd x.natAbs p.natAbs).coeffB, ?_⟩⟩
    rw [hxa]; grind
  · refine ⟨-(Nat.extendedGcd x.natAbs p.natAbs).coeffA,
      ⟨-(Nat.extendedGcd x.natAbs p.natAbs).coeffB, ?_⟩⟩
    rw [hxa]; grind

/-! ## Order-3 tensors -/

/-- The trilinear sum `∑_s u_s ⊗ v_s ⊗ w_s`, entry `(i, j, k)`. -/
def tri (u v w : Nat → Nat → Int) (Δ i j k : Nat) : Int :=
  ssum (fun s => u s i * v s j * w s k) Δ

/-- The tangent vector `∑_s (a_s ⊗ v_s ⊗ w_s + u_s ⊗ b_s ⊗ w_s + u_s ⊗ v_s ⊗ c_s)`. -/
def tan (u v w a b c : Nat → Nat → Int) (Δ i j k : Nat) : Int :=
  ssum (fun s => a s i * v s j * w s k + u s i * b s j * w s k + u s i * v s j * c s k) Δ

/-- Bounded "for all entries" quantifier. -/
def AllEntries (n1 n2 n3 : Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ i, i < n1 → ∀ j, j < n2 → ∀ k, k < n3 → P i j k

/-- The tuple cancels modulo `p`: `∑_s u_s ⊗ v_s ⊗ w_s ≡ 0`. -/
def Cancels (p : Int) (Δ n1 n2 n3 : Nat) (u v w : Nat → Nat → Int) : Prop :=
  AllEntries n1 n2 n3 fun i j k => p ∣ tri u v w Δ i j k

/-- **Trivial Witt carry**, stated without division: some tangent vector `t` has
`∑ u_s ⊗ v_s ⊗ w_s ≡ p · t (mod p²)`.  For a cancelling tuple with carry `κ`
(`∑ u_s ⊗ v_s ⊗ w_s = p κ`) this says exactly `κ ≡ t (mod p)`, i.e. `κ ∈ T(U)`. -/
def CarryTrivial (p : Int) (Δ n1 n2 n3 : Nat) (u v w : Nat → Nat → Int) : Prop :=
  ∃ a b c : Nat → Nat → Int,
    AllEntries n1 n2 n3 fun i j k => p * p ∣ tri u v w Δ i j k - p * tan u v w a b c Δ i j k

/-- The pairing `⟨Λ, X⟩ = ∑_{i,j,k} Λ_{ijk} X_{ijk}`. -/
def pair (n1 n2 n3 : Nat) (L X : Nat → Nat → Nat → Int) : Int :=
  ssum (fun i => ssum (fun j => ssum (fun k => L i j k * X i j k) n3) n2) n1

/-- The trilinear form `Λ(x, y, z) = ⟨Λ, x ⊗ y ⊗ z⟩`. -/
def eval (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (x y z : Nat → Int) : Int :=
  pair n1 n2 n3 L (fun i j k => x i * y j * z k)

theorem pair_congr (n1 n2 n3 : Nat) (L X Y : Nat → Nat → Nat → Int)
    (h : AllEntries n1 n2 n3 fun i j k => X i j k = Y i j k) :
    pair n1 n2 n3 L X = pair n1 n2 n3 L Y := by
  unfold pair
  apply ssum_congr; intro i hi
  apply ssum_congr; intro j hj
  apply ssum_congr; intro k hk
  rw [h i hi j hj k hk]

theorem pair_add (n1 n2 n3 : Nat) (L X Y : Nat → Nat → Nat → Int) :
    pair n1 n2 n3 L (fun i j k => X i j k + Y i j k) = pair n1 n2 n3 L X + pair n1 n2 n3 L Y := by
  unfold pair
  rw [← ssum_add]; apply ssum_congr; intro i _
  rw [← ssum_add]; apply ssum_congr; intro j _
  rw [← ssum_add]; apply ssum_congr; intro k _
  grind

theorem pair_smul (n1 n2 n3 : Nat) (L X : Nat → Nat → Nat → Int) (c : Int) :
    pair n1 n2 n3 L (fun i j k => c * X i j k) = c * pair n1 n2 n3 L X := by
  unfold pair
  rw [← ssum_mul_left]; apply ssum_congr; intro i _
  rw [← ssum_mul_left]; apply ssum_congr; intro j _
  rw [← ssum_mul_left]; apply ssum_congr; intro k _
  grind

theorem pair_zero (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) :
    pair n1 n2 n3 L (fun _ _ _ => 0) = 0 := by
  have := pair_smul n1 n2 n3 L (fun _ _ _ => 0) 0
  simp only [Int.zero_mul] at this
  exact this

/-- The pairing commutes with finite sums of tensors. -/
theorem pair_ssum (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int)
    (X : Nat → Nat → Nat → Nat → Int) (n : Nat) :
    pair n1 n2 n3 L (fun i j k => ssum (fun s => X s i j k) n)
      = ssum (fun s => pair n1 n2 n3 L (X s)) n := by
  induction n with
  | zero => simp only [ssum_zero]; exact pair_zero n1 n2 n3 L
  | succ n ih =>
    simp only [ssum_succ]
    rw [pair_add, ih]

theorem pair_dvd (n1 n2 n3 : Nat) (L X : Nat → Nat → Nat → Int) (d : Int)
    (h : AllEntries n1 n2 n3 fun i j k => d ∣ X i j k) : d ∣ pair n1 n2 n3 L X := by
  unfold pair
  apply ssum_dvd; intro i hi
  apply ssum_dvd; intro j hj
  apply ssum_dvd; intro k hk
  exact Int.dvd_trans (h i hi j hj k hk) (Int.dvd_mul_left _ _)

theorem pair_dvd_sub (n1 n2 n3 : Nat) (L X Y : Nat → Nat → Nat → Int) (d : Int)
    (h : AllEntries n1 n2 n3 fun i j k => d ∣ X i j k - Y i j k) :
    d ∣ pair n1 n2 n3 L X - pair n1 n2 n3 L Y := by
  have e : pair n1 n2 n3 L X - pair n1 n2 n3 L Y
      = pair n1 n2 n3 L (fun i j k => X i j k + (-1) * Y i j k) := by
    rw [pair_add, pair_smul]; grind
  rw [e]
  apply pair_dvd
  intro i hi j hj k hk
  have := h i hi j hj k hk
  have e2 : X i j k + -1 * Y i j k = X i j k - Y i j k := by grind
  rw [e2]; exact this

end WittCarryDualSieve
