/-
  m-adic Minkowski peaks of interval-weighted Davenport constants.

  Pure `Init` (no imports), Lean 4.36.0.

  * `D_q(C_n^R)`: least `k` such that every sequence of `k` elements of `(ℤ/n)^R` has a nonzero
    zero sum with weights in `{0, ±1, …, ±(q-1)}` (`DLe`, `DEq`).
  * `μ(n,R,k)`: largest `ℓ∞`-shortest nonzero vector of a kernel lattice
    `L(A) = {a ∈ ℤ^k : A a ≡ 0 (mod n)}` over all `R×k` matrices `A` (`AllRel`, `MuEq`);
    `D_q(C_n^R) ≤ k ↔ μ(n,R,k) < q` (`dLe_iff_mu_lt`).
  * K-method functional `λ_K(c) = min_{1≤j<n} max_i ‖j c_i mod n‖` (`KLe`), exact bridge to the
    kernel lattice of `gOf c` for `c₀ = 1` (`bridge`).

  Main results: `madic_mu`, `madic_lambda`, `madic_pre`, `madic_peak`, `kle_divisor`,
  `allRel_divisor`, `allRel_odd_dip`, `dyadic_isolated_peak`, `ternary_mu`, `ternary_isolated_peak`.
-/
namespace MinkowskiPeaks

/-- `sumTo f k = f 0 + ⋯ + f (k-1)`. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_congr (f g : Nat → Int) (k : Nat) (h : ∀ i, i < k → f i = g i) :
    sumTo f k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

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

/-! ### Pigeonhole on `Nat` -/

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

/-! ### Base-`q` digits and base-`n` codes -/

/-- the `i`-th base-`q` digit of `x` -/
def dig (q x i : Nat) : Nat := x / q ^ i % q

theorem dig_inj (q : Nat) (hq : 0 < q) : ∀ (k x y : Nat), x < q ^ k → y < q ^ k →
    (∀ i, i < k → dig q x i = dig q y i) → x = y := by
  intro k
  induction k with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ k ih =>
    intro x y hx hy hd
    have h0 : x % q = y % q := by
      have := hd 0 (by omega); simpa [dig] using this
    have hs : x / q = y / q := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul hq]; rw [Nat.pow_succ] at hx; exact hx
      · rw [Nat.div_lt_iff_lt_mul hq]; rw [Nat.pow_succ] at hy; exact hy
      · intro i hi
        have := hd (i + 1) (by omega)
        simp only [dig, Nat.div_div_eq_div_mul] at this ⊢
        rw [Nat.pow_succ, Nat.mul_comm] at this
        exact this
    have e1 := Nat.div_add_mod x q
    have e2 := Nat.div_add_mod y q
    rw [hs, h0] at e1
    omega

theorem dig_lt (q x i : Nat) (hq : 0 < q) : dig q x i < q := Nat.mod_lt _ hq

/-- base-`n` code of the residues `s 0 mod n, …, s (R-1) mod n` -/
def enc (n : Nat) (s : Nat → Int) : Nat → Nat
  | 0 => 0
  | R + 1 => enc n s R + (s R % (n : Int)).toNat * n ^ R

theorem enc_lt (n : Nat) (hn : 0 < n) (s : Nat → Int) : ∀ R, enc n s R < n ^ R := by
  intro R
  induction R with
  | zero => simp [enc]
  | succ R ih =>
    simp only [enc]
    have h1 : (s R % (n : Int)).toNat ≤ n - 1 := by
      have := Int.emod_lt_of_pos (s R) (b := (n : Int)) (by omega)
      have := Int.emod_nonneg (s R) (b := (n : Int)) (by omega)
      omega
    have h2 : (s R % (n : Int)).toNat * n ^ R ≤ (n - 1) * n ^ R := Nat.mul_le_mul_right _ h1
    have h3 : (n - 1) * n ^ R + n ^ R = n ^ (R + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.pow_succ, Nat.add_sub_cancel, Nat.mul_succ, Nat.mul_comm]
    omega

theorem enc_inj (n : Nat) (hn : 0 < n) (s t : Nat → Int) : ∀ R, enc n s R = enc n t R →
    ∀ r, r < R → s r % (n : Int) = t r % (n : Int) := by
  intro R
  induction R with
  | zero => intro _ r hr; omega
  | succ R ih =>
    intro h r hr
    simp only [enc] at h
    have hs := enc_lt n hn s R
    have ht := enc_lt n hn t R
    have hpos : 0 < n ^ R := Nat.pow_pos hn
    have d1 := Nat.add_mul_div_right (enc n s R) (s R % (n : Int)).toNat hpos
    have d2 := Nat.add_mul_div_right (enc n t R) (t R % (n : Int)).toNat hpos
    have m1 := Nat.add_mul_mod_self_right (enc n s R) (s R % (n : Int)).toNat (n ^ R)
    have m2 := Nat.add_mul_mod_self_right (enc n t R) (t R % (n : Int)).toNat (n ^ R)
    rw [Nat.div_eq_of_lt hs] at d1
    rw [Nat.div_eq_of_lt ht] at d2
    rw [Nat.mod_eq_of_lt hs] at m1
    rw [Nat.mod_eq_of_lt ht] at m2
    rw [h] at d1 m1
    by_cases hrR : r < R
    · exact ih (by omega) r hrR
    · have : r = R := by omega
      subst this
      have a1 := Int.emod_nonneg (s r) (b := (n : Int)) (by omega)
      have a2 := Int.emod_nonneg (t r) (b := (n : Int)) (by omega)
      omega

/-! ### Weighted zero sums, `μ`, and `D_q` -/

/-- `∑_{i<k} a_i g_{i,r}`: row `r` of the weighted sum of the sequence `g_0,…,g_{k-1}`. -/
def wsum (k : Nat) (a : Nat → Int) (g : Nat → Nat → Int) (r : Nat) : Int :=
  sumTo (fun i => a i * g i r) k

/-- The sequence `g_0,…,g_{k-1}` in `(ℤ/n)^R` has a nonzero zero sum with weights in `[-B,B]`;
equivalently the kernel lattice `L(A)` of the `R×k` matrix `A = (g_{i,r})` has a nonzero vector
with `ℓ∞`-norm at most `B`. -/
def HasRel (n R k B : Nat) (g : Nat → Nat → Int) : Prop :=
  ∃ a : Nat → Int, (∃ i, i < k ∧ a i ≠ 0) ∧ (∀ i, i < k → (a i).natAbs ≤ B) ∧
    ∀ r, r < R → (n : Int) ∣ wsum k a g r

/-- `μ(n,R,k) ≤ B`: every `R×k` matrix mod `n` has `λ∞(L(A)) ≤ B`. -/
def AllRel (n R k B : Nat) : Prop := ∀ g, HasRel n R k B g

/-- `μ(n,R,k) = v`. -/
def MuEq (n R k v : Nat) : Prop := AllRel n R k v ∧ ¬ AllRel n R k (v - 1)

/-- `D_q(C_n^R) ≤ k`: weights `±1,…,±(q-1)`. -/
def DLe (n R q k : Nat) : Prop := AllRel n R k (q - 1)

/-- `D_q(C_n^R) = D`. -/
def DEq (n R q D : Nat) : Prop := DLe n R q D ∧ ¬ DLe n R q (D - 1)

theorem hasRel_mono_B (n R k B B' : Nat) (g : Nat → Nat → Int) (hB : B ≤ B') :
    HasRel n R k B g → HasRel n R k B' g := by
  rintro ⟨a, h0, h1, h2⟩
  exact ⟨a, h0, fun i hi => Nat.le_trans (h1 i hi) hB, h2⟩

theorem hasRel_succ (n R k B : Nat) (g : Nat → Nat → Int) :
    HasRel n R k B g → HasRel n R (k + 1) B g := by
  rintro ⟨a, ⟨i0, hi0, ha0⟩, h1, h2⟩
  refine ⟨fun i => if i < k then a i else 0, ⟨i0, by omega, by simp [hi0, ha0]⟩, ?_, ?_⟩
  · intro i hi
    by_cases h : i < k
    · simp [h, h1 i h]
    · simp [h]
  · intro r hr
    have : wsum (k + 1) (fun i => if i < k then a i else 0) g r = wsum k a g r := by
      simp only [wsum, sumTo]
      rw [sumTo_congr _ (fun i => a i * g i r) k (fun i hi => by simp [hi])]
      simp
    rw [this]; exact h2 r hr

theorem allRel_mono_k (n R k k' B : Nat) (hk : k ≤ k') : AllRel n R k B → AllRel n R k' B := by
  intro h g
  induction k' with
  | zero => have : k = 0 := by omega
            subst this; exact h g
  | succ k' ih =>
    by_cases hk' : k ≤ k'
    · exact hasRel_succ n R k' B g (ih hk')
    · have : k = k' + 1 := by omega
      subst this; exact h g

theorem allRel_mono_B (n R k B B' : Nat) (hB : B ≤ B') : AllRel n R k B → AllRel n R k B' :=
  fun h g => hasRel_mono_B n R k B B' g hB (h g)

/-- `DEq` really pins down the least admissible length. -/
theorem dEq_iff (n R q D : Nat) (hD : 1 ≤ D) (h : DEq n R q D) :
    ∀ k, DLe n R q k ↔ D ≤ k := by
  intro k
  constructor
  · intro hk
    apply Classical.byContradiction
    intro hlt
    exact h.2 (allRel_mono_k n R k (D - 1) (q - 1) (by omega) hk)
  · intro hk; exact allRel_mono_k n R D k (q - 1) hk h.1

/-- `MuEq` really pins down the exact worst-case shortest vector. -/
theorem muEq_iff (n R k v : Nat) (hv : 1 ≤ v) (h : MuEq n R k v) :
    ∀ B, AllRel n R k B ↔ v ≤ B := by
  intro B
  constructor
  · intro hB
    apply Classical.byContradiction
    intro hlt
    exact h.2 (allRel_mono_B n R k B (v - 1) (by omega) hB)
  · intro hB; exact allRel_mono_B n R k v B hB h.1

/-- The lattice dictionary of the bridge: `D_q(C_n^R) ≤ k ↔ μ(n,R,k) < q`. -/
theorem dLe_iff_mu_lt (n R q k v : Nat) (hq : 1 ≤ q) (hv : 1 ≤ v) (h : MuEq n R k v) :
    DLe n R q k ↔ v < q := by
  have := muEq_iff n R k v hv h (q - 1)
  unfold DLe; rw [this]; omega

/-! ### The pigeonhole bound `n^R < (B+1)^k ⟹ μ(n,R,k) ≤ B` -/

theorem allRel_of_pow (n R k B : Nat) (hn : 0 < n) (h : n ^ R < (B + 1) ^ k) :
    AllRel n R k B := by
  intro g
  let q := B + 1
  let v : Nat → Nat → Int := fun x i => ((dig q x i : Nat) : Int)
  let f : Nat → Nat := fun x => enc n (fun r => wsum k (v x) g r) R
  obtain ⟨x, y, hxy, hy, hf⟩ := pigeon (n ^ R) (q ^ k) f h (fun x _ => enc_lt n hn _ R)
  refine ⟨fun i => v x i - v y i, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hall
    have : x = y := by
      apply dig_inj q (by omega) k x y (by omega) hy
      intro i hi
      apply Classical.byContradiction
      intro hne
      exact hall ⟨i, hi, by simp only [v]; omega⟩
    omega
  · intro i _
    have h1 := dig_lt q x i (by omega)
    have h2 := dig_lt q y i (by omega)
    simp only [v]; omega
  · intro r hr
    have he := enc_inj n hn _ _ R hf r hr
    have : wsum k (fun i => v x i - v y i) g r = wsum k (v x) g r - wsum k (v y) g r := by
      simp only [wsum]
      rw [← sumTo_sub]
      apply sumTo_congr; intro i _; rw [Int.sub_mul]
    rw [this]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)

/-! ### The standard basis: `μ(n,R,R) ≥ n` -/

/-- the standard basis `e_0,…,e_{R-1}` -/
def basis (i r : Nat) : Int := if i = r then 1 else 0

theorem wsum_basis (k : Nat) (a : Nat → Int) (r : Nat) (hr : r < k) : wsum k a basis r = a r := by
  simp only [wsum]
  rw [sumTo_congr _ (fun i => if i = r then a r else 0) k (fun i _ => by
    by_cases h : i = r
    · subst h; simp [basis]
    · simp [basis, h])]
  simp [sumTo_single, hr]

theorem basis_noRel (n R B : Nat) (hB : B < n) : ¬ HasRel n R R B basis := by
  rintro ⟨a, ⟨i0, hi0, ha0⟩, h1, h2⟩
  have hd := h2 i0 hi0
  rw [wsum_basis R a i0 hi0] at hd
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by have := h1 i0 hi0; simp; omega)
  exact ha0 this

theorem not_allRel_basis (n R B : Nat) (hB : B < n) : ¬ AllRel n R R B :=
  fun h => basis_noRel n R B hB (h basis)

/-! ### Centred residues and the modular `ℓ∞` norm -/

/-- `‖x mod n‖ = min (x mod n, n - x mod n)`. -/
def cn (n x : Nat) : Nat := min (x % n) (n - x % n)

/-- the centred representative of `x mod n`, of absolute value `≤ n/2` -/
def cen (n : Nat) (x : Int) : Int := if 2 * (x % (n : Int)) ≤ n then x % (n : Int) else x % (n : Int) - n

theorem cen_dvd (n : Nat) (x : Int) : (n : Int) ∣ cen n x - x := by
  have e := Int.emod_def x n
  unfold cen
  split
  · exact ⟨-(x / n), by rw [e]; grind⟩
  · exact ⟨-(x / n) - 1, by rw [e]; grind⟩

theorem cen_abs (n : Nat) (hn : 0 < n) (x : Int) : (cen n x).natAbs ≤ n / 2 := by
  have h1 := Int.emod_nonneg x (b := (n : Int)) (by omega)
  have h2 := Int.emod_lt_of_pos x (b := (n : Int)) (by omega)
  unfold cen; split <;> omega

theorem cen_eq_zero (n : Nat) (hn : 0 < n) (x : Int) (h : cen n x = 0) : (n : Int) ∣ x := by
  have h1 := Int.emod_nonneg x (b := (n : Int)) (by omega)
  have h2 := Int.emod_lt_of_pos x (b := (n : Int)) (by omega)
  unfold cen at h
  split at h
  · exact Int.dvd_of_emod_eq_zero h
  · omega

theorem cen_natAbs (n : Nat) (hn : 0 < n) (x : Nat) : (cen n (x : Int)).natAbs = cn n x := by
  have e : (x : Int) % (n : Int) = ((x % n : Nat) : Int) := (Int.natCast_emod x n).symm
  have := Nat.mod_lt x hn
  unfold cen cn; rw [e]; split <;> omega

/-- the centred representative is a shortest representative -/
theorem cn_le_of_dvd (n : Nat) (hn : 0 < n) (x : Nat) (y : Int) (h : (n : Int) ∣ (x : Int) - y) :
    cn n x ≤ y.natAbs := by
  have hx : (x : Int) % n = y % n :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  have e : (x : Int) % (n : Int) = ((x % n : Nat) : Int) := (Int.natCast_emod x n).symm
  have ey := Int.emod_def y n
  have hr := Nat.mod_lt x hn
  rw [e] at hx
  unfold cn
  generalize hq : y / n = q at ey
  rcases Int.lt_trichotomy q 0 with hq0 | hq0 | hq0
  · have : (n : Int) * q ≤ -(n : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (show (0 : Int) ≤ n by omega)
      simpa using this
    omega
  · subst hq0; simp at ey; omega
  · have : (n : Int) ≤ (n : Int) * q := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show (0 : Int) ≤ n by omega)
      simpa using this
    omega

/-! ### The K-method (discrete lonely runner) functional -/

/-- `λ_K(c) ≤ B`: some multiple `j c` with `1 ≤ j < n` has every coordinate within `B` of `0 mod n`. -/
def KLe (n k : Nat) (c : Nat → Nat) (B : Nat) : Prop :=
  ∃ j, 1 ≤ j ∧ j < n ∧ ∀ i, i < k → cn n (j * c i) ≤ B

/-- the kernel matrix of a vector `c` with `c 0 = 1`: row `r` reads `a_{r+1} - c_{r+1} a_0` -/
def gOf (c : Nat → Nat) (i r : Nat) : Int :=
  (if i = r + 1 then 1 else 0) + (if i = 0 then -((c (r + 1) : Nat) : Int) else 0)

theorem wsum_two (k : Nat) (a : Nat → Int) (u v : Nat) (s t : Int) (hu : u < k) (hv : v < k)
    (huv : u ≠ v) :
    sumTo (fun i => a i * ((if i = u then s else 0) + (if i = v then t else 0))) k =
      a u * s + a v * t := by
  rw [sumTo_congr _ (fun i => (if i = u then a u * s else 0) + (if i = v then a v * t else 0)) k
    (fun i _ => by
      by_cases h1 : i = u
      · subst h1; simp [huv]
      · by_cases h2 : i = v
        · subst h2; simp [h1]
        · simp [h1, h2])]
  rw [sumTo_add, sumTo_single, sumTo_single]; simp [hu, hv]

theorem wsum_gOf (R : Nat) (a : Nat → Int) (c : Nat → Nat) (r : Nat) (hr : r < R) :
    wsum (R + 1) a (gOf c) r = a (r + 1) - (c (r + 1) : Int) * a 0 := by
  simp only [wsum, gOf]
  rw [wsum_two (R + 1) a (r + 1) 0 1 _ (by omega) (by omega) (by omega)]; grind

/-- **Duality bridge.** For `c` with `c_0 = 1` the kernel lattice of `gOf c` is
`{a : a ≡ j c mod n}`; its shortest-vector problem is exactly the K-method one. -/
theorem bridge (n R B : Nat) (c : Nat → Nat) (hc : c 0 = 1) (hB : B < n) :
    HasRel n R (R + 1) B (gOf c) ↔ KLe n (R + 1) c B := by
  have hn : 0 < n := by omega
  have key : ∀ (a : Nat → Int), (∀ r, r < R → (n : Int) ∣ wsum (R + 1) a (gOf c) r) →
      ∀ i, i < R + 1 → (n : Int) ∣ a i - (c i : Int) * a 0 := by
    intro a h i hi
    rcases i with _ | i
    · rw [hc]; simp
    · have := h i (by omega); rw [wsum_gOf R a c i (by omega)] at this; exact this
  constructor
  · rintro ⟨a, ⟨i0, hi0, ha0⟩, h1, h2⟩
    have hk := key a h2
    have hj0 : ¬ (n : Int) ∣ a 0 := by
      intro hd
      apply ha0
      have h4 : (n : Int) ∣ a i0 := by
        have := hk i0 hi0
        have h3 : (n : Int) ∣ (c i0 : Int) * a 0 := Int.dvd_trans hd (Int.dvd_mul_left _ _)
        have := Int.dvd_add this h3; simpa using this
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h4 (by have := h1 i0 hi0; simp; omega)
    have hm0 := Int.emod_nonneg (a 0) (b := (n : Int)) (by omega)
    have hm1 := Int.emod_lt_of_pos (a 0) (b := (n : Int)) (by omega)
    refine ⟨(a 0 % n).toNat, ?_, by omega, ?_⟩
    · apply Classical.byContradiction; intro h0
      exact hj0 (Int.dvd_of_emod_eq_zero (by omega))
    · intro i hi
      apply Nat.le_trans (cn_le_of_dvd n hn _ (a i) _) (h1 i hi)
      have e1 : (((a 0 % n).toNat * c i : Nat) : Int) = (a 0 % n) * (c i : Int) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg hm0]
      rw [e1]
      have e2 := Int.emod_def (a 0) n
      have := hk i hi
      have : (n : Int) ∣ (a 0 % n) * (c i : Int) - (c i : Int) * a 0 :=
        ⟨-(a 0 / n) * (c i : Int), by rw [e2]; grind⟩
      have := Int.dvd_sub this (hk i hi)
      have e3 : a 0 % ↑n * ↑(c i) - ↑(c i) * a 0 - (a i - ↑(c i) * a 0) = a 0 % ↑n * ↑(c i) - a i := by
        grind
      rw [e3] at this; exact this
  · rintro ⟨j, hj1, hjn, hj⟩
    refine ⟨fun i => cen n ((j * c i : Nat) : Int), ⟨0, by omega, ?_⟩, ?_, ?_⟩
    · intro h0
      have := cen_eq_zero n hn _ h0
      rw [hc, Nat.mul_one] at this
      have := Int.natCast_dvd_natCast.mp this
      have := Nat.le_of_dvd (by omega) this; omega
    · intro i hi; rw [cen_natAbs n hn]; exact hj i hi
    · intro r hr
      rw [wsum_gOf R _ c r hr]
      have d1 := cen_dvd n ((j * c (r + 1) : Nat) : Int)
      have d2 := cen_dvd n ((j * c 0 : Nat) : Int)
      rw [hc, Nat.mul_one] at d2
      have := Int.dvd_sub d1 (Int.dvd_trans d2 (Int.dvd_mul_left (c (r + 1) : Int) (cen n ↑j - ↑j)))
      rw [hc, Nat.mul_one]
      have e : cen n ↑(j * c (r + 1)) - ↑(j * c (r + 1)) - ↑(c (r + 1)) * (cen n ↑j - ↑j) =
          cen n ↑(j * c (r + 1)) - ↑(c (r + 1)) * cen n ↑j := by
        push_cast; grind
      rw [← e]; exact this

/-! ### The infinite `m`-adic Minkowski family -/

/-- the kernel matrix of `(1, m, …, m^R)`: row `r` reads `a_{r+1} - m a_r` -/
def gM (m : Nat) (i r : Nat) : Int := (if i = r + 1 then 1 else 0) + (if i = r then -(m : Int) else 0)

theorem wsum_gM (k m : Nat) (a : Nat → Int) (r : Nat) (hr : r + 1 < k) :
    wsum k a (gM m) r = a (r + 1) - (m : Int) * a r := by
  simp only [wsum, gM]
  rw [wsum_two k a (r + 1) r 1 _ (by omega) (by omega) (by omega)]; grind

/-- No nonzero relation of `gM m` modulo `m^(R+1)` has weights below `m^R`. -/
theorem madic_noRel (m R : Nat) (hm : 2 ≤ m) :
    ¬ HasRel (m ^ (R + 1)) R (R + 1) (m ^ R - 1) (gM m) := by
  rintro ⟨a, ⟨i0, hi0, ha0⟩, h1, h2⟩
  have hrel : ∀ r, r < R → ((m ^ (R + 1) : Nat) : Int) ∣ a (r + 1) - (m : Int) * a r := by
    intro r hr; have := h2 r hr; rwa [wsum_gM (R + 1) m a r (by omega)] at this
  have hpos : 0 < m ^ R := Nat.pow_pos (by omega)
  have small : ∀ i, i < R + 1 → ((m ^ R : Nat) : Int) ∣ a i → a i = 0 := by
    intro i hi hd
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    have := h1 i hi; simp only [Int.natAbs_natCast]; omega
  have fwd : ∀ i, i ≤ R → ((m ^ i : Nat) : Int) ∣ a i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h3 : ((m ^ (i + 1) : Nat) : Int) ∣ ((m ^ (R + 1) : Nat) : Int) :=
        Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow m (by omega))
      have h4 := Int.dvd_trans h3 (hrel i (by omega))
      have h5 : ((m ^ (i + 1) : Nat) : Int) ∣ (m : Int) * a i := by
        rw [Nat.pow_succ', Int.natCast_mul]; exact Int.mul_dvd_mul_left _ (ih (by omega))
      have := Int.dvd_add h4 h5; simpa using this
  have bwd : ∀ t, t ≤ R → a (R - t) = 0 := by
    intro t
    induction t with
    | zero => intro _; exact small R (by omega) (fwd R (by omega))
    | succ t ih =>
      intro ht
      have e : R - t = (R - (t + 1)) + 1 := by omega
      have h3 := hrel (R - (t + 1)) (by omega)
      rw [← e, ih (by omega)] at h3
      have h4 : ((m : Int) * ((m ^ R : Nat) : Int)) ∣ (m : Int) * a (R - (t + 1)) := by
        rw [← Int.natCast_mul, ← Nat.pow_succ']
        have := Int.dvd_neg.mpr h3; simpa using this
      exact small _ (by omega) (Int.dvd_of_mul_dvd_mul_left (by omega) h4)
  exact ha0 (by have := bwd (R - i0) (by omega); rwa [show R - (R - i0) = i0 by omega] at this)

/-- **`m`-adic K-method witness.** `λ_K(1, m, …, m^R) = m^R` modulo `m^(R+1)`. -/
theorem madic_lambda (m R : Nat) (hm : 2 ≤ m) :
    KLe (m ^ (R + 1)) (R + 1) (fun i => m ^ i) (m ^ R) ∧
      ¬ KLe (m ^ (R + 1)) (R + 1) (fun i => m ^ i) (m ^ R - 1) := by
  have hlt : m ^ R < m ^ (R + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos : 0 < m ^ R := Nat.pow_pos (by omega)
  constructor
  · refine ⟨m ^ R, by omega, hlt, ?_⟩
    intro i _
    rcases i with _ | i
    · simp only [Nat.pow_zero, Nat.mul_one, cn, Nat.mod_eq_of_lt hlt]; exact Nat.min_le_left _ _
    · have : m ^ R * m ^ (i + 1) = m ^ (R + 1) * m ^ i := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      simp only [cn, this, Nat.mul_mod_right]; simp
  · rintro ⟨j, hj1, hjn, hj⟩
    have hn : 0 < m ^ (R + 1) := by omega
    apply madic_noRel m R hm
    refine ⟨fun i => cen (m ^ (R + 1)) ((j * m ^ i : Nat) : Int), ⟨0, by omega, ?_⟩, ?_, ?_⟩
    · intro h0
      have := cen_eq_zero _ hn _ h0
      simp only [Nat.pow_zero, Nat.mul_one] at this
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp this); omega
    · intro i hi; rw [cen_natAbs _ hn]; exact hj i hi
    · intro r hr
      rw [wsum_gM (R + 1) m _ r (by omega)]
      have d1 := cen_dvd (m ^ (R + 1)) ((j * m ^ (r + 1) : Nat) : Int)
      have d2 := cen_dvd (m ^ (R + 1)) ((j * m ^ r : Nat) : Int)
      have e : ((j * m ^ (r + 1) : Nat) : Int) = (m : Int) * ((j * m ^ r : Nat) : Int) := by
        rw [Nat.pow_succ]; push_cast; grind
      have e2 : cen (m ^ (R + 1)) ↑(j * m ^ (r + 1)) - ↑m * cen (m ^ (R + 1)) ↑(j * m ^ r) =
          (cen (m ^ (R + 1)) ↑(j * m ^ (r + 1)) - ↑(j * m ^ (r + 1))) -
          ↑m * (cen (m ^ (R + 1)) ↑(j * m ^ r) - ↑(j * m ^ r)) := by
        rw [e]; grind
      rw [e2]
      exact Int.dvd_sub d1 (Int.dvd_trans d2 (Int.dvd_mul_left (m : Int) _))

/-- `D_{m^R}(C_{m^(R+1)-1}^R) = R+1` for all `m ≥ 2`, `R ≥ 1`. -/
theorem madic_pre (m R : Nat) (hm : 2 ≤ m) (hR : 1 ≤ R) :
    DEq (m ^ (R + 1) - 1) R (m ^ R) (R + 1) := by
  have hlt : m ^ R < m ^ (R + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos : 0 < m ^ R := Nat.pow_pos (by omega)
  constructor
  · apply allRel_of_pow _ _ _ _ (by omega)
    rw [show m ^ R - 1 + 1 = m ^ R by omega, ← Nat.pow_mul,
      show R * (R + 1) = (R + 1) * R from Nat.mul_comm _ _, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  · exact not_allRel_basis _ _ _ (by omega)

/-- `D_{m^R}(C_{m^(R+1)}^R) = R+2` for all `m ≥ 2`, `R ≥ 1`: the Minkowski-equality peak. -/
theorem madic_peak (m R : Nat) (hm : 2 ≤ m) (hR : 1 ≤ R) :
    DEq (m ^ (R + 1)) R (m ^ R) (R + 2) := by
  have hpos : 0 < m ^ R := Nat.pow_pos (by omega)
  constructor
  · apply allRel_of_pow _ _ _ _ (Nat.pow_pos (by omega))
    rw [show m ^ R - 1 + 1 = m ^ R by omega, ← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    rw [Nat.mul_comm (R + 1) R, Nat.mul_succ R (R + 1)]; omega
  · exact fun h => madic_noRel m R hm (h (gM m))

/-- `μ(m^(R+1), R, R+1) = m^R` (Minkowski equality `q^(R+1) = n^R`). -/
theorem madic_mu (m R : Nat) (hm : 2 ≤ m) : MuEq (m ^ (R + 1)) R (R + 1) (m ^ R) := by
  constructor
  · apply allRel_of_pow _ _ _ _ (Nat.pow_pos (by omega))
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  · exact fun h => madic_noRel m R hm (h (gM m))

/-! ### The universal divisor ceiling -/

/-- K-method form: `j = n/d` gives `λ_K(c) ≤ ⌊d/2⌋ (n/d)` for every `c`. -/
theorem kle_divisor (n d k : Nat) (c : Nat → Nat) (hd : 2 ≤ d) (hdn : d ∣ n) (hn : 0 < n) :
    KLe n k c (d / 2 * (n / d)) := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at hn
    · exact h
  rw [Nat.mul_div_cancel_left e (by omega)]
  refine ⟨e, he, ?_, ?_⟩
  · have := Nat.mul_le_mul_right e hd; omega
  · intro i _
    have hm : e * c i % (d * e) = e * (c i % d) := by
      rw [Nat.mul_comm d e]; exact Nat.mul_mod_mul_left e (c i) d
    have hr := Nat.mod_lt (c i) (show 0 < d by omega)
    simp only [cn, hm]
    rw [Nat.mul_comm (d / 2) e]
    by_cases h2 : 2 * (c i % d) ≤ d
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_left e (by omega))
    · apply Nat.le_trans (Nat.min_le_right _ _)
      rw [Nat.mul_comm d e, ← Nat.mul_sub]
      exact Nat.mul_le_mul_left e (by omega)

/-- Matrix form: `μ(n,R,R+1) ≤ ⌊d/2⌋ (n/d)` whenever `d ∣ n`, `d ≥ 2`. -/
theorem allRel_divisor (n R d : Nat) (hd : 2 ≤ d) (hdn : d ∣ n) (hn : 0 < n) :
    AllRel n R (R + 1) (d / 2 * (n / d)) := by
  intro g
  obtain ⟨b, ⟨i0, hi0, hb0⟩, hb1, hb2⟩ := allRel_of_pow d R (R + 1) (d - 1) (by omega)
    (by rw [show d - 1 + 1 = d by omega]; exact Nat.pow_lt_pow_right (by omega) (by omega)) g
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at hn
    · exact h
  rw [Nat.mul_div_cancel_left e (by omega)]
  refine ⟨fun i => (e : Int) * cen d (b i), ⟨i0, hi0, ?_⟩, ?_, ?_⟩
  · intro h0
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · have := cen_eq_zero d (by omega) _ h
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by have := hb1 i0 hi0; simp; omega)
      exact hb0 this
  · intro i _
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm (d / 2) e]
    exact Nat.mul_le_mul_left e (cen_abs d (by omega) _)
  · intro r hr
    have hw : wsum (R + 1) (fun i => (e : Int) * cen d (b i)) g r =
        (e : Int) * wsum (R + 1) (fun i => cen d (b i)) g r := by
      simp only [wsum]; rw [← sumTo_mul]; apply sumTo_congr; intro i _; rw [Int.mul_assoc]
    rw [hw, Int.natCast_mul, Int.mul_comm (d : Int)]
    apply Int.mul_dvd_mul_left
    have hsub : (d : Int) ∣ wsum (R + 1) (fun i => cen d (b i)) g r - wsum (R + 1) b g r := by
      simp only [wsum]; rw [← sumTo_sub]
      apply sumTo_dvd; intro i _
      rw [← Int.sub_mul]; exact Int.dvd_trans (cen_dvd d (b i)) (Int.dvd_mul_right _ _)
    have := Int.dvd_add hsub (hb2 r hr); simpa using this

/-- At `m = 2` the divisor ceiling for `d = 2` is attained: `μ(2^(R+1), R, R+1) = 2^R = ⌊2/2⌋·2^R`. -/
theorem dyadic_divisor_ceiling_sharp (R : Nat) :
    AllRel (2 ^ (R + 1)) R (R + 1) (2 / 2 * (2 ^ (R + 1) / 2)) ∧ MuEq (2 ^ (R + 1)) R (R + 1) (2 ^ R) := by
  refine ⟨allRel_divisor _ R 2 (by omega) ⟨2 ^ R, Nat.pow_succ'⟩ (Nat.pow_pos (by omega)), ?_⟩
  exact madic_mu 2 R (by omega)

theorem dyadic_ceiling_value (R : Nat) : 2 / 2 * (2 ^ (R + 1) / 2) = 2 ^ R := by
  rw [Nat.pow_succ']; simp

/-! ### The post-peak dip at odd moduli -/

/-- **Middle-residue lemma.** For odd `n = 2h+1`, if `R < k < h` then every `R×k` matrix mod `n`
has a nonzero kernel vector with all entries in `[-(h-1), h-1]`: only the two middle residues
`±h` are excluded, each coordinate excludes at most two multipliers, and `2k < 2h = n-1`. -/
theorem allRel_odd_dip (h R k : Nat) (hRk : R < k) (hkh : k < h) :
    AllRel (2 * h + 1) R k (h - 1) := by
  intro g
  have hn : 0 < 2 * h + 1 := by omega
  obtain ⟨b, ⟨i0, hi0, hb0⟩, hb1, hb2⟩ := allRel_of_pow (2 * h + 1) R k (2 * h + 1 - 1) hn
    (by rw [show 2 * h + 1 - 1 + 1 = 2 * h + 1 by omega]; exact Nat.pow_lt_pow_right (by omega) hRk) g
  have rel : ∀ j : Nat, ∀ r, r < R →
      ((2 * h + 1 : Nat) : Int) ∣ wsum k (fun i => cen (2 * h + 1) ((j : Int) * b i)) g r := by
    intro j r hr
    have h1 : ((2 * h + 1 : Nat) : Int) ∣
        wsum k (fun i => cen (2 * h + 1) ((j : Int) * b i)) g r - wsum k (fun i => (j : Int) * b i) g r := by
      simp only [wsum]; rw [← sumTo_sub]
      apply sumTo_dvd; intro i _
      rw [← Int.sub_mul]; exact Int.dvd_trans (cen_dvd _ _) (Int.dvd_mul_right _ _)
    have h2 : wsum k (fun i => (j : Int) * b i) g r = (j : Int) * wsum k b g r := by
      simp only [wsum]; rw [← sumTo_mul]; apply sumTo_congr; intro i _; rw [Int.mul_assoc]
    have h3 : ((2 * h + 1 : Nat) : Int) ∣ wsum k (fun i => (j : Int) * b i) g r := by
      rw [h2]; exact Int.dvd_trans (hb2 r hr) (Int.dvd_mul_left _ _)
    have := Int.dvd_add h1 h3; simpa using this
  have bnd : ∀ (j : Nat) i, (cen (2 * h + 1) ((j : Int) * b i)).natAbs ≤ h := by
    intro j i; have := cen_abs (2 * h + 1) hn ((j : Int) * b i); omega
  have unit : ∀ (j : Nat) i, (cen (2 * h + 1) ((j : Int) * b i)).natAbs = h →
      ∃ u : Int, ((2 * h + 1 : Nat) : Int) ∣ u * b i - 1 := by
    intro j i hj
    have hd := cen_dvd (2 * h + 1) ((j : Int) * b i)
    rcases Int.natAbs_eq (cen (2 * h + 1) ((j : Int) * b i)) with he | he <;> rw [hj] at he
    · refine ⟨-2 * (j : Int), ?_⟩
      rw [he] at hd
      have := Int.dvd_sub (Int.dvd_trans hd (Int.dvd_mul_left 2 _))
        (Int.dvd_refl ((2 * h + 1 : Nat) : Int))
      have e : 2 * ((h : Int) - (j : Int) * b i) - ((2 * h + 1 : Nat) : Int) = -2 * (j : Int) * b i - 1 := by
        push_cast; grind
      rw [e] at this; exact this
    · refine ⟨2 * (j : Int), ?_⟩
      rw [he] at hd
      have := Int.dvd_sub (Int.dvd_trans hd (Int.dvd_mul_left (-2) _))
        (Int.dvd_refl ((2 * h + 1 : Nat) : Int))
      have e : -2 * (-(h : Int) - (j : Int) * b i) - ((2 * h + 1 : Nat) : Int) = 2 * (j : Int) * b i - 1 := by
        push_cast; grind
      rw [e] at this; exact this
  have cancel : ∀ u x t : Int, ((2 * h + 1 : Nat) : Int) ∣ u * x - 1 →
      ((2 * h + 1 : Nat) : Int) ∣ t * x → ((2 * h + 1 : Nat) : Int) ∣ t := by
    intro u x t h1 h2
    have := Int.dvd_sub (Int.dvd_trans h2 (Int.dvd_mul_left u _)) (Int.dvd_trans h1 (Int.dvd_mul_left t _))
    have e : u * (t * x) - t * (u * x - 1) = t := by grind
    rwa [e] at this
  by_cases hU : ∃ i, i < k ∧ ∃ j : Nat, (cen (2 * h + 1) ((j : Int) * b i)).natAbs = h
  · obtain ⟨i1, hi1, j1, hj1⟩ := hU
    obtain ⟨u, hu⟩ := unit j1 i1 hj1
    have good : ∃ j : Nat, 1 ≤ j ∧ j < 2 * h + 1 ∧
        ∀ i, i < k → (cen (2 * h + 1) ((j : Int) * b i)).natAbs ≠ h := by
      apply Classical.byContradiction; intro hno
      have hall : ∀ x : Nat, ∃ i : Nat, x < 2 * h →
          i < k ∧ (cen (2 * h + 1) (((x + 1 : Nat) : Int) * b i)).natAbs = h := by
        intro x
        by_cases hx : x < 2 * h
        · apply Classical.byContradiction; intro hx2
          exact hno ⟨x + 1, by omega, by omega, fun i hi he => hx2 ⟨i, fun _ => ⟨hi, he⟩⟩⟩
        · exact ⟨0, fun h' => absurd h' hx⟩
      let I : Nat → Nat := fun x => Classical.choose (hall x)
      have hI : ∀ x, x < 2 * h → I x < k ∧
          (cen (2 * h + 1) (((x + 1 : Nat) : Int) * b (I x))).natAbs = h :=
        fun x => Classical.choose_spec (hall x)
      let f : Nat → Nat := fun x =>
        2 * I x + (if cen (2 * h + 1) (((x + 1 : Nat) : Int) * b (I x)) = h then 0 else 1)
      have hf : ∀ x, x < 2 * h → f x < 2 * k := by
        intro x hx; have := (hI x hx).1; simp only [f]; split <;> omega
      obtain ⟨x, y, hxy, hy, hfxy⟩ := pigeon (2 * k) (2 * h) f (by omega) hf
      have hIx := hI x (by omega)
      have hIy := hI y hy
      have hii : I x = I y := by simp only [f] at hfxy; split at hfxy <;> split at hfxy <;> omega
      have hce : cen (2 * h + 1) (((x + 1 : Nat) : Int) * b (I x)) =
          cen (2 * h + 1) (((y + 1 : Nat) : Int) * b (I x)) := by
        have a1 := hIx.2
        have a2 := hIy.2
        rw [← hii] at a2
        simp only [f] at hfxy
        rw [hii] at hfxy
        rw [hii] at a1 ⊢
        split at hfxy <;> split at hfxy <;> omega
      have d1 := cen_dvd (2 * h + 1) (((x + 1 : Nat) : Int) * b (I x))
      have d2 := cen_dvd (2 * h + 1) (((y + 1 : Nat) : Int) * b (I x))
      rw [hce] at d1
      have := Int.dvd_sub d1 d2
      have e : cen (2 * h + 1) (((y + 1 : Nat) : Int) * b (I x)) - ((x + 1 : Nat) : Int) * b (I x) -
          (cen (2 * h + 1) (((y + 1 : Nat) : Int) * b (I x)) - ((y + 1 : Nat) : Int) * b (I x)) =
          ((y : Int) - x) * b (I x) := by push_cast; grind
      rw [e] at this
      obtain ⟨u', hu'⟩ := unit (x + 1) (I x) hIx.2
      have := cancel u' _ _ hu' this
      have := Int.le_of_dvd (by omega) this
      omega
    obtain ⟨j, hj1', hjn, hj⟩ := good
    refine ⟨fun i => cen (2 * h + 1) ((j : Int) * b i), ⟨i1, hi1, ?_⟩, ?_, rel j⟩
    · intro h0
      have := cancel u _ _ hu (cen_eq_zero _ hn _ h0)
      have := Int.le_of_dvd (by omega) this
      omega
    · intro i hi; show (cen _ _).natAbs ≤ h - 1; have := bnd j i; have := hj i hi; omega
  · refine ⟨fun i => cen (2 * h + 1) (((1 : Nat) : Int) * b i), ⟨i0, hi0, ?_⟩, ?_, rel 1⟩
    · intro h0
      have := cen_eq_zero _ hn _ h0
      rw [Int.natCast_one, Int.one_mul] at this
      exact hb0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by have := hb1 i0 hi0; simp; omega))
    · intro i hi
      show (cen _ _).natAbs ≤ h - 1
      have := bnd 1 i
      have : (cen (2 * h + 1) (((1 : Nat) : Int) * b i)).natAbs ≠ h := fun he => hU ⟨i, hi, 1, he⟩
      omega

theorem succ_lt_two_pow (R : Nat) (hR : 2 ≤ R) : R + 1 < 2 ^ R := by
  induction R with
  | zero => omega
  | succ R ih =>
    rw [Nat.pow_succ]
    by_cases h : 2 ≤ R
    · have := ih h; omega
    · have : R = 1 := by omega
      subst this; decide

/-- `D_{2^R}(C_{2^(R+1)+1}^R) = R+1` for all `R ≥ 2`. -/
theorem dyadic_dip (R : Nat) (hR : 2 ≤ R) : DEq (2 ^ (R + 1) + 1) R (2 ^ R) (R + 1) := by
  have hp : 2 ^ (R + 1) = 2 * 2 ^ R := Nat.pow_succ'
  have hpos : 0 < 2 ^ R := Nat.pow_pos (by omega)
  constructor
  · unfold DLe; rw [hp]
    exact allRel_odd_dip (2 ^ R) R (R + 1) (by omega) (succ_lt_two_pow R hR)
  · exact not_allRel_basis _ _ _ (by omega)

/-- **Isolated dyadic peak, all ranks `R ≥ 2`.**
`(D_{2^R}(C_{2^(R+1)-1}^R), D_{2^R}(C_{2^(R+1)}^R), D_{2^R}(C_{2^(R+1)+1}^R)) = (R+1, R+2, R+1)`. -/
theorem dyadic_isolated_peak (R : Nat) (hR : 2 ≤ R) :
    DEq (2 ^ (R + 1) - 1) R (2 ^ R) (R + 1) ∧ DEq (2 ^ (R + 1)) R (2 ^ R) (R + 2) ∧
      DEq (2 ^ (R + 1) + 1) R (2 ^ R) (R + 1) :=
  ⟨madic_pre 2 R (by omega) (by omega), madic_peak 2 R (by omega) (by omega), dyadic_dip R hR⟩

/-! ### Finite certificates (kernel-checked by `decide`) -/

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => f k || anyBelow f k

theorem allBelow_spec (f : Nat → Bool) (k : Nat) (h : allBelow f k = true) :
    ∀ i, i < k → f i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hik : i = k
    · subst hik; exact h.1
    · exact ih h.2 i (by omega)

theorem allBelow_of (f : Nat → Bool) (k : Nat) (h : ∀ i, i < k → f i = true) :
    allBelow f k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true]
    exact ⟨h k (by omega), ih (fun i hi => h i (by omega))⟩

theorem anyBelow_spec (f : Nat → Bool) (k : Nat) (h : anyBelow f k = true) :
    ∃ i, i < k ∧ f i = true := by
  induction k with
  | zero => simp [anyBelow] at h
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k, by omega, h⟩
    · obtain ⟨i, hi, hf⟩ := ih h; exact ⟨i, by omega, hf⟩

theorem anyBelow_of (f : Nat → Bool) (k i : Nat) (hi : i < k) (h : f i = true) :
    anyBelow f k = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true]
    by_cases hik : i = k
    · subst hik; exact Or.inl h
    · exact Or.inr (ih (by omega))

/-- Boolean K-method test: is `λ_K(c) ≤ B`? -/
def kTest (n k : Nat) (c : Nat → Nat) (B : Nat) : Bool :=
  anyBelow (fun j => decide (1 ≤ j) && allBelow (fun i => decide (cn n (j * c i) ≤ B)) k) n

theorem kTest_of_KLe (n k : Nat) (c : Nat → Nat) (B : Nat) (h : KLe n k c B) : kTest n k c B = true := by
  obtain ⟨j, hj1, hjn, hj⟩ := h
  apply anyBelow_of _ n j hjn
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hj1, allBelow_of _ k (fun i hi => by simpa using hj i hi)⟩

/-- `(1, 23, 17)` modulo `26` and `(1, 25, 18)` modulo `28` -/
def c26 (i : Nat) : Nat := if i = 0 then 1 else if i = 1 then 23 else 17
def c28 (i : Nat) : Nat := if i = 0 then 1 else if i = 1 then 25 else 18

theorem c26_lambda : KLe 26 3 c26 8 ∧ ¬ KLe 26 3 c26 7 := by
  refine ⟨⟨2, by omega, by omega, ?_⟩, fun h => absurd (kTest_of_KLe _ _ _ _ h) (by decide)⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide

theorem c28_lambda : KLe 28 3 c28 8 ∧ ¬ KLe 28 3 c28 7 := by
  refine ⟨⟨2, by omega, by omega, ?_⟩, fun h => absurd (kTest_of_KLe _ _ _ _ h) (by decide)⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide

/-! ### The ternary peak at `n = 27` -/

theorem wsum3 (a : Nat → Int) (g : Nat → Nat → Int) (r : Nat) :
    wsum 3 a g r = a 0 * g 0 r + a 1 * g 1 r + a 2 * g 2 r := by
  simp [wsum, sumTo]

theorem dvd_lin3 (m x0 x1 x2 y0 y1 y2 w0 w1 w2 : Int) (h0 : m ∣ x0 - y0) (h1 : m ∣ x1 - y1)
    (h2 : m ∣ x2 - y2) (hy : m ∣ w0 * y0 + w1 * y1 + w2 * y2) : m ∣ w0 * x0 + w1 * x1 + w2 * x2 := by
  have := Int.dvd_add (Int.dvd_add (Int.dvd_add hy (Int.dvd_trans h0 (Int.dvd_mul_left w0 _)))
    (Int.dvd_trans h1 (Int.dvd_mul_left w1 _))) (Int.dvd_trans h2 (Int.dvd_mul_left w2 _))
  have e : w0 * y0 + w1 * y1 + w2 * y2 + w0 * (x0 - y0) + w1 * (x1 - y1) + w2 * (x2 - y2) =
      w0 * x0 + w1 * x1 + w2 * x2 := by grind
  rwa [e] at this

/-- every `2×3` matrix mod `4` kills a vector with an odd coordinate -/
def ok4 (a b c d e f : Nat) : Bool :=
  anyBelow (fun w0 => anyBelow (fun w1 => anyBelow (fun w2 =>
    (w0 % 2 == 1 || w1 % 2 == 1 || w2 % 2 == 1) &&
      (w0 * a + w1 * b + w2 * c) % 4 == 0 && (w0 * d + w1 * e + w2 * f) % 4 == 0) 4) 4) 4

theorem cert4 : allBelow (fun a => allBelow (fun b => allBelow (fun c => allBelow (fun d =>
    allBelow (fun e => allBelow (fun f => ok4 a b c d e f) 4) 4) 4) 4) 4) 4 = true := by
  decide +kernel

/-- every vector mod `28` that is a unit mod `2` and nonzero mod `7` has `λ_K ≤ 8` -/
def ok28 (c0 c1 c2 : Nat) : Bool :=
  !((c0 % 2 == 1 || c1 % 2 == 1 || c2 % 2 == 1) && (c0 % 7 != 0 || c1 % 7 != 0 || c2 % 7 != 0)) ||
    anyBelow (fun j => decide (1 ≤ j) &&
      ((j * c0) % 28 != 0 || (j * c1) % 28 != 0 || (j * c2) % 28 != 0) &&
      decide (cn 28 (j * c0) ≤ 8) && decide (cn 28 (j * c1) ≤ 8) && decide (cn 28 (j * c2) ≤ 8)) 28

theorem cert28 : allBelow (fun c0 => allBelow (fun c1 => allBelow (fun c2 => ok28 c0 c1 c2) 28) 28) 28
    = true := by
  decide +kernel

theorem mod4_kernel (g : Nat → Nat → Int) : ∃ w0 w1 w2 : Nat,
    (w0 % 2 = 1 ∨ w1 % 2 = 1 ∨ w2 % 2 = 1) ∧
      ∀ r, r < 2 → (4 : Int) ∣ (w0 : Int) * g 0 r + (w1 : Int) * g 1 r + (w2 : Int) * g 2 r := by
  let G : Nat → Nat → Nat := fun i r => (g i r % 4).toNat
  have hG : ∀ i r, G i r < 4 ∧ (4 : Int) ∣ g i r - (G i r : Int) := by
    intro i r
    have h1 := Int.emod_nonneg (g i r) (b := 4) (by omega)
    have h2 := Int.emod_lt_of_pos (g i r) (b := 4) (by omega)
    refine ⟨by simp only [G]; omega, ?_⟩
    simp only [G]; rw [Int.toNat_of_nonneg h1]
    exact ⟨g i r / 4, by have := Int.emod_def (g i r) 4; omega⟩
  have h := allBelow_spec _ _ cert4 (G 0 0) (hG 0 0).1
  have h := allBelow_spec _ _ h (G 1 0) (hG 1 0).1
  have h := allBelow_spec _ _ h (G 2 0) (hG 2 0).1
  have h := allBelow_spec _ _ h (G 0 1) (hG 0 1).1
  have h := allBelow_spec _ _ h (G 1 1) (hG 1 1).1
  have h := allBelow_spec _ _ h (G 2 1) (hG 2 1).1
  obtain ⟨w0, -, h⟩ := anyBelow_spec _ _ h
  obtain ⟨w1, -, h⟩ := anyBelow_spec _ _ h
  obtain ⟨w2, -, h⟩ := anyBelow_spec _ _ h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hodd, hr0⟩, hr1⟩ := h
  refine ⟨w0, w1, w2, by omega, ?_⟩
  intro r hr
  have hrow : ∀ r, r < 2 → (w0 * G 0 r + w1 * G 1 r + w2 * G 2 r) % 4 = 0 := by
    intro r hr; rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact hr0
    · exact hr1
  apply dvd_lin3 4 _ _ _ (G 0 r) (G 1 r) (G 2 r) _ _ _ (hG 0 r).2 (hG 1 r).2 (hG 2 r).2
  have := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero (hrow r hr))
  push_cast at this; exact this

/-- `μ(28, 2, 3) ≤ 8`: a `2`-adic kernel vector with an odd coordinate and a `7`-adic nonzero
kernel vector glue (by `21 w + 8 u`) to a vector of order `28` in the kernel, and every such
vector has a multiple of norm `≤ 8` (`cert28`). -/
theorem allRel_28 : AllRel 28 2 3 8 := by
  intro g
  obtain ⟨w0, w1, w2, hodd, hw⟩ := mod4_kernel g
  obtain ⟨b, ⟨i0, hi0, hb0⟩, hb1, hb2⟩ := allRel_of_pow 7 2 3 6 (by omega) (by decide) g
  let u : Nat → Nat := fun i => (b i % 7).toNat
  have hu : ∀ i, u i < 7 ∧ (7 : Int) ∣ b i - (u i : Int) := by
    intro i
    have h1 := Int.emod_nonneg (b i) (b := 7) (by omega)
    have h2 := Int.emod_lt_of_pos (b i) (b := 7) (by omega)
    refine ⟨by simp only [u]; omega, ?_⟩
    simp only [u]; rw [Int.toNat_of_nonneg h1]
    exact ⟨b i / 7, by have := Int.emod_def (b i) 7; omega⟩
  have hu0 : u 0 % 7 ≠ 0 ∨ u 1 % 7 ≠ 0 ∨ u 2 % 7 ≠ 0 := by
    have hb := hb1 i0 hi0
    have hne : u i0 ≠ 0 := by
      intro h0
      have := (hu i0).2; rw [h0] at this
      exact hb0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (by simpa using this) (by simp; omega))
    have := (hu i0).1
    rcases (show i0 = 0 ∨ i0 = 1 ∨ i0 = 2 by omega) with rfl | rfl | rfl <;> omega
  have hu7 : ∀ r, r < 2 → (7 : Int) ∣ (u 0 : Int) * g 0 r + (u 1 : Int) * g 1 r + (u 2 : Int) * g 2 r := by
    intro r hr
    have hb := hb2 r hr; rw [wsum3] at hb; push_cast at hb
    have e : (u 0 : Int) * g 0 r + (u 1 : Int) * g 1 r + (u 2 : Int) * g 2 r =
        (b 0 * g 0 r + b 1 * g 1 r + b 2 * g 2 r) - (g 0 r * (b 0 - u 0) + g 1 r * (b 1 - u 1) +
          g 2 r * (b 2 - u 2)) := by grind
    rw [e]
    apply Int.dvd_sub hb
    exact Int.dvd_add (Int.dvd_add (Int.dvd_trans (hu 0).2 (Int.dvd_mul_left _ _))
      (Int.dvd_trans (hu 1).2 (Int.dvd_mul_left _ _))) (Int.dvd_trans (hu 2).2 (Int.dvd_mul_left _ _))
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (21 * w0 + 8 * u 0) % 28 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = (21 * w1 + 8 * u 1) % 28 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = (21 * w2 + 8 * u 2) % 28 := ⟨_, rfl⟩
  have hci : ∀ (w x : Nat), (28 : Int) ∣ (((21 * w + 8 * x) % 28 : Nat) : Int) -
      (21 * (w : Int) + 8 * (x : Int)) := by
    intro w x
    exact ⟨-((21 * w + 8 * x) / 28 : Nat), by
      have := Nat.div_add_mod (21 * w + 8 * x) 28; push_cast; omega⟩
  have hcrel : ∀ r, r < 2 →
      (28 : Int) ∣ g 0 r * (c0 : Int) + g 1 r * (c1 : Int) + g 2 r * (c2 : Int) := by
    intro r hr
    subst hc0 hc1 hc2
    apply dvd_lin3 28 _ _ _ _ _ _ _ _ _ (hci w0 (u 0)) (hci w1 (u 1)) (hci w2 (u 2))
    obtain ⟨s, hs⟩ := hw r hr
    obtain ⟨t, ht⟩ := hu7 r hr
    exact ⟨3 * s + 2 * t, by grind⟩
  have hok := allBelow_spec _ _ (allBelow_spec _ _ (allBelow_spec _ _ cert28 c0 (by omega)) c1
    (by omega)) c2 (by omega)
  simp only [ok28, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hok
  rcases hok with hno | hyes
  · exfalso
    have := (hu 0).1
    have := (hu 1).1
    have := (hu 2).1
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hno
    omega
  · obtain ⟨j, -, hj⟩ := anyBelow_spec _ _ hyes
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hj
    obtain ⟨⟨⟨⟨hj1, hnz⟩, n0⟩, n1⟩, n2⟩ := hj
    have hz : ∀ x : Nat, cen 28 ((j * x : Nat) : Int) = 0 → (j * x) % 28 = 0 := by
      intro x h0
      exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp (cen_eq_zero 28 (by omega) _ h0))
    refine ⟨fun i => cen 28 ((j * (if i = 0 then c0 else if i = 1 then c1 else c2) : Nat) : Int),
      ?_, ?_, ?_⟩
    · rcases hnz with (h | h) | h
      · exact ⟨0, by omega, fun h0 => h (hz c0 (by simpa using h0))⟩
      · exact ⟨1, by omega, fun h0 => h (hz c1 (by simpa using h0))⟩
      · exact ⟨2, by omega, fun h0 => h (hz c2 (by simpa using h0))⟩
    · intro i hi
      show (cen 28 _).natAbs ≤ 8
      rw [cen_natAbs 28 (by omega)]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simpa
    · intro r hr
      rw [wsum3]
      show (28 : Int) ∣ cen 28 ↑(j * c0) * g 0 r + cen 28 ↑(j * c1) * g 1 r + cen 28 ↑(j * c2) * g 2 r
      rw [Int.mul_comm (cen 28 ↑(j * c0)), Int.mul_comm (cen 28 ↑(j * c1)),
        Int.mul_comm (cen 28 ↑(j * c2))]
      apply dvd_lin3 28 _ _ _ ((j * c0 : Nat) : Int) ((j * c1 : Nat) : Int) ((j * c2 : Nat) : Int)
        _ _ _ (cen_dvd 28 _) (cen_dvd 28 _) (cen_dvd 28 _)
      obtain ⟨s, hs⟩ := hcrel r hr
      exact ⟨(j : Int) * s, by push_cast; grind⟩

theorem not_allRel_of_KLe (n R B : Nat) (c : Nat → Nat) (hc : c 0 = 1) (hB : B < n)
    (h : ¬ KLe n (R + 1) c B) : ¬ AllRel n R (R + 1) B :=
  fun hA => h ((bridge n R B c hc hB).mp (hA (gOf c)))

/-- **Ternary rank-two peak.** `μ(26,2,3) = 8`, `μ(27,2,3) = 9`, `μ(28,2,3) = 8`. -/
theorem ternary_mu : MuEq 26 2 3 8 ∧ MuEq 27 2 3 9 ∧ MuEq 28 2 3 8 := by
  refine ⟨⟨allRel_of_pow 26 2 3 8 (by omega) (by decide),
      not_allRel_of_KLe 26 2 7 c26 rfl (by omega) c26_lambda.2⟩,
    madic_mu 3 2 (by omega),
    ⟨allRel_28, not_allRel_of_KLe 28 2 7 c28 rfl (by omega) c28_lambda.2⟩⟩

/-- **Ternary isolated peak.** `(D_9(C_26^2), D_9(C_27^2), D_9(C_28^2)) = (3, 4, 3)`. -/
theorem ternary_isolated_peak : DEq 26 2 9 3 ∧ DEq 27 2 9 4 ∧ DEq 28 2 9 3 :=
  ⟨⟨allRel_of_pow 26 2 3 8 (by omega) (by decide), not_allRel_basis 26 2 8 (by omega)⟩,
    madic_peak 3 2 (by omega) (by omega),
    ⟨allRel_28, not_allRel_basis 28 2 8 (by omega)⟩⟩

end MinkowskiPeaks
