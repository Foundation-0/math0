import WittCarryDualSieve.Pairing

/-!
# The quadratic form `Q_Λ` over `𝔽₂`

With `0/1` lifts, the carry of a cancelling `0/1` combination `x` of points is, entry
by entry, the second elementary symmetric function of the summands.  Pairing with `Λ`
gives the quadratic form

  `Q_Λ(x) = ∑_{a<b} x_a x_b ⟨Λ, (X_a ⊙ X_b) ⊗ (Y_a ⊙ Y_b) ⊗ (Z_a ⊙ Z_b)⟩`.

We prove `⟨Λ, κ(x)⟩ ≡ Q_Λ(x) (mod 2)` on cancelling `x`, and that `Q_Λ` is additive
on `K(Λ)` (its polarization vanishes there), so `Q_Λ ≡ 0` on `K(Λ)` as soon as it
vanishes on a spanning set.
-/

namespace WittCarryDualSieve

/-- `2 e₂ = S² - S` for `0/1` summands, where `e₂ = ∑_{a<b} y_a y_b = ∑_b y_b (∑_{a<b} y_a)`. -/
theorem e2_identity (y : Nat → Int) (M : Nat) (hy : ∀ a, a < M → y a * y a = y a) :
    2 * ssum (fun b => y b * ssum y b) M = ssum y M * ssum y M - ssum y M := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp only [ssum_succ]
    rw [Int.mul_add, ih (fun a ha => hy a (by omega))]
    have := hy M (by omega)
    grind

/-- If `∑ y_a = 2 K` with `0/1` summands, then `K ≡ e₂ (mod 2)`. -/
theorem half_e2 (y : Nat → Int) (M : Nat) (hy : ∀ a, a < M → y a * y a = y a) (K : Int)
    (hS : ssum y M = 2 * K) : 2 ∣ K - ssum (fun b => y b * ssum y b) M := by
  have h := e2_identity y M hy
  rw [hS] at h
  have h2 : ssum (fun b => y b * ssum y b) M = 2 * K * K - K := by
    apply Int.eq_of_mul_eq_mul_left (show (2 : Int) ≠ 0 by decide)
    grind
  exact ⟨K - K * K, by rw [h2]; grind⟩

/-- The quadratic form `Q_Λ` of the dual sieve on `0/1` combinations of points `a < M`. -/
def Qform (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (X Y Z : Nat → Nat → Int)
    (x : Nat → Int) (M : Nat) : Int :=
  ssum (fun b => ssum (fun a => x a * x b *
      pair n1 n2 n3 L (fun i j k => (X a i * X b i) * (Y a j * Y b j) * (Z a k * Z b k))) b) M

/-- `0/1`-valued point lifts. -/
def ZeroOne (M n1 n2 n3 : Nat) (X Y Z : Nat → Nat → Int) : Prop :=
  (∀ a, a < M → ∀ i, i < n1 → X a i * X a i = X a i) ∧
  (∀ a, a < M → ∀ j, j < n2 → Y a j * Y a j = Y a j) ∧
  (∀ a, a < M → ∀ k, k < n3 → Z a k * Z a k = Z a k)

/-- **Dual quadratic-form soundness.**  For `0/1` point lifts, a `0/1` cancelling
combination `x` with carry `κ` (`∑ x_a t̃_a = 2 κ`) has `⟨Λ, κ⟩ ≡ Q_Λ(x) (mod 2)`. -/
theorem quadratic_soundness (M n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int)
    (X Y Z : Nat → Nat → Int) (x : Nat → Int) (K : Nat → Nat → Nat → Int)
    (h01 : ZeroOne M n1 n2 n3 X Y Z) (hx : ∀ a, a < M → x a * x a = x a)
    (hK : AllEntries n1 n2 n3 fun i j k => wtri x X Y Z M i j k = 2 * K i j k) :
    2 ∣ pair n1 n2 n3 L K - Qform n1 n2 n3 L X Y Z x M := by
  let y : Nat → Nat → Nat → Nat → Int := fun a i j k => x a * (X a i * Y a j * Z a k)
  let E : Nat → Nat → Nat → Int := fun i j k =>
    ssum (fun b => y b i j k * ssum (fun a => y a i j k) b) M
  have hE : AllEntries n1 n2 n3 fun i j k => 2 ∣ K i j k - E i j k := by
    intro i hi j hj k hk
    apply half_e2 (fun a => y a i j k) M _ (K i j k) (hK i hi j hj k hk)
    intro a ha
    have e1 := hx a ha
    have e2 := h01.1 a ha i hi
    have e3 := h01.2.1 a ha j hj
    have e4 := h01.2.2 a ha k hk
    show x a * (X a i * Y a j * Z a k) * (x a * (X a i * Y a j * Z a k))
      = x a * (X a i * Y a j * Z a k)
    have : x a * (X a i * Y a j * Z a k) * (x a * (X a i * Y a j * Z a k))
        = (x a * x a) * ((X a i * X a i) * (Y a j * Y a j) * (Z a k * Z a k)) := by grind
    rw [this, e1, e2, e3, e4]
  have hQ : pair n1 n2 n3 L E = Qform n1 n2 n3 L X Y Z x M := by
    show pair n1 n2 n3 L (fun i j k => ssum (fun b => y b i j k * ssum (fun a => y a i j k) b) M)
      = _
    rw [pair_ssum]
    unfold Qform
    apply ssum_congr; intro b _
    have e : (fun i j k => y b i j k * ssum (fun a => y a i j k) b)
        = (fun i j k => ssum (fun a => y b i j k * y a i j k) b) := by
      funext i j k; rw [ssum_mul_left]
    rw [e, pair_ssum]
    apply ssum_congr; intro a _
    rw [← pair_smul]
    apply pair_congr; intro i _ j _ k _
    show x b * (X b i * Y b j * Z b k) * (x a * (X a i * Y a j * Z a k)) = _
    grind
  rw [← hQ]
  exact pair_dvd_sub n1 n2 n3 L K E 2 hE

theorem wtri_lin (m m' m'' : Nat → Int) (X Y Z : Nat → Nat → Int) (M i j k : Nat) (e : Int) :
    wtri (fun a => m a + m' a - e * m'' a) X Y Z M i j k
      = wtri m X Y Z M i j k + wtri m' X Y Z M i j k - e * wtri m'' X Y Z M i j k := by
  unfold wtri
  rw [← ssum_add, ← ssum_mul_left, ← ssum_sub]
  apply ssum_congr; intro a _; grind

theorem phi_lin (m m' m'' c : Nat → Int) (M : Nat) (e : Int) :
    phi (fun a => m a + m' a - e * m'' a) c M = phi m c M + phi m' c M - e * phi m'' c M := by
  unfold phi
  rw [← ssum_add, ← ssum_mul_left, ← ssum_sub]
  apply ssum_congr; intro a _; grind

/-- **Polarization vanishes on `K(Λ)`.**  For singular-type points (`Λ(t̃_a) = 2 c_a`)
and cancelling `0/1` combinations `x`, `y`, the `𝔽₂`-sum `x ⊕ y = x + y - 2xy` satisfies
`Q_Λ(x ⊕ y) ≡ Q_Λ(x) + Q_Λ(y) (mod 2)`.  So `Q_Λ` restricted to `K(Λ)` is linear and the
pairwise checks `Q_Λ(b_r ⊕ b_s)` are implied by the checks `Q_Λ(b_r)`. -/
theorem quadratic_additive (M n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int)
    (X Y Z : Nat → Nat → Int) (c x y : Nat → Int) (Kx Ky : Nat → Nat → Nat → Int)
    (h01 : ZeroOne M n1 n2 n3 X Y Z)
    (hx : ∀ a, a < M → x a * x a = x a) (hy : ∀ a, a < M → y a * y a = y a)
    (hc : ∀ a, a < M → eval n1 n2 n3 L (X a) (Y a) (Z a) = 2 * c a)
    (hKx : AllEntries n1 n2 n3 fun i j k => wtri x X Y Z M i j k = 2 * Kx i j k)
    (hKy : AllEntries n1 n2 n3 fun i j k => wtri y X Y Z M i j k = 2 * Ky i j k) :
    2 ∣ Qform n1 n2 n3 L X Y Z (fun a => x a + y a - 2 * (x a * y a)) M
      - Qform n1 n2 n3 L X Y Z x M - Qform n1 n2 n3 L X Y Z y M := by
  let z : Nat → Int := fun a => x a + y a - 2 * (x a * y a)
  let Kz : Nat → Nat → Nat → Int := fun i j k =>
    Kx i j k + Ky i j k - wtri (fun a => x a * y a) X Y Z M i j k
  have hKz : AllEntries n1 n2 n3 fun i j k => wtri z X Y Z M i j k = 2 * Kz i j k := by
    intro i hi j hj k hk
    show wtri (fun a => x a + y a - 2 * (x a * y a)) X Y Z M i j k = _
    rw [wtri_lin x y (fun a => x a * y a), hKx i hi j hj k hk, hKy i hi j hj k hk]
    grind
  have hz : ∀ a, a < M → z a * z a = z a := by
    intro a ha
    have e1 := hx a ha
    have e2 := hy a ha
    show (x a + y a - 2 * (x a * y a)) * (x a + y a - 2 * (x a * y a)) = _
    have : (x a + y a - 2 * (x a * y a)) * (x a + y a - 2 * (x a * y a))
        = x a * x a + y a * y a + 2 * (x a * y a) - 4 * ((x a * x a) * y a)
          - 4 * (x a * (y a * y a)) + 4 * ((x a * x a) * (y a * y a)) := by grind
    rw [this, e1, e2]; grind
  have qz := quadratic_soundness M n1 n2 n3 L X Y Z z Kz h01 hz hKz
  have qx := quadratic_soundness M n1 n2 n3 L X Y Z x Kx h01 hx hKx
  have qy := quadratic_soundness M n1 n2 n3 L X Y Z y Ky h01 hy hKy
  have lz := carry_pairing_linear 2 (by decide) M n1 n2 n3 L X Y Z c z Kz hc hKz
  have lx := carry_pairing_linear 2 (by decide) M n1 n2 n3 L X Y Z c x Kx hc hKx
  have ly := carry_pairing_linear 2 (by decide) M n1 n2 n3 L X Y Z c y Ky hc hKy
  have pl : phi z c M = phi x c M + phi y c M - 2 * phi (fun a => x a * y a) c M :=
    phi_lin x y (fun a => x a * y a) c M 2
  obtain ⟨q1, h1⟩ := qz
  obtain ⟨q2, h2⟩ := qx
  obtain ⟨q3, h3⟩ := qy
  refine ⟨-q1 + q2 + q3 - phi (fun a => x a * y a) c M, ?_⟩
  show Qform n1 n2 n3 L X Y Z z M - _ - _ = _
  grind

/-- **Quadratic basis criterion.**  If `0/1` cancelling vectors `B_0, ..., B_{R-1}`
span `K(Λ)` mod 2 and `z ≡ ∑ λ_r B_r (mod 2)` is a cancelling `0/1` combination, then
`Q_Λ(z) ≡ ∑ λ_r Q_Λ(B_r) (mod 2)`.  So `Q_Λ ≡ 0` on `K(Λ)` exactly when
`Q_Λ(B_r) ≡ 0` for every basis vector: `m` checks, not `m²`. -/
theorem quadratic_basis_criterion (M n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int)
    (X Y Z : Nat → Nat → Int) (c z : Nat → Int) (Kz : Nat → Nat → Nat → Int)
    (B : Nat → Nat → Int) (KB : Nat → Nat → Nat → Nat → Int) (lam : Nat → Int) (R : Nat)
    (h01 : ZeroOne M n1 n2 n3 X Y Z)
    (hc : ∀ a, a < M → eval n1 n2 n3 L (X a) (Y a) (Z a) = 2 * c a)
    (hz : ∀ a, a < M → z a * z a = z a)
    (hKz : AllEntries n1 n2 n3 fun i j k => wtri z X Y Z M i j k = 2 * Kz i j k)
    (hB : ∀ r, r < R → ∀ a, a < M → B r a * B r a = B r a)
    (hKB : ∀ r, r < R → AllEntries n1 n2 n3 fun i j k => wtri (B r) X Y Z M i j k = 2 * KB r i j k)
    (hspan : ∀ a, a < M → 2 ∣ z a - ssum (fun r => lam r * B r a) R) :
    2 ∣ Qform n1 n2 n3 L X Y Z z M - ssum (fun r => lam r * Qform n1 n2 n3 L X Y Z (B r) M) R := by
  have qz := quadratic_soundness M n1 n2 n3 L X Y Z z Kz h01 hz hKz
  have lz := carry_pairing_linear 2 (by decide) M n1 n2 n3 L X Y Z c z Kz hc hKz
  have h1 := phi_congr 2 z (fun a => ssum (fun r => lam r * B r a) R) c M hspan
  rw [phi_combination] at h1
  have h2 : 2 ∣ ssum (fun r => lam r * phi (B r) c M) R
      - ssum (fun r => lam r * Qform n1 n2 n3 L X Y Z (B r) M) R := by
    apply ssum_dvd_sub; intro r hr
    have qr := quadratic_soundness M n1 n2 n3 L X Y Z (B r) (KB r) h01 (hB r hr) (hKB r hr)
    have lr := carry_pairing_linear 2 (by decide) M n1 n2 n3 L X Y Z c (B r) (KB r) hc (hKB r hr)
    rw [lr] at qr
    obtain ⟨q, hq⟩ := qr
    have e : lam r * phi (B r) c M - lam r * Qform n1 n2 n3 L X Y Z (B r) M
        = lam r * (phi (B r) c M - Qform n1 n2 n3 L X Y Z (B r) M) := by grind
    exact ⟨lam r * q, by rw [e, hq]; grind⟩
  rw [lz] at qz
  obtain ⟨a1, e1⟩ := qz
  obtain ⟨a2, e2⟩ := h1
  obtain ⟨a3, e3⟩ := h2
  exact ⟨-a1 + a2 + a3, by grind⟩

end WittCarryDualSieve
