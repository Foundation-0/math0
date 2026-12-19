/-!
# Erdős Problem #195: 2-Adic Symmetric-Flush Parity Interleaving & Structural Obstructions

Pure-`Init` Lean 4.36.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only).

## Main Theorems Certified
1. `exists_five_ap_free_int` (Theorem 0): Elementary 5-AP-free bijection `h : ℕ ≃ ℤ`.
2. `exists_strong_erdos_195_bijection` (Theorem 1 — NEW): Bijection `f : ℕ ≃ ℤ` avoiding
   - ALL monotone `(even, odd, even)` 3-APs,
   - ALL monotone 4-APs with odd common difference (`2 ∤ d`) — lifting LeSaulnier–Vijay [LV11] Thm 3 to `ℤ`,
   - ALL monotone 5-APs of any nonzero difference — strictly strengthening Adenwalla [Ad22] Thm 1.
3. `exists_strong_doubly_infinite_bijection` (Theorem 2 — NEW): Doubly-infinite bijection `g : ℤ ≃ ℤ` avoiding
   - ALL monotone 3-APs with odd common difference (`2 ∤ d`),
   - ALL monotone 4-APs with `4 ∤ d`,
   - ALL monotone 5-APs of any nonzero difference — strictly strengthening Adenwalla [Ad22] Thm 2.
4. `every_perm_int_has_monotone_3ap` (Theorem 3c): Every bijection `f : ℕ ≃ ℤ` contains a monotone 3-AP
   (yielding `3 ≤ k(ℤ) ≤ 4` together with Theorem 1, for ℕ-indexed enumerations of `ℤ`; the lower
   bound for ℤ-indexed bijections `ℤ ≃ ℤ` is not formalised here).
5. `finite_reflection_rigidity` (Theorem 3a): Any finite nonempty `A₀ ⊂ ℤ` closed under reflection
   `x ↦ 2b - x` for `b₁, b₂` forces `b₁ = b₂`.
6. `cross_zero_deadlock` (Theorem 3b): Sign-reversed 2-adic preference across zero forces a monotone 4-AP
   on `{(10, 6, 2, -2), (-10, -6, -2, 2)}` (conditional: the required index order is a hypothesis).
7. `adenwalla_z_lift_counterexample`: Exact odd-difference monotone 4-AP `(-8900, 901, 10702, 20503)`
   (`d = 9801`) in the symmetric `ℤ`-lift of Adenwalla [Ad22] Thm 4 (`n = 2, a = 10`).
-/

namespace Erdos195

/-! ## Section 1: Core Definitions -/

structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

theorem Bijection.injective {α β : Type} (e : Bijection α β) {a₁ a₂ : α}
    (h : e.toFun a₁ = e.toFun a₂) : a₁ = a₂ := by
  have h1 := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at h1
  exact h1

theorem Bijection.surjective {α β : Type} (e : Bijection α β) (b : β) :
    ∃ a, e.toFun a = b :=
  ⟨e.invFun b, e.right_inv b⟩

/-- `f : ℕ → ℤ` contains a nontrivial monotone `k`-term arithmetic progression. -/
def HasMonotoneAP (f : Nat → Int) (k : Nat) : Prop :=
  ∃ (a d : Int) (idx : Fin k → Nat),
    d ≠ 0 ∧
    (∀ i j : Fin k, i < j → idx i < idx j) ∧
    (∀ i : Fin k, f (idx i) = a + (i.val : Int) * d)

/-- `f : ℕ → ℤ` contains a nontrivial monotone `k`-AP whose common difference is not divisible by `m`. -/
def HasMonotoneAPMod (f : Nat → Int) (k : Nat) (m : Int) : Prop :=
  ∃ (a d : Int) (idx : Fin k → Nat),
    d ≠ 0 ∧ d % m ≠ 0 ∧
    (∀ i j : Fin k, i < j → idx i < idx j) ∧
    (∀ i : Fin k, f (idx i) = a + (i.val : Int) * d)

/-- `f : ℕ → ℤ` contains a monotone 3-AP of parity `(even, odd, even)`. -/
def HasMonotoneEOE3AP (f : Nat → Int) : Prop :=
  ∃ (i₀ i₁ i₂ : Nat) (d : Int),
    i₀ < i₁ ∧ i₁ < i₂ ∧ d ≠ 0 ∧
    f i₀ % 2 = 0 ∧ f i₁ % 2 = 1 ∧ f i₂ % 2 = 0 ∧
    f i₁ = f i₀ + d ∧ f i₂ = f i₀ + 2 * d

/-- `g : ℤ → ℤ` contains a nontrivial monotone `k`-term arithmetic progression. -/
def HasMonotoneAPInt (g : Int → Int) (k : Nat) : Prop :=
  ∃ (a d : Int) (idx : Fin k → Int),
    d ≠ 0 ∧
    (∀ i j : Fin k, i < j → idx i < idx j) ∧
    (∀ i : Fin k, g (idx i) = a + (i.val : Int) * d)

/-- `g : ℤ → ℤ` contains a nontrivial monotone `k`-AP with `m ∤ d`. -/
def HasMonotoneAPIntMod (g : Int → Int) (k : Nat) (m : Int) : Prop :=
  ∃ (a d : Int) (idx : Fin k → Int),
    d ≠ 0 ∧ d % m ≠ 0 ∧
    (∀ i j : Fin k, i < j → idx i < idx j) ∧
    (∀ i : Fin k, g (idx i) = a + (i.val : Int) * d)

/-! ## Section 2: Elementary Arithmetic & 2-Adic Valuation Engine -/

theorem pow_pos_nat (b k : Nat) (hb : b > 0) : b ^ k > 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hb

theorem pow_two_pos (k : Nat) : 2 ^ k > 0 := pow_pos_nat 2 k (by omega)
theorem pow_ten_pos (k : Nat) : 10 ^ k > 0 := pow_pos_nat 10 k (by omega)

theorem pow_two_split {k j : Nat} (hjk : j ≤ k) : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
  have hk : k = j + (k - j) := by omega
  calc 2 ^ k = 2 ^ (j + (k - j)) := by rw [← hk]
    _ = 2 ^ j * 2 ^ (k - j) := Nat.pow_add 2 j (k - j)

theorem int_ediv_add_mul (x m : Int) (b : Nat) (hb : b > 0) :
    (x + (b : Int) * m) / (b : Int) = x / (b : Int) + m :=
  Int.add_mul_ediv_left x m (by omega)

/-- Exact 2-adic bit of `x ∈ ℤ` at position `k` using Euclidean (floor) division `/`. -/
def bit2 (x : Int) (k : Nat) : Bool :=
  (x / ((2 ^ k : Nat) : Int)) % 2 == 1

/-- Exact 2-adic valuation of `n : ℕ` (returns `0` for `n = 0`). -/
def v2Nat (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + v2Nat (n / 2)
  else 0
termination_by n
decreasing_by omega

theorem v2Nat_eq_unfold (n : Nat) :
    v2Nat n = if n = 0 then 0 else if n % 2 = 0 then 1 + v2Nat (n / 2) else 0 := by
  rw [v2Nat.eq_def]
  simp only [dite_eq_ite]

theorem pow_two_dvd_of_v2Nat : ∀ n : Nat, n ≠ 0 → ∃ q : Nat, n = 2 ^ (v2Nat n) * q ∧ q % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hv : v2Nat n = if n % 2 = 0 then 1 + v2Nat (n / 2) else 0 := by
      rw [v2Nat_eq_unfold]; simp [hn]
    rw [hv]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hlt : n / 2 < n := by omega
      have hne : n / 2 ≠ 0 := by omega
      obtain ⟨q, hq_eq, hq_odd⟩ := ih (n / 2) hlt hne
      let k := v2Nat (n / 2)
      have hq_eq' : n / 2 = 2 ^ k * q := hq_eq
      refine ⟨q, ?_, hq_odd⟩
      change n = 2 ^ (1 + k) * q
      rw [Nat.pow_add, Nat.pow_one]
      have hhalf : n = 2 * (n / 2) := by omega
      calc n = 2 * (n / 2) := hhalf
        _ = 2 * (2 ^ k * q) := by rw [hq_eq']
        _ = (2 * 2 ^ k) * q := (Nat.mul_assoc _ _ _).symm
    · simp only [hev, ↓reduceIte]
      exact ⟨n, by simp, by omega⟩

theorem v2Nat_unique : ∀ (k n q : Nat), n = 2 ^ k * q → q % 2 = 1 → v2Nat n = k := by
  intro k
  induction k with
  | zero =>
    intro n q hnq hodd
    simp only [Nat.pow_zero, Nat.one_mul] at hnq
    subst hnq
    rw [v2Nat_eq_unfold]
    have hne : n ≠ 0 := by omega
    have hne2 : n % 2 ≠ 0 := by omega
    simp [hne, hne2]
  | succ k ih =>
    intro n q hnq hodd
    rw [Nat.pow_succ] at hnq
    have hqpos : q > 0 := by omega
    have hppos : 2 ^ k > 0 := pow_two_pos k
    have hmpos : 2 ^ k * q > 0 := Nat.mul_pos hppos hqpos
    have hmul2 : n = (2 ^ k * q) * 2 := by rw [hnq, Nat.mul_right_comm]
    have hne : n ≠ 0 := by omega
    have hev : n % 2 = 0 := by omega
    have hdiv : n / 2 = 2 ^ k * q := by omega
    rw [v2Nat_eq_unfold]
    simp only [hne, ↓reduceIte, hev]
    rw [ih (n / 2) q hdiv hodd]
    omega

theorem int_v2_decomp (d : Int) (hd : d ≠ 0) :
    ∃ m : Int, d = ((2 ^ (v2Nat d.natAbs) : Nat) : Int) * m ∧ m % 2 = 1 := by
  have hna : d.natAbs ≠ 0 := by omega
  obtain ⟨q, hq_eq, hq_odd⟩ := pow_two_dvd_of_v2Nat d.natAbs hna
  let k := v2Nat d.natAbs
  have hq_eq' : d.natAbs = 2 ^ k * q := hq_eq
  by_cases hnonneg : 0 ≤ d
  · refine ⟨(q : Int), ?_, by omega⟩
    have hd_eq : d = (d.natAbs : Int) := by omega
    calc d = (d.natAbs : Int) := hd_eq
      _ = ((2 ^ k * q : Nat) : Int) := by rw [hq_eq']
      _ = ((2 ^ k : Nat) : Int) * (q : Int) := Int.natCast_mul _ _
  · refine ⟨-(q : Int), ?_, by omega⟩
    have hd_eq : d = -(d.natAbs : Int) := by omega
    calc d = -(d.natAbs : Int) := hd_eq
      _ = -((2 ^ k * q : Nat) : Int) := by rw [hq_eq']
      _ = -(((2 ^ k : Nat) : Int) * (q : Int)) := by rw [Int.natCast_mul]
      _ = ((2 ^ k : Nat) : Int) * -(q : Int) := (Int.mul_neg _ _).symm

theorem int_v2_eq_of_decomp (d m : Int) (k : Nat)
    (heq : d = ((2 ^ k : Nat) : Int) * m) (hodd : m % 2 = 1) :
    v2Nat d.natAbs = k := by
  have hna : d.natAbs = 2 ^ k * m.natAbs := by
    rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
  have hmod : m.natAbs % 2 = 1 := by omega
  exact v2Nat_unique k d.natAbs m.natAbs hna hmod

theorem bit2_add_pow_odd (x m : Int) (k : Nat) (hodd : m % 2 = 1) :
    bit2 (x + ((2 ^ k : Nat) : Int) * m) k = !(bit2 x k) := by
  unfold bit2
  rw [int_ediv_add_mul x m (2 ^ k) (pow_two_pos k)]
  cases hq : ((x / ((2 ^ k : Nat) : Int)) % 2 == 1) <;> simp_all <;> omega

theorem bit2_add_pow_even (x m : Int) (k : Nat) (hev : m % 2 = 0) :
    bit2 (x + ((2 ^ k : Nat) : Int) * m) k = bit2 x k := by
  unfold bit2
  rw [int_ediv_add_mul x m (2 ^ k) (pow_two_pos k)]
  cases hq : ((x / ((2 ^ k : Nat) : Int)) % 2 == 1) <;> simp_all <;> omega

theorem bit2_add_higher_pow (x m : Int) (k j : Nat) (hjk : j < k) :
    bit2 (x + ((2 ^ k : Nat) : Int) * m) j = bit2 x j := by
  have hpow : (2 ^ k : Nat) = 2 ^ j * 2 ^ (k - j) := pow_two_split (by omega)
  have hmul : ((2 ^ k : Nat) : Int) * m = ((2 ^ j : Nat) : Int) * (((2 ^ (k - j) : Nat) : Int) * m) := by
    rw [hpow, Int.natCast_mul, Int.mul_assoc]
  rw [hmul]
  have htwo_dvd : (2 ^ (k - j) : Nat) % 2 = 0 := by
    have h1 : k - j = (k - j - 1) + 1 := by omega
    calc (2 ^ (k - j) : Nat) % 2 = (2 ^ ((k - j - 1) + 1) : Nat) % 2 := by rw [← h1]
      _ = (2 ^ (k - j - 1) * 2) % 2 := by rw [Nat.pow_succ]
      _ = 0 := by omega
  have hev : (((2 ^ (k - j) : Nat) : Int) * m) % 2 = 0 := by
    have h2 : (2 ^ (k - j) : Nat) = 2 * ((2 ^ (k - j) : Nat) / 2) := by omega
    have h3 : (((2 ^ (k - j) : Nat) : Int) * m) = 2 * ((((2 ^ (k - j) : Nat) / 2 : Nat) : Int) * m) := by
      calc (((2 ^ (k - j) : Nat) : Int) * m)
          = (((2 * ((2 ^ (k - j) : Nat) / 2) : Nat) : Int) * m) := by rw [← h2]
        _ = (2 : Int) * (((2 ^ (k - j) : Nat) / 2 : Nat) : Int) * m := by rw [Int.natCast_mul]; rfl
        _ = 2 * ((((2 ^ (k - j) : Nat) / 2 : Nat) : Int) * m) := Int.mul_assoc _ _ _
    rw [h3]
    omega
  exact bit2_add_pow_even x (((2 ^ (k - j) : Nat) : Int) * m) j hev

/-- Decidable 2-adic strict total order `lt0Bool` and its exact reversal `lt1Bool`. -/
def lt0Bool (x y : Int) : Bool :=
  if x == y then false
  else !(bit2 x (v2Nat (y - x).natAbs))

def lt1Bool (x y : Int) : Bool :=
  lt0Bool y x

def lt0 (x y : Int) : Prop := lt0Bool x y = true
def lt1 (x y : Int) : Prop := lt1Bool x y = true

theorem bit2_flip_at_v2 {x y : Int} (hne : x ≠ y) :
    bit2 y (v2Nat (y - x).natAbs) = !(bit2 x (v2Nat (y - x).natAbs)) := by
  have hd : y - x ≠ 0 := by omega
  obtain ⟨m, hm_eq, hm_odd⟩ := int_v2_decomp (y - x) hd
  let k := v2Nat (y - x).natAbs
  have hy : y = x + ((2 ^ k : Nat) : Int) * m := by
    change y - x = ((2 ^ k : Nat) : Int) * m at hm_eq
    omega
  calc bit2 y k = bit2 (x + ((2 ^ k : Nat) : Int) * m) k := by rw [hy]
    _ = !(bit2 x k) := bit2_add_pow_odd x m k hm_odd

theorem lt0Bool_irrefl (x : Int) : lt0Bool x x = false := by
  simp [lt0Bool]

theorem lt1Bool_irrefl (x : Int) : lt1Bool x x = false := by
  simp [lt1Bool, lt0Bool]

theorem lt0Bool_antisymm {x y : Int} (hne : x ≠ y) : lt0Bool y x = !(lt0Bool x y) := by
  have hne' : y ≠ x := fun h => hne h.symm
  have hxy : (x == y) = false := by simp [hne]
  have hyx : (y == x) = false := by simp [hne']
  have habs : (x - y).natAbs = (y - x).natAbs := by omega
  simp only [lt0Bool, hxy, hyx, Bool.false_eq_true, ↓reduceIte, habs]
  rw [bit2_flip_at_v2 hne]

theorem lt0_irrefl (x : Int) : ¬ lt0 x x := by
  simp [lt0, lt0Bool_irrefl]

theorem lt0_asymm {x y : Int} (h : lt0 x y) : ¬ lt0 y x := by
  have hne : x ≠ y := by
    intro heq; subst heq; exact lt0_irrefl x h
  intro hyx
  unfold lt0 at h hyx
  rw [lt0Bool_antisymm hne, h] at hyx
  contradiction

theorem lt0_total {x y : Int} (hne : x ≠ y) : lt0 x y ∨ lt0 y x := by
  unfold lt0
  cases h : lt0Bool x y
  · right; rw [lt0Bool_antisymm hne, h]; rfl
  · left; rfl

theorem lt1_total {x y : Int} (hne : x ≠ y) : lt1 x y ∨ lt1 y x := by
  unfold lt1 lt1Bool
  rcases lt0_total hne with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem lt0_bit2_false {x y : Int} (h : lt0 x y) : bit2 x (v2Nat (y - x).natAbs) = false := by
  have hne : x ≠ y := fun heq => by subst heq; exact lt0_irrefl x h
  unfold lt0 lt0Bool at h
  have hxyf : (x == y) = false := by simp [hne]
  rw [hxyf] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h
  exact h

theorem lt0_trans {x y z : Int} (hxy : lt0 x y) (hyz : lt0 y z) : lt0 x z := by
  have hne_xy : x ≠ y := fun h => by subst h; exact lt0_irrefl x hxy
  have hne_yz : y ≠ z := fun h => by subst h; exact lt0_irrefl y hyz
  let k₁ := v2Nat (y - x).natAbs
  let k₂ := v2Nat (z - y).natAbs
  have hbx : bit2 x k₁ = false := lt0_bit2_false hxy
  have hby : bit2 y k₂ = false := lt0_bit2_false hyz
  obtain ⟨m₁, hm₁_eq, hm₁_odd⟩ := int_v2_decomp (y - x) (by omega)
  obtain ⟨m₂, hm₂_eq, hm₂_odd⟩ := int_v2_decomp (z - y) (by omega)
  have hne_k : k₁ ≠ k₂ := by
    intro hk
    have hby1 : bit2 y k₁ = true := by
      have hf := bit2_flip_at_v2 hne_xy
      change bit2 y k₁ = !(bit2 x k₁) at hf
      rw [hf, hbx]; rfl
    rw [hk] at hby1
    rw [hby] at hby1
    contradiction
  by_cases hlt : k₁ < k₂
  · have hpow : (2 ^ k₂ : Nat) = 2 ^ k₁ * 2 ^ (k₂ - k₁) := pow_two_split (by omega)
    let m₃ : Int := m₁ + ((2 ^ (k₂ - k₁) : Nat) : Int) * m₂
    have hdecomp : z - x = ((2 ^ k₁ : Nat) : Int) * m₃ := by
      have hzx : z - x = (y - x) + (z - y) := by omega
      change y - x = ((2 ^ k₁ : Nat) : Int) * m₁ at hm₁_eq
      change z - y = ((2 ^ k₂ : Nat) : Int) * m₂ at hm₂_eq
      calc z - x = (y - x) + (z - y) := hzx
        _ = ((2 ^ k₁ : Nat) : Int) * m₁ + ((2 ^ k₂ : Nat) : Int) * m₂ := by rw [hm₁_eq, hm₂_eq]
        _ = ((2 ^ k₁ : Nat) : Int) * m₁ + ((2 ^ k₁ : Nat) : Int) * (((2 ^ (k₂ - k₁) : Nat) : Int) * m₂) := by
            rw [hpow, Int.natCast_mul, Int.mul_assoc]
        _ = ((2 ^ k₁ : Nat) : Int) * m₃ := (Int.mul_add _ _ _).symm
    have hpow_even : (2 ^ (k₂ - k₁) : Nat) % 2 = 0 := by
      have h1 : k₂ - k₁ = (k₂ - k₁ - 1) + 1 := by omega
      calc (2 ^ (k₂ - k₁) : Nat) % 2 = (2 ^ ((k₂ - k₁ - 1) + 1) : Nat) % 2 := by rw [← h1]
        _ = (2 ^ (k₂ - k₁ - 1) * 2) % 2 := by rw [Nat.pow_succ]
        _ = 0 := by omega
    have hm₃_odd : m₃ % 2 = 1 := by
      have h2 : (2 ^ (k₂ - k₁) : Nat) = 2 * ((2 ^ (k₂ - k₁) : Nat) / 2) := by omega
      have h3 : m₃ = m₁ + 2 * ((((2 ^ (k₂ - k₁) : Nat) / 2 : Nat) : Int) * m₂) := by
        calc m₃ = m₁ + ((2 ^ (k₂ - k₁) : Nat) : Int) * m₂ := rfl
          _ = m₁ + ((2 * ((2 ^ (k₂ - k₁) : Nat) / 2) : Nat) : Int) * m₂ := by rw [← h2]
          _ = m₁ + (2 : Int) * (((2 ^ (k₂ - k₁) : Nat) / 2 : Nat) : Int) * m₂ := by rw [Int.natCast_mul]; rfl
          _ = m₁ + 2 * ((((2 ^ (k₂ - k₁) : Nat) / 2 : Nat) : Int) * m₂) := by rw [Int.mul_assoc]
      rw [h3]; omega
    have hne_xz : x ≠ z := by
      intro heq
      have h0 : z - x = 0 := by omega
      rw [h0] at hdecomp
      have hp : ((2 ^ k₁ : Nat) : Int) > 0 := by have := pow_two_pos k₁; omega
      have hm0 : m₃ = 0 := by
        rcases Int.mul_eq_zero.mp hdecomp.symm with h | h
        · omega
        · exact h
      rw [hm0] at hm₃_odd; omega
    have hk3 : v2Nat (z - x).natAbs = k₁ := int_v2_eq_of_decomp (z - x) m₃ k₁ hdecomp hm₃_odd
    unfold lt0 lt0Bool
    have hxzf : (x == z) = false := by simp [hne_xz]
    simp [hxzf, hk3, hbx]
  · have hlt2 : k₂ < k₁ := by omega
    have hpow : (2 ^ k₁ : Nat) = 2 ^ k₂ * 2 ^ (k₁ - k₂) := pow_two_split (by omega)
    let m₃ : Int := ((2 ^ (k₁ - k₂) : Nat) : Int) * m₁ + m₂
    have hdecomp : z - x = ((2 ^ k₂ : Nat) : Int) * m₃ := by
      have hzx : z - x = (y - x) + (z - y) := by omega
      change y - x = ((2 ^ k₁ : Nat) : Int) * m₁ at hm₁_eq
      change z - y = ((2 ^ k₂ : Nat) : Int) * m₂ at hm₂_eq
      calc z - x = (y - x) + (z - y) := hzx
        _ = ((2 ^ k₁ : Nat) : Int) * m₁ + ((2 ^ k₂ : Nat) : Int) * m₂ := by rw [hm₁_eq, hm₂_eq]
        _ = ((2 ^ k₂ : Nat) : Int) * (((2 ^ (k₁ - k₂) : Nat) : Int) * m₁) + ((2 ^ k₂ : Nat) : Int) * m₂ := by
            rw [hpow, Int.natCast_mul, Int.mul_assoc]
        _ = ((2 ^ k₂ : Nat) : Int) * m₃ := (Int.mul_add _ _ _).symm
    have hpow_even : (2 ^ (k₁ - k₂) : Nat) % 2 = 0 := by
      have h1 : k₁ - k₂ = (k₁ - k₂ - 1) + 1 := by omega
      calc (2 ^ (k₁ - k₂) : Nat) % 2 = (2 ^ ((k₁ - k₂ - 1) + 1) : Nat) % 2 := by rw [← h1]
        _ = (2 ^ (k₁ - k₂ - 1) * 2) % 2 := by rw [Nat.pow_succ]
        _ = 0 := by omega
    have hm₃_odd : m₃ % 2 = 1 := by
      have h2 : (2 ^ (k₁ - k₂) : Nat) = 2 * ((2 ^ (k₁ - k₂) : Nat) / 2) := by omega
      have h3 : m₃ = 2 * ((((2 ^ (k₁ - k₂) : Nat) / 2 : Nat) : Int) * m₁) + m₂ := by
        calc m₃ = ((2 ^ (k₁ - k₂) : Nat) : Int) * m₁ + m₂ := rfl
          _ = ((2 * ((2 ^ (k₁ - k₂) : Nat) / 2) : Nat) : Int) * m₁ + m₂ := by rw [← h2]
          _ = (2 : Int) * (((2 ^ (k₁ - k₂) : Nat) / 2 : Nat) : Int) * m₁ + m₂ := by rw [Int.natCast_mul]; rfl
          _ = 2 * ((((2 ^ (k₁ - k₂) : Nat) / 2 : Nat) : Int) * m₁) + m₂ := by rw [Int.mul_assoc]
      rw [h3]; omega
    have hne_xz : x ≠ z := by
      intro heq
      have h0 : z - x = 0 := by omega
      rw [h0] at hdecomp
      have hp : ((2 ^ k₂ : Nat) : Int) > 0 := by have := pow_two_pos k₂; omega
      have hm0 : m₃ = 0 := by
        rcases Int.mul_eq_zero.mp hdecomp.symm with h | h
        · omega
        · exact h
      rw [hm0] at hm₃_odd; omega
    have hk3 : v2Nat (z - x).natAbs = k₂ := int_v2_eq_of_decomp (z - x) m₃ k₂ hdecomp hm₃_odd
    have hbx2 : bit2 x k₂ = false := by
      change y - x = ((2 ^ k₁ : Nat) : Int) * m₁ at hm₁_eq
      have hy_eq : y = x + ((2 ^ k₁ : Nat) : Int) * m₁ := by omega
      have hb := bit2_add_higher_pow x m₁ k₁ k₂ hlt2
      rw [← hy_eq] at hb
      rw [← hb, hby]
    unfold lt0 lt0Bool
    have hxzf : (x == z) = false := by simp [hne_xz]
    simp [hxzf, hk3, hbx2]

theorem lt1_trans {x y z : Int} (hxy : lt1 x y) (hyz : lt1 y z) : lt1 x z :=
  lt0_trans hyz hxy

/-- Core 2-adic 3-AP exclusion: `lt0` admits NO monotone 3-AP. -/
theorem binary_no_three_lt0 {a b c : Int} (hne : a ≠ b) (hap : c - b = b - a)
    (hab : lt0 a b) : ¬ lt0 b c := by
  have hba : bit2 a (v2Nat (b - a).natAbs) = false := lt0_bit2_false hab
  have hbb : bit2 b (v2Nat (b - a).natAbs) = true := by
    rw [bit2_flip_at_v2 hne, hba]; rfl
  intro hbc
  have hbb2 : bit2 b (v2Nat (c - b).natAbs) = false := lt0_bit2_false hbc
  rw [hap] at hbb2
  rw [hbb] at hbb2
  contradiction

/-- Core 2-adic 3-AP exclusion: `lt1` admits NO monotone 3-AP. -/
theorem binary_no_three_lt1 {a b c : Int} (hne : a ≠ b) (hap : c - b = b - a)
    (hab : lt1 a b) : ¬ lt1 b c := by
  intro hbc
  have hcb_ne : c ≠ b := by omega
  have hap' : a - b = b - c := by omega
  exact binary_no_three_lt0 hcb_ne hap' hbc hab

/-- Core 2-adic 4-AP polarity-invariance lemma: `lt0 a b ↔ lt0 c d`. -/
theorem flip_no_four_lt0 {a b c d : Int} (hne : a ≠ b)
    (hca : c - a = 2 * (b - a)) (hdc : d - c = b - a) :
    lt0 a b ↔ lt0 c d := by
  have hcd_ne : c ≠ d := by omega
  let k := v2Nat (b - a).natAbs
  obtain ⟨m, hm_eq, _⟩ := int_v2_decomp (b - a) (by omega)
  change b - a = ((2 ^ k : Nat) : Int) * m at hm_eq
  have hca_eq : c = a + ((2 ^ k : Nat) : Int) * (2 * m) := by
    have : c - a = ((2 ^ k : Nat) : Int) * (2 * m) := by
      rw [hca, hm_eq]
      rw [← Int.mul_assoc, Int.mul_comm 2 ((2 ^ k : Nat) : Int), Int.mul_assoc]
    omega
  have hbit : bit2 c k = bit2 a k := by
    calc bit2 c k = bit2 (a + ((2 ^ k : Nat) : Int) * (2 * m)) k := by rw [hca_eq]
      _ = bit2 a k := bit2_add_pow_even a (2 * m) k (by omega)
  have habs : (d - c).natAbs = (b - a).natAbs := by rw [hdc]
  have habf : (a == b) = false := by simp [hne]
  have hcdf : (c == d) = false := by simp [hcd_ne]
  unfold lt0 lt0Bool
  simp only [habf, hcdf, Bool.false_eq_true, ↓reduceIte, habs]
  change (!(bit2 a k) = true) ↔ (!(bit2 c k) = true)
  rw [hbit]

theorem flip_no_four_01 {a b c d : Int} (hne : a ≠ b)
    (hca : c - a = 2 * (b - a)) (hdc : d - c = b - a)
    (hab : lt0 a b) : ¬ lt1 c d := by
  have hcd : lt0 c d := (flip_no_four_lt0 hne hca hdc).mp hab
  exact lt0_asymm hcd

theorem flip_no_four_10 {a b c d : Int} (hne : a ≠ b)
    (hca : c - a = 2 * (b - a)) (hdc : d - c = b - a)
    (hab : lt1 a b) : ¬ lt0 c d := by
  intro hcd
  have hlt0 : lt0 a b := (flip_no_four_lt0 hne hca hdc).mpr hcd
  exact lt0_asymm hlt0 hab

/-! ## Section 3: Pure-`Init` Sorting & Infinite Block-Concatenation Bijection -/

def insertSorted (cmp : Int → Int → Bool) (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if cmp x y then x :: y :: ys else y :: insertSorted cmp x ys

def isort (cmp : Int → Int → Bool) : List Int → List Int
  | [] => []
  | x :: xs => insertSorted cmp x (isort cmp xs)

theorem mem_insertSorted (cmp : Int → Int → Bool) (x z : Int) (l : List Int) :
    z ∈ insertSorted cmp x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    cases cmp x y
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · intro h
        rcases h with rfl | (rfl | hmem)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
    · simp

theorem mem_isort (cmp : Int → Int → Bool) (z : Int) (l : List Int) :
    z ∈ isort cmp l ↔ z ∈ l := by
  induction l with
  | nil => simp [isort]
  | cons x xs ih =>
    simp [isort, mem_insertSorted, ih]

theorem nodup_insertSorted (cmp : Int → Int → Bool) (x : Int) (l : List Int)
    (hx : x ∉ l) (hl : l.Nodup) : (insertSorted cmp x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    have hxy : x ≠ y := fun h => hx (by simp [h])
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    have hl' := List.nodup_cons.mp hl
    cases cmp x y
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hxys hl'.2⟩
      intro hmem
      rw [mem_insertSorted] at hmem
      rcases hmem with rfl | hy
      · exact hxy rfl
      · exact hl'.1 hy
    · simp only [↓reduceIte]
      exact List.nodup_cons.mpr ⟨hx, hl⟩

theorem nodup_isort (cmp : Int → Int → Bool) (l : List Int) (hl : l.Nodup) :
    (isort cmp l).Nodup := by
  induction l with
  | nil => simp [isort]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    unfold isort
    apply nodup_insertSorted
    · rw [mem_isort]; exact hl.1
    · exact ih hl.2

theorem pairwise_insertSorted (cmp : Int → Int → Bool)
    (htot : ∀ a b, a ≠ b → cmp a b = true ∨ cmp b a = true)
    (htrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true)
    (x : Int) (l : List Int) (hx : x ∉ l) (hp : l.Pairwise (fun a b => cmp a b = true)) :
    (insertSorted cmp x l).Pairwise (fun a b => cmp a b = true) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    have hxy_ne : x ≠ y := fun h => hx (by simp [h])
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    have hp' := List.pairwise_cons.mp hp
    cases hcmp : cmp x y
    · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hyx : cmp y x = true := by
        rcases htot x y hxy_ne with h | h
        · rw [h] at hcmp; contradiction
        · exact h
      refine ⟨?_, ih hxys hp'.2⟩
      intro z hz
      rw [mem_insertSorted] at hz
      rcases hz with rfl | hzys
      · exact hyx
      · exact hp'.1 z hzys
    · simp only [↓reduceIte]
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hzys
      · exact hcmp
      · exact htrans x y z hcmp (hp'.1 z hzys)

theorem pairwise_isort (cmp : Int → Int → Bool)
    (htot : ∀ a b, a ≠ b → cmp a b = true ∨ cmp b a = true)
    (htrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true)
    (l : List Int) (hl : l.Nodup) :
    (isort cmp l).Pairwise (fun a b => cmp a b = true) := by
  induction l with
  | nil => simp [isort]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    unfold isort
    apply pairwise_insertSorted cmp htot htrans
    · rw [mem_isort]; exact hl.1
    · exact ih hl.2

theorem pairwise_getElem_of_lt {R : Int → Int → Prop} :
    ∀ (l : List Int) (_ : l.Pairwise R) (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      i < j → R l[i] l[j] := by
  intro l hp
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons a as ih =>
    intro i j hi hj hij
    rw [List.pairwise_cons] at hp
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < as.length := by simp at hj; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hp.1 as[j'] (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hp.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Inclusive integer range `[lo, lo + 1, ..., hi]`. -/
def intRange (lo hi : Int) : List Int :=
  if hi < lo then []
  else (List.range (hi - lo + 1).toNat).map (fun (k : Nat) => lo + (k : Int))

theorem mem_intRange {lo hi x : Int} : x ∈ intRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold intRange
  by_cases h : hi < lo
  · simp [h]; omega
  · simp only [h, ↓reduceIte, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro ⟨hlo, hhi⟩
      refine ⟨(x - lo).toNat, by omega, by omega⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l hl
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have := hinj b a hfb
    subst this
    exact hl.1 hb

theorem nodup_range : ∀ n : Nat, (List.range n).Nodup := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    have hnd : ∀ (l : List Nat) (x : Nat), l.Nodup → x ∉ l → (l ++ [x]).Nodup := by
      intro l x hl hx
      induction l with
      | nil => simp
      | cons a as iha =>
        rw [List.nodup_cons] at hl
        simp only [List.cons_append, List.nodup_cons]
        refine ⟨?_, iha hl.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
        intro hmem
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | rfl
        · exact hl.1 h1
        · exact hx (List.mem_cons_self ..)
    exact hnd (List.range n) n ih (by simp)

theorem nodup_intRange (lo hi : Int) : (intRange lo hi).Nodup := by
  unfold intRange
  by_cases h : hi < lo
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact nodup_map_inj (fun (a₁ a₂ : Nat) h => by omega) _ (nodup_range _)

theorem nodup_append_disjoint {l₁ l₂ : List Int}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simp [h₂]
  | cons a as ih =>
    rw [List.nodup_cons] at h₁
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h₁.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · exact h₁.1 h
    · exact hdisj a (List.mem_cons_self ..) h

theorem nodup_filter {p : Int → Bool} : ∀ l : List Int, l.Nodup → (l.filter p).Nodup := by
  intro l hl
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hl.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rw [List.mem_filter] at hmem
      exact hl.1 hmem.1

/-- Locate the first index of `x` in list `l` (returns `l.length` if absent). -/
def idxOf (x : Int) : List Int → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + idxOf x ys

theorem idxOf_lt_length {x : Int} : ∀ {l : List Int}, x ∈ l → idxOf x l < l.length := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons y ys ih =>
    intro h
    unfold idxOf
    by_cases hxy : x = y
    · subst hxy; simp
    · have hfalse : (x == y) = false := by simp [hxy]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [List.mem_cons] at h
      rcases h with rfl | hys
      · exact absurd rfl hxy
      · have := ih hys; omega

theorem getElem_idxOf {x : Int} : ∀ {l : List Int} (hx : x ∈ l), l[idxOf x l]'(idxOf_lt_length hx) = x := by
  intro l
  induction l with
  | nil => intro hx; cases hx
  | cons y ys ih =>
    intro hx
    by_cases hxy : x = y
    · subst hxy; simp [idxOf]
    · have hfalse : (x == y) = false := by simp [hxy]
      have hys : x ∈ ys := by
        rw [List.mem_cons] at hx
        rcases hx with rfl | h
        · exact absurd rfl hxy
        · exact h
      have hidx : idxOf x (y :: ys) = 1 + idxOf x ys := by simp [idxOf, hfalse]
      simp only [hidx, Nat.add_comm 1, List.getElem_cons_succ]
      exact ih hys

theorem idxOf_getElem_of_nodup : ∀ {l : List Int}, l.Nodup → ∀ (i : Nat) (hi : i < l.length),
    idxOf l[i] l = i := by
  intro l
  induction l with
  | nil => intro _ i hi; simp at hi
  | cons y ys ih =>
    intro hnd i hi
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [idxOf]
    | succ i' =>
      have hi' : i' < ys.length := by simp at hi; omega
      simp only [List.getElem_cons_succ]
      have hne : ys[i']'hi' ≠ y := by
        intro heq
        apply hnd.1
        rw [← heq]
        exact List.getElem_mem hi'
      have hfalse : (ys[i']'hi' == y) = false := by simp [hne]
      unfold idxOf
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd.2 i' hi']
      omega

/-- Prefix cumulative length of a sequence of nonempty blocks. -/
def prefixLen (block : Nat → List Int) : Nat → Nat
  | 0 => 0
  | m + 1 => prefixLen block m + (block m).length

theorem prefixLen_mono (block : Nat → List Int) {m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    prefixLen block m₁ ≤ prefixLen block m₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m' _ ih =>
    have hstep : prefixLen block m'.succ = prefixLen block m' + (block m').length := rfl
    omega

/-- Locate `(blockIndex, offset)` of global index `n` inside a sequence of nonempty blocks. -/
def locateAux (block : Nat → List Int) (hpos : ∀ m, (block m).length ≥ 1) (m rem : Nat) :
    { p : Nat × Nat // p.2 < (block p.1).length ∧ prefixLen block m + rem = prefixLen block p.1 + p.2 } :=
  if h : rem < (block m).length then
    ⟨(m, rem), h, rfl⟩
  else
    have hdec : rem - (block m).length < rem := by have := hpos m; omega
    let res := locateAux block hpos (m + 1) (rem - (block m).length)
    ⟨res.val, res.property.1, by
      have h1 : prefixLen block (m + 1) + (rem - (block m).length) = prefixLen block res.val.1 + res.val.2 := res.property.2
      have h2 : prefixLen block (m + 1) = prefixLen block m + (block m).length := rfl
      omega⟩
termination_by rem

def locate (block : Nat → List Int) (hpos : ∀ m, (block m).length ≥ 1) (n : Nat) :=
  locateAux block hpos 0 n

theorem prefixLen_add_lt_unique (block : Nat → List Int) {m₁ o₁ m₂ o₂ : Nat}
    (ho₁ : o₁ < (block m₁).length) (ho₂ : o₂ < (block m₂).length)
    (heq : prefixLen block m₁ + o₁ = prefixLen block m₂ + o₂) :
    m₁ = m₂ ∧ o₁ = o₂ := by
  by_cases hlt : m₁ < m₂
  · have hle : prefixLen block (m₁ + 1) ≤ prefixLen block m₂ := prefixLen_mono block (by omega)
    have hstep : prefixLen block (m₁ + 1) = prefixLen block m₁ + (block m₁).length := rfl
    omega
  · by_cases hgt : m₂ < m₁
    · have hle : prefixLen block (m₂ + 1) ≤ prefixLen block m₁ := prefixLen_mono block (by omega)
      have hstep : prefixLen block (m₂ + 1) = prefixLen block m₂ + (block m₂).length := rfl
      omega
    · have hm : m₁ = m₂ := by omega
      subst hm
      exact ⟨rfl, by omega⟩

theorem prefixLen_add_lt_iff (block : Nat → List Int) {m₁ o₁ m₂ o₂ : Nat}
    (ho₁ : o₁ < (block m₁).length) (ho₂ : o₂ < (block m₂).length) :
    prefixLen block m₁ + o₁ < prefixLen block m₂ + o₂ ↔
      m₁ < m₂ ∨ (m₁ = m₂ ∧ o₁ < o₂) := by
  constructor
  · intro hlt
    by_cases hm : m₁ < m₂
    · exact Or.inl hm
    · by_cases hm2 : m₂ < m₁
      · have hle : prefixLen block (m₂ + 1) ≤ prefixLen block m₁ := prefixLen_mono block (by omega)
        have hstep : prefixLen block (m₂ + 1) = prefixLen block m₂ + (block m₂).length := rfl
        omega
      · have heq : m₁ = m₂ := by omega
        subst heq
        exact Or.inr ⟨rfl, by omega⟩
  · intro h
    rcases h with hlt | ⟨rfl, holt⟩
    · have hle : prefixLen block (m₁ + 1) ≤ prefixLen block m₂ := prefixLen_mono block (by omega)
      have hstep : prefixLen block (m₁ + 1) = prefixLen block m₁ + (block m₁).length := rfl
      omega
    · omega

theorem getElem_eq_of_eq {block : Nat → List Int} {m₁ m₂ o₁ o₂ : Nat}
    (hm : m₁ = m₂) (ho : o₁ = o₂) (h₁ : o₁ < (block m₁).length) (h₂ : o₂ < (block m₂).length) :
    (block m₁)[o₁]'h₁ = (block m₂)[o₂]'h₂ := by
  subst hm; subst ho; rfl

/-- Build an explicit bijection `ℕ ≃ ℤ` by concatenating disjoint nonempty blocks covering `ℤ`. -/
def concatBijection (block : Nat → List Int) (blockOf : Int → Nat)
    (hpos : ∀ m, (block m).length ≥ 1)
    (hnodup : ∀ m, (block m).Nodup)
    (hmem : ∀ x, x ∈ block (blockOf x))
    (hdisj : ∀ m₁ m₂ x, x ∈ block m₁ → x ∈ block m₂ → m₁ = m₂) :
    Bijection Nat Int where
  toFun n :=
    let loc := locate block hpos n
    (block loc.val.1)[loc.val.2]'(loc.property.1)
  invFun x :=
    prefixLen block (blockOf x) + idxOf x (block (blockOf x))
  left_inv n := by
    dsimp only
    let loc := locate block hpos n
    have ho : loc.val.2 < (block loc.val.1).length := loc.property.1
    have hn : n = prefixLen block loc.val.1 + loc.val.2 := by
      have h := loc.property.2
      simp only [prefixLen, Nat.zero_add] at h
      exact h
    let x := (block loc.val.1)[loc.val.2]'ho
    have hx_m : x ∈ block loc.val.1 := List.getElem_mem ho
    have hx_bo : x ∈ block (blockOf x) := hmem x
    have hm_eq : blockOf x = loc.val.1 := hdisj (blockOf x) loc.val.1 x hx_bo hx_m
    change prefixLen block (blockOf x) + idxOf x (block (blockOf x)) = n
    rw [hm_eq]
    have hidx : idxOf x (block loc.val.1) = loc.val.2 := idxOf_getElem_of_nodup (hnodup loc.val.1) loc.val.2 ho
    rw [hidx, ← hn]
  right_inv x := by
    dsimp only
    let m := blockOf x
    have hx : x ∈ block m := hmem x
    let o := idxOf x (block m)
    have ho : o < (block m).length := idxOf_lt_length hx
    let n := prefixLen block m + o
    let loc := locate block hpos n
    have hloc_o : loc.val.2 < (block loc.val.1).length := loc.property.1
    have hloc_eq : prefixLen block m + o = prefixLen block loc.val.1 + loc.val.2 := by
      have h := loc.property.2
      simp only [prefixLen, Nat.zero_add] at h
      exact h
    obtain ⟨hm_eq, ho_eq⟩ := prefixLen_add_lt_unique block ho hloc_o hloc_eq
    change (block loc.val.1)[loc.val.2]'hloc_o = x
    rw [getElem_eq_of_eq hm_eq.symm ho_eq.symm hloc_o ho]
    exact getElem_idxOf hx

theorem concat_lt_iff (block : Nat → List Int) (blockOf : Int → Nat)
    (hpos : ∀ m, (block m).length ≥ 1)
    (hnodup : ∀ m, (block m).Nodup)
    (hmem : ∀ x, x ∈ block (blockOf x))
    (hdisj : ∀ m₁ m₂ x, x ∈ block m₁ → x ∈ block m₂ → m₁ = m₂)
    (i j : Nat) :
    let e := concatBijection block blockOf hpos hnodup hmem hdisj
    let x := e.toFun i
    let y := e.toFun j
    i < j ↔ blockOf x < blockOf y ∨
      (blockOf x = blockOf y ∧ idxOf x (block (blockOf x)) < idxOf y (block (blockOf y))) := by
  dsimp only
  let e := concatBijection block blockOf hpos hnodup hmem hdisj
  have hi : i = prefixLen block (blockOf (e.toFun i)) + idxOf (e.toFun i) (block (blockOf (e.toFun i))) :=
    (e.left_inv i).symm
  have hj : j = prefixLen block (blockOf (e.toFun j)) + idxOf (e.toFun j) (block (blockOf (e.toFun j))) :=
    (e.left_inv j).symm
  have hiff := prefixLen_add_lt_iff block
    (idxOf_lt_length (hmem (e.toFun i)))
    (idxOf_lt_length (hmem (e.toFun j)))
  rw [← hi, ← hj] at hiff
  exact hiff

/-! ## Section 4: Theorem 0 — Elementary 5-AP-Free Bijection `h : ℕ ≃ ℤ` -/

def log10Ceil (n : Nat) : Nat :=
  if h : n = 0 then 0
  else 1 + log10Ceil (n / 10)
termination_by n
decreasing_by omega

theorem log10Ceil_eq_unfold (n : Nat) :
    log10Ceil n = if n = 0 then 0 else 1 + log10Ceil (n / 10) := by
  rw [log10Ceil.eq_def]
  simp only [dite_eq_ite]

theorem log10Ceil_zero : log10Ceil 0 = 0 := by simp [log10Ceil_eq_unfold]

theorem log10Ceil_bounds : ∀ n : Nat, n > 0 →
    log10Ceil n ≥ 1 ∧ 10 ^ (log10Ceil n - 1) ≤ n ∧ n < 10 ^ (log10Ceil n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    have hne : n ≠ 0 := by omega
    have hl : log10Ceil n = 1 + log10Ceil (n / 10) := by
      rw [log10Ceil_eq_unfold]; simp [hne]
    rw [hl]
    by_cases hlt10 : n < 10
    · have hdiv : n / 10 = 0 := by omega
      rw [hdiv, log10Ceil_zero]
      simp; omega
    · have hdiv_pos : n / 10 > 0 := by omega
      have hdiv_lt : n / 10 < n := by omega
      obtain ⟨hge1, hlo, hhi⟩ := ih (n / 10) hdiv_lt hdiv_pos
      refine ⟨by omega, ?_, ?_⟩
      · have h1 : 1 + log10Ceil (n / 10) - 1 = (log10Ceil (n / 10) - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]
        omega
      · have h2 : 1 + log10Ceil (n / 10) = log10Ceil (n / 10) + 1 := by omega
        rw [h2, Nat.pow_succ]
        omega

def rawH (m : Nat) : List Int :=
  if m = 0 then [0]
  else
    intRange (-((10 ^ m : Nat) : Int) + 1) (-((10 ^ (m - 1) : Nat) : Int)) ++
    intRange ((10 ^ (m - 1) : Nat) : Int) (((10 ^ m : Nat) : Int) - 1)

def blockH (m : Nat) : List Int :=
  if m = 0 then [0]
  else isort (if m % 2 = 1 then lt0Bool else lt1Bool) (rawH m)

def blockOfH (x : Int) : Nat := log10Ceil x.natAbs

theorem pow_ten_mono {a b : Nat} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]; omega

theorem mem_rawH {m : Nat} {x : Int} :
    x ∈ rawH m ↔ (m = 0 ∧ x = 0) ∨ (m ≥ 1 ∧ 10 ^ (m - 1) ≤ x.natAbs ∧ x.natAbs < 10 ^ m) := by
  unfold rawH
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte, List.mem_append, mem_intRange, false_and, false_or]
    have hm1 : m ≥ 1 := by omega
    have hpos : 10 ^ (m - 1) > 0 := pow_ten_pos (m - 1)
    have hle : 10 ^ (m - 1) ≤ 10 ^ m := pow_ten_mono (by omega)
    constructor
    · intro h
      refine ⟨hm1, ?_, ?_⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rintro ⟨_, hlo, hhi⟩
      by_cases hx : x ≥ 0
      · right; omega
      · left; omega

theorem mem_blockH {m : Nat} {x : Int} :
    x ∈ blockH m ↔ (m = 0 ∧ x = 0) ∨ (m ≥ 1 ∧ 10 ^ (m - 1) ≤ x.natAbs ∧ x.natAbs < 10 ^ m) := by
  unfold blockH
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte, mem_isort, mem_rawH]

theorem nodup_rawH (m : Nat) : (rawH m).Nodup := by
  unfold rawH
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    apply nodup_append_disjoint (nodup_intRange _ _) (nodup_intRange _ _)
    intro x h1 h2
    rw [mem_intRange] at h1 h2
    have hp := pow_ten_pos (m - 1)
    omega

theorem nodup_blockH (m : Nat) : (blockH m).Nodup := by
  unfold blockH
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    exact nodup_isort _ _ (nodup_rawH m)

theorem blockH_pos (m : Nat) : (blockH m).length ≥ 1 := by
  by_cases hm : m = 0
  · subst hm; simp [blockH]
  · have hmem : ((10 ^ (m - 1) : Nat) : Int) ∈ blockH m := by
      rw [mem_blockH]
      right
      have h1 : m = (m - 1) + 1 := by omega
      have hpow : 10 ^ m = 10 ^ (m - 1) * 10 := by
        calc 10 ^ m = 10 ^ ((m - 1) + 1) := by rw [← h1]
          _ = 10 ^ (m - 1) * 10 := Nat.pow_succ 10 (m - 1)
      have hp := pow_ten_pos (m - 1)
      exact ⟨by omega, by simp, by simp; omega⟩
    cases h : blockH m with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => simp

theorem mem_blockOfH (x : Int) : x ∈ blockH (blockOfH x) := by
  rw [mem_blockH]
  unfold blockOfH
  by_cases hx : x = 0
  · subst hx; left; simp [log10Ceil_zero]
  · right
    exact log10Ceil_bounds x.natAbs (by omega)

theorem blockH_disjoint (m₁ m₂ : Nat) (x : Int) (h₁ : x ∈ blockH m₁) (h₂ : x ∈ blockH m₂) :
    m₁ = m₂ := by
  rw [mem_blockH] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨hm₁, hlo₁, hhi₁⟩
  · rcases h₂ with ⟨rfl, _⟩ | ⟨hm₂, hlo₂, _⟩
    · rfl
    · have := pow_ten_pos (m₂ - 1); simp at hlo₂
  · rcases h₂ with ⟨rfl, rfl⟩ | ⟨hm₂, hlo₂, hhi₂⟩
    · have := pow_ten_pos (m₁ - 1); simp at hlo₁
    · by_cases hlt : m₁ < m₂
      · have : 10 ^ m₁ ≤ 10 ^ (m₂ - 1) := pow_ten_mono (by omega)
        omega
      · by_cases hgt : m₂ < m₁
        · have : 10 ^ m₂ ≤ 10 ^ (m₁ - 1) := pow_ten_mono (by omega)
          omega
        · omega

def hBijection : Bijection Nat Int :=
  concatBijection blockH blockOfH blockH_pos nodup_blockH mem_blockOfH blockH_disjoint

theorem blockH_pairwise_lt0 {m : Nat} (_hm : m ≥ 1) (hodd : m % 2 = 1) :
    (blockH m).Pairwise lt0 := by
  unfold blockH
  have hne : m ≠ 0 := by omega
  simp only [hne, ↓reduceIte, hodd]
  exact pairwise_isort lt0Bool (fun _ _ h => lt0_total h) (fun _ _ _ => lt0_trans) _ (nodup_rawH m)

theorem blockH_pairwise_lt1 {m : Nat} (hm : m ≥ 1) (hev : m % 2 = 0) :
    (blockH m).Pairwise lt1 := by
  unfold blockH
  have hne : m ≠ 0 := by omega
  have hne1 : m % 2 ≠ 1 := by omega
  simp only [hne, ↓reduceIte, hne1]
  exact pairwise_isort lt1Bool (fun _ _ h => lt1_total h) (fun _ _ _ => lt1_trans) _ (nodup_rawH m)

theorem blockH_lt_order {m : Nat} {i j : Nat} (hm : m ≥ 1) (hij : i < j)
    (hi : blockOfH (hBijection.toFun i) = m) (hj : blockOfH (hBijection.toFun j) = m) :
    (m % 2 = 1 → lt0 (hBijection.toFun i) (hBijection.toFun j)) ∧
    (m % 2 = 0 → lt1 (hBijection.toFun i) (hBijection.toFun j)) := by
  have hord := (concat_lt_iff blockH blockOfH blockH_pos nodup_blockH mem_blockOfH blockH_disjoint i j).mp hij
  change blockOfH (hBijection.toFun i) < blockOfH (hBijection.toFun j) ∨
    (blockOfH (hBijection.toFun i) = blockOfH (hBijection.toFun j) ∧
     idxOf (hBijection.toFun i) (blockH (blockOfH (hBijection.toFun i))) <
     idxOf (hBijection.toFun j) (blockH (blockOfH (hBijection.toFun j)))) at hord
  rw [hi, hj] at hord
  have hidx_lt : idxOf (hBijection.toFun i) (blockH m) < idxOf (hBijection.toFun j) (blockH m) := by
    rcases hord with h | ⟨_, h⟩
    · omega
    · exact h
  have hxi : hBijection.toFun i ∈ blockH m := by rw [← hi]; exact mem_blockOfH _
  have hxj : hBijection.toFun j ∈ blockH m := by rw [← hj]; exact mem_blockOfH _
  have hgi := getElem_idxOf hxi
  have hgj := getElem_idxOf hxj
  constructor
  · intro hodd
    have hp := pairwise_getElem_of_lt (blockH m) (blockH_pairwise_lt0 hm hodd)
      (idxOf (hBijection.toFun i) (blockH m)) (idxOf (hBijection.toFun j) (blockH m))
      (idxOf_lt_length hxi) (idxOf_lt_length hxj) hidx_lt
    rwa [hgi, hgj] at hp
  · intro hev
    have hp := pairwise_getElem_of_lt (blockH m) (blockH_pairwise_lt1 hm hev)
      (idxOf (hBijection.toFun i) (blockH m)) (idxOf (hBijection.toFun j) (blockH m))
      (idxOf_lt_length hxi) (idxOf_lt_length hxj) hidx_lt
    rwa [hgi, hgj] at hp

theorem natAbs_lt_of_blockOfH_le {x : Int} {m : Nat} (h : blockOfH x ≤ m) :
    x.natAbs < 10 ^ m := by
  have hmem := mem_blockOfH x
  rw [mem_blockH] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, _, hhi⟩
  · have := pow_ten_pos m; simp; omega
  · have := pow_ten_mono h; omega

theorem blockOfH_le_of_natAbs_lt {x : Int} {m : Nat} (h : x.natAbs < 10 ^ m) :
    blockOfH x ≤ m := by
  by_cases hle : blockOfH x ≤ m
  · exact hle
  · exfalso
    have hmem := mem_blockOfH x
    rw [mem_blockH] at hmem
    rcases hmem with ⟨h0, _⟩ | ⟨_, hlo, _⟩
    · omega
    · have : 10 ^ m ≤ 10 ^ (blockOfH x - 1) := pow_ten_mono (by omega)
      omega

/-- **Theorem 0**: `hBijection : ℕ ≃ ℤ` contains NO monotone 5-AP. -/
theorem exists_five_ap_free_int : ¬ HasMonotoneAP hBijection.toFun 5 := by
  rintro ⟨a, d, idx, hd, hmono, hap⟩
  let p₀ := idx ⟨0, by omega⟩
  let p₁ := idx ⟨1, by omega⟩
  let p₂ := idx ⟨2, by omega⟩
  let p₃ := idx ⟨3, by omega⟩
  let p₄ := idx ⟨4, by omega⟩
  have hp01 : p₀ < p₁ := hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : Nat) < 1 by omega)
  have hp12 : p₁ < p₂ := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (show (1 : Nat) < 2 by omega)
  have hp23 : p₂ < p₃ := hmono ⟨2, by omega⟩ ⟨3, by omega⟩ (show (2 : Nat) < 3 by omega)
  have hp34 : p₃ < p₄ := hmono ⟨3, by omega⟩ ⟨4, by omega⟩ (show (3 : Nat) < 4 by omega)
  have ha0 : hBijection.toFun p₀ = a := by have h := hap ⟨0, by omega⟩; simp at h; exact h
  have ha1 : hBijection.toFun p₁ = a + d := by have h := hap ⟨1, by omega⟩; simp at h; exact h
  have ha2 : hBijection.toFun p₂ = a + 2 * d := by have h := hap ⟨2, by omega⟩; exact h
  have ha3 : hBijection.toFun p₃ = a + 3 * d := by have h := hap ⟨3, by omega⟩; exact h
  have ha4 : hBijection.toFun p₄ = a + 4 * d := by have h := hap ⟨4, by omega⟩; exact h
  let b₀ := blockOfH (hBijection.toFun p₀)
  let b₁ := blockOfH (hBijection.toFun p₁)
  let b₂ := blockOfH (hBijection.toFun p₂)
  let b₃ := blockOfH (hBijection.toFun p₃)
  let b₄ := blockOfH (hBijection.toFun p₄)
  have hb_mono : ∀ {u v : Nat}, u < v → blockOfH (hBijection.toFun u) ≤ blockOfH (hBijection.toFun v) := by
    intro u v huv
    have h := (concat_lt_iff blockH blockOfH blockH_pos nodup_blockH mem_blockOfH blockH_disjoint u v).mp huv
    change blockOfH (hBijection.toFun u) < blockOfH (hBijection.toFun v) ∨
      (blockOfH (hBijection.toFun u) = blockOfH (hBijection.toFun v) ∧ _) at h
    rcases h with hlt | ⟨heq, _⟩ <;> omega
  have hb01 : b₀ ≤ b₁ := hb_mono hp01
  have hb12 : b₁ ≤ b₂ := hb_mono hp12
  have hb23 : b₂ ≤ b₃ := hb_mono hp23
  have hb34 : b₃ ≤ b₄ := hb_mono hp34
  have hb1_ge1 : b₁ ≥ 1 := by
    by_cases h0 : b₁ = 0
    · exfalso
      have hb0z : b₀ = 0 := by omega
      have h0m : hBijection.toFun p₀ ∈ blockH 0 := by rw [← hb0z]; exact mem_blockOfH _
      have h1m : hBijection.toFun p₁ ∈ blockH 0 := by rw [← h0]; exact mem_blockOfH _
      rw [mem_blockH] at h0m h1m
      have ha0z : hBijection.toFun p₀ = 0 := by
        rcases h0m with ⟨_, h⟩ | ⟨h, _, _⟩
        · exact h
        · omega
      have ha1z : hBijection.toFun p₁ = 0 := by
        rcases h1m with ⟨_, h⟩ | ⟨h, _, _⟩
        · exact h
        · omega
      omega
    · omega
  by_cases hlt : b₁ < b₂
  · have hna0 : (hBijection.toFun p₀).natAbs < 10 ^ b₁ := natAbs_lt_of_blockOfH_le hb01
    have hna1 : (hBijection.toFun p₁).natAbs < 10 ^ b₁ := natAbs_lt_of_blockOfH_le (Nat.le_refl b₁)
    have hnd : d.natAbs < 2 * 10 ^ b₁ := by omega
    have hpow : 10 ^ (b₁ + 1) = 10 ^ b₁ * 10 := Nat.pow_succ 10 b₁
    have hb2_le : b₂ ≤ b₁ + 1 := blockOfH_le_of_natAbs_lt (by omega)
    have hb3_le : b₃ ≤ b₁ + 1 := blockOfH_le_of_natAbs_lt (by omega)
    have hb4_le : b₄ ≤ b₁ + 1 := blockOfH_le_of_natAbs_lt (by omega)
    have hb2_eq : b₂ = b₁ + 1 := by omega
    have hb3_eq : b₃ = b₁ + 1 := by omega
    have hb4_eq : b₄ = b₁ + 1 := by omega
    have h23 := blockH_lt_order (by omega) hp23 hb2_eq hb3_eq
    have h34 := blockH_lt_order (by omega) hp34 hb3_eq hb4_eq
    by_cases hpar : (b₁ + 1) % 2 = 1
    · exact binary_no_three_lt0 (by omega) (by omega) (h23.1 hpar) (h34.1 hpar)
    · have hev : (b₁ + 1) % 2 = 0 := by omega
      exact binary_no_three_lt1 (by omega) (by omega) (h23.2 hev) (h34.2 hev)
  · have hb2_eq : b₂ = b₁ := by omega
    have h12 := blockH_lt_order hb1_ge1 hp12 rfl hb2_eq
    have hb3_gt : b₁ < b₃ := by
      by_cases hle : b₃ ≤ b₁
      · exfalso
        have hb3_eq : b₃ = b₁ := by omega
        have h23 := blockH_lt_order hb1_ge1 hp23 hb2_eq hb3_eq
        by_cases hpar : b₁ % 2 = 1
        · exact binary_no_three_lt0 (by omega) (by omega) (h12.1 hpar) (h23.1 hpar)
        · have hev : b₁ % 2 = 0 := by omega
          exact binary_no_three_lt1 (by omega) (by omega) (h12.2 hev) (h23.2 hev)
      · omega
    have hna1 : (hBijection.toFun p₁).natAbs < 10 ^ b₁ := natAbs_lt_of_blockOfH_le (Nat.le_refl b₁)
    have hna2 : (hBijection.toFun p₂).natAbs < 10 ^ b₁ := natAbs_lt_of_blockOfH_le (by omega)
    have hnd : d.natAbs < 2 * 10 ^ b₁ := by omega
    have hpow : 10 ^ (b₁ + 1) = 10 ^ b₁ * 10 := Nat.pow_succ 10 b₁
    have hb3_le : b₃ ≤ b₁ + 1 := blockOfH_le_of_natAbs_lt (by omega)
    have hb4_le : b₄ ≤ b₁ + 1 := blockOfH_le_of_natAbs_lt (by omega)
    have hb3_eq : b₃ = b₁ + 1 := by omega
    have hb4_eq : b₄ = b₁ + 1 := by omega
    have h34 := blockH_lt_order (by omega) hp34 hb3_eq hb4_eq
    by_cases hpar : b₁ % 2 = 1
    · have hev : (b₁ + 1) % 2 = 0 := by omega
      exact flip_no_four_01 (by omega) (by omega) (by omega) (h12.1 hpar) (h34.2 hev)
    · have hev : b₁ % 2 = 0 := by omega
      have hodd : (b₁ + 1) % 2 = 1 := by omega
      exact flip_no_four_10 (by omega) (by omega) (by omega) (h12.2 hev) (h34.1 hodd)

/-! ## Section 5: Theorem 1 — Symmetric-Flush Parity Interleaving Bijection `f : ℕ ≃ ℤ` -/

def oddSeq (m : Nat) : Int := 2 * hBijection.toFun m + 1

theorem oddSeq_emod (m : Nat) : oddSeq m % 2 = 1 := by
  unfold oddSeq; omega

theorem oddSeq_inj {m₁ m₂ : Nat} (h : oddSeq m₁ = oddSeq m₂) : m₁ = m₂ := by
  unfold oddSeq at h
  exact hBijection.injective (by omega)

def radiusF : Nat → Nat
  | 0 => 10 * ((oddSeq 0).natAbs + 1)
  | m + 1 => 10 * (radiusF m + (oddSeq m).natAbs + (oddSeq (m + 1)).natAbs + 1)

theorem radiusF_ge_abs_plus (m : Nat) : radiusF m ≥ (oddSeq m).natAbs + 10 * (m + 1) := by
  induction m with
  | zero =>
    unfold radiusF; omega
  | succ m ih =>
    unfold radiusF; omega

def inAF (m : Nat) (x : Int) : Bool :=
  (x % 2 == 0) && decide ((x - oddSeq m).natAbs ≤ radiusF m)

def inBF (m : Nat) (x : Int) : Bool :=
  inAF m x && match m with
    | 0 => true
    | k + 1 => !(inAF k x)

theorem inAF_step {m : Nat} {x : Int} (h : inAF m x = true) : inAF (m + 1) x = true := by
  unfold inAF at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  unfold radiusF
  omega

theorem inAF_mono {m₁ m₂ : Nat} {x : Int} (hle : m₁ ≤ m₂) (h : inAF m₁ x = true) :
    inAF m₂ x = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact inAF_step ih

theorem inAF_reflect {m : Nat} {x : Int} (h : inAF m x = true) :
    inAF m (2 * oddSeq m - x) = true := by
  unfold inAF at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  refine ⟨by omega, ?_⟩
  have habs : (2 * oddSeq m - x - oddSeq m).natAbs = (x - oddSeq m).natAbs := by omega
  rw [habs]
  exact h.2

theorem inAF_cover {x : Int} (hev : x % 2 = 0) : inAF x.natAbs x = true := by
  unfold inAF
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨hev, ?_⟩
  have hge := radiusF_ge_abs_plus x.natAbs
  omega

def rawBF (m : Nat) : List Int :=
  (intRange (oddSeq m - (radiusF m : Int)) (oddSeq m + (radiusF m : Int))).filter (inBF m)

def blockBF (m : Nat) : List Int :=
  isort (if m % 2 = 0 then lt0Bool else lt1Bool) (rawBF m)

def stageF (m : Nat) : List Int :=
  blockBF m ++ [oddSeq m]

theorem mem_rawBF {m : Nat} {x : Int} : x ∈ rawBF m ↔ inBF m x = true := by
  unfold rawBF
  rw [List.mem_filter, mem_intRange]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    unfold inBF inAF at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    omega

theorem mem_blockBF {m : Nat} {x : Int} : x ∈ blockBF m ↔ inBF m x = true := by
  unfold blockBF
  rw [mem_isort, mem_rawBF]

theorem blockBF_even {m : Nat} {x : Int} (h : x ∈ blockBF m) : x % 2 = 0 := by
  rw [mem_blockBF] at h
  unfold inBF inAF at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem nodup_rawBF (m : Nat) : (rawBF m).Nodup :=
  nodup_filter _ (nodup_intRange _ _)

theorem nodup_blockBF (m : Nat) : (blockBF m).Nodup :=
  nodup_isort _ _ (nodup_rawBF m)

theorem nodup_stageF (m : Nat) : (stageF m).Nodup := by
  unfold stageF
  apply nodup_append_disjoint (nodup_blockBF m) (by simp)
  intro x hmem hsing
  rw [List.mem_singleton] at hsing
  subst hsing
  have hev := blockBF_even hmem
  have hodd := oddSeq_emod m
  omega

theorem stageF_pos (m : Nat) : (stageF m).length ≥ 1 := by
  unfold stageF; simp

/-- Find the least `m ≤ bound` satisfying `p m = true` (starting from `cur`). -/
def firstTrue (p : Nat → Bool) (cur bound : Nat) : Nat :=
  if h : cur < bound then
    if p cur then cur else firstTrue p (cur + 1) bound
  else cur
termination_by bound - cur
decreasing_by omega

theorem firstTrue_eq_unfold (p : Nat → Bool) (cur bound : Nat) :
    firstTrue p cur bound = if cur < bound then (if p cur then cur else firstTrue p (cur + 1) bound) else cur := by
  rw [firstTrue.eq_def]
  simp only [dite_eq_ite]

theorem firstTrue_spec (p : Nat → Bool) (cur bound : Nat)
    (hle : cur ≤ bound) (hbd : p bound = true)
    (hprev : ∀ k, k < cur → p k = false) :
    p (firstTrue p cur bound) = true ∧ ∀ k, k < firstTrue p cur bound → p k = false := by
  rw [firstTrue_eq_unfold]
  by_cases hlt : cur < bound
  · simp only [hlt, ↓reduceIte]
    cases hpc : p cur
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply firstTrue_spec p (cur + 1) bound (by omega) hbd
      intro k hk
      by_cases hkeq : k = cur
      · subst hkeq; exact hpc
      · exact hprev k (by omega)
    · simp only [↓reduceIte]
      exact ⟨hpc, hprev⟩
  · simp only [hlt, ↓reduceIte]
    have heq : cur = bound := by omega
    subst heq
    exact ⟨hbd, hprev⟩
termination_by bound - cur
decreasing_by omega

def blockOfF (x : Int) : Nat :=
  if x % 2 = 0 then
    firstTrue (fun m => inAF m x) 0 x.natAbs
  else
    hBijection.invFun (x / 2)

theorem mem_stageF_blockOfF (x : Int) : x ∈ stageF (blockOfF x) := by
  unfold stageF blockOfF
  by_cases hev : x % 2 = 0
  · simp only [hev, ↓reduceIte, List.mem_append]
    left
    rw [mem_blockBF]
    have hspec := firstTrue_spec (fun m => inAF m x) 0 x.natAbs (Nat.zero_le _) (inAF_cover hev) (by intro k hk; omega)
    let m := firstTrue (fun m => inAF m x) 0 x.natAbs
    change inBF m x = true
    unfold inBF
    cases hm : m with
    | zero =>
      simp only [Bool.and_true]
      rw [← hm]; exact hspec.1
    | succ k =>
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, ?_⟩
      · rw [← hm]; exact hspec.1
      · exact hspec.2 k (by omega)
  · simp only [hev, ↓reduceIte, List.mem_append, List.mem_singleton]
    right
    unfold oddSeq
    rw [hBijection.right_inv]
    omega

theorem stageF_disjoint (m₁ m₂ : Nat) (x : Int) (h₁ : x ∈ stageF m₁) (h₂ : x ∈ stageF m₂) :
    m₁ = m₂ := by
  unfold stageF at h₁ h₂
  rw [List.mem_append, List.mem_singleton] at h₁ h₂
  rcases h₁ with hb₁ | rfl
  · rcases h₂ with hb₂ | rfl
    · rw [mem_blockBF] at hb₁ hb₂
      unfold inBF at hb₁ hb₂
      by_cases hlt : m₁ < m₂
      · cases hm₂ : m₂ with
        | zero => omega
        | succ k =>
          rw [hm₂] at hb₂
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb₁ hb₂
          have hle : m₁ ≤ k := by omega
          have hcontra := inAF_mono hle hb₁.1
          rw [hcontra] at hb₂
          exact absurd hb₂.2 (by decide)
      · by_cases hgt : m₂ < m₁
        · cases hm₁ : m₁ with
          | zero => omega
          | succ k =>
            rw [hm₁] at hb₁
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb₁ hb₂
            have hle : m₂ ≤ k := by omega
            have hcontra := inAF_mono hle hb₂.1
            rw [hcontra] at hb₁
            exact absurd hb₁.2 (by decide)
        · omega
    · have := blockBF_even hb₁; have := oddSeq_emod m₂; omega
  · rcases h₂ with hb₂ | heq
    · have := blockBF_even hb₂; have := oddSeq_emod m₁; omega
    · exact oddSeq_inj heq

def fBijection : Bijection Nat Int :=
  concatBijection stageF blockOfF stageF_pos nodup_stageF mem_stageF_blockOfF stageF_disjoint

theorem blockOfF_oddSeq (m : Nat) : blockOfF (oddSeq m) = m := by
  have h1 : oddSeq m ∈ stageF m := by simp [stageF]
  have h2 : oddSeq m ∈ stageF (blockOfF (oddSeq m)) := mem_stageF_blockOfF (oddSeq m)
  exact stageF_disjoint _ _ _ h2 h1

theorem blockOfF_le_of_inAF {m : Nat} {x : Int} (h : inAF m x = true) : blockOfF x ≤ m := by
  by_cases hle : blockOfF x ≤ m
  · exact hle
  · exfalso
    have hmem := mem_stageF_blockOfF x
    unfold stageF at hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    have hev : x % 2 = 0 := by
      unfold inAF at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    rcases hmem with hb | hodd
    · rw [mem_blockBF] at hb
      cases hm : blockOfF x with
      | zero => omega
      | succ k =>
        rw [hm] at hb
        unfold inBF at hb
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
        have hcontra := inAF_mono (by omega : m ≤ k) h
        rw [hcontra] at hb
        exact absurd hb.2 (by decide)
    · have := oddSeq_emod (blockOfF x); rw [← hodd] at this; omega

theorem inAF_of_even_blockOfF_le {m : Nat} {x : Int} (hev : x % 2 = 0) (hle : blockOfF x ≤ m) :
    inAF m x = true := by
  have hmem := mem_stageF_blockOfF x
  unfold stageF at hmem
  rw [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hb | hodd
  · rw [mem_blockBF] at hb
    unfold inBF at hb
    simp only [Bool.and_eq_true] at hb
    exact inAF_mono hle hb.1
  · have := oddSeq_emod (blockOfF x); rw [← hodd] at this; omega

theorem idxOf_append_left {x : Int} {l₁ l₂ : List Int} (h : x ∈ l₁) :
    idxOf x (l₁ ++ l₂) = idxOf x l₁ := by
  induction l₁ with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.cons_append]
    unfold idxOf
    by_cases hxy : x = y
    · subst hxy; simp
    · have hf : (x == y) = false := by simp [hxy]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_cons] at h
      rcases h with rfl | hys
      · exact absurd rfl hxy
      · rw [ih hys]

theorem idxOf_append_right {x : Int} {l₁ l₂ : List Int} (h : x ∉ l₁) :
    idxOf x (l₁ ++ l₂) = l₁.length + idxOf x l₂ := by
  induction l₁ with
  | nil => simp
  | cons y ys ih =>
    have hxy : x ≠ y := fun heq => h (by simp [heq])
    have hf : (x == y) = false := by simp [hxy]
    simp only [List.cons_append, idxOf, hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih (fun hm => h (List.mem_cons_of_mem y hm))]
    omega

theorem even_before_oddSeq_iff (i j : Nat) (m : Nat)
    (heven : fBijection.toFun i % 2 = 0) (hodd : fBijection.toFun j = oddSeq m) :
    i < j ↔ blockOfF (fBijection.toFun i) ≤ m := by
  have hord := concat_lt_iff stageF blockOfF stageF_pos nodup_stageF mem_stageF_blockOfF stageF_disjoint i j
  change i < j ↔ blockOfF (fBijection.toFun i) < blockOfF (fBijection.toFun j) ∨
    (blockOfF (fBijection.toFun i) = blockOfF (fBijection.toFun j) ∧
     idxOf (fBijection.toFun i) (stageF (blockOfF (fBijection.toFun i))) <
     idxOf (fBijection.toFun j) (stageF (blockOfF (fBijection.toFun j)))) at hord
  rw [hodd, blockOfF_oddSeq] at hord
  rw [hord]
  constructor
  · intro h
    rcases h with hlt | ⟨heq, _⟩ <;> omega
  · intro hle
    by_cases hlt : blockOfF (fBijection.toFun i) < m
    · exact Or.inl hlt
    · have heq : blockOfF (fBijection.toFun i) = m := by omega
      right
      refine ⟨heq, ?_⟩
      have hx_stage : fBijection.toFun i ∈ stageF m := by rw [← heq]; exact mem_stageF_blockOfF _
      unfold stageF at hx_stage
      rw [List.mem_append, List.mem_singleton] at hx_stage
      have hx_b : fBijection.toFun i ∈ blockBF m := by
        rcases hx_stage with hb | ho
        · exact hb
        · have := oddSeq_emod m; rw [← ho] at this; omega
      have hnot : oddSeq m ∉ blockBF m := by
        intro hm
        have := blockBF_even hm; have := oddSeq_emod m; omega
      rw [heq]
      unfold stageF
      rw [idxOf_append_left hx_b, idxOf_append_right hnot]
      have := idxOf_lt_length hx_b
      omega

theorem blockBF_pairwise_lt0 {m : Nat} (hev : m % 2 = 0) :
    (blockBF m).Pairwise lt0 := by
  unfold blockBF
  simp only [hev, ↓reduceIte]
  exact pairwise_isort lt0Bool (fun _ _ h => lt0_total h) (fun _ _ _ => lt0_trans) _ (nodup_rawBF m)

theorem blockBF_pairwise_lt1 {m : Nat} (hodd : m % 2 = 1) :
    (blockBF m).Pairwise lt1 := by
  unfold blockBF
  have hne : m % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact pairwise_isort lt1Bool (fun _ _ h => lt1_total h) (fun _ _ _ => lt1_trans) _ (nodup_rawBF m)

theorem blockBF_lt_order {m i j : Nat} (hij : i < j)
    (hi_ev : fBijection.toFun i % 2 = 0) (hj_ev : fBijection.toFun j % 2 = 0)
    (hi : blockOfF (fBijection.toFun i) = m) (hj : blockOfF (fBijection.toFun j) = m) :
    (m % 2 = 0 → lt0 (fBijection.toFun i) (fBijection.toFun j)) ∧
    (m % 2 = 1 → lt1 (fBijection.toFun i) (fBijection.toFun j)) := by
  have hord := (concat_lt_iff stageF blockOfF stageF_pos nodup_stageF mem_stageF_blockOfF stageF_disjoint i j).mp hij
  change blockOfF (fBijection.toFun i) < blockOfF (fBijection.toFun j) ∨
    (blockOfF (fBijection.toFun i) = blockOfF (fBijection.toFun j) ∧
     idxOf (fBijection.toFun i) (stageF (blockOfF (fBijection.toFun i))) <
     idxOf (fBijection.toFun j) (stageF (blockOfF (fBijection.toFun j)))) at hord
  rw [hi, hj] at hord
  have hidx_lt : idxOf (fBijection.toFun i) (stageF m) < idxOf (fBijection.toFun j) (stageF m) := by
    rcases hord with h | ⟨_, h⟩
    · omega
    · exact h
  have hxi : fBijection.toFun i ∈ blockBF m := by
    have hm := mem_stageF_blockOfF (fBijection.toFun i)
    rw [hi] at hm; unfold stageF at hm; rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · have := oddSeq_emod m; rw [← h] at this; omega
  have hxj : fBijection.toFun j ∈ blockBF m := by
    have hm := mem_stageF_blockOfF (fBijection.toFun j)
    rw [hj] at hm; unfold stageF at hm; rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · have := oddSeq_emod m; rw [← h] at this; omega
  unfold stageF at hidx_lt
  rw [idxOf_append_left hxi, idxOf_append_left hxj] at hidx_lt
  have hgi := getElem_idxOf hxi
  have hgj := getElem_idxOf hxj
  constructor
  · intro hev
    have hp := pairwise_getElem_of_lt (blockBF m) (blockBF_pairwise_lt0 hev)
      (idxOf (fBijection.toFun i) (blockBF m)) (idxOf (fBijection.toFun j) (blockBF m))
      (idxOf_lt_length hxi) (idxOf_lt_length hxj) hidx_lt
    rwa [hgi, hgj] at hp
  · intro hodd
    have hp := pairwise_getElem_of_lt (blockBF m) (blockBF_pairwise_lt1 hodd)
      (idxOf (fBijection.toFun i) (blockBF m)) (idxOf (fBijection.toFun j) (blockBF m))
      (idxOf_lt_length hxi) (idxOf_lt_length hxj) hidx_lt
    rwa [hgi, hgj] at hp

/-- **Theorem 1a**: `fBijection` avoids ALL monotone `(even, odd, even)` 3-APs. -/
theorem fBijection_no_eoe_3ap : ¬ HasMonotoneEOE3AP fBijection.toFun := by
  rintro ⟨i₀, i₁, i₂, d, h01, h12, _, he0, ho1, he2, hap1, hap2⟩
  let m := hBijection.invFun (fBijection.toFun i₁ / 2)
  have h1_odd : fBijection.toFun i₁ = oddSeq m := by
    unfold oddSeq; rw [hBijection.right_inv]; omega
  have hle0 : blockOfF (fBijection.toFun i₀) ≤ m :=
    (even_before_oddSeq_iff i₀ i₁ m he0 h1_odd).mp h01
  have hin0 : inAF m (fBijection.toFun i₀) = true := inAF_of_even_blockOfF_le he0 hle0
  have h2_refl : fBijection.toFun i₂ = 2 * oddSeq m - fBijection.toFun i₀ := by omega
  have hin2 : inAF m (fBijection.toFun i₂) = true := by
    rw [h2_refl]; exact inAF_reflect hin0
  have hle2 : blockOfF (fBijection.toFun i₂) ≤ m := blockOfF_le_of_inAF hin2
  have h21 : i₂ < i₁ := (even_before_oddSeq_iff i₂ i₁ m he2 h1_odd).mpr hle2
  omega

/-- **Theorem 1b**: `fBijection` avoids ALL monotone 4-APs with odd difference (`2 ∤ d`). -/
theorem fBijection_no_odd_4ap : ¬ HasMonotoneAPMod fBijection.toFun 4 2 := by
  rintro ⟨a, d, idx, hd, hodd, hmono, hap⟩
  let p₀ := idx ⟨0, by omega⟩
  let p₁ := idx ⟨1, by omega⟩
  let p₂ := idx ⟨2, by omega⟩
  let p₃ := idx ⟨3, by omega⟩
  have hp01 : p₀ < p₁ := hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : Nat) < 1 by omega)
  have hp12 : p₁ < p₂ := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (show (1 : Nat) < 2 by omega)
  have hp23 : p₂ < p₃ := hmono ⟨2, by omega⟩ ⟨3, by omega⟩ (show (2 : Nat) < 3 by omega)
  have ha0 : fBijection.toFun p₀ = a := by have h := hap ⟨0, by omega⟩; simp at h; exact h
  have ha1 : fBijection.toFun p₁ = a + d := by have h := hap ⟨1, by omega⟩; simp at h; exact h
  have ha2 : fBijection.toFun p₂ = a + 2 * d := by have h := hap ⟨2, by omega⟩; exact h
  have ha3 : fBijection.toFun p₃ = a + 3 * d := by have h := hap ⟨3, by omega⟩; exact h
  by_cases ha_ev : a % 2 = 0
  · exact fBijection_no_eoe_3ap ⟨p₀, p₁, p₂, d, hp01, hp12, hd, by omega, by omega, by omega, by omega, by omega⟩
  · exact fBijection_no_eoe_3ap ⟨p₁, p₂, p₃, d, hp12, hp23, hd, by omega, by omega, by omega, by omega, by omega⟩

private theorem radiusF_dist_step (x y o₁ o₂ : Int) (r₁ : Nat)
    (hx : (x - o₁).natAbs ≤ r₁) (hy : (y - o₁).natAbs ≤ r₁)
    (k : Int) (hk0 : 0 ≤ k) (hk3 : k ≤ 3) :
    ((y + k * (y - x)) - o₂).natAbs ≤ 10 * (r₁ + o₁.natAbs + o₂.natAbs + 1) := by
  have hmul : (k * (y - x)).natAbs ≤ 3 * (2 * r₁) := by
    have hkna : k.natAbs ≤ 3 := by omega
    have hdy : (y - x).natAbs ≤ 2 * r₁ := by omega
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hkna hdy
  omega

private theorem ap_ne12 {a d : Int} (hd : d ≠ 0) : a + d ≠ a + 2 * d := by omega
private theorem ap_ne23 {a d : Int} (hd : d ≠ 0) : a + 2 * d ≠ a + 3 * d := by omega
private theorem ap_diff234 (a d : Int) : (a + 4 * d) - (a + 3 * d) = (a + 3 * d) - (a + 2 * d) := by omega
private theorem ap_diff123 (a d : Int) : (a + 3 * d) - (a + 2 * d) = (a + 2 * d) - (a + d) := by omega
private theorem ap_diff13 (a d : Int) : (a + 3 * d) - (a + d) = 2 * ((a + 2 * d) - (a + d)) := by omega
private theorem ap_diff43 (a d : Int) : (a + 4 * d) - (a + 3 * d) = (a + 2 * d) - (a + d) := by omega
private theorem ap_eq2_from01 (a d : Int) : a + 2 * d = (a + d) + 1 * ((a + d) - a) := by omega
private theorem ap_eq3_from01 (a d : Int) : a + 3 * d = (a + d) + 2 * ((a + d) - a) := by omega
private theorem ap_eq4_from01 (a d : Int) : a + 4 * d = (a + d) + 3 * ((a + d) - a) := by omega
private theorem ap_eq3_from12 (a d : Int) : a + 3 * d = (a + 2 * d) + 1 * ((a + 2 * d) - (a + d)) := by omega
private theorem ap_eq4_from12 (a d : Int) : a + 4 * d = (a + 2 * d) + 2 * ((a + 2 * d) - (a + d)) := by omega
private theorem nat_mod2_one {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 := by omega
private theorem nat_mod2_succ_one {n : Nat} (h : n % 2 = 0) : (n + 1) % 2 = 1 := by omega
private theorem nat_mod2_succ_zero {n : Nat} (h : n % 2 = 1) : (n + 1) % 2 = 0 := by omega

/-- **Theorem 1c**: `fBijection` avoids ALL monotone 5-APs of any nonzero difference. -/
theorem fBijection_no_5ap : ¬ HasMonotoneAP fBijection.toFun 5 := by
  rintro ⟨a, d, idx, hd, hmono, hap⟩
  by_cases hd_odd : d % 2 ≠ 0
  · refine fBijection_no_odd_4ap ⟨a, d, fun i => idx ⟨i.val, by omega⟩, hd, hd_odd, ?_, ?_⟩
    · intro i j hij; exact hmono ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    · intro i; exact hap ⟨i.val, by omega⟩
  · have hd_ev : d % 2 = 0 := by omega
    by_cases ha_odd : a % 2 = 1
    · refine exists_five_ap_free_int ⟨a / 2, d / 2,
        fun i => blockOfF (fBijection.toFun (idx i)), by omega, ?_, ?_⟩
      · intro i j hij
        have hlt := hmono i j hij
        have hord := (concat_lt_iff stageF blockOfF stageF_pos nodup_stageF mem_stageF_blockOfF stageF_disjoint (idx i) (idx j)).mp hlt
        change blockOfF (fBijection.toFun (idx i)) < blockOfF (fBijection.toFun (idx j)) ∨
          (blockOfF (fBijection.toFun (idx i)) = blockOfF (fBijection.toFun (idx j)) ∧ _) at hord
        have hi_odd : fBijection.toFun (idx i) % 2 = 1 := by
          rw [hap i]
          have hd2 : d = 2 * (d / 2) := by omega
          rw [hd2, ← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc]
          omega
        have hj_odd : fBijection.toFun (idx j) % 2 = 1 := by
          rw [hap j]
          have hd2 : d = 2 * (d / 2) := by omega
          rw [hd2, ← Int.mul_assoc, Int.mul_comm (j.val : Int) 2, Int.mul_assoc]
          omega
        have hfi : fBijection.toFun (idx i) = oddSeq (blockOfF (fBijection.toFun (idx i))) := by
          have hm := mem_stageF_blockOfF (fBijection.toFun (idx i))
          unfold stageF at hm; rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with hb | ho
          · have := blockBF_even hb; omega
          · exact ho
        have hfj : fBijection.toFun (idx j) = oddSeq (blockOfF (fBijection.toFun (idx j))) := by
          have hm := mem_stageF_blockOfF (fBijection.toFun (idx j))
          unfold stageF at hm; rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with hb | ho
          · have := blockBF_even hb; omega
          · exact ho
        rcases hord with hblt | ⟨hbeq, _⟩
        · exact hblt
        · have heq_val : fBijection.toFun (idx i) = fBijection.toFun (idx j) := by
            rw [hfi, hfj, hbeq]
          have := fBijection.injective heq_val
          omega
      · intro i
        have hi_odd : fBijection.toFun (idx i) % 2 = 1 := by
          rw [hap i]
          have hd2 : d = 2 * (d / 2) := by omega
          rw [hd2, ← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc]
          omega
        have hfi : fBijection.toFun (idx i) = oddSeq (blockOfF (fBijection.toFun (idx i))) := by
          have hm := mem_stageF_blockOfF (fBijection.toFun (idx i))
          unfold stageF at hm; rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with hb | ho
          · have := blockBF_even hb; omega
          · exact ho
        unfold oddSeq at hfi
        have hi_ap := hap i
        have hd2 : d = 2 * (d / 2) := by omega
        have ha2 : a = 2 * (a / 2) + 1 := by omega
        have hcomb : a + (i.val : Int) * d = 2 * (a / 2 + (i.val : Int) * (d / 2)) + 1 := by
          calc a + (i.val : Int) * d
              = (2 * (a / 2) + 1) + (i.val : Int) * (2 * (d / 2)) := by rw [← ha2, ← hd2]
            _ = (2 * (a / 2) + 1) + 2 * ((i.val : Int) * (d / 2)) := by
                rw [← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc]
            _ = 2 * (a / 2 + (i.val : Int) * (d / 2)) + 1 := by rw [Int.mul_add]; omega
        dsimp only
        omega
    · have ha_ev : a % 2 = 0 := by omega
      let p₀ := idx ⟨0, by omega⟩
      let p₁ := idx ⟨1, by omega⟩
      let p₂ := idx ⟨2, by omega⟩
      let p₃ := idx ⟨3, by omega⟩
      let p₄ := idx ⟨4, by omega⟩
      have hp01 : p₀ < p₁ := hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : Nat) < 1 by omega)
      have hp12 : p₁ < p₂ := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (show (1 : Nat) < 2 by omega)
      have hp23 : p₂ < p₃ := hmono ⟨2, by omega⟩ ⟨3, by omega⟩ (show (2 : Nat) < 3 by omega)
      have hp34 : p₃ < p₄ := hmono ⟨3, by omega⟩ ⟨4, by omega⟩ (show (3 : Nat) < 4 by omega)
      have ha0 : fBijection.toFun p₀ = a := by have h := hap ⟨0, by omega⟩; simp at h; exact h
      have ha1 : fBijection.toFun p₁ = a + d := by have h := hap ⟨1, by omega⟩; simp at h; exact h
      have ha2 : fBijection.toFun p₂ = a + 2 * d := by have h := hap ⟨2, by omega⟩; exact h
      have ha3 : fBijection.toFun p₃ = a + 3 * d := by have h := hap ⟨3, by omega⟩; exact h
      have ha4 : fBijection.toFun p₄ = a + 4 * d := by have h := hap ⟨4, by omega⟩; exact h
      have hev0 : fBijection.toFun p₀ % 2 = 0 := by rw [ha0]; exact ha_ev
      have hev1 : fBijection.toFun p₁ % 2 = 0 := by rw [ha1]; omega
      have hev2 : fBijection.toFun p₂ % 2 = 0 := by rw [ha2]; omega
      have hev3 : fBijection.toFun p₃ % 2 = 0 := by rw [ha3]; omega
      have hev4 : fBijection.toFun p₄ % 2 = 0 := by rw [ha4]; omega
      let b₀ := blockOfF (fBijection.toFun p₀)
      let b₁ := blockOfF (fBijection.toFun p₁)
      let b₂ := blockOfF (fBijection.toFun p₂)
      let b₃ := blockOfF (fBijection.toFun p₃)
      let b₄ := blockOfF (fBijection.toFun p₄)
      have hb_mono : ∀ {u v : Nat}, u < v → blockOfF (fBijection.toFun u) ≤ blockOfF (fBijection.toFun v) := by
        intro u v huv
        have h := (concat_lt_iff stageF blockOfF stageF_pos nodup_stageF mem_stageF_blockOfF stageF_disjoint u v).mp huv
        change blockOfF (fBijection.toFun u) < blockOfF (fBijection.toFun v) ∨
          (blockOfF (fBijection.toFun u) = blockOfF (fBijection.toFun v) ∧ _) at h
        rcases h with hlt | ⟨heq, _⟩
        · exact Nat.le_of_lt hlt
        · exact Nat.le_of_eq heq
      have hb01 : b₀ ≤ b₁ := hb_mono hp01
      have hb12 : b₁ ≤ b₂ := hb_mono hp12
      have hb23 : b₂ ≤ b₃ := hb_mono hp23
      have hb34 : b₃ ≤ b₄ := hb_mono hp34
      have hin_next : ∀ (m : Nat) (x : Int), x % 2 = 0 → (x - oddSeq (m + 1)).natAbs ≤ radiusF (m + 1) →
          blockOfF x ≤ m + 1 := by
        intro m x hxe hbd
        apply blockOfF_le_of_inAF
        unfold inAF; simp [hxe, hbd]
      by_cases hlt : b₁ < b₂
      · have hin0 := inAF_of_even_blockOfF_le hev0 hb01
        have hin1 := inAF_of_even_blockOfF_le hev1 (Nat.le_refl b₁)
        unfold inAF at hin0 hin1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin0 hin1
        have hr_next : radiusF (b₁ + 1) = 10 * (radiusF b₁ + (oddSeq b₁).natAbs + (oddSeq (b₁ + 1)).natAbs + 1) := rfl
        have hb2_le : b₂ ≤ b₁ + 1 := by
          apply hin_next b₁ (fBijection.toFun p₂) hev2
          rw [hr_next]
          have h2eq : fBijection.toFun p₂ = fBijection.toFun p₁ + 1 * (fBijection.toFun p₁ - fBijection.toFun p₀) := by
            rw [ha0, ha1, ha2]; exact ap_eq2_from01 a d
          rw [h2eq]
          exact radiusF_dist_step _ _ (oddSeq b₁) (oddSeq (b₁ + 1)) (radiusF b₁) hin0.2 hin1.2 1 (by decide) (by decide)
        have hb3_le : b₃ ≤ b₁ + 1 := by
          apply hin_next b₁ (fBijection.toFun p₃) hev3
          rw [hr_next]
          have h3eq : fBijection.toFun p₃ = fBijection.toFun p₁ + 2 * (fBijection.toFun p₁ - fBijection.toFun p₀) := by
            rw [ha0, ha1, ha3]; exact ap_eq3_from01 a d
          rw [h3eq]
          exact radiusF_dist_step _ _ (oddSeq b₁) (oddSeq (b₁ + 1)) (radiusF b₁) hin0.2 hin1.2 2 (by decide) (by decide)
        have hb4_le : b₄ ≤ b₁ + 1 := by
          apply hin_next b₁ (fBijection.toFun p₄) hev4
          rw [hr_next]
          have h4eq : fBijection.toFun p₄ = fBijection.toFun p₁ + 3 * (fBijection.toFun p₁ - fBijection.toFun p₀) := by
            rw [ha0, ha1, ha4]; exact ap_eq4_from01 a d
          rw [h4eq]
          exact radiusF_dist_step _ _ (oddSeq b₁) (oddSeq (b₁ + 1)) (radiusF b₁) hin0.2 hin1.2 3 (by decide) (by decide)
        have hb2_eq : b₂ = b₁ + 1 := Nat.le_antisymm hb2_le hlt
        have hb3_eq : b₃ = b₁ + 1 := Nat.le_antisymm hb3_le (Nat.le_trans hlt hb23)
        have hb4_eq : b₄ = b₁ + 1 := Nat.le_antisymm hb4_le (Nat.le_trans hlt (Nat.le_trans hb23 hb34))
        have h23 := blockBF_lt_order hp23 hev2 hev3 hb2_eq hb3_eq
        have h34 := blockBF_lt_order hp34 hev3 hev4 hb3_eq hb4_eq
        have h23_ne : fBijection.toFun p₂ ≠ fBijection.toFun p₃ := by rw [ha2, ha3]; exact ap_ne23 hd
        have h234_ap : fBijection.toFun p₄ - fBijection.toFun p₃ = fBijection.toFun p₃ - fBijection.toFun p₂ := by
          rw [ha2, ha3, ha4]; exact ap_diff234 a d
        by_cases hpar : (b₁ + 1) % 2 = 0
        · exact binary_no_three_lt0 h23_ne h234_ap (h23.1 hpar) (h34.1 hpar)
        · exact binary_no_three_lt1 h23_ne h234_ap (h23.2 (nat_mod2_one hpar)) (h34.2 (nat_mod2_one hpar))
      · have hb2_eq : b₂ = b₁ := Nat.le_antisymm (Nat.le_of_not_lt hlt) hb12
        have h12 := blockBF_lt_order hp12 hev1 hev2 rfl hb2_eq
        have h12_ne : fBijection.toFun p₁ ≠ fBijection.toFun p₂ := by rw [ha1, ha2]; exact ap_ne12 hd
        have h123_ap : fBijection.toFun p₃ - fBijection.toFun p₂ = fBijection.toFun p₂ - fBijection.toFun p₁ := by
          rw [ha1, ha2, ha3]; exact ap_diff123 a d
        have hb3_gt : b₁ < b₃ := by
          by_cases hle : b₃ ≤ b₁
          · exfalso
            have hb3_eq : b₃ = b₁ := Nat.le_antisymm hle (Nat.le_trans hb12 hb23)
            have h23 := blockBF_lt_order hp23 hev2 hev3 hb2_eq hb3_eq
            by_cases hpar : b₁ % 2 = 0
            · exact binary_no_three_lt0 h12_ne h123_ap (h12.1 hpar) (h23.1 hpar)
            · exact binary_no_three_lt1 h12_ne h123_ap (h12.2 (nat_mod2_one hpar)) (h23.2 (nat_mod2_one hpar))
          · exact Nat.lt_of_not_le hle
        have hin1 := inAF_of_even_blockOfF_le hev1 (Nat.le_refl b₁)
        have hin2 := inAF_of_even_blockOfF_le hev2 (Nat.le_of_eq hb2_eq)
        unfold inAF at hin1 hin2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin1 hin2
        have hr_next : radiusF (b₁ + 1) = 10 * (radiusF b₁ + (oddSeq b₁).natAbs + (oddSeq (b₁ + 1)).natAbs + 1) := rfl
        have hb3_le : b₃ ≤ b₁ + 1 := by
          apply hin_next b₁ (fBijection.toFun p₃) hev3
          rw [hr_next]
          have h3eq : fBijection.toFun p₃ = fBijection.toFun p₂ + 1 * (fBijection.toFun p₂ - fBijection.toFun p₁) := by
            rw [ha1, ha2, ha3]; exact ap_eq3_from12 a d
          rw [h3eq]
          exact radiusF_dist_step _ _ (oddSeq b₁) (oddSeq (b₁ + 1)) (radiusF b₁) hin1.2 hin2.2 1 (by decide) (by decide)
        have hb4_le : b₄ ≤ b₁ + 1 := by
          apply hin_next b₁ (fBijection.toFun p₄) hev4
          rw [hr_next]
          have h4eq : fBijection.toFun p₄ = fBijection.toFun p₂ + 2 * (fBijection.toFun p₂ - fBijection.toFun p₁) := by
            rw [ha1, ha2, ha4]; exact ap_eq4_from12 a d
          rw [h4eq]
          exact radiusF_dist_step _ _ (oddSeq b₁) (oddSeq (b₁ + 1)) (radiusF b₁) hin1.2 hin2.2 2 (by decide) (by decide)
        have hb3_eq : b₃ = b₁ + 1 := Nat.le_antisymm hb3_le hb3_gt
        have hb4_eq : b₄ = b₁ + 1 := Nat.le_antisymm hb4_le (Nat.le_trans hb3_gt hb34)
        have h34 := blockBF_lt_order hp34 hev3 hev4 hb3_eq hb4_eq
        have h31_eq : fBijection.toFun p₃ - fBijection.toFun p₁ = 2 * (fBijection.toFun p₂ - fBijection.toFun p₁) := by
          rw [ha1, ha2, ha3]; exact ap_diff13 a d
        have h43_eq : fBijection.toFun p₄ - fBijection.toFun p₃ = fBijection.toFun p₂ - fBijection.toFun p₁ := by
          rw [ha1, ha2, ha3, ha4]; exact ap_diff43 a d
        by_cases hpar : b₁ % 2 = 0
        · exact flip_no_four_01 h12_ne h31_eq h43_eq (h12.1 hpar) (h34.2 (nat_mod2_succ_one hpar))
        · exact flip_no_four_10 h12_ne h31_eq h43_eq (h12.2 (nat_mod2_one hpar)) (h34.1 (nat_mod2_succ_zero (nat_mod2_one hpar)))

/-- **Theorem 1 (Combined)**: Explicit bijection `f : ℕ ≃ ℤ` simultaneously avoiding
    monotone `(even, odd, even)` 3-APs, odd-difference 4-APs, and all 5-APs. -/
theorem exists_strong_erdos_195_bijection :
    ∃ f : Bijection Nat Int,
      ¬ HasMonotoneEOE3AP f.toFun ∧
      ¬ HasMonotoneAPMod f.toFun 4 2 ∧
      ¬ HasMonotoneAP f.toFun 5 :=
  ⟨fBijection, fBijection_no_eoe_3ap, fBijection_no_odd_4ap, fBijection_no_5ap⟩

/-! ## Section 6: Theorem 2 — Doubly-Infinite Bijection `g : ℤ ≃ ℤ` -/

def gBijection : Bijection Int Int where
  toFun n :=
    if n ≥ 0 then 2 * fBijection.toFun n.toNat
    else 2 * fBijection.toFun (-1 - n).toNat + 1
  invFun y :=
    if y % 2 = 0 then (fBijection.invFun (y / 2) : Int)
    else -1 - (fBijection.invFun (y / 2) : Int)
  left_inv n := by
    by_cases hn : n ≥ 0
    · simp only [hn, ↓reduceIte]
      have hev : (2 * fBijection.toFun n.toNat) % 2 = 0 := by omega
      have hdiv : (2 * fBijection.toFun n.toNat) / 2 = fBijection.toFun n.toNat := by omega
      simp only [hev, ↓reduceIte, hdiv, fBijection.left_inv]
      omega
    · simp only [hn, ↓reduceIte]
      have hne : (2 * fBijection.toFun (-1 - n).toNat + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * fBijection.toFun (-1 - n).toNat + 1) / 2 = fBijection.toFun (-1 - n).toNat := by omega
      simp only [hne, ↓reduceIte, hdiv, fBijection.left_inv]
      omega
  right_inv y := by
    by_cases hy : y % 2 = 0
    · simp only [hy, ↓reduceIte]
      have hge : (fBijection.invFun (y / 2) : Int) ≥ 0 := by omega
      simp only [hge, ↓reduceIte, Int.toNat_natCast, fBijection.right_inv]
      omega
    · simp only [hy, ↓reduceIte]
      have hlt : ¬ (-1 - (fBijection.invFun (y / 2) : Int) ≥ 0) := by omega
      simp only [hlt, ↓reduceIte]
      have hsub : (-1 - (-1 - (fBijection.invFun (y / 2) : Int))).toNat = fBijection.invFun (y / 2) := by omega
      rw [hsub, fBijection.right_inv]
      omega

theorem gBijection_parity (n : Int) :
    (n ≥ 0 → gBijection.toFun n % 2 = 0) ∧
    (n < 0 → gBijection.toFun n % 2 = 1) := by
  constructor
  · intro hn; unfold gBijection; simp [hn]
  · intro hn
    have hnot : ¬ (n ≥ 0) := by omega
    unfold gBijection; simp [hnot]

/-- **Theorem 2a**: `gBijection : ℤ ≃ ℤ` avoids ALL monotone 3-APs with odd difference (`2 ∤ d`). -/
theorem gBijection_no_odd_3ap : ¬ HasMonotoneAPIntMod gBijection.toFun 3 2 := by
  rintro ⟨a, d, idx, _, hd_odd, hmono, hap⟩
  let p₀ := idx ⟨0, by omega⟩
  let p₁ := idx ⟨1, by omega⟩
  let p₂ := idx ⟨2, by omega⟩
  have h01 : p₀ < p₁ := hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : Nat) < 1 by omega)
  have h12 : p₁ < p₂ := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (show (1 : Nat) < 2 by omega)
  have ha0 : gBijection.toFun p₀ = a := by have h := hap ⟨0, by omega⟩; simp at h; exact h
  have ha1 : gBijection.toFun p₁ = a + d := by have h := hap ⟨1, by omega⟩; simp at h; exact h
  have ha2 : gBijection.toFun p₂ = a + 2 * d := by have h := hap ⟨2, by omega⟩; exact h
  by_cases hp1 : p₁ ≥ 0
  · have hp2 : p₂ ≥ 0 := by omega
    have h1e := (gBijection_parity p₁).1 hp1
    have h2e := (gBijection_parity p₂).1 hp2
    omega
  · have hp0 : p₀ < 0 := by omega
    have h0o := (gBijection_parity p₀).2 hp0
    have h1o := (gBijection_parity p₁).2 (by omega)
    omega

/-- Helper: lift any even-difference monotone `k`-AP in `gBijection` to `fBijection` with difference `±d/2`. -/
theorem gBijection_even_ap_to_f {k : Nat} (hk : k ≥ 1) {a d : Int} {idx : Fin k → Int}
    (_hd : d ≠ 0) (hd_ev : d % 2 = 0)
    (hmono : ∀ i j : Fin k, i < j → idx i < idx j)
    (hap : ∀ i : Fin k, gBijection.toFun (idx i) = a + (i.val : Int) * d) :
    (∃ (a' : Int) (idx' : Fin k → Nat),
      (∀ i j : Fin k, i < j → idx' i < idx' j) ∧
      (∀ i : Fin k, fBijection.toFun (idx' i) = a' + (i.val : Int) * (d / 2))) ∨
    (∃ (a' : Int) (idx' : Fin k → Nat),
      (∀ i j : Fin k, i < j → idx' i < idx' j) ∧
      (∀ i : Fin k, fBijection.toFun (idx' i) = a' + (i.val : Int) * (-(d / 2)))) := by
  by_cases ha_ev : a % 2 = 0
  · left
    have hall_nonneg : ∀ i : Fin k, idx i ≥ 0 := by
      intro i
      by_cases hi : idx i ≥ 0
      · exact hi
      · exfalso
        have ho := (gBijection_parity (idx i)).2 (by omega)
        rw [hap i] at ho
        have hd2 : d = 2 * (d / 2) := by omega
        rw [hd2, ← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc] at ho
        omega
    refine ⟨a / 2, fun i => (idx i).toNat, ?_, ?_⟩
    · intro i j hij
      dsimp only
      have h1 := hmono i j hij
      have h2 := hall_nonneg i
      have h3 := hall_nonneg j
      omega
    · intro i
      dsimp only
      have hi := hall_nonneg i
      have hgi := hap i
      unfold gBijection at hgi
      simp only [hi, ↓reduceIte] at hgi
      have hd2 : d = 2 * (d / 2) := by omega
      have ha2 : a = 2 * (a / 2) := by omega
      have hmul : a + (i.val : Int) * d = 2 * (a / 2 + (i.val : Int) * (d / 2)) := by
        calc a + (i.val : Int) * d
            = 2 * (a / 2) + (i.val : Int) * (2 * (d / 2)) := by rw [← ha2, ← hd2]
          _ = 2 * (a / 2) + 2 * ((i.val : Int) * (d / 2)) := by
              rw [← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc]
          _ = 2 * (a / 2 + (i.val : Int) * (d / 2)) := (Int.mul_add _ _ _).symm
      omega
  · right
    have hall_neg : ∀ i : Fin k, idx i < 0 := by
      intro i
      by_cases hi : idx i < 0
      · exact hi
      · exfalso
        have he := (gBijection_parity (idx i)).1 (by omega)
        rw [hap i] at he
        have hd2 : d = 2 * (d / 2) := by omega
        rw [hd2, ← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc] at he
        omega
    refine ⟨a / 2 + ((k - 1 : Nat) : Int) * (d / 2),
      fun i => (-1 - idx ⟨k - 1 - i.val, by omega⟩).toNat, ?_, ?_⟩
    · intro i j hij
      dsimp only
      have hrev : (⟨k - 1 - j.val, by omega⟩ : Fin k) < ⟨k - 1 - i.val, by omega⟩ := by
        show k - 1 - j.val < k - 1 - i.val; omega
      have h1 := hmono _ _ hrev
      have h2 := hall_neg ⟨k - 1 - j.val, by omega⟩
      have h3 := hall_neg ⟨k - 1 - i.val, by omega⟩
      omega
    · intro i
      dsimp only
      let j : Fin k := ⟨k - 1 - i.val, by omega⟩
      have hj := hall_neg j
      have hnot : ¬ (idx j ≥ 0) := by omega
      have hgj := hap j
      unfold gBijection at hgj
      simp only [hnot, ↓reduceIte] at hgj
      have hd2 : d = 2 * (d / 2) := by omega
      have ha2 : a = 2 * (a / 2) + 1 := by omega
      have hjk : (j.val : Int) = ((k - 1 : Nat) : Int) - (i.val : Int) := by
        show ((k - 1 - i.val : Nat) : Int) = _; omega
      have h1 : a + (j.val : Int) * d =
          2 * (a / 2 + ((k - 1 : Nat) : Int) * (d / 2) + (i.val : Int) * (-(d / 2))) + 1 := by
        rw [hjk, Int.sub_mul, Int.mul_neg]
        have hA : ((k - 1 : Nat) : Int) * d = 2 * (((k - 1 : Nat) : Int) * (d / 2)) := by
          calc ((k - 1 : Nat) : Int) * d
              = ((k - 1 : Nat) : Int) * (2 * (d / 2)) := by rw [← hd2]
            _ = 2 * (((k - 1 : Nat) : Int) * (d / 2)) := by
                rw [← Int.mul_assoc, Int.mul_comm ((k - 1 : Nat) : Int) 2, Int.mul_assoc]
        have hB : (i.val : Int) * d = 2 * ((i.val : Int) * (d / 2)) := by
          calc (i.val : Int) * d
              = (i.val : Int) * (2 * (d / 2)) := by rw [← hd2]
            _ = 2 * ((i.val : Int) * (d / 2)) := by
                rw [← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc]
        rw [hA, hB]
        omega
      change fBijection.toFun (-1 - idx j).toNat = _
      omega

/-- **Theorem 2b**: `gBijection : ℤ ≃ ℤ` avoids ALL monotone 4-APs with `4 ∤ d`. -/
theorem gBijection_no_nondiv4_4ap : ¬ HasMonotoneAPIntMod gBijection.toFun 4 4 := by
  rintro ⟨a, d, idx, hd, hd4, hmono, hap⟩
  by_cases hd2 : d % 2 ≠ 0
  · refine gBijection_no_odd_3ap ⟨a, d, fun i => idx ⟨i.val, by omega⟩, hd, hd2, ?_, ?_⟩
    · intro i j hij; exact hmono ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    · intro i; exact hap ⟨i.val, by omega⟩
  · have hd_ev : d % 2 = 0 := by omega
    rcases gBijection_even_ap_to_f (by omega) hd hd_ev hmono hap with
      ⟨a', idx', hm', ha'⟩ | ⟨a', idx', hm', ha'⟩
    · exact fBijection_no_odd_4ap ⟨a', d / 2, idx', by omega, by omega, hm', ha'⟩
    · exact fBijection_no_odd_4ap ⟨a', -(d / 2), idx', by omega, by omega, hm', ha'⟩

/-- **Theorem 2c**: `gBijection : ℤ ≃ ℤ` avoids ALL monotone 5-APs of any nonzero difference. -/
theorem gBijection_no_5ap : ¬ HasMonotoneAPInt gBijection.toFun 5 := by
  rintro ⟨a, d, idx, hd, hmono, hap⟩
  by_cases hd2 : d % 2 ≠ 0
  · refine gBijection_no_odd_3ap ⟨a, d, fun i => idx ⟨i.val, by omega⟩, hd, hd2, ?_, ?_⟩
    · intro i j hij; exact hmono ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    · intro i; exact hap ⟨i.val, by omega⟩
  · have hd_ev : d % 2 = 0 := by omega
    rcases gBijection_even_ap_to_f (by omega) hd hd_ev hmono hap with
      ⟨a', idx', hm', ha'⟩ | ⟨a', idx', hm', ha'⟩
    · exact fBijection_no_5ap ⟨a', d / 2, idx', by omega, hm', ha'⟩
    · exact fBijection_no_5ap ⟨a', -(d / 2), idx', by omega, hm', ha'⟩

/-- **Theorem 2 (Combined)**: Explicit doubly-infinite bijection `g : ℤ ≃ ℤ` simultaneously
    avoiding odd-difference 3-APs, `(4 ∤ d)` 4-APs, and all 5-APs. -/
theorem exists_strong_doubly_infinite_bijection :
    ∃ g : Bijection Int Int,
      ¬ HasMonotoneAPIntMod g.toFun 3 2 ∧
      ¬ HasMonotoneAPIntMod g.toFun 4 4 ∧
      ¬ HasMonotoneAPInt g.toFun 5 :=
  ⟨gBijection, gBijection_no_odd_3ap, gBijection_no_nondiv4_4ap, gBijection_no_5ap⟩

/-! ## Section 7: Theorem 3 — Lower Bound & Exact Structural Obstructions -/

/-- **Theorem 3c (Lower Bound)**: Every bijection `f : ℕ ≃ ℤ` contains a monotone 3-AP.
    Combined with Theorem 1, this formally certifies `3 ≤ k(ℤ) ≤ 4` for ℕ-indexed enumerations of `ℤ`
    (it says nothing about ℤ-indexed bijections as in Theorem 2). -/
theorem every_perm_int_has_monotone_3ap (f : Bijection Nat Int) :
    HasMonotoneAP f.toFun 3 := by
  let x₀ := f.toFun 0
  let x₁ := f.toFun 1
  let d := x₁ - x₀
  have hd : d ≠ 0 := by
    intro h0
    have heq : f.toFun 0 = f.toFun 1 := by omega
    have := f.injective heq
    omega
  let x₂ := x₀ + 2 * d
  let i₂ := f.invFun x₂
  have hi₂_val : f.toFun i₂ = x₂ := f.right_inv x₂
  have hi₂_ne0 : i₂ ≠ 0 := by
    intro h0; rw [h0] at hi₂_val; omega
  have hi₂_ne1 : i₂ ≠ 1 := by
    intro h1; rw [h1] at hi₂_val; omega
  let idx : Fin 3 → Nat := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | _ => i₂
  refine ⟨x₀, d, idx, hd, ?_, ?_⟩
  · intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hlt : i < j := hij
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show 0 < 1; omega
    · show 0 < i₂; omega
    · show 1 < i₂; omega
  · intro i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => show f.toFun 0 = x₀ + (0 : Int) * d; omega
    | 1 => show f.toFun 1 = x₀ + (1 : Int) * d; omega
    | 2 => show f.toFun i₂ = x₀ + (2 : Int) * d; exact hi₂_val

def listMin (x : Int) : List Int → Int
  | [] => x
  | y :: ys => listMin (if y < x then y else x) ys

def listMax (x : Int) : List Int → Int
  | [] => x
  | y :: ys => listMax (if x < y then y else x) ys

theorem listMin_le : ∀ (acc : Int) (l : List Int),
    listMin acc l ≤ acc ∧ ∀ z ∈ l, listMin acc l ≤ z := by
  intro acc l
  induction l generalizing acc with
  | nil => simp [listMin]
  | cons y ys ih =>
    unfold listMin
    by_cases hy : y < acc
    · simp only [hy, ↓reduceIte]
      have ⟨h1, h2⟩ := ih y
      refine ⟨by omega, ?_⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hys
      · exact h1
      · exact h2 z hys
    · simp only [hy, ↓reduceIte]
      have ⟨h1, h2⟩ := ih acc
      refine ⟨h1, ?_⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hys
      · omega
      · exact h2 z hys

theorem listMin_mem : ∀ (acc : Int) (l : List Int),
    listMin acc l = acc ∨ listMin acc l ∈ l := by
  intro acc l
  induction l generalizing acc with
  | nil => left; rfl
  | cons y ys ih =>
    unfold listMin
    by_cases hy : y < acc
    · simp only [hy, ↓reduceIte]
      rcases ih y with h | h
      · right; rw [h]; exact List.mem_cons_self ..
      · right; exact List.mem_cons_of_mem y h
    · simp only [hy, ↓reduceIte]
      rcases ih acc with h | h
      · left; exact h
      · right; exact List.mem_cons_of_mem y h

theorem listMax_ge : ∀ (acc : Int) (l : List Int),
    acc ≤ listMax acc l ∧ ∀ z ∈ l, z ≤ listMax acc l := by
  intro acc l
  induction l generalizing acc with
  | nil => simp [listMax]
  | cons y ys ih =>
    unfold listMax
    by_cases hy : acc < y
    · simp only [hy, ↓reduceIte]
      have ⟨h1, h2⟩ := ih y
      refine ⟨by omega, ?_⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hys
      · exact h1
      · exact h2 z hys
    · simp only [hy, ↓reduceIte]
      have ⟨h1, h2⟩ := ih acc
      refine ⟨h1, ?_⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hys
      · omega
      · exact h2 z hys

theorem listMax_mem : ∀ (acc : Int) (l : List Int),
    listMax acc l = acc ∨ listMax acc l ∈ l := by
  intro acc l
  induction l generalizing acc with
  | nil => left; rfl
  | cons y ys ih =>
    unfold listMax
    by_cases hy : acc < y
    · simp only [hy, ↓reduceIte]
      rcases ih y with h | h
      · right; rw [h]; exact List.mem_cons_self ..
      · right; exact List.mem_cons_of_mem y h
    · simp only [hy, ↓reduceIte]
      rcases ih acc with h | h
      · left; exact h
      · right; exact List.mem_cons_of_mem y h

/-- **Theorem 3a (Finite Reflection Rigidity)**: Any nonempty finite set `A₀` of integers
    simultaneously closed under reflections `x ↦ 2b₁ - x` and `x ↦ 2b₂ - x` forces `b₁ = b₂`. -/
theorem finite_reflection_rigidity (a : Int) (as : List Int) (b₁ b₂ : Int)
    (h₁ : ∀ x ∈ a :: as, 2 * b₁ - x ∈ a :: as)
    (h₂ : ∀ x ∈ a :: as, 2 * b₂ - x ∈ a :: as) :
    b₁ = b₂ := by
  let m := listMin a as
  let M := listMax a as
  have hm_mem : m ∈ a :: as := by
    rcases listMin_mem a as with h | h
    · change listMin a as ∈ a :: as; rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a h
  have hM_mem : M ∈ a :: as := by
    rcases listMax_mem a as with h | h
    · change listMax a as ∈ a :: as; rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a h
  have hm_le : ∀ z ∈ a :: as, m ≤ z := by
    intro z hz; rw [List.mem_cons] at hz
    rcases hz with h | h
    · rw [h]; exact (listMin_le a as).1
    · exact (listMin_le a as).2 z h
  have hM_ge : ∀ z ∈ a :: as, z ≤ M := by
    intro z hz; rw [List.mem_cons] at hz
    rcases hz with h | h
    · rw [h]; exact (listMax_ge a as).1
    · exact (listMax_ge a as).2 z h
  have h1a : 2 * b₁ - m ≤ M := hM_ge _ (h₁ m hm_mem)
  have h1b : m ≤ 2 * b₁ - M := hm_le _ (h₁ M hM_mem)
  have h2a : 2 * b₂ - m ≤ M := hM_ge _ (h₂ m hm_mem)
  have h2b : m ≤ 2 * b₂ - M := hm_le _ (h₂ M hM_mem)
  omega

/-- **Theorem 3b (Cross-Zero Deadlock)**: Sign-mirrored 2-adic preference across zero
    (`10 ≺ 6` on `+`, `-10 ≺ -6` on `-`, both preceding `{2, -2}`) unconditionally forces
    a monotone 4-AP (`(10, 6, 2, -2)` or `(-10, -6, -2, 2)`). -/
theorem cross_zero_deadlock (f : Nat → Int)
    (i10 i6 im10 im6 i2 im2 : Nat)
    (hf10 : f i10 = 10) (hf6 : f i6 = 6)
    (hfm10 : f im10 = -10) (hfm6 : f im6 = -6)
    (hf2 : f i2 = 2) (hfm2 : f im2 = -2)
    (hpos : i10 < i6) (hneg : im10 < im6)
    (h6_2 : i6 < i2) (h6_m2 : i6 < im2)
    (hm6_2 : im6 < i2) (hm6_m2 : im6 < im2)
    (hne : i2 ≠ im2) :
    HasMonotoneAP f 4 := by
  by_cases hlt : i2 < im2
  · let idx : Fin 4 → Nat := fun k =>
      match k.val with | 0 => i10 | 1 => i6 | 2 => i2 | _ => im2
    refine ⟨10, -4, idx, by omega, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hltij : i < j := hij
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
          (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpos
      · show i10 < i2; omega
      · show i10 < im2; omega
      · exact h6_2
      · exact h6_m2
      · exact hlt
    · intro i; rcases i with ⟨i, hi⟩
      match i with
      | 0 => show f i10 = 10 + (0 : Int) * (-4); omega
      | 1 => show f i6 = 10 + (1 : Int) * (-4); omega
      | 2 => show f i2 = 10 + (2 : Int) * (-4); omega
      | 3 => show f im2 = 10 + (3 : Int) * (-4); omega
  · have hgt : im2 < i2 := by omega
    let idx : Fin 4 → Nat := fun k =>
      match k.val with | 0 => im10 | 1 => im6 | 2 => im2 | _ => i2
    refine ⟨-10, 4, idx, by omega, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hltij : i < j := hij
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
          (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hneg
      · show im10 < im2; omega
      · show im10 < i2; omega
      · exact hm6_m2
      · exact hm6_2
      · exact hgt
    · intro i; rcases i with ⟨i, hi⟩
      match i with
      | 0 => show f im10 = -10 + (0 : Int) * 4; omega
      | 1 => show f im6 = -10 + (1 : Int) * 4; omega
      | 2 => show f im2 = -10 + (2 : Int) * 4; omega
      | 3 => show f i2 = -10 + (3 : Int) * 4; omega

/-- Slot index in the symmetric `ℤ`-lift of Adenwalla [Ad22] Thm 4 (`n = 2, a = 10`):
    `E₁(0), E₂(1), O₁(2), E₃(3), O₂(4), E₄(5), O₃(6), E₅(7), O₄(8), E₆(9), O₅(10), ...` -/
def adenwallaSlot (x : Int) : Nat :=
  let m := log10Ceil x.natAbs
  if x % 2 = 0 then
    if m ≤ 1 then 0 else 2 * m - 3
  else
    2 * m

theorem log10Ceil_unique {n m : Nat} (hm : m ≥ 1)
    (hlo : 10 ^ (m - 1) ≤ n) (hhi : n < 10 ^ m) : log10Ceil n = m := by
  have hn : n > 0 := by have := pow_ten_pos (m - 1); omega
  obtain ⟨hge1, hlo', hhi'⟩ := log10Ceil_bounds n hn
  by_cases hlt : log10Ceil n < m
  · have : 10 ^ log10Ceil n ≤ 10 ^ (m - 1) := pow_ten_mono (by omega)
    omega
  · by_cases hgt : m < log10Ceil n
    · have : 10 ^ m ≤ 10 ^ (log10Ceil n - 1) := pow_ten_mono (by omega)
      omega
    · omega

/-- **Exact Adenwalla `ℤ`-lift Counterexample**: `(-8900, 901, 10702, 20503)` is an
    odd-difference (`d = 9801`) 4-AP whose symmetric Adenwalla slots `(5, 6, 7, 10)`
    are strictly increasing. -/
theorem adenwalla_z_lift_counterexample :
    let a₀ : Int := -8900
    let a₁ : Int := 901
    let a₂ : Int := 10702
    let a₃ : Int := 20503
    let d  : Int := 9801
    d % 2 = 1 ∧
    a₁ = a₀ + d ∧ a₂ = a₀ + 2 * d ∧ a₃ = a₀ + 3 * d ∧
    adenwallaSlot a₀ < adenwallaSlot a₁ ∧
    adenwallaSlot a₁ < adenwallaSlot a₂ ∧
    adenwallaSlot a₂ < adenwallaSlot a₃ := by
  dsimp only
  have hl0 : log10Ceil (-8900 : Int).natAbs = 4 := log10Ceil_unique (by omega) (by decide) (by decide)
  have hl1 : log10Ceil (901 : Int).natAbs = 3 := log10Ceil_unique (by omega) (by decide) (by decide)
  have hl2 : log10Ceil (10702 : Int).natAbs = 5 := log10Ceil_unique (by omega) (by decide) (by decide)
  have hl3 : log10Ceil (20503 : Int).natAbs = 5 := log10Ceil_unique (by omega) (by decide) (by decide)
  have hs0 : adenwallaSlot (-8900) = 5 := by unfold adenwallaSlot; rw [hl0]; decide
  have hs1 : adenwallaSlot 901 = 6 := by unfold adenwallaSlot; rw [hl1]; decide
  have hs2 : adenwallaSlot 10702 = 7 := by unfold adenwallaSlot; rw [hl2]; decide
  have hs3 : adenwallaSlot 20503 = 10 := by unfold adenwallaSlot; rw [hl3]; decide
  rw [hs0, hs1, hs2, hs3]
  omega

end Erdos195

-- Axiom footprint audit for every top-level theorem
#print axioms Erdos195.exists_five_ap_free_int
#print axioms Erdos195.fBijection_no_eoe_3ap
#print axioms Erdos195.fBijection_no_odd_4ap
#print axioms Erdos195.fBijection_no_5ap
#print axioms Erdos195.exists_strong_erdos_195_bijection
#print axioms Erdos195.gBijection_no_odd_3ap
#print axioms Erdos195.gBijection_no_nondiv4_4ap
#print axioms Erdos195.gBijection_no_5ap
#print axioms Erdos195.exists_strong_doubly_infinite_bijection
#print axioms Erdos195.every_perm_int_has_monotone_3ap
#print axioms Erdos195.finite_reflection_rigidity
#print axioms Erdos195.cross_zero_deadlock
#print axioms Erdos195.adenwalla_z_lift_counterexample
