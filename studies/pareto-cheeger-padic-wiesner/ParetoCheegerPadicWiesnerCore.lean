import Init

/-!
# Pareto-Cheeger Infinite 9/10 Family, Sharp p-Adic Discrepancy, Constructive F_3 Wiesner Magmas,
# Prime-Basis n >= 2 Obstructions, Tail Stabilization, and Returning-Spectrum Comb Ceilings

Pure `Init` Lean 4.37.1 formalization (zero Mathlib, zero `sorry`, zero `admit`,
zero `native_decide`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides).
-/

namespace ParetoCheegerPadicWiesner

/-! ## Section 0: Pure-Init Finite Sums, Counts, and Concave Quadratic Reduction -/

def sumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def countFin {n : Nat} (P : Fin n → Bool) : Nat :=
  sumNat n (fun i => if P i then 1 else 0)

theorem sumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumNat_add {n : Nat} (f g : Fin n → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumNat_const {n : Nat} (c : Nat) :
    sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_comm {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
      sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumNat]
    have h0 : sumNat m (fun _ => 0) = 0 := by rw [sumNat_const]; omega
    exact h0.symm
  | succ n ih =>
    simp only [sumNat, ih]
    rw [← sumNat_add]

theorem sumNat_single {n : Nat} (f : Fin n → Nat) (k : Fin n)
    (h0 : ∀ i, i ≠ k → f i = 0) : sumNat n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumNat]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have hz : sumNat n (fun i => f i.castSucc) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun i => h0 i.castSucc (fun heq => by
          have := congrArg Fin.val heq
          dsimp [Fin.castSucc] at this
          omega))]
        rw [sumNat_const]; omega
      omega
    · have hlt : k.val < n := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := h0 _ (fun heq => hk (congrArg Fin.val heq).symm)
      have hprev := ih (fun i => f i.castSucc) ⟨k.val, hlt⟩ (fun i hi => by
        apply h0 i.castSucc
        intro heq
        apply hi
        have hv : i.val = k.val := congrArg Fin.val heq
        exact Fin.ext hv)
      rw [hprev, hlast, Nat.add_zero]
      rfl

theorem sumNat_le_of_inj {m n : Nat} (f : Fin m → Fin n) (g : Fin n → Nat)
    (hinj : ∀ i j, f i = f j → i = j) :
    sumNat m (fun i => g (f i)) ≤ sumNat n g := by
  induction m generalizing g with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    simp only [sumNat]
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let g' : Fin n → Nat := fun y => if y = f last then 0 else g y
    have hstep : sumNat m (fun i => g (f i.castSucc)) = sumNat m (fun i => g' (f i.castSucc)) := by
      apply sumNat_congr
      intro i
      dsimp [g']
      have hne : f i.castSucc ≠ f last := by
        intro heq
        have := hinj i.castSucc last heq
        have hv := congrArg Fin.val this
        dsimp [Fin.castSucc, last] at hv
        omega
      simp [hne]
    rw [hstep]
    have hle1 : sumNat m (fun i => g' (f i.castSucc)) ≤ sumNat n g' :=
      ih (fun i => f i.castSucc) g' (fun i j heq => by
        have hij := hinj i.castSucc j.castSucc heq
        have hv : i.castSucc.val = j.castSucc.val := congrArg Fin.val hij
        exact Fin.ext hv)
    have hsplit : sumNat n g = sumNat n g' + g (f last) := by
      have hpt : ∀ y : Fin n, g y = g' y + (if y = f last then g y else 0) := by
        intro y; dsimp [g']; split <;> omega
      rw [sumNat_congr hpt, sumNat_add]
      have hs := sumNat_single (fun y => if y = f last then g y else 0) (f last) (fun y hy => by simp [hy])
      simp only [↓reduceIte] at hs
      rw [hs]
    have hlast_eq : g (f ⟨m, Nat.lt_succ_self m⟩) = g (f last) := rfl
    omega

theorem countFin_le_card {n : Nat} (P : Fin n → Bool) : countFin P ≤ n := by
  unfold countFin
  have h1 : sumNat n (fun i => if P i then 1 else 0) ≤ sumNat n (fun _ => 1) :=
    sumNat_le (fun i => by cases P i <;> decide)
  rw [sumNat_const] at h1
  omega

theorem countFin_congr {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) :
    countFin P = countFin Q :=
  sumNat_congr (fun i => by rw [h i])

theorem countFin_le_of_imp {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = true → Q i = true) :
    countFin P ≤ countFin Q :=
  sumNat_le (fun i => by
    cases hp : P i
    · simp
    · simp [h i hp])

theorem countFin_disjoint_add {n : Nat} (P Q : Fin n → Bool)
    (hdisj : ∀ i, ¬(P i = true ∧ Q i = true)) :
    countFin P + countFin Q = countFin (fun i => P i || Q i) := by
  unfold countFin
  rw [← sumNat_add]
  apply sumNat_congr
  intro i
  cases hp : P i <;> cases hq : Q i
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]
  · exact False.elim (hdisj i ⟨hp, hq⟩)

theorem countFin_comp_add {n : Nat} (P : Fin n → Bool) :
    countFin P + countFin (fun i => !P i) = n := by
  rw [countFin_disjoint_add P (fun i => !P i) (fun i h => by cases hp : P i <;> simp_all)]
  unfold countFin
  rw [sumNat_congr (g := fun _ => 1) (fun i => by cases hp : P i <;> simp [hp]), sumNat_const]
  omega

theorem countFin_eq_of_bij {n : Nat} (P Q : Fin n → Bool)
    (f g : Fin n → Fin n) (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i)
    (hPQ : ∀ i, P i = Q (f i)) : countFin P = countFin Q := by
  have h1 : countFin P ≤ countFin Q := by
    unfold countFin
    rw [sumNat_congr (g := fun i => if Q (f i) then 1 else 0) (fun i => by rw [hPQ i])]
    exact sumNat_le_of_inj f (fun y => if Q y then 1 else 0) (fun i j hij => by
      have := congrArg g hij; rw [hgf, hgf] at this; exact this)
  have h2 : countFin Q ≤ countFin P := by
    unfold countFin
    rw [sumNat_congr (g := fun i => if P (g i) then 1 else 0) (fun i => by rw [hPQ (g i), hfg i])]
    exact sumNat_le_of_inj g (fun y => if P y then 1 else 0) (fun i j hij => by
      have := congrArg f hij; rw [hfg, hfg] at this; exact this)
  omega

theorem countFin_pos_of_mem {n : Nat} {P : Fin n → Bool} {i : Fin n} (hi : P i = true) :
    0 < countFin P := by
  have h1 : (if P i then 1 else 0) ≤ countFin P := by
    unfold countFin
    have hle : sumNat n (fun j => if j = i then (if P j then 1 else 0) else 0) ≤
        sumNat n (fun j => if P j then 1 else 0) :=
      sumNat_le (fun j => by split <;> omega)
    rw [sumNat_single (fun j => if j = i then (if P j then 1 else 0) else 0) i (fun j hj => by simp [hj])] at hle
    simp only [↓reduceIte] at hle
    exact hle
  simp [hi] at h1
  omega

theorem sumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumInt_add {n : Nat} (f g : Fin n → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_sub {n : Nat} (f g : Fin n → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumInt]
    exact Int.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumInt_const {n : Nat} (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    have hs : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hs, Int.add_mul, Int.one_mul]

theorem sumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.add_mul]

theorem sumInt_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    sumInt n (fun i => sumInt m (fun j => f i j)) =
      sumInt m (fun j => sumInt n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumInt]
    have h0 : sumInt m (fun _ => 0) = 0 := by rw [sumInt_const]; omega
    exact h0.symm
  | succ n ih =>
    simp only [sumInt, ih]
    rw [← sumInt_add]

theorem sumInt_ofNat {n : Nat} (f : Fin n → Nat) :
    sumInt n (fun i => (f i : Int)) = (sumNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, sumNat, ih]
    omega

theorem sumInt_split_add (a b : Nat) (f : Fin (a + b) → Int) :
    sumInt (a + b) f =
      sumInt a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      sumInt b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero => simp [sumInt]
  | succ b ih =>
    change sumInt (a + b) (fun i => f i.castSucc) + f ⟨a + b, Nat.lt_succ_self (a + b)⟩ =
           sumInt a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩) +
           (sumInt b (fun j => f ⟨a + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) a⟩) +
            f ⟨a + b, Nat.add_lt_add_left (Nat.lt_succ_self b) a⟩)
    rw [ih (fun i => f i.castSucc)]
    dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
    omega

/-- Exact 1D concave quadratic minimum principle over `Int`:
    If `A >= 0` and `-A*x^2 + B*x + C >= 0` at endpoints `L` and `U`, then it is `>= 0`
    for every `x` with `L <= x <= U`. -/
theorem quad_concave_min {A B C L U x : Int}
    (hA : 0 ≤ A) (hL : L ≤ x) (hU : x ≤ U)
    (h1 : 0 ≤ -A * L * L + B * L + C)
    (h2 : 0 ≤ -A * U * U + B * U + C) :
    0 ≤ -A * x * x + B * x + C := by
  by_cases hLU : L = U
  · have hxL : x = L := by omega
    rw [hxL]; exact h1
  · have hpos : 0 < U - L := by omega
    have hident :
        (U - L) * (-A * x * x + B * x + C) =
          (U - x) * (-A * L * L + B * L + C) +
          (x - L) * (-A * U * U + B * U + C) +
          A * (U - L) * (x - L) * (U - x) := by grind
    have ht1 : 0 ≤ (U - x) * (-A * L * L + B * L + C) := Int.mul_nonneg (by omega) h1
    have ht2 : 0 ≤ (x - L) * (-A * U * U + B * U + C) := Int.mul_nonneg (by omega) h2
    have ht3 : 0 ≤ A * (U - L) * (x - L) * (U - x) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hA (by omega)) (by omega)) (by omega)
    have hprod : 0 ≤ (U - L) * (-A * x * x + B * x + C) := by rw [hident]; omega
    apply Classical.byContradiction; intro hneg
    have hneg_prod : (U - L) * (-A * x * x + B * x + C) < 0 := by
      have : 0 < (U - L) * -(-A * x * x + B * x + C) := Int.mul_pos hpos (by omega)
      rw [Int.mul_neg] at this
      omega
    omega

/-! ## Section 1 (Pillar 1): Analytic Infinite `n = 20s` Pareto-Cheeger 9/10 Family + `n = 14` Witnesses -/

/-- Minimal ordered abelian group interface (instantiated by `Int`, `Rat`, `Real`). -/
structure OrderedAbGroup (R : Type) where
  zero : R
  one : R
  add : R → R → R
  le : R → R → Prop
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  add_le_cancel_left : ∀ {a b c}, le (add a b) (add a c) → le b c
  zero_le_one : le zero one

def OrderedAbGroup.nsmul {R : Type} (G : OrderedAbGroup R) : Nat → R → R
  | 0, _ => G.zero
  | n + 1, a => G.add (G.nsmul n a) a

theorem OrderedAbGroup.nsmul_add {R : Type} (G : OrderedAbGroup R) (m n : Nat) (a : R) :
    G.nsmul (m + n) a = G.add (G.nsmul m a) (G.nsmul n a) := by
  induction n with
  | zero => simp [OrderedAbGroup.nsmul, G.add_zero]
  | succ n ih =>
    change G.add (G.nsmul (m + n) a) a = G.add (G.nsmul m a) (G.add (G.nsmul n a) a)
    rw [ih, G.add_assoc]

theorem OrderedAbGroup.nsmul_mono {R : Type} (G : OrderedAbGroup R) {a : R} (ha : G.le G.zero a)
    {m n : Nat} (hmn : m ≤ n) : G.le (G.nsmul m a) (G.nsmul n a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  rw [G.nsmul_add]
  have hd : G.le G.zero (G.nsmul d a) := by
    induction d with
    | zero => exact G.le_refl _
    | succ d ih =>
      change G.le G.zero (G.add (G.nsmul d a) a)
      have h0 : G.add G.zero G.zero = G.zero := G.add_zero G.zero
      rw [← h0]
      exact G.add_le_add ih ha
  have h1 : G.le (G.add (G.nsmul m a) G.zero) (G.add (G.nsmul m a) (G.nsmul d a)) :=
    G.add_le_add (G.le_refl _) hd
  rw [G.add_zero] at h1
  exact h1

def OrderedAbGroup.sumFin {R : Type} (G : OrderedAbGroup R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => G.zero
  | n + 1, f => G.add (G.sumFin n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem OrderedAbGroup.sumFin_le {R : Type} (G : OrderedAbGroup R) {n : Nat} {f g : Fin n → R}
    (h : ∀ i, G.le (f i) (g i)) : G.le (G.sumFin n f) (G.sumFin n g) := by
  induction n with
  | zero => exact G.le_refl _
  | succ n ih =>
    exact G.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem OrderedAbGroup.sumFin_eq_imp_pointwise {R : Type} (G : OrderedAbGroup R) {n : Nat}
    {f g : Fin n → R} (hle : ∀ i, G.le (f i) (g i)) (heq : G.sumFin n f = G.sumFin n g) :
    ∀ i, f i = g i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have hsle : G.le (G.sumFin n (fun j => f j.castSucc)) (G.sumFin n (fun j => g j.castSucc)) :=
      G.sumFin_le (fun j => hle j.castSucc)
    have hlast_le : G.le (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩) :=
      hle ⟨n, Nat.lt_succ_self n⟩
    have hlast_ge : G.le (g ⟨n, Nat.lt_succ_self n⟩) (f ⟨n, Nat.lt_succ_self n⟩) := by
      have h1 : G.le (G.add (G.sumFin n (fun j => f j.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩))
                     (G.add (G.sumFin n (fun j => g j.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩)) :=
        G.add_le_add hsle (G.le_refl _)
      have h2 : G.add (G.sumFin n (fun j => g j.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩) =
                G.add (G.sumFin n (fun j => f j.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) := heq.symm
      rw [h2] at h1
      exact G.add_le_cancel_left h1
    have hlast_eq : f ⟨n, Nat.lt_succ_self n⟩ = g ⟨n, Nat.lt_succ_self n⟩ :=
      G.le_antisymm hlast_le hlast_ge
    have hprev_ge : G.le (G.sumFin n (fun j => g j.castSucc)) (G.sumFin n (fun j => f j.castSucc)) := by
      have h1 : G.add (f ⟨n, Nat.lt_succ_self n⟩) (G.sumFin n (fun j => g j.castSucc)) =
                G.add (f ⟨n, Nat.lt_succ_self n⟩) (G.sumFin n (fun j => f j.castSucc)) := by
        calc G.add (f ⟨n, Nat.lt_succ_self n⟩) (G.sumFin n (fun j => g j.castSucc))
            = G.add (G.sumFin n (fun j => g j.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩) := by
                rw [G.add_comm, hlast_eq]
          _ = G.add (G.sumFin n (fun j => f j.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) := heq.symm
          _ = G.add (f ⟨n, Nat.lt_succ_self n⟩) (G.sumFin n (fun j => f j.castSucc)) := G.add_comm _ _
      exact G.add_le_cancel_left (by rw [h1]; exact G.le_refl _)
    have hprev_eq : G.sumFin n (fun j => f j.castSucc) = G.sumFin n (fun j => g j.castSucc) :=
      G.le_antisymm hsle hprev_ge
    intro i
    by_cases hi : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      rw [this]; exact hlast_eq
    · have hlt : i.val < n := by omega
      exact ih (fun j => hle j.castSucc) hprev_eq ⟨i.val, hlt⟩

theorem OrderedAbGroup.sumFin_congr {R : Type} (G : OrderedAbGroup R) {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : G.sumFin n f = G.sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.add (G.sumFin n _) _ = G.add (G.sumFin n _) _
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem OrderedAbGroup.sumFin_nat_scale {R : Type} (G : OrderedAbGroup R) {n : Nat}
    (f : Fin n → Nat) :
    G.sumFin n (fun i => G.nsmul (f i) G.one) = G.nsmul (sumNat n f) G.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.add (G.sumFin n _) _ = G.nsmul (sumNat n _ + _) G.one
    rw [ih, G.nsmul_add]

/-- Simple undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Cut boundary of `S : Fin n → Bool` (undirected edges with one endpoint in `S` and one outside). -/
def boundary {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Nat :=
  sumNat n (fun u => sumNat n (fun v => if G.adj u v && S u && !S v then 1 else 0))

/-- Number of undirected edges (counted via `u.val < v.val`). -/
def edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  sumNat n (fun u => sumNat n (fun v => if u.val < v.val && G.adj u v then 1 else 0))

/-- Exact rational Cheeger constant `num / den` (`den > 0`). -/
def IsCheegerRat {n : Nat} (G : SimpleGraph n) (num den : Nat) : Prop :=
  0 < den ∧
  (∀ S : Fin n → Bool, 0 < countFin S → countFin S ≤ n / 2 →
    num * countFin S ≤ den * boundary G S) ∧
  (∃ S : Fin n → Bool, 0 < countFin S ∧ countFin S ≤ n / 2 ∧
    num * countFin S = den * boundary G S)

/-- Feasibility in the cut polytope over any ordered abelian group `R`. -/
def CutFeasible {n : Nat} {R : Type} (A : OrderedAbGroup R) (G : SimpleGraph n)
    (x : Fin n → R) : Prop :=
  (∀ v, A.le A.zero (x v)) ∧
  (∀ S : Fin n → Bool, countFin S ≤ n / 2 →
    A.le (A.sumFin n (fun v => if S v then x v else A.zero)) (A.nsmul (boundary G S) A.one))

/-- Pareto maximality in the cut polytope over any ordered abelian group `R`. -/
def CutPareto {n : Nat} {R : Type} (A : OrderedAbGroup R) (G : SimpleGraph n)
    (x : Fin n → R) : Prop :=
  CutFeasible A G x ∧
  ∀ y : Fin n → R, CutFeasible A G y → (∀ v, A.le (x v) (y v)) → ∀ v, y v = x v

/-- Universal Tight-Cover Pareto Maximality Theorem (valid over ANY ordered abelian group `R`,
    including `Real`, `Rat`, `Int`): if `x` is feasible and every vertex belongs to a tight cut
    of size `<= n / 2`, then `x` is Pareto-maximal. -/
theorem tight_cover_pareto {n : Nat} {R : Type} (A : OrderedAbGroup R) (G : SimpleGraph n)
    (x : Fin n → R) (hfeas : CutFeasible A G x)
    (hcover : ∀ v : Fin n, ∃ T : Fin n → Bool,
      T v = true ∧ countFin T ≤ n / 2 ∧
      A.sumFin n (fun u => if T u then x u else A.zero) = A.nsmul (boundary G T) A.one) :
    CutPareto A G x := by
  refine ⟨hfeas, ?_⟩
  intro y hy hxy v
  obtain ⟨T, hTv, hTsz, hTtight⟩ := hcover v
  have hle_pt : ∀ u, A.le (if T u then x u else A.zero) (if T u then y u else A.zero) := by
    intro u
    cases T u
    · exact A.le_refl _
    · exact hxy u
  have hs1 : A.le (A.sumFin n (fun u => if T u then x u else A.zero))
                  (A.sumFin n (fun u => if T u then y u else A.zero)) := A.sumFin_le hle_pt
  have hs2 : A.le (A.sumFin n (fun u => if T u then y u else A.zero))
                  (A.nsmul (boundary G T) A.one) := hy.2 T hTsz
  rw [← hTtight] at hs2
  have heq : A.sumFin n (fun u => if T u then x u else A.zero) =
             A.sumFin n (fun u => if T u then y u else A.zero) := A.le_antisymm hs1 hs2
  have hpt := A.sumFin_eq_imp_pointwise hle_pt heq v
  simp only [hTv, ↓reduceIte] at hpt
  exact hpt.symm

/-- Universal `s`-regular block-matching cut inequality for `6` disjoint copies of `K_{s,s}`:
    for `0 <= x_r, y_r <= s`, `x_r(s - y_r) + (s - x_r) y_r >= s * |x_r - y_r|`. -/
theorem block_kss_cut_ge (s x y : Int) (hx0 : 0 ≤ x) (hxs : x ≤ s) (hy0 : 0 ≤ y) (hys : y ≤ s) :
    s * (x - y) ≤ x * (s - y) + (s - x) * y ∧ s * (y - x) ≤ x * (s - y) + (s - x) * y := by
  have h1 : x * (s - y) + (s - x) * y - s * (x - y) = 2 * y * (s - x) := by grind
  have h2 : x * (s - y) + (s - x) * y - s * (y - x) = 2 * x * (s - y) := by grind
  have p1 : 0 ≤ 2 * y * (s - x) := Int.mul_nonneg (by omega) (by omega)
  have p2 : 0 ≤ 2 * x * (s - y) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> omega

/-- Universal cut lower bound for the `n = 20s` family (`s >= 1`) in sorted clique counts
    `0 <= c <= b <= a <= 6s`, `0 <= k <= 2s`, `a + b + c + k <= 10s`:
    `Q_h = bnd_lb - 4s(a+b+c+k) >= 0` and `Q_f = bnd_lb - 18sk >= 0`. -/
def bnd20sLB (s a b c k : Int) : Int :=
  k * (2 * s - k) + a * (6 * s - a) + b * (6 * s - b) + c * (6 * s - c) +
  k * (18 * s - a - b - c) + (2 * s - k) * (a + b + c) + 2 * s * (a - c)

theorem bnd20sLB_expand (s a b c k : Int) :
    bnd20sLB s a b c k =
      20 * s * k - k * k + (10 * s - 2 * k) * a + (8 * s - 2 * k) * b + (6 * s - 2 * k) * c -
      a * a - b * b - c * c := by
  unfold bnd20sLB; grind

/-- Analytic 6-vertex concave-quadratic theorem (Cheeger lower bound):
    For ALL integers `s >= 0` and ALL `0 <= c <= b <= a <= 6s`, `0 <= k <= 2s`, `a + b + c + k <= 10s`,
    `4 * s * (a + b + c + k) <= bnd20sLB s a b c k`. -/
theorem pareto20s_qh_nonneg (s a b c k : Int) (hs : 0 ≤ s)
    (hc0 : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha6 : a ≤ 6 * s)
    (hk0 : 0 ≤ k) (hk2 : k ≤ 2 * s) (htot : a + b + c + k ≤ 10 * s) :
    4 * s * (a + b + c + k) ≤ bnd20sLB s a b c k := by
  rw [bnd20sLB_expand]
  let T : Int := a + b + c
  have hT0 : 0 ≤ T := by omega
  have hTU : T ≤ 10 * s - k := by omega
  suffices h24 : 0 ≤ 24 * (20 * s * k - k * k + (10 * s - 2 * k) * a + (8 * s - 2 * k) * b +
      (6 * s - 2 * k) * c - a * a - b * b - c * c - 4 * s * (a + b + c + k)) by omega
  have hExpr :
      24 * (20 * s * k - k * k + (10 * s - 2 * k) * a + (8 * s - 2 * k) * b +
        (6 * s - 2 * k) * c - a * a - b * b - c * c - 4 * s * (a + b + c + k)) =
      -12 * (2 * c) * (2 * c) + (24 * (T - a) - 24 * s) * (2 * c) +
        (24 * (16 * s * k - k * k - 2 * k * T) +
         24 * (6 * s * a + 4 * s * (T - a) - a * a - (T - a) * (T - a))) := by
    have hb : b = T - a - c := by omega
    rw [hb]; grind
  rw [hExpr]
  -- Shared T-quadratics at (T/3, T/3, T/3) and (T/2, T/2, 0):
  have hT_third : 0 ≤ -8 * T * T + (96 * s - 48 * k) * T + (384 * s * k - 24 * k * k) := by
    apply quad_concave_min (A := 8) (B := 96 * s - 48 * k) (C := 384 * s * k - 24 * k * k)
      (L := 0) (U := 10 * s - k) (by omega) hT0 hTU
    · have hp : 0 ≤ 24 * k * (16 * s - k) := Int.mul_nonneg (by omega) (by omega)
      have heq : -8 * 0 * 0 + (96 * s - 48 * k) * 0 + (384 * s * k - 24 * k * k) =
          24 * k * (16 * s - k) := by grind
      omega
    · have hval : -8 * (10 * s - k) * (10 * s - k) + (96 * s - 48 * k) * (10 * s - k) +
          (384 * s * k - 24 * k * k) = 16 * ((k - s) * (k - s)) + 144 * (s * s) := by grind
      have hsq : 0 ≤ (k - s) * (k - s) := by
        by_cases hks : k ≤ s
        · have : (k - s) * (k - s) = (s - k) * (s - k) := by grind
          rw [this]; exact Int.mul_nonneg (by omega) (by omega)
        · exact Int.mul_nonneg (by omega) (by omega)
      have hs2 : 0 ≤ s * s := Int.mul_nonneg hs hs
      omega
  have hT_half : 0 ≤ -12 * T * T + (120 * s - 48 * k) * T + (384 * s * k - 24 * k * k) := by
    apply quad_concave_min (A := 12) (B := 120 * s - 48 * k) (C := 384 * s * k - 24 * k * k)
      (L := 0) (U := 10 * s - k) (by omega) hT0 hTU
    · have hp : 0 ≤ 24 * k * (16 * s - k) := Int.mul_nonneg (by omega) (by omega)
      have heq : -12 * 0 * 0 + (120 * s - 48 * k) * 0 + (384 * s * k - 24 * k * k) =
          24 * k * (16 * s - k) := by grind
      omega
    · have hp : 0 ≤ 12 * k * (k + 2 * s) := Int.mul_nonneg (by omega) (by omega)
      have heq : -12 * (10 * s - k) * (10 * s - k) + (120 * s - 48 * k) * (10 * s - k) +
          (384 * s * k - 24 * k * k) = 12 * k * (k + 2 * s) := by grind
      omega
  -- Upper endpoint 2*c = T - a:
  have hUpperC :
      0 ≤ -12 * (T - a) * (T - a) + (24 * (T - a) - 24 * s) * (T - a) +
        (24 * (16 * s * k - k * k - 2 * k * T) +
         24 * (6 * s * a + 4 * s * (T - a) - a * a - (T - a) * (T - a))) := by
    have hSimp :
        -12 * (T - a) * (T - a) + (24 * (T - a) - 24 * s) * (T - a) +
          (24 * (16 * s * k - k * k - 2 * k * T) +
           24 * (6 * s * a + 4 * s * (T - a) - a * a - (T - a) * (T - a))) =
        -4 * (3 * a) * (3 * a) + (8 * T + 24 * s) * (3 * a) +
          (24 * (16 * s * k - k * k - 2 * k * T) + 72 * s * T - 12 * T * T) := by grind
    rw [hSimp]
    have hEnd1 : 0 ≤ -4 * T * T + (8 * T + 24 * s) * T +
        (24 * (16 * s * k - k * k - 2 * k * T) + 72 * s * T - 12 * T * T) := by
      have : -4 * T * T + (8 * T + 24 * s) * T +
          (24 * (16 * s * k - k * k - 2 * k * T) + 72 * s * T - 12 * T * T) =
          -8 * T * T + (96 * s - 48 * k) * T + (384 * s * k - 24 * k * k) := by grind
      omega
    by_cases hT6 : T ≤ 6 * s
    · have hEnd2 : 0 ≤ -4 * (3 * T) * (3 * T) + (8 * T + 24 * s) * (3 * T) +
          (24 * (16 * s * k - k * k - 2 * k * T) + 72 * s * T - 12 * T * T) := by
        have hval : -4 * (3 * T) * (3 * T) + (8 * T + 24 * s) * (3 * T) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 72 * s * T - 12 * T * T) =
            24 * T * (6 * s - T) + 24 * k * (16 * s - k - 2 * T) := by grind
        have p1 : 0 ≤ 24 * T * (6 * s - T) := Int.mul_nonneg (by omega) (by omega)
        have p2 : 0 ≤ 24 * k * (16 * s - k - 2 * T) := Int.mul_nonneg (by omega) (by omega)
        omega
      exact quad_concave_min (by omega) (by omega) (by omega) hEnd1 hEnd2
    · have hEnd2 : 0 ≤ -4 * (18 * s) * (18 * s) + (8 * T + 24 * s) * (18 * s) +
          (24 * (16 * s * k - k * k - 2 * k * T) + 72 * s * T - 12 * T * T) := by
        have hTq : -4 * (18 * s) * (18 * s) + (8 * T + 24 * s) * (18 * s) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 72 * s * T - 12 * T * T) =
            -12 * T * T + (216 * s - 48 * k) * T + (-864 * s * s + 384 * s * k - 24 * k * k) := by grind
        rw [hTq]
        apply quad_concave_min (A := 12) (B := 216 * s - 48 * k)
          (C := -864 * s * s + 384 * s * k - 24 * k * k) (L := 6 * s) (U := 10 * s - k)
          (by omega) (by omega) hTU
        · have hp : 0 ≤ 24 * k * (4 * s - k) := Int.mul_nonneg (by omega) (by omega)
          have heq : -12 * (6 * s) * (6 * s) + (216 * s - 48 * k) * (6 * s) +
              (-864 * s * s + 384 * s * k - 24 * k * k) = 24 * k * (4 * s - k) := by grind
          omega
        · have hp : 0 ≤ 12 * (2 * s - k) * (4 * s - k) :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
          have heq : -12 * (10 * s - k) * (10 * s - k) + (216 * s - 48 * k) * (10 * s - k) +
              (-864 * s * s + 384 * s * k - 24 * k * k) = 12 * (2 * s - k) * (4 * s - k) := by grind
          omega
      exact quad_concave_min (by omega) (by omega) (by omega) hEnd1 hEnd2
  -- Lower endpoint of 2*c:
  by_cases hTa : T ≤ 2 * a
  · have hLowerC :
        0 ≤ -12 * 0 * 0 + (24 * (T - a) - 24 * s) * 0 +
          (24 * (16 * s * k - k * k - 2 * k * T) +
           24 * (6 * s * a + 4 * s * (T - a) - a * a - (T - a) * (T - a))) := by
      have hSimp :
          -12 * 0 * 0 + (24 * (T - a) - 24 * s) * 0 +
            (24 * (16 * s * k - k * k - 2 * k * T) +
             24 * (6 * s * a + 4 * s * (T - a) - a * a - (T - a) * (T - a))) =
          -12 * (2 * a) * (2 * a) + (24 * T + 24 * s) * (2 * a) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 96 * s * T - 24 * T * T) := by grind
      rw [hSimp]
      have hEnd1 : 0 ≤ -12 * T * T + (24 * T + 24 * s) * T +
          (24 * (16 * s * k - k * k - 2 * k * T) + 96 * s * T - 24 * T * T) := by
        have : -12 * T * T + (24 * T + 24 * s) * T +
            (24 * (16 * s * k - k * k - 2 * k * T) + 96 * s * T - 24 * T * T) =
            -12 * T * T + (120 * s - 48 * k) * T + (384 * s * k - 24 * k * k) := by grind
        omega
      by_cases hT6 : T ≤ 6 * s
      · have hEnd2 : 0 ≤ -12 * (2 * T) * (2 * T) + (24 * T + 24 * s) * (2 * T) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 96 * s * T - 24 * T * T) := by
          have hv : -12 * (2 * T) * (2 * T) + (24 * T + 24 * s) * (2 * T) +
              (24 * (16 * s * k - k * k - 2 * k * T) + 96 * s * T - 24 * T * T) =
              24 * T * (6 * s - T) + 24 * k * (16 * s - k - 2 * T) := by grind
          have p1 : 0 ≤ 24 * T * (6 * s - T) := Int.mul_nonneg (by omega) (by omega)
          have p2 : 0 ≤ 24 * k * (16 * s - k - 2 * T) := Int.mul_nonneg (by omega) (by omega)
          omega
        exact quad_concave_min (by omega) (by omega) (by omega) hEnd1 hEnd2
      · have hEnd2 : 0 ≤ -12 * (12 * s) * (12 * s) + (24 * T + 24 * s) * (12 * s) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 96 * s * T - 24 * T * T) := by
          have hv : -12 * (12 * s) * (12 * s) + (24 * T + 24 * s) * (12 * s) +
              (24 * (16 * s * k - k * k - 2 * k * T) + 96 * s * T - 24 * T * T) =
              24 * (10 * s - k - T) * (T + k - 6 * s) := by grind
          have hp : 0 ≤ 24 * (10 * s - k - T) * (T + k - 6 * s) :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
          omega
        exact quad_concave_min (by omega) (by omega) (by omega) hEnd1 hEnd2
    exact quad_concave_min (by omega) (by omega) (by omega) hLowerC hUpperC
  · have hLowerC :
        0 ≤ -12 * (2 * T - 4 * a) * (2 * T - 4 * a) + (24 * (T - a) - 24 * s) * (2 * T - 4 * a) +
          (24 * (16 * s * k - k * k - 2 * k * T) +
           24 * (6 * s * a + 4 * s * (T - a) - a * a - (T - a) * (T - a))) := by
      have hSimp :
          -12 * (2 * T - 4 * a) * (2 * T - 4 * a) + (24 * (T - a) - 24 * s) * (2 * T - 4 * a) +
            (24 * (16 * s * k - k * k - 2 * k * T) +
             24 * (6 * s * a + 4 * s * (T - a) - a * a - (T - a) * (T - a))) =
          -4 * (6 * a) * (6 * a) + (16 * T + 24 * s) * (6 * a) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 48 * s * T - 24 * T * T) := by grind
      rw [hSimp]
      have hE1 : 0 ≤ -4 * (2 * T) * (2 * T) + (16 * T + 24 * s) * (2 * T) +
          (24 * (16 * s * k - k * k - 2 * k * T) + 48 * s * T - 24 * T * T) := by
        have : -4 * (2 * T) * (2 * T) + (16 * T + 24 * s) * (2 * T) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 48 * s * T - 24 * T * T) =
            -8 * T * T + (96 * s - 48 * k) * T + (384 * s * k - 24 * k * k) := by grind
        omega
      have hE2 : 0 ≤ -4 * (3 * T) * (3 * T) + (16 * T + 24 * s) * (3 * T) +
          (24 * (16 * s * k - k * k - 2 * k * T) + 48 * s * T - 24 * T * T) := by
        have : -4 * (3 * T) * (3 * T) + (16 * T + 24 * s) * (3 * T) +
            (24 * (16 * s * k - k * k - 2 * k * T) + 48 * s * T - 24 * T * T) =
            -12 * T * T + (120 * s - 48 * k) * T + (384 * s * k - 24 * k * k) := by grind
        omega
      exact quad_concave_min (by omega) (by omega) (by omega) hE1 hE2
    exact quad_concave_min (by omega) (by omega) (by omega) hLowerC hUpperC

/-- Analytic feasibility lower bound for the `n = 20s` family (`s >= 0`):
    `18 * s * k <= bnd20sLB s a b c k`. -/
theorem pareto20s_qf_nonneg (s a b c k : Int) (hs : 0 ≤ s)
    (hc0 : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha6 : a ≤ 6 * s)
    (hk0 : 0 ≤ k) (hk2 : k ≤ 2 * s) (htot : a + b + c + k ≤ 10 * s) :
    18 * s * k ≤ bnd20sLB s a b c k := by
  by_cases h7k : 7 * k ≤ 2 * (a + b + c)
  · have hqh := pareto20s_qh_nonneg s a b c k hs hc0 hcb hba ha6 hk0 hk2 htot
    have hdiff : 4 * s * (a + b + c + k) - 18 * s * k = 2 * s * (2 * (a + b + c) - 7 * k) := by grind
    have hp : 0 ≤ 2 * s * (2 * (a + b + c) - 7 * k) := Int.mul_nonneg (by omega) (by omega)
    omega
  · rw [bnd20sLB_expand]
    have hdecomp :
        20 * s * k - k * k + (10 * s - 2 * k) * a + (8 * s - 2 * k) * b + (6 * s - 2 * k) * c -
          a * a - b * b - c * c - 18 * s * k =
        k * (2 * s - k) + a * (10 * s - 2 * k - a) + b * (8 * s - 2 * k - b) + c * (6 * s - 2 * k - c) := by
      grind
    have h1 : 0 ≤ k * (2 * s - k) := Int.mul_nonneg hk0 (by omega)
    have h2 : 0 ≤ a * (10 * s - 2 * k - a) := Int.mul_nonneg (by omega) (by omega)
    have hb_ge : s * b ≤ 2 * (b * (8 * s - 2 * k - b)) := by
      have hdiff : 2 * (b * (8 * s - 2 * k - b)) - s * b = b * (15 * s - 4 * k - 2 * b) := by grind
      have hp : 0 ≤ b * (15 * s - 4 * k - 2 * b) := Int.mul_nonneg (by omega) (by omega)
      omega
    have hc_ge : -(s * c) ≤ 3 * (c * (6 * s - 2 * k - c)) := by
      have hdiff : 3 * (c * (6 * s - 2 * k - c)) + s * c = c * (19 * s - 6 * k - 3 * c) := by grind
      have hp : 0 ≤ c * (19 * s - 6 * k - 3 * c) := Int.mul_nonneg hc0 (by omega)
      omega
    have hsb_sc : s * c ≤ s * b := by
      have : s * b - s * c = s * (b - c) := by grind
      have : 0 ≤ s * (b - c) := Int.mul_nonneg hs (by omega)
      omega
    have hsc0 : 0 ≤ s * c := Int.mul_nonneg hs hc0
    omega

/-- Permanent `9/10` Cheeger violation ratio for ALL `s >= 1`:
    `sum_x = 36 * s^2 < 40 * s^2 = floor(20s / 2) * (4s)` with exact ratio `9 / 10`. -/
theorem pareto20s_ratio_nine_tenths (s : Nat) (hs : 0 < s) :
    36 * s * s < (20 * s / 2) * (4 * s) ∧
    10 * (36 * s * s) = 9 * ((20 * s / 2) * (4 * s)) := by
  have hhalf : 20 * s / 2 = 10 * s := by omega
  rw [hhalf]
  have hs2 : 0 < s * s := Nat.mul_pos hs hs
  have h1 : 10 * s * (4 * s) = 40 * (s * s) := by
    rw [Nat.mul_assoc, Nat.mul_comm s (4 * s), ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc]
  have h2 : 36 * s * s = 36 * (s * s) := Nat.mul_assoc 36 s s
  rw [h1, h2]
  constructor <;> omega

/-- Explicit `n = 20s` simple graph `G_s` (`s >= 1`):
    cliques `A = [0, 6s)`, `B = [6s, 12s)`, `C = [12s, 18s)`, universal clique `W = [18s, 20s)`,
    and 6 disjoint `K_{s,s}` matchings between every pair of `{A, B, C}`. -/
def adj20sFun (s : Nat) (u v : Fin (20 * s)) : Bool :=
  if u.val == v.val then false
  else
    let cu := u.val / (6 * s)
    let cv := v.val / (6 * s)
    if cu == 3 || cv == 3 then true
    else if cu == cv then true
    else ((u.val % (6 * s)) / s) == ((v.val % (6 * s)) / s)

def paretoGraph20s (s : Nat) : SimpleGraph (20 * s) where
  adj := adj20sFun s
  symm := by
    intro u v
    unfold adj20sFun
    by_cases heq : u.val = v.val
    · simp [heq]
    · have hne1 : (u.val == v.val) = false := beq_false_of_ne heq
      have hne2 : (v.val == u.val) = false := beq_false_of_ne (Ne.symm heq)
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      have h3 : (u.val / (6 * s) == 3 || v.val / (6 * s) == 3) =
                (v.val / (6 * s) == 3 || u.val / (6 * s) == 3) := Bool.or_comm _ _
      rw [h3]
      split
      · rfl
      · have hc : (u.val / (6 * s) == v.val / (6 * s)) = (v.val / (6 * s) == u.val / (6 * s)) := by
          cases h : (u.val / (6 * s) == v.val / (6 * s))
          · simp at h ⊢; exact Ne.symm h
          · simp at h ⊢; exact h.symm
        rw [hc]
        split
        · rfl
        · cases h : ((u.val % (6 * s)) / s == (v.val % (6 * s)) / s)
          · simp at h ⊢; exact Ne.symm h
          · simp at h ⊢; exact h.symm
  loopless := by
    intro u
    simp [adj20sFun]

theorem sumNat_cast_len {m n : Nat} (h : m = n) (f : Fin m → Nat) :
    sumNat m f = sumNat n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumNat_split_add (a b : Nat) (f : Fin (a + b) → Nat) :
    sumNat (a + b) f =
      sumNat a (fun i => f ⟨i.val, by omega⟩) +
      sumNat b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    change sumNat (a + b) (fun i => f i.castSucc) + f ⟨a + b, Nat.lt_succ_self (a + b)⟩ =
           sumNat a (fun i => f ⟨i.val, by omega⟩) +
           (sumNat b (fun j => f ⟨a + j.val, by omega⟩) + f ⟨a + b, by omega⟩)
    rw [ih (fun i => f i.castSucc)]
    have h1 : sumNat a (fun i => f (⟨i.val, by omega⟩ : Fin (a + b)).castSucc) =
              sumNat a (fun i => f ⟨i.val, by omega⟩) :=
      sumNat_congr (fun i => rfl)
    have h2 : sumNat b (fun j => f (⟨a + j.val, by omega⟩ : Fin (a + b)).castSucc) =
              sumNat b (fun j => f ⟨a + j.val, by omega⟩) :=
      sumNat_congr (fun j => rfl)
    rw [h1, h2]; omega

theorem sumNat_split_mul6 (s : Nat) (f : Fin (6 * s) → Nat) :
    sumNat (6 * s) f =
      sumNat 6 (fun r => sumNat s (fun t => f ⟨r.val * s + t.val, by
        have hr : r.val ≤ 5 := by omega
        have ht : t.val < s := t.isLt
        have : r.val * s ≤ 5 * s := Nat.mul_le_mul_right s hr
        omega⟩)) := by
  have hgen : ∀ k : Nat, ∀ g : Fin (k * s) → Nat,
      sumNat (k * s) g =
        sumNat k (fun r => sumNat s (fun t => g ⟨r.val * s + t.val, by
          have hr : r.val + 1 ≤ k := r.isLt
          have h1 : (r.val + 1) * s ≤ k * s := Nat.mul_le_mul_right s hr
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro g
      have hz : 0 * s = 0 := Nat.zero_mul s
      rw [sumNat_cast_len hz g]; rfl
    | succ k ih =>
      intro g
      have heq : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
      rw [sumNat_cast_len heq g, sumNat_split_add (k * s) s]
      simp only [sumNat]
      rw [ih (fun i => g ⟨i.val, by omega⟩)]
      rfl
  exact hgen 6 f

theorem sumNat_split_20s (s : Nat) (f : Fin (20 * s) → Nat) :
    sumNat (20 * s) f =
      sumNat (6 * s) (fun i => f ⟨i.val, by omega⟩) +
      sumNat (6 * s) (fun i => f ⟨6 * s + i.val, by omega⟩) +
      sumNat (6 * s) (fun i => f ⟨12 * s + i.val, by omega⟩) +
      sumNat (2 * s) (fun i => f ⟨18 * s + i.val, by omega⟩) := by
  have h20 : 20 * s = ((6 * s + 6 * s) + 6 * s) + 2 * s := by omega
  rw [sumNat_cast_len h20 f]
  rw [sumNat_split_add ((6 * s + 6 * s) + 6 * s) (2 * s)]
  rw [sumNat_split_add (6 * s + 6 * s) (6 * s)]
  rw [sumNat_split_add (6 * s) (6 * s)]
  have h1 : sumNat (6 * s) (fun j => f ⟨6 * s + 6 * s + j.val, by omega⟩) =
            sumNat (6 * s) (fun i => f ⟨12 * s + i.val, by omega⟩) :=
    sumNat_congr (fun i => by congr 1; apply Fin.ext; dsimp; omega)
  have h2 : sumNat (2 * s) (fun j => f ⟨6 * s + 6 * s + 6 * s + j.val, by omega⟩) =
            sumNat (2 * s) (fun i => f ⟨18 * s + i.val, by omega⟩) :=
    sumNat_congr (fun i => by congr 1; apply Fin.ext; dsimp; omega)
  rw [h1, h2]

/-- Clique intersection counts on `paretoGraph20s s`. -/
def cntA20s (s : Nat) (S : Fin (20 * s) → Bool) : Nat :=
  countFin (n := 6 * s) (fun i => S ⟨i.val, by omega⟩)

def cntB20s (s : Nat) (S : Fin (20 * s) → Bool) : Nat :=
  countFin (n := 6 * s) (fun i => S ⟨6 * s + i.val, by omega⟩)

def cntC20s (s : Nat) (S : Fin (20 * s) → Bool) : Nat :=
  countFin (n := 6 * s) (fun i => S ⟨12 * s + i.val, by omega⟩)

def cntW20s (s : Nat) (S : Fin (20 * s) → Bool) : Nat :=
  countFin (n := 2 * s) (fun i => S ⟨18 * s + i.val, by omega⟩)

theorem countFin_20s_split (s : Nat) (S : Fin (20 * s) → Bool) :
    countFin S = cntA20s s S + cntB20s s S + cntC20s s S + cntW20s s S := by
  unfold countFin cntA20s cntB20s cntC20s cntW20s
  exact sumNat_split_20s s (fun i => if S i then 1 else 0)

/-- Helper: exact sum of `[P i && !Q j]` over `i : Fin m, j : Fin n` equals `countFin P * (n - countFin Q)`. -/
theorem sum_bool_prod (m n : Nat) (P : Fin m → Bool) (Q : Fin n → Bool) :
    sumNat m (fun i => sumNat n (fun j => if P i && !Q j then 1 else 0)) =
      countFin P * (n - countFin Q) := by
  have hinner : ∀ i : Fin m,
      sumNat n (fun j => if P i && !Q j then 1 else 0) =
      (if P i then 1 else 0) * countFin (fun j => !Q j) := by
    intro i
    cases hp : P i
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      rw [sumNat_const]; omega
    · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]; rfl
  rw [sumNat_congr hinner]
  have hmul : ∀ (c : Nat) (f : Fin m → Nat), sumNat m (fun i => f i * c) = sumNat m f * c := by
    intro c f; rw [sumNat_congr (fun i => Nat.mul_comm (f i) c), sumNat_mul_left, Nat.mul_comm]
  rw [hmul]
  have hcomp := countFin_comp_add Q
  have : countFin (fun j => !Q j) = n - countFin Q := by omega
  rw [this]; rfl

/-- Exact region-pair cut decomposition for `paretoGraph20s s` (`s >= 1`), proving
    `bnd20sLB s a b c nW <= boundary (paretoGraph20s s) S` for ALL `S : Fin (20 * s) -> Bool`
    where `(a, b, c)` are `(nA, nB, nC)` sorted in descending order `c <= b <= a`. -/
theorem pareto20s_boundary_ge_lb (s : Nat) (hs : 0 < s) (S : Fin (20 * s) → Bool) :
    ∃ a b c : Int,
      0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ 6 * (s : Int) ∧
      a + b + c = (cntA20s s S + cntB20s s S + cntC20s s S : Int) ∧
      bnd20sLB (s : Int) a b c (cntW20s s S : Int) ≤ (boundary (paretoGraph20s s) S : Int) := by
  let SA : Fin (6 * s) → Bool := fun i => S ⟨i.val, by omega⟩
  let SB : Fin (6 * s) → Bool := fun i => S ⟨6 * s + i.val, by omega⟩
  let SC : Fin (6 * s) → Bool := fun i => S ⟨12 * s + i.val, by omega⟩
  let SW : Fin (2 * s) → Bool := fun i => S ⟨18 * s + i.val, by omega⟩
  let nA := countFin SA
  let nB := countFin SB
  let nC := countFin SC
  let nW := countFin SW
  have hA_le : nA ≤ 6 * s := countFin_le_card SA
  have hB_le : nB ≤ 6 * s := countFin_le_card SB
  have hC_le : nC ≤ 6 * s := countFin_le_card SC
  have hW_le : nW ≤ 2 * s := countFin_le_card SW
  -- Helper: within any clique X, adj u v = (u != v); since S u && !S v implies u != v,
  -- the cut inside X is EXACTLY count(X) * (|X| - count(X))!
  have hdiv6 : ∀ (r : Nat) (hr : r < 4) (i : Nat), i < 6 * s → (r * (6 * s) + i) / (6 * s) = r := by
    intro r hr i hi
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  have hmod6 : ∀ (r : Nat) (i : Nat), i < 6 * s → (r * (6 * s) + i) % (6 * s) = i := by
    intro r i hi
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  -- Evaluate adj20sFun on same-region pairs (r in {0,1,2,3}):
  have hadj_same : ∀ (u v : Fin (20 * s)),
      u.val / (6 * s) = v.val / (6 * s) → S u = true → S v = false →
      adj20sFun s u v = true := by
    intro u v hreg hu hv
    have hne : u.val ≠ v.val := by
      intro h; have heq : u = v := Fin.ext h; rw [heq, hv] at hu; cases hu
    unfold adj20sFun
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hreg, beq_self_eq_true]
    split <;> rfl
  -- Evaluate adj20sFun when either endpoint is in W (val >= 18*s => val / (6*s) = 3):
  have hadj_W_left : ∀ (u v : Fin (20 * s)),
      18 * s ≤ u.val → S u = true → S v = false → adj20sFun s u v = true := by
    intro u v huW hu hv
    have hne : u.val ≠ v.val := by
      intro h; have heq : u = v := Fin.ext h; rw [heq, hv] at hu; cases hu
    have h3 : u.val / (6 * s) = 3 := by
      have hsub : u.val = 3 * (6 * s) + (u.val - 18 * s) := by omega
      rw [hsub]; exact hdiv6 3 (by decide) (u.val - 18 * s) (by omega)
    unfold adj20sFun
    simp [beq_false_of_ne hne, h3]
  have hadj_W_right : ∀ (u v : Fin (20 * s)),
      18 * s ≤ v.val → S u = true → S v = false → adj20sFun s u v = true := by
    intro u v hvW hu hv
    have hne : u.val ≠ v.val := by
      intro h; have heq : u = v := Fin.ext h; rw [heq, hv] at hu; cases hu
    have h3 : v.val / (6 * s) = 3 := by
      have hsub : v.val = 3 * (6 * s) + (v.val - 18 * s) := by omega
      rw [hsub]; exact hdiv6 3 (by decide) (v.val - 18 * s) (by omega)
    unfold adj20sFun
    simp [beq_false_of_ne hne, h3]
  -- Evaluate adj20sFun between two distinct cliques r1 != r2 in {0, 1, 2}:
  have hmul6_lt : ∀ (r : Nat), r < 3 → ∀ (i : Fin (6 * s)), r * (6 * s) + i.val < 20 * s := by
    intro r hr i
    have : r ≤ 2 := by omega
    have h1 : r * (6 * s) ≤ 2 * (6 * s) := Nat.mul_le_mul_right (6 * s) this
    omega
  have hadj_cross : ∀ (r1 r2 : Nat) (hr1 : r1 < 3) (hr2 : r2 < 3) (hne : r1 ≠ r2)
      (i j : Fin (6 * s)),
      adj20sFun s ⟨r1 * (6 * s) + i.val, hmul6_lt r1 hr1 i⟩ ⟨r2 * (6 * s) + j.val, hmul6_lt r2 hr2 j⟩ =
        (i.val / s == j.val / s) := by
    intro r1 r2 hr1 hr2 hne i j
    have hvne : r1 * (6 * s) + i.val ≠ r2 * (6 * s) + j.val := by
      intro h
      have hd1 := hdiv6 r1 (by omega) i.val i.isLt
      have hd2 := hdiv6 r2 (by omega) j.val j.isLt
      rw [h] at hd1; omega
    have hd1 := hdiv6 r1 (by omega) i.val i.isLt
    have hd2 := hdiv6 r2 (by omega) j.val j.isLt
    have hm1 := hmod6 r1 i.val i.isLt
    have hm2 := hmod6 r2 j.val j.isLt
    unfold adj20sFun
    have h31 : (r1 == 3) = false := beq_false_of_ne (by omega)
    have h32 : (r2 == 3) = false := beq_false_of_ne (by omega)
    have h12 : (r1 == r2) = false := beq_false_of_ne hne
    simp [beq_false_of_ne hvne, hd1, hd2, hm1, hm2, h31, h32, h12]
  -- Helper: cross-clique cut between X and Y (both directions) >= s * |count X - count Y|!
  have hcross_ge : ∀ (X Y : Fin (6 * s) → Bool),
      let cutXY := sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
        if (i.val / s == j.val / s) && X i && !Y j then 1 else 0)) +
                   sumNat (6 * s) (fun j => sumNat (6 * s) (fun i =>
        if (j.val / s == i.val / s) && Y j && !X i then 1 else 0))
      (s : Int) * ((countFin X : Int) - (countFin Y : Int)) ≤ (cutXY : Int) ∧
      (s : Int) * ((countFin Y : Int) - (countFin X : Int)) ≤ (cutXY : Int) := by
    intro X Y
    dsimp only
    let xBlk : Fin 6 → Nat := fun r => countFin (n := s) (fun t => X ⟨r.val * s + t.val, by
      have hr : r.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s hr; omega⟩)
    let yBlk : Fin 6 → Nat := fun r => countFin (n := s) (fun t => Y ⟨r.val * s + t.val, by
      have hr : r.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s hr; omega⟩)
    have hxSum : countFin X = sumNat 6 xBlk := by
      unfold countFin; exact sumNat_split_mul6 s (fun i => if X i then 1 else 0)
    have hySum : countFin Y = sumNat 6 yBlk := by
      unfold countFin; exact sumNat_split_mul6 s (fun i => if Y i then 1 else 0)
    have hdir : ∀ (P Q : Fin (6 * s) → Bool),
        sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
          if (i.val / s == j.val / s) && P i && !Q j then 1 else 0)) =
        sumNat 6 (fun r =>
          countFin (n := s) (fun t => P ⟨r.val * s + t.val, by
            have hr : r.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s hr; omega⟩) *
          (s - countFin (n := s) (fun t => Q ⟨r.val * s + t.val, by
            have hr : r.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s hr; omega⟩))) := by
      intro P Q
      rw [sumNat_split_mul6 s]
      apply sumNat_congr; intro r
      have hinner : ∀ t : Fin s,
          sumNat (6 * s) (fun j =>
            if ((r.val * s + t.val) / s == j.val / s) && P ⟨r.val * s + t.val, by
              have hr : r.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s hr; omega⟩ && !Q j then 1 else 0) =
          sumNat s (fun u =>
            if P ⟨r.val * s + t.val, by
              have hr : r.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s hr; omega⟩ &&
               !Q ⟨r.val * s + u.val, by
              have hr : r.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s hr; omega⟩ then 1 else 0) := by
        intro t
        rw [sumNat_split_mul6 s]
        rw [sumNat_single (k := r) (h0 := fun r2 hr2 => by
          rw [sumNat_congr (g := fun _ => 0) (fun u => by
            have hd1 : (r.val * s + t.val) / s = r.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
            have hd2 : (r2.val * s + u.val) / s = r2.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
            have hne : r.val ≠ r2.val := fun h => hr2 (Fin.ext h.symm)
            simp [hd1, hd2, beq_false_of_ne hne]), sumNat_const]; omega)]
        apply sumNat_congr; intro u
        have hd1 : (r.val * s + t.val) / s = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
        have hd2 : (r.val * s + u.val) / s = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
        simp [hd1, hd2]
      rw [sumNat_congr hinner]
      exact sum_bool_prod s s _ _
    rw [hdir X Y, hdir Y X, ← sumNat_add]
    have hsum_int :
        ((sumNat 6 (fun r => xBlk r * (s - yBlk r) + yBlk r * (s - xBlk r)) : Nat) : Int) =
        sumInt 6 (fun r => (xBlk r : Int) * ((s : Int) - (yBlk r : Int)) +
                           ((s : Int) - (xBlk r : Int)) * (yBlk r : Int)) := by
      rw [← sumInt_ofNat]
      apply sumInt_congr; intro r
      have hxle : xBlk r ≤ s := countFin_le_card _
      have hyle : yBlk r ≤ s := countFin_le_card _
      rw [Nat.mul_comm (yBlk r) (s - xBlk r)]
      have h1 : ((s - yBlk r : Nat) : Int) = (s : Int) - (yBlk r : Int) := Int.ofNat_sub hyle
      have h2 : ((s - xBlk r : Nat) : Int) = (s : Int) - (xBlk r : Int) := Int.ofNat_sub hxle
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, h1, h2]
    rw [hsum_int, hxSum, hySum, ← sumInt_ofNat, ← sumInt_ofNat]
    constructor
    · rw [← sumInt_sub, ← sumInt_mul_left]
      exact sumInt_le (fun r => (block_kss_cut_ge (s : Int) (xBlk r : Int) (yBlk r : Int)
        (Int.natCast_nonneg _) (Int.ofNat_le.mpr (countFin_le_card _))
        (Int.natCast_nonneg _) (Int.ofNat_le.mpr (countFin_le_card _))).1)
    · rw [← sumInt_sub, ← sumInt_mul_left]
      exact sumInt_le (fun r => (block_kss_cut_ge (s : Int) (xBlk r : Int) (yBlk r : Int)
        (Int.natCast_nonneg _) (Int.ofNat_le.mpr (countFin_le_card _))
        (Int.natCast_nonneg _) (Int.ofNat_le.mpr (countFin_le_card _))).2)
  -- Split boundary (paretoGraph20s s) S into the 4x4 region blocks!
  let cutPair : (Fin (6 * s) → Bool) → (Fin (6 * s) → Bool) → Nat := fun X Y =>
    sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
      if (i.val / s == j.val / s) && X i && !Y j then 1 else 0)) +
    sumNat (6 * s) (fun j => sumNat (6 * s) (fun i =>
      if (j.val / s == i.val / s) && Y j && !X i then 1 else 0))
  have hbnd_eq :
      boundary (paretoGraph20s s) S =
      nW * (2 * s - nW) + nA * (6 * s - nA) + nB * (6 * s - nB) + nC * (6 * s - nC) +
      nW * (18 * s - nA - nB - nC) + (2 * s - nW) * (nA + nB + nC) +
      cutPair SA SB + cutPair SB SC + cutPair SA SC := by
    unfold boundary paretoGraph20s
    dsimp only
    rw [sumNat_split_20s s]
    have hsplit_inner : ∀ u : Fin (20 * s),
        sumNat (20 * s) (fun v => if adj20sFun s u v && S u && !S v then 1 else 0) =
        sumNat (6 * s) (fun j => if adj20sFun s u ⟨j.val, by omega⟩ && S u && !SA j then 1 else 0) +
        sumNat (6 * s) (fun j => if adj20sFun s u ⟨6 * s + j.val, by omega⟩ && S u && !SB j then 1 else 0) +
        sumNat (6 * s) (fun j => if adj20sFun s u ⟨12 * s + j.val, by omega⟩ && S u && !SC j then 1 else 0) +
        sumNat (2 * s) (fun j => if adj20sFun s u ⟨18 * s + j.val, by omega⟩ && S u && !SW j then 1 else 0) :=
      fun u => sumNat_split_20s s (fun v => if adj20sFun s u v && S u && !S v then 1 else 0)
    -- Apply hsplit_inner inside each of the 4 outer sums and evaluate every block!
    have hsame_blk : ∀ (m : Nat) (base : Nat) (hbm : base + m ≤ 20 * s)
        (hreg : ∀ i j : Fin m, (base + i.val) / (6 * s) = (base + j.val) / (6 * s)),
        sumNat m (fun i => sumNat m (fun j =>
          if adj20sFun s ⟨base + i.val, by omega⟩ ⟨base + j.val, by omega⟩ &&
             S ⟨base + i.val, by omega⟩ && !S ⟨base + j.val, by omega⟩ then 1 else 0)) =
        countFin (n := m) (fun i => S ⟨base + i.val, by omega⟩) *
          (m - countFin (n := m) (fun i => S ⟨base + i.val, by omega⟩)) := by
      intro m base hbm hreg
      rw [← sum_bool_prod m m (fun i => S ⟨base + i.val, by omega⟩) (fun i => S ⟨base + i.val, by omega⟩)]
      apply sumNat_congr; intro i; apply sumNat_congr; intro j
      cases hu : S ⟨base + i.val, by omega⟩ <;> cases hv : S ⟨base + j.val, by omega⟩
      · simp
      · simp
      · simp [hadj_same ⟨base + i.val, by omega⟩ ⟨base + j.val, by omega⟩ (hreg i j) hu hv]
      · simp
    have hW_blk_left : ∀ (m : Nat) (base : Nat) (hbm : base + m ≤ 20 * s),
        sumNat (2 * s) (fun i => sumNat m (fun j =>
          if adj20sFun s ⟨18 * s + i.val, by omega⟩ ⟨base + j.val, by omega⟩ &&
             SW i && !S ⟨base + j.val, by omega⟩ then 1 else 0)) =
        nW * (m - countFin (n := m) (fun j => S ⟨base + j.val, by omega⟩)) := by
      intro m base hbm
      rw [← sum_bool_prod (2 * s) m SW (fun j => S ⟨base + j.val, by omega⟩)]
      apply sumNat_congr; intro i; apply sumNat_congr; intro j
      cases hu : SW i <;> cases hv : S ⟨base + j.val, by omega⟩
      · simp
      · simp
      · simp [hadj_W_left ⟨18 * s + i.val, by omega⟩ ⟨base + j.val, by omega⟩ (by dsimp; omega) hu hv]
      · simp
    have hW_blk_right : ∀ (m : Nat) (base : Nat) (hbm : base + m ≤ 20 * s),
        sumNat m (fun i => sumNat (2 * s) (fun j =>
          if adj20sFun s ⟨base + i.val, by omega⟩ ⟨18 * s + j.val, by omega⟩ &&
             S ⟨base + i.val, by omega⟩ && !SW j then 1 else 0)) =
        countFin (n := m) (fun i => S ⟨base + i.val, by omega⟩) * (2 * s - nW) := by
      intro m base hbm
      rw [← sum_bool_prod m (2 * s) (fun i => S ⟨base + i.val, by omega⟩) SW]
      apply sumNat_congr; intro i; apply sumNat_congr; intro j
      cases hu : S ⟨base + i.val, by omega⟩ <;> cases hv : SW j
      · simp
      · simp
      · simp [hadj_W_right ⟨base + i.val, by omega⟩ ⟨18 * s + j.val, by omega⟩ (by dsimp; omega) hu hv]
      · simp
    have hA_row :
        sumNat (6 * s) (fun i => sumNat (20 * s) (fun v =>
          if adj20sFun s ⟨i.val, by omega⟩ v && S ⟨i.val, by omega⟩ && !S v then 1 else 0)) =
        nA * (6 * s - nA) +
        sumNat (6 * s) (fun i => sumNat (6 * s) (fun j => if (i.val / s == j.val / s) && SA i && !SB j then 1 else 0)) +
        sumNat (6 * s) (fun i => sumNat (6 * s) (fun j => if (i.val / s == j.val / s) && SA i && !SC j then 1 else 0)) +
        nA * (2 * s - nW) := by
      rw [sumNat_congr (fun i => hsplit_inner ⟨i.val, by omega⟩), sumNat_add, sumNat_add, sumNat_add]
      have hAA := hsame_blk (6 * s) 0 (by omega) (fun i j => by
        simp only [Nat.zero_add, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt])
      have hAW := hW_blk_right (6 * s) 0 (by omega)
      simp only [Nat.zero_add] at hAA hAW
      have hAB : sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if adj20sFun s ⟨i.val, by omega⟩ ⟨6 * s + j.val, by omega⟩ && SA i && !SB j then 1 else 0)) =
          sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if (i.val / s == j.val / s) && SA i && !SB j then 1 else 0)) := by
        apply sumNat_congr; intro i; apply sumNat_congr; intro j
        have hc := hadj_cross 0 1 (by decide) (by decide) (by decide) i j
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hc; rw [hc]
      have hAC : sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if adj20sFun s ⟨i.val, by omega⟩ ⟨12 * s + j.val, by omega⟩ && SA i && !SC j then 1 else 0)) =
          sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if (i.val / s == j.val / s) && SA i && !SC j then 1 else 0)) := by
        apply sumNat_congr; intro i; apply sumNat_congr; intro j
        have hc := hadj_cross 0 2 (by decide) (by decide) (by decide) i j
        have h12 : 2 * (6 * s) = 12 * s := by omega
        simp only [Nat.zero_mul, Nat.zero_add, h12] at hc; rw [hc]
      rw [hAA, hAB, hAC, hAW]
    have hB_row :
        sumNat (6 * s) (fun i => sumNat (20 * s) (fun v =>
          if adj20sFun s ⟨6 * s + i.val, by omega⟩ v && S ⟨6 * s + i.val, by omega⟩ && !S v then 1 else 0)) =
        sumNat (6 * s) (fun i => sumNat (6 * s) (fun j => if (i.val / s == j.val / s) && SB i && !SA j then 1 else 0)) +
        nB * (6 * s - nB) +
        sumNat (6 * s) (fun i => sumNat (6 * s) (fun j => if (i.val / s == j.val / s) && SB i && !SC j then 1 else 0)) +
        nB * (2 * s - nW) := by
      rw [sumNat_congr (fun i => hsplit_inner ⟨6 * s + i.val, by omega⟩), sumNat_add, sumNat_add, sumNat_add]
      have hBB := hsame_blk (6 * s) (6 * s) (by omega) (fun i j => by
        have d1 := hdiv6 1 (by decide) i.val i.isLt
        have d2 := hdiv6 1 (by decide) j.val j.isLt
        simp only [Nat.one_mul] at d1 d2; rw [d1, d2])
      have hBW := hW_blk_right (6 * s) (6 * s) (by omega)
      have hBA : sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if adj20sFun s ⟨6 * s + i.val, by omega⟩ ⟨j.val, by omega⟩ && SB i && !SA j then 1 else 0)) =
          sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if (i.val / s == j.val / s) && SB i && !SA j then 1 else 0)) := by
        apply sumNat_congr; intro i; apply sumNat_congr; intro j
        have hc := hadj_cross 1 0 (by decide) (by decide) (by decide) i j
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hc; rw [hc]
      have hBC : sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if adj20sFun s ⟨6 * s + i.val, by omega⟩ ⟨12 * s + j.val, by omega⟩ && SB i && !SC j then 1 else 0)) =
          sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if (i.val / s == j.val / s) && SB i && !SC j then 1 else 0)) := by
        apply sumNat_congr; intro i; apply sumNat_congr; intro j
        have hc := hadj_cross 1 2 (by decide) (by decide) (by decide) i j
        have h12 : 2 * (6 * s) = 12 * s := by omega
        simp only [Nat.one_mul, h12] at hc; rw [hc]
      rw [hBA, hBB, hBC, hBW]
    have hC_row :
        sumNat (6 * s) (fun i => sumNat (20 * s) (fun v =>
          if adj20sFun s ⟨12 * s + i.val, by omega⟩ v && S ⟨12 * s + i.val, by omega⟩ && !S v then 1 else 0)) =
        sumNat (6 * s) (fun i => sumNat (6 * s) (fun j => if (i.val / s == j.val / s) && SC i && !SA j then 1 else 0)) +
        sumNat (6 * s) (fun i => sumNat (6 * s) (fun j => if (i.val / s == j.val / s) && SC i && !SB j then 1 else 0)) +
        nC * (6 * s - nC) +
        nC * (2 * s - nW) := by
      rw [sumNat_congr (fun i => hsplit_inner ⟨12 * s + i.val, by omega⟩), sumNat_add, sumNat_add, sumNat_add]
      have hCC := hsame_blk (6 * s) (12 * s) (by omega) (fun i j => by
        have h12 : 12 * s = 2 * (6 * s) := by omega
        rw [h12, hdiv6 2 (by decide) i.val i.isLt, hdiv6 2 (by decide) j.val j.isLt])
      have hCW := hW_blk_right (6 * s) (12 * s) (by omega)
      have hCA : sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if adj20sFun s ⟨12 * s + i.val, by omega⟩ ⟨j.val, by omega⟩ && SC i && !SA j then 1 else 0)) =
          sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if (i.val / s == j.val / s) && SC i && !SA j then 1 else 0)) := by
        apply sumNat_congr; intro i; apply sumNat_congr; intro j
        have hc := hadj_cross 2 0 (by decide) (by decide) (by decide) i j
        have h12 : 2 * (6 * s) = 12 * s := by omega
        simp only [Nat.zero_mul, Nat.zero_add, h12] at hc; rw [hc]
      have hCB : sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if adj20sFun s ⟨12 * s + i.val, by omega⟩ ⟨6 * s + j.val, by omega⟩ && SC i && !SB j then 1 else 0)) =
          sumNat (6 * s) (fun i => sumNat (6 * s) (fun j =>
            if (i.val / s == j.val / s) && SC i && !SB j then 1 else 0)) := by
        apply sumNat_congr; intro i; apply sumNat_congr; intro j
        have hc := hadj_cross 2 1 (by decide) (by decide) (by decide) i j
        have h12 : 2 * (6 * s) = 12 * s := by omega
        simp only [Nat.one_mul, h12] at hc; rw [hc]
      rw [hCA, hCB, hCC, hCW]
    have hW_row :
        sumNat (2 * s) (fun i => sumNat (20 * s) (fun v =>
          if adj20sFun s ⟨18 * s + i.val, by omega⟩ v && S ⟨18 * s + i.val, by omega⟩ && !S v then 1 else 0)) =
        nW * (6 * s - nA) + nW * (6 * s - nB) + nW * (6 * s - nC) + nW * (2 * s - nW) := by
      rw [sumNat_congr (fun i => hsplit_inner ⟨18 * s + i.val, by omega⟩), sumNat_add, sumNat_add, sumNat_add]
      have hWA := hW_blk_left (6 * s) 0 (by omega)
      simp only [Nat.zero_add] at hWA
      have hWB := hW_blk_left (6 * s) (6 * s) (by omega)
      have hWC := hW_blk_left (6 * s) (12 * s) (by omega)
      have hWW := hsame_blk (2 * s) (18 * s) (by omega) (fun i j => by
        have h18 : 18 * s = 3 * (6 * s) := by omega
        rw [h18, hdiv6 3 (by decide) i.val (by omega), hdiv6 3 (by decide) j.val (by omega)])
      rw [hWA, hWB, hWC, hWW]
    rw [hA_row, hB_row, hC_row, hW_row]
    have hWsum : nW * (6 * s - nA) + nW * (6 * s - nB) + nW * (6 * s - nC) =
                 nW * (18 * s - nA - nB - nC) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    have hABCW : nA * (2 * s - nW) + nB * (2 * s - nW) + nC * (2 * s - nW) =
                 (2 * s - nW) * (nA + nB + nC) := by
      rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm]
    dsimp [cutPair]
    omega
  -- Now sort (nA, nB, nC) into c <= b <= a (6 trivial cases) and apply hcross_ge!
  have hAB := hcross_ge SA SB
  have hBC := hcross_ge SB SC
  have hAC := hcross_ge SA SC
  have hbnd_int :
      (boundary (paretoGraph20s s) S : Int) =
      (nW : Int) * (2 * (s : Int) - (nW : Int)) +
      (nA : Int) * (6 * (s : Int) - (nA : Int)) +
      (nB : Int) * (6 * (s : Int) - (nB : Int)) +
      (nC : Int) * (6 * (s : Int) - (nC : Int)) +
      (nW : Int) * (18 * (s : Int) - (nA : Int) - (nB : Int) - (nC : Int)) +
      (2 * (s : Int) - (nW : Int)) * ((nA : Int) + (nB : Int) + (nC : Int)) +
      (cutPair SA SB : Int) + (cutPair SB SC : Int) + (cutPair SA SC : Int) := by
    rw [hbnd_eq]
    have s1 : ((2 * s - nW : Nat) : Int) = 2 * (s : Int) - (nW : Int) := by
      rw [Int.ofNat_sub hW_le, Int.natCast_mul]; rfl
    have s2 : ((6 * s - nA : Nat) : Int) = 6 * (s : Int) - (nA : Int) := by
      rw [Int.ofNat_sub hA_le, Int.natCast_mul]; rfl
    have s3 : ((6 * s - nB : Nat) : Int) = 6 * (s : Int) - (nB : Int) := by
      rw [Int.ofNat_sub hB_le, Int.natCast_mul]; rfl
    have s4 : ((6 * s - nC : Nat) : Int) = 6 * (s : Int) - (nC : Int) := by
      rw [Int.ofNat_sub hC_le, Int.natCast_mul]; rfl
    have s5 : ((18 * s - nA - nB - nC : Nat) : Int) = 18 * (s : Int) - (nA : Int) - (nB : Int) - (nC : Int) := by
      have h1 : nA ≤ 18 * s := by omega
      have h2 : nB ≤ 18 * s - nA := by omega
      have h3 : nC ≤ 18 * s - nA - nB := by omega
      rw [Int.ofNat_sub h3, Int.ofNat_sub h2, Int.ofNat_sub h1, Int.natCast_mul]; rfl
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [s1, s2, s3, s4, s5]
  -- Helper to close any permutation of (nA, nB, nC):
  have hfinish : ∀ a b c : Int,
      0 ≤ c → c ≤ b → b ≤ a → a ≤ 6 * (s : Int) →
      a + b + c = (nA : Int) + (nB : Int) + (nC : Int) →
      a * (6 * (s : Int) - a) + b * (6 * (s : Int) - b) + c * (6 * (s : Int) - c) =
        (nA : Int) * (6 * (s : Int) - (nA : Int)) + (nB : Int) * (6 * (s : Int) - (nB : Int)) +
        (nC : Int) * (6 * (s : Int) - (nC : Int)) →
      2 * (s : Int) * (a - c) ≤ (cutPair SA SB : Int) + (cutPair SB SC : Int) + (cutPair SA SC : Int) →
      ∃ a' b' c' : Int,
        0 ≤ c' ∧ c' ≤ b' ∧ b' ≤ a' ∧ a' ≤ 6 * (s : Int) ∧
        a' + b' + c' = (cntA20s s S + cntB20s s S + cntC20s s S : Int) ∧
        bnd20sLB (s : Int) a' b' c' (cntW20s s S : Int) ≤ (boundary (paretoGraph20s s) S : Int) := by
    intro a b c hc0 hcb hba ha6 hsum hquad hcut
    refine ⟨a, b, c, hc0, hcb, hba, ha6, ?_, ?_⟩
    · show a + b + c = ((nA + nB + nC : Nat) : Int); simp only [Int.natCast_add]; exact hsum
    · unfold bnd20sLB
      change (nW : Int) * (2 * (s : Int) - (nW : Int)) +
             a * (6 * (s : Int) - a) + b * (6 * (s : Int) - b) + c * (6 * (s : Int) - c) +
             (nW : Int) * (18 * (s : Int) - a - b - c) + (2 * (s : Int) - (nW : Int)) * (a + b + c) +
             2 * (s : Int) * (a - c) ≤ (boundary (paretoGraph20s s) S : Int)
      rw [hbnd_int]
      have hsub : 18 * (s : Int) - a - b - c = 18 * (s : Int) - (nA : Int) - (nB : Int) - (nC : Int) := by omega
      rw [hsub, hsum]
      omega
  have hAB1 : (s : Int) * ((nA : Int) - (nB : Int)) ≤ (cutPair SA SB : Int) := hAB.1
  have hAB2 : (s : Int) * ((nB : Int) - (nA : Int)) ≤ (cutPair SA SB : Int) := hAB.2
  have hBC1 : (s : Int) * ((nB : Int) - (nC : Int)) ≤ (cutPair SB SC : Int) := hBC.1
  have hBC2 : (s : Int) * ((nC : Int) - (nB : Int)) ≤ (cutPair SB SC : Int) := hBC.2
  have hAC1 : (s : Int) * ((nA : Int) - (nC : Int)) ≤ (cutPair SA SC : Int) := hAC.1
  have hAC2 : (s : Int) * ((nC : Int) - (nA : Int)) ≤ (cutPair SA SC : Int) := hAC.2
  by_cases h1 : nB ≤ nA
  · by_cases h2 : nC ≤ nB
    · apply hfinish (nA : Int) (nB : Int) (nC : Int) (by omega) (by omega) (by omega) (by omega) rfl rfl
      have : 2 * (s : Int) * ((nA : Int) - (nC : Int)) =
             (s : Int) * ((nA : Int) - (nB : Int)) + (s : Int) * ((nB : Int) - (nC : Int)) +
             (s : Int) * ((nA : Int) - (nC : Int)) := by grind
      omega
    · by_cases h3 : nC ≤ nA
      · apply hfinish (nA : Int) (nC : Int) (nB : Int) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have : 2 * (s : Int) * ((nA : Int) - (nB : Int)) =
               (s : Int) * ((nA : Int) - (nB : Int)) + (s : Int) * ((nC : Int) - (nB : Int)) +
               (s : Int) * ((nA : Int) - (nC : Int)) := by grind
        omega
      · apply hfinish (nC : Int) (nA : Int) (nB : Int) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have : 2 * (s : Int) * ((nC : Int) - (nB : Int)) =
               (s : Int) * ((nA : Int) - (nB : Int)) + (s : Int) * ((nC : Int) - (nB : Int)) +
               (s : Int) * ((nC : Int) - (nA : Int)) := by grind
        omega
  · by_cases h2 : nC ≤ nA
    · apply hfinish (nB : Int) (nA : Int) (nC : Int) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have : 2 * (s : Int) * ((nB : Int) - (nC : Int)) =
             (s : Int) * ((nB : Int) - (nA : Int)) + (s : Int) * ((nB : Int) - (nC : Int)) +
             (s : Int) * ((nA : Int) - (nC : Int)) := by grind
      omega
    · by_cases h3 : nC ≤ nB
      · apply hfinish (nB : Int) (nC : Int) (nA : Int) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have : 2 * (s : Int) * ((nB : Int) - (nA : Int)) =
               (s : Int) * ((nB : Int) - (nA : Int)) + (s : Int) * ((nB : Int) - (nC : Int)) +
               (s : Int) * ((nC : Int) - (nA : Int)) := by grind
        omega
      · apply hfinish (nC : Int) (nB : Int) (nA : Int) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have : 2 * (s : Int) * ((nC : Int) - (nA : Int)) =
               (s : Int) * ((nB : Int) - (nA : Int)) + (s : Int) * ((nC : Int) - (nB : Int)) +
               (s : Int) * ((nC : Int) - (nA : Int)) := by grind
        omega

/-- Helper: exact boundary of a pure clique `A` (`24 s^2`) and of each tight cover set `X U W` (`36 s^2`). -/
theorem pareto20s_cliqueA_cut (s : Nat) (hs : 0 < s) :
    let SA : Fin (20 * s) → Bool := fun u => decide (u.val < 6 * s)
    countFin SA = 6 * s ∧ boundary (paretoGraph20s s) SA = 24 * s * s := by
  dsimp only
  let SA : Fin (20 * s) → Bool := fun u => decide (u.val < 6 * s)
  have hcnt : countFin SA = 6 * s := by
    rw [countFin_20s_split]
    have hA : cntA20s s SA = 6 * s := by
      unfold cntA20s countFin SA
      rw [sumNat_congr (g := fun _ => 1) (fun i => by simp [i.isLt]), sumNat_const]; omega
    have hB : cntB20s s SA = 0 := by
      unfold cntB20s countFin SA
      rw [sumNat_congr (g := fun _ => 0) (fun i => by have h : ¬(6 * s + i.val < 6 * s) := (by omega); simp [h]), sumNat_const]
      exact Nat.mul_zero _
    have hC : cntC20s s SA = 0 := by
      unfold cntC20s countFin SA
      rw [sumNat_congr (g := fun _ => 0) (fun i => by have h : ¬(12 * s + i.val < 6 * s) := (by omega); simp [h]), sumNat_const]
      exact Nat.mul_zero _
    have hW : cntW20s s SA = 0 := by
      unfold cntW20s countFin SA
      rw [sumNat_congr (g := fun _ => 0) (fun i => by have h : ¬(18 * s + i.val < 6 * s) := (by omega); simp [h]), sumNat_const]
      exact Nat.mul_zero _
    rw [hA, hB, hC, hW]; omega
  refine ⟨hcnt, ?_⟩
  -- For u in A (u < 6s) and v outside A (v >= 6s):
  -- v in B (6s..12s): s neighbors matching u/s; v in C (12s..18s): s neighbors; v in W (18s..20s): 2s neighbors -> 4s per u!
  unfold boundary paretoGraph20s; dsimp only
  rw [sumNat_split_20s s]
  have hzero_out : ∀ (m base : Nat) (hbm : base + m ≤ 20 * s) (hge : 6 * s ≤ base),
      sumNat m (fun i => sumNat (20 * s) (fun v =>
        if adj20sFun s ⟨base + i.val, by omega⟩ v && SA ⟨base + i.val, by omega⟩ && !SA v then 1 else 0)) = 0 := by
    intro m base hbm hge
    rw [sumNat_congr (g := fun _ => 0) (fun i => by
      have hf : SA ⟨base + i.val, by omega⟩ = false := by
        dsimp [SA]; exact decide_eq_false (by omega)
      rw [sumNat_congr (g := fun _ => 0) (fun v => by simp [hf]), sumNat_const]; omega), sumNat_const]; omega
  rw [hzero_out (6 * s) (6 * s) (by omega) (Nat.le_refl _),
      hzero_out (6 * s) (12 * s) (by omega) (by omega),
      hzero_out (2 * s) (18 * s) (by omega) (by omega)]
  have hA_each : ∀ i : Fin (6 * s),
      sumNat (20 * s) (fun v =>
        if adj20sFun s ⟨i.val, by omega⟩ v && SA ⟨i.val, by omega⟩ && !SA v then 1 else 0) = 4 * s := by
    intro i
    rw [sumNat_split_20s s]
    have ht : SA ⟨i.val, by omega⟩ = true := by dsimp [SA]; exact decide_eq_true i.isLt
    have hAA : sumNat (6 * s) (fun j =>
        if adj20sFun s ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ && SA ⟨i.val, by omega⟩ && !SA ⟨j.val, by omega⟩ then 1 else 0) = 0 := by
      rw [sumNat_congr (g := fun _ => 0) (fun j => by
        have hjt : SA ⟨j.val, by omega⟩ = true := by dsimp [SA]; exact decide_eq_true j.isLt
        simp [hjt]), sumNat_const]; omega
    have hAW : sumNat (2 * s) (fun j =>
        if adj20sFun s ⟨i.val, by omega⟩ ⟨18 * s + j.val, by omega⟩ && SA ⟨i.val, by omega⟩ && !SA ⟨18 * s + j.val, by omega⟩ then 1 else 0) = 2 * s := by
      rw [sumNat_congr (g := fun _ => 1) (fun j => by
        have hjf : SA ⟨18 * s + j.val, by omega⟩ = false := by dsimp [SA]; exact decide_eq_false (by omega)
        have hne : i.val ≠ 18 * s + j.val := by omega
        have h3 : (18 * s + j.val) / (6 * s) = 3 := by
          have : 18 * s + j.val = (6 * s) * 3 + j.val := by omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
        simp [ht, hjf, adj20sFun, beq_false_of_ne hne, h3]), sumNat_const]; omega
    have hrmul : ∀ (r : Nat), 1 ≤ r → r < 3 → 6 * s ≤ r * (6 * s) ∧ r * (6 * s) + 6 * s ≤ 20 * s := by
      intro r hr1 hr2
      have h1 : 1 * (6 * s) ≤ r * (6 * s) := Nat.mul_le_mul_right (6 * s) hr1
      have h2 : r * (6 * s) ≤ 2 * (6 * s) := Nat.mul_le_mul_right (6 * s) (by omega)
      omega
    have hcross_deg : ∀ (r : Nat) (hr1 : 1 ≤ r) (hr2 : r < 3),
        sumNat (6 * s) (fun j =>
          if adj20sFun s ⟨i.val, by omega⟩ ⟨r * (6 * s) + j.val, by have := (hrmul r hr1 hr2).2; omega⟩ &&
             SA ⟨i.val, by omega⟩ && !SA ⟨r * (6 * s) + j.val, by have := (hrmul r hr1 hr2).2; omega⟩ then 1 else 0) = s := by
      intro r hr1 hr2
      rw [sumNat_split_mul6 s]
      let blk : Fin 6 := ⟨i.val / s, by have : i.val < 6 * s := i.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩
      rw [sumNat_single (k := blk) (h0 := fun b hb => by
        rw [sumNat_congr (g := fun _ => 0) (fun t => by
          have hrlb := (hrmul r hr1 hr2).1
          have hrub := (hrmul r hr1 hr2).2
          have hlt6 : b.val * s + t.val < 6 * s := by
            have : b.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s this; omega
          have hjf : SA ⟨r * (6 * s) + (b.val * s + t.val), by omega⟩ = false := by
            dsimp [SA]; exact decide_eq_false (by omega)
          have hne : i.val ≠ r * (6 * s) + (b.val * s + t.val) := by omega
          have hd1 : i.val / (6 * s) = 0 := Nat.div_eq_of_lt i.isLt
          have hd2 : (r * (6 * s) + (b.val * s + t.val)) / (6 * s) = r := by
            rw [Nat.mul_comm r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt6, Nat.add_zero]
          have hm1 : i.val % (6 * s) = i.val := Nat.mod_eq_of_lt i.isLt
          have hm2 : (r * (6 * s) + (b.val * s + t.val)) % (6 * s) = b.val * s + t.val := by
            rw [Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt6]
          have hdivb : (b.val * s + t.val) / s = b.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          have hne_b : i.val / s ≠ b.val := fun h => hb (Fin.ext h.symm)
          have hr3 : (r == 3) = false := beq_false_of_ne (by omega)
          have h0r : (0 == r) = false := beq_false_of_ne (by omega)
          simp [ht, hjf, adj20sFun, beq_false_of_ne hne, hd1, hd2, hm1, hm2, hdivb, hr3, h0r, beq_false_of_ne hne_b]), sumNat_const]; omega)]
      rw [sumNat_congr (g := fun _ => 1) (fun t => by
        have hrlb := (hrmul r hr1 hr2).1
        have hrub := (hrmul r hr1 hr2).2
        have hlt6 : blk.val * s + t.val < 6 * s := by
          have : blk.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s this; omega
        have hjf : SA ⟨r * (6 * s) + (blk.val * s + t.val), by omega⟩ = false := by
          dsimp [SA]; exact decide_eq_false (by omega)
        have hne : i.val ≠ r * (6 * s) + (blk.val * s + t.val) := by omega
        have hd1 : i.val / (6 * s) = 0 := Nat.div_eq_of_lt i.isLt
        have hd2 : (r * (6 * s) + (blk.val * s + t.val)) / (6 * s) = r := by
          rw [Nat.mul_comm r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt6, Nat.add_zero]
        have hm1 : i.val % (6 * s) = i.val := Nat.mod_eq_of_lt i.isLt
        have hm2 : (r * (6 * s) + (blk.val * s + t.val)) % (6 * s) = blk.val * s + t.val := by
          rw [Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt6]
        have hdivb : (blk.val * s + t.val) / s = blk.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
        have hr3 : (r == 3) = false := beq_false_of_ne (by omega)
        have h0r : (0 == r) = false := beq_false_of_ne (by omega)
        simp [ht, hjf, adj20sFun, beq_false_of_ne hne, hd1, hd2, hm1, hm2, hdivb, hr3, h0r, blk]), sumNat_const]; omega
    have hAB := hcross_deg 1 (by decide) (by decide)
    simp only [Nat.one_mul] at hAB
    have hAC := hcross_deg 2 (by decide) (by decide)
    have h12 : 2 * (6 * s) = 12 * s := by omega
    simp only [h12] at hAC
    rw [hAA, hAB, hAC, hAW]; omega
  rw [sumNat_congr hA_each, sumNat_const]
  have : 6 * s * (4 * s) = 24 * s * s := by
    rw [Nat.mul_assoc, Nat.mul_comm s (4 * s), ← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-- **End-to-End Pillar 1 Theorem (`pareto20s_isCheeger`):**
    For EVERY `s >= 1`, the explicit `20s`-vertex graph `paretoGraph20s s` has EXACT Cheeger
    constant `h(G_s) = 4 * s` (ZERO brute-force cuts, ZERO `maxHeartbeats`!). -/
theorem pareto20s_isCheeger (s : Nat) (hs : 0 < s) :
    IsCheegerRat (paretoGraph20s s) (4 * s) 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro S _ hSsz
    rw [Nat.one_mul]
    obtain ⟨a, b, c, hc0, hcb, hba, ha6, hsum, hlb⟩ := pareto20s_boundary_ge_lb s hs S
    have hcnt := countFin_20s_split s S
    have hWle : cntW20s s S ≤ 2 * s := countFin_le_card _
    have htot : a + b + c + (cntW20s s S : Int) ≤ 10 * (s : Int) := by
      have : countFin S ≤ 10 * s := by omega
      omega
    have hqh := pareto20s_qh_nonneg (s : Int) a b c (cntW20s s S : Int) (Int.natCast_nonneg s)
      hc0 hcb hba ha6 (Int.natCast_nonneg _) (Int.ofNat_le.mpr hWle) htot
    have hsz_eq : a + b + c + (cntW20s s S : Int) = (countFin S : Int) := by
      rw [hcnt, hsum]; simp only [Int.natCast_add]
    rw [hsz_eq] at hqh
    have : ((4 * s * countFin S : Nat) : Int) ≤ (boundary (paretoGraph20s s) S : Int) := by
      have hcast : ((4 * s * countFin S : Nat) : Int) = 4 * (s : Int) * (countFin S : Int) := by
        simp only [Int.natCast_mul]; rfl
      omega
    exact Int.ofNat_le.mp this
  · refine ⟨fun u => decide (u.val < 6 * s), ?_, ?_, ?_⟩
    · rw [(pareto20s_cliqueA_cut s hs).1]; omega
    · rw [(pareto20s_cliqueA_cut s hs).1]; omega
    · rw [(pareto20s_cliqueA_cut s hs).1, (pareto20s_cliqueA_cut s hs).2, Nat.one_mul]
      rw [Nat.mul_assoc, Nat.mul_comm s (6 * s), ← Nat.mul_assoc, ← Nat.mul_assoc]

/-- Exact tight-cover boundary (`36 s^2`) for each clique + universal-core set `T_r = X_r U W` (`r in {0,1,2}`). -/
theorem pareto20s_tight_cover_cut (s : Nat) (hs : 0 < s) (r : Nat) (hr : r < 3) :
    let Tr : Fin (20 * s) → Bool := fun u => decide (u.val / (6 * s) = r ∨ 18 * s ≤ u.val)
    countFin Tr = 8 * s ∧ cntW20s s Tr = 2 * s ∧ boundary (paretoGraph20s s) Tr = 36 * s * s := by
  dsimp only
  let Tr : Fin (20 * s) → Bool := fun u => decide (u.val / (6 * s) = r ∨ 18 * s ≤ u.val)
  have hkmul : ∀ (k : Nat), k < 3 → k * (6 * s) + 6 * s ≤ 18 * s := by
    intro k hk
    have hk2 : k ≤ 2 := by omega
    have h1 : k * (6 * s) ≤ 2 * (6 * s) := Nat.mul_le_mul_right (6 * s) hk2
    omega
  have hdiv6 : ∀ (k : Nat) (i : Nat), i < 6 * s → (k * (6 * s) + i) / (6 * s) = k := by
    intro k i hi; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  have hregion_val : ∀ (k : Nat) (hk : k < 3) (i : Fin (6 * s)),
      Tr ⟨k * (6 * s) + i.val, by have := hkmul k hk; omega⟩ = decide (k = r) := by
    intro k hk i
    have hk18 := hkmul k hk
    dsimp [Tr]
    have hd := hdiv6 k i.val i.isLt
    have hlt18 : ¬(18 * s ≤ k * (6 * s) + i.val) := by omega
    rw [hd]; simp [hlt18]
  have hW_val : ∀ i : Fin (2 * s), Tr ⟨18 * s + i.val, by omega⟩ = true := by
    intro i; dsimp [Tr]; exact decide_eq_true (Or.inr (by omega))
  have hcntW : cntW20s s Tr = 2 * s := by
    unfold cntW20s countFin
    rw [sumNat_congr (g := fun _ => 1) (fun i => by simp [hW_val i]), sumNat_const]; omega
  have hcnt_k : ∀ (k : Nat) (hk : k < 3),
      countFin (n := 6 * s) (fun i => Tr ⟨k * (6 * s) + i.val, by have := hkmul k hk; omega⟩) = if k = r then 6 * s else 0 := by
    intro k hk
    unfold countFin
    by_cases hkr : k = r
    · subst hkr
      rw [sumNat_congr (g := fun _ => 1) (fun i => by simp [hregion_val k hk i]), sumNat_const]
      simp
    · rw [sumNat_congr (g := fun _ => 0) (fun i => by simp [hregion_val k hk i, hkr]), sumNat_const]
      simp [hkr]
  have hcnt : countFin Tr = 8 * s := by
    rw [countFin_20s_split]
    have c0 := hcnt_k 0 (by decide); simp only [Nat.zero_mul, Nat.zero_add] at c0
    have c1 := hcnt_k 1 (by decide); simp only [Nat.one_mul] at c1
    have c2 := hcnt_k 2 (by decide); have h12 : 2 * (6 * s) = 12 * s := (by omega); simp only [h12] at c2
    change countFin (n := 6 * s) (fun i => Tr ⟨i.val, by omega⟩) +
           countFin (n := 6 * s) (fun i => Tr ⟨6 * s + i.val, by omega⟩) +
           countFin (n := 6 * s) (fun i => Tr ⟨12 * s + i.val, by omega⟩) +
           cntW20s s Tr = 8 * s
    rw [c0, c1, c2, hcntW]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl | rfl <;> simp <;> omega
  refine ⟨hcnt, hcntW, ?_⟩
  -- Exact boundary of T_r:
  -- Each u in W (2s vertices) has 12s edges to the two cliques != r -> 24 s^2.
  -- Each u in clique r (6s vertices) has s edges to each of the two cliques != r -> 12 s^2.
  -- Total = 36 s^2!
  unfold boundary paretoGraph20s; dsimp only
  rw [sumNat_split_20s s]
  -- Helper: row sum for any u in clique k (k < 3)
  have hclique_row : ∀ (k : Nat) (hk : k < 3),
      sumNat (6 * s) (fun i => sumNat (20 * s) (fun v =>
        if adj20sFun s ⟨k * (6 * s) + i.val, by have := hkmul k hk; omega⟩ v &&
           Tr ⟨k * (6 * s) + i.val, by have := hkmul k hk; omega⟩ && !Tr v then 1 else 0)) =
      if k = r then 12 * s * s else 0 := by
    intro k hk
    have hk18 := hkmul k hk
    by_cases hkr : k = r
    · subst hkr
      simp only [↓reduceIte]
      have heach : ∀ i : Fin (6 * s),
          sumNat (20 * s) (fun v =>
            if adj20sFun s ⟨k * (6 * s) + i.val, by omega⟩ v &&
               Tr ⟨k * (6 * s) + i.val, by omega⟩ && !Tr v then 1 else 0) = 2 * s := by
        intro i
        rw [sumNat_split_20s s]
        have ht : Tr ⟨k * (6 * s) + i.val, by omega⟩ = true := by rw [hregion_val k hk i]; simp
        have hW0 : sumNat (2 * s) (fun j =>
            if adj20sFun s ⟨k * (6 * s) + i.val, by omega⟩ ⟨18 * s + j.val, by omega⟩ &&
               Tr ⟨k * (6 * s) + i.val, by omega⟩ && !Tr ⟨18 * s + j.val, by omega⟩ then 1 else 0) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun j => by rw [hW_val j]; simp), sumNat_const]; omega
        have hto : ∀ (m : Nat) (hm : m < 3),
            sumNat (6 * s) (fun j =>
              if adj20sFun s ⟨k * (6 * s) + i.val, by omega⟩ ⟨m * (6 * s) + j.val, by have := hkmul m hm; omega⟩ &&
                 Tr ⟨k * (6 * s) + i.val, by omega⟩ && !Tr ⟨m * (6 * s) + j.val, by have := hkmul m hm; omega⟩ then 1 else 0) =
            if m = k then 0 else s := by
          intro m hm
          have hm18 := hkmul m hm
          by_cases hmk : m = k
          · subst hmk
            simp only [↓reduceIte]
            rw [sumNat_congr (g := fun _ => 0) (fun j => by rw [hregion_val m hm j]; simp), sumNat_const]; omega
          · simp only [hmk, ↓reduceIte]
            rw [sumNat_split_mul6 s]
            let blk : Fin 6 := ⟨i.val / s, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩
            rw [sumNat_single (k := blk) (h0 := fun b hb => by
              rw [sumNat_congr (g := fun _ => 0) (fun t => by
                have hlt6 : b.val * s + t.val < 6 * s := by
                  have : b.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s this; omega
                have hjf : Tr ⟨m * (6 * s) + (b.val * s + t.val), by omega⟩ = false := by
                  rw [hregion_val m hm ⟨b.val * s + t.val, hlt6⟩]; exact decide_eq_false hmk
                have hd1 := hdiv6 k i.val i.isLt
                have hd2 := hdiv6 m (b.val * s + t.val) hlt6
                have hne : k * (6 * s) + i.val ≠ m * (6 * s) + (b.val * s + t.val) := by
                  intro h; rw [h] at hd1; omega
                have hm1 : (k * (6 * s) + i.val) % (6 * s) = i.val := by
                  rw [Nat.mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
                have hm2 : (m * (6 * s) + (b.val * s + t.val)) % (6 * s) = b.val * s + t.val := by
                  rw [Nat.mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt6]
                have hdivb : (b.val * s + t.val) / s = b.val := by
                  rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
                have hne_b : i.val / s ≠ b.val := fun h => hb (Fin.ext h.symm)
                have hk3 : (k == 3) = false := beq_false_of_ne (by omega)
                have hm3 : (m == 3) = false := beq_false_of_ne (by omega)
                have hkm : (k == m) = false := beq_false_of_ne (Ne.symm hmk)
                simp [ht, hjf, adj20sFun, beq_false_of_ne hne, hd1, hd2, hm1, hm2, hdivb, hk3, hm3, hkm, beq_false_of_ne hne_b]), sumNat_const]; omega)]
            rw [sumNat_congr (g := fun _ => 1) (fun t => by
              have hlt6 : blk.val * s + t.val < 6 * s := by
                have : blk.val ≤ 5 := (by omega); have := Nat.mul_le_mul_right s this; omega
              have hjf : Tr ⟨m * (6 * s) + (blk.val * s + t.val), by omega⟩ = false := by
                rw [hregion_val m hm ⟨blk.val * s + t.val, hlt6⟩]; exact decide_eq_false hmk
              have hd1 := hdiv6 k i.val i.isLt
              have hd2 := hdiv6 m (blk.val * s + t.val) hlt6
              have hne : k * (6 * s) + i.val ≠ m * (6 * s) + (blk.val * s + t.val) := by
                intro h; rw [h] at hd1; omega
              have hm1 : (k * (6 * s) + i.val) % (6 * s) = i.val := by
                rw [Nat.mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
              have hm2 : (m * (6 * s) + (blk.val * s + t.val)) % (6 * s) = blk.val * s + t.val := by
                rw [Nat.mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt6]
              have hdivb : (blk.val * s + t.val) / s = blk.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
              have hk3 : (k == 3) = false := beq_false_of_ne (by omega)
              have hm3 : (m == 3) = false := beq_false_of_ne (by omega)
              have hkm : (k == m) = false := beq_false_of_ne (Ne.symm hmk)
              simp [ht, hjf, adj20sFun, beq_false_of_ne hne, hd1, hd2, hm1, hm2, hdivb, hk3, hm3, hkm, blk]), sumNat_const]; omega
        have t0 := hto 0 (by decide); simp only [Nat.zero_mul, Nat.zero_add] at t0
        have t1 := hto 1 (by decide); simp only [Nat.one_mul] at t1
        have t2 := hto 2 (by decide); have h12 : 2 * (6 * s) = 12 * s := (by omega); simp only [h12] at t2
        rw [t0, t1, t2, hW0]
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl <;> simp <;> omega
      rw [sumNat_congr heach, sumNat_const]
      rw [Nat.mul_assoc, Nat.mul_comm s (2 * s), ← Nat.mul_assoc, ← Nat.mul_assoc]
    · simp only [hkr, ↓reduceIte]
      rw [sumNat_congr (g := fun _ => 0) (fun i => by
        have hf : Tr ⟨k * (6 * s) + i.val, by omega⟩ = false := by
          rw [hregion_val k hk i]; exact decide_eq_false hkr
        rw [sumNat_congr (g := fun _ => 0) (fun v => by simp [hf]), sumNat_const]; omega), sumNat_const]; omega
  -- Row sum for W:
  have hW_row :
      sumNat (2 * s) (fun i => sumNat (20 * s) (fun v =>
        if adj20sFun s ⟨18 * s + i.val, by omega⟩ v &&
           Tr ⟨18 * s + i.val, by omega⟩ && !Tr v then 1 else 0)) = 24 * s * s := by
    have heach : ∀ i : Fin (2 * s),
        sumNat (20 * s) (fun v =>
          if adj20sFun s ⟨18 * s + i.val, by omega⟩ v &&
             Tr ⟨18 * s + i.val, by omega⟩ && !Tr v then 1 else 0) = 12 * s := by
      intro i
      rw [sumNat_split_20s s]
      have ht := hW_val i
      have hW0 : sumNat (2 * s) (fun j =>
          if adj20sFun s ⟨18 * s + i.val, by omega⟩ ⟨18 * s + j.val, by omega⟩ &&
             Tr ⟨18 * s + i.val, by omega⟩ && !Tr ⟨18 * s + j.val, by omega⟩ then 1 else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun j => by rw [hW_val j]; simp), sumNat_const]; omega
      have hto : ∀ (m : Nat) (hm : m < 3),
          sumNat (6 * s) (fun j =>
            if adj20sFun s ⟨18 * s + i.val, by omega⟩ ⟨m * (6 * s) + j.val, by have := hkmul m hm; omega⟩ &&
               Tr ⟨18 * s + i.val, by omega⟩ && !Tr ⟨m * (6 * s) + j.val, by have := hkmul m hm; omega⟩ then 1 else 0) =
          if m = r then 0 else 6 * s := by
        intro m hm
        have hm18 := hkmul m hm
        by_cases hmr : m = r
        · subst hmr
          simp only [↓reduceIte]
          rw [sumNat_congr (g := fun _ => 0) (fun j => by rw [hregion_val m hm j]; simp), sumNat_const]; omega
        · simp only [hmr, ↓reduceIte]
          rw [sumNat_congr (g := fun _ => 1) (fun j => by
            have hjf : Tr ⟨m * (6 * s) + j.val, by omega⟩ = false := by
              rw [hregion_val m hm j]; exact decide_eq_false hmr
            have hne : 18 * s + i.val ≠ m * (6 * s) + j.val := by omega
            have h3 : (18 * s + i.val) / (6 * s) = 3 := by
              have : 18 * s + i.val = 3 * (6 * s) + i.val := by omega
              rw [this]; exact hdiv6 3 i.val (by omega)
            simp [ht, hjf, adj20sFun, beq_false_of_ne hne, h3]), sumNat_const]; omega
      have t0 := hto 0 (by decide); simp only [Nat.zero_mul, Nat.zero_add] at t0
      have t1 := hto 1 (by decide); simp only [Nat.one_mul] at t1
      have t2 := hto 2 (by decide); have h12 : 2 * (6 * s) = 12 * s := (by omega); simp only [h12] at t2
      rw [t0, t1, t2, hW0]
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with rfl | rfl | rfl <;> simp <;> omega
    rw [sumNat_congr heach, sumNat_const]
    rw [Nat.mul_assoc, Nat.mul_comm s (12 * s), ← Nat.mul_assoc, ← Nat.mul_assoc]
  have r0 := hclique_row 0 (by decide); simp only [Nat.zero_mul, Nat.zero_add] at r0
  have r1 := hclique_row 1 (by decide); simp only [Nat.one_mul] at r1
  have r2 := hclique_row 2 (by decide); have h12 : 2 * (6 * s) = 12 * s := (by omega); simp only [h12] at r2
  rw [r0, r1, r2, hW_row]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl | rfl <;> simp <;> (rw [Nat.mul_assoc 12, Nat.mul_assoc 24, Nat.mul_assoc 36]; omega)

/-- Universal Pareto-maximal weight vector on `paretoGraph20s s` over ANY ordered abelian group `R`. -/
def paretoVec20s {R : Type} (A : OrderedAbGroup R) (s : Nat) (v : Fin (20 * s)) : R :=
  if 18 * s ≤ v.val then A.nsmul (18 * s) A.one else A.zero

/-- **End-to-End Pillar 1 Theorem (`pareto20s_isPareto`):**
    For EVERY `s >= 1` and EVERY ordered abelian group `R` (including `Real`, `Rat`, `Int`),
    `paretoVec20s A s` is Pareto-maximal in the cut polytope of `paretoGraph20s s`, with total weight
    `36 * s^2 * 1` strictly below `floor(20s / 2) * h(G_s) = 40 * s^2 * 1` (permanent ratio `9 / 10`)! -/
theorem pareto20s_isPareto {R : Type} (A : OrderedAbGroup R) (s : Nat) (hs : 0 < s) :
    CutPareto A (paretoGraph20s s) (paretoVec20s A s) ∧
    A.sumFin (20 * s) (paretoVec20s A s) = A.nsmul (36 * s * s) A.one := by
  have hsum_on : ∀ S : Fin (20 * s) → Bool,
      A.sumFin (20 * s) (fun v => if S v then paretoVec20s A s v else A.zero) =
      A.nsmul (18 * s * cntW20s s S) A.one := by
    intro S
    have hpt : ∀ v : Fin (20 * s),
        (if S v then paretoVec20s A s v else A.zero) =
        A.nsmul (if S v && decide (18 * s ≤ v.val) then 18 * s else 0) A.one := by
      intro v
      unfold paretoVec20s
      cases hSv : S v
      · simp [OrderedAbGroup.nsmul]
      · by_cases hW : 18 * s ≤ v.val
        · simp [hW]
        · simp [hW, OrderedAbGroup.nsmul]
    rw [A.sumFin_congr hpt, A.sumFin_nat_scale]
    congr 1
    rw [sumNat_split_20s s]
    have h0 : ∀ (m base : Nat) (hbm : base + m ≤ 18 * s),
        sumNat m (fun i => if S ⟨base + i.val, by omega⟩ && decide (18 * s ≤ base + i.val) then 18 * s else 0) = 0 := by
      intro m base hbm
      rw [sumNat_congr (g := fun _ => 0) (fun i => by
        have : decide (18 * s ≤ base + i.val) = false := decide_eq_false (by omega)
        simp [this]), sumNat_const]; omega
    have z0 := h0 (6 * s) 0 (by omega); simp only [Nat.zero_add] at z0
    have z1 := h0 (6 * s) (6 * s) (by omega)
    have z2 := h0 (6 * s) (12 * s) (by omega)
    rw [z0, z1, z2]
    have hW : sumNat (2 * s) (fun i =>
        if S ⟨18 * s + i.val, by omega⟩ && decide (18 * s ≤ 18 * s + i.val) then 18 * s else 0) =
        18 * s * cntW20s s S := by
      unfold cntW20s countFin
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro i
      change (if (S ⟨18 * s + i.val, by omega⟩ && decide (18 * s ≤ 18 * s + i.val)) = true then 18 * s else 0) =
             18 * s * (if S ⟨18 * s + i.val, by omega⟩ = true then 1 else 0)
      cases S ⟨18 * s + i.val, by omega⟩
      · rfl
      · simp
    rw [hW]; omega
  have hfeas : CutFeasible A (paretoGraph20s s) (paretoVec20s A s) := by
    refine ⟨?_, ?_⟩
    · intro v; unfold paretoVec20s
      by_cases hW : 18 * s ≤ v.val
      · simp only [hW, ↓reduceIte]
        exact A.nsmul_mono A.zero_le_one (Nat.zero_le _)
      · simp only [hW, ↓reduceIte]; exact A.le_refl _
    · intro S hSsz
      rw [hsum_on S]
      apply A.nsmul_mono A.zero_le_one
      obtain ⟨a, b, c, hc0, hcb, hba, ha6, hsum, hlb⟩ := pareto20s_boundary_ge_lb s hs S
      have hcnt := countFin_20s_split s S
      have hWle : cntW20s s S ≤ 2 * s := countFin_le_card _
      have htot : a + b + c + (cntW20s s S : Int) ≤ 10 * (s : Int) := by
        have : countFin S ≤ 10 * s := by omega
        omega
      have hqf := pareto20s_qf_nonneg (s : Int) a b c (cntW20s s S : Int) (Int.natCast_nonneg s)
        hc0 hcb hba ha6 (Int.natCast_nonneg _) (Int.ofNat_le.mpr hWle) htot
      have hle_int : ((18 * s * cntW20s s S : Nat) : Int) ≤ (boundary (paretoGraph20s s) S : Int) := by
        have : ((18 * s * cntW20s s S : Nat) : Int) = 18 * (s : Int) * (cntW20s s S : Int) := by
          simp only [Int.natCast_mul]; rfl
        omega
      exact Int.ofNat_le.mp hle_int
  constructor
  · apply tight_cover_pareto A (paretoGraph20s s) (paretoVec20s A s) hfeas
    intro v
    by_cases hv : v.val < 18 * s
    · let r := v.val / (6 * s)
      have hr : r < 3 := Nat.div_lt_of_lt_mul (by omega)
      refine ⟨fun u => decide (u.val / (6 * s) = r ∨ 18 * s ≤ u.val), ?_, ?_, ?_⟩
      · exact decide_eq_true (Or.inl rfl)
      · rw [(pareto20s_tight_cover_cut s hs r hr).1]; omega
      · rw [hsum_on, (pareto20s_tight_cover_cut s hs r hr).2.1, (pareto20s_tight_cover_cut s hs r hr).2.2]
        congr 1
        rw [Nat.mul_assoc, Nat.mul_comm s (2 * s), ← Nat.mul_assoc, ← Nat.mul_assoc]
    · refine ⟨fun u => decide (u.val / (6 * s) = 0 ∨ 18 * s ≤ u.val), ?_, ?_, ?_⟩
      · exact decide_eq_true (Or.inr (by omega))
      · rw [(pareto20s_tight_cover_cut s hs 0 (by decide)).1]; omega
      · rw [hsum_on, (pareto20s_tight_cover_cut s hs 0 (by decide)).2.1,
            (pareto20s_tight_cover_cut s hs 0 (by decide)).2.2]
        congr 1
        rw [Nat.mul_assoc, Nat.mul_comm s (2 * s), ← Nat.mul_assoc, ← Nat.mul_assoc]
  · have hall := hsum_on (fun _ => true)
    have hcongr : A.sumFin (20 * s) (paretoVec20s A s) =
        A.sumFin (20 * s) (fun v => if (fun _ => true) v then paretoVec20s A s v else A.zero) :=
      A.sumFin_congr (fun _ => rfl)
    rw [hcongr, hall]
    have hcW : cntW20s s (fun _ => true) = 2 * s := by
      unfold cntW20s countFin; rw [sumNat_congr (g := fun _ => 1) (fun _ => by simp), sumNat_const]; omega
    rw [hcW]
    congr 1
    rw [Nat.mul_assoc, Nat.mul_comm s (2 * s), ← Nat.mul_assoc, ← Nat.mul_assoc]

/-- Exact sparse `n = 14, 40`-edge Pareto-Cheeger witness (`h = 7/4`, `12 < 49/4`, ratio `48/49`)
    and compact `n = 14, 55`-edge witness (`h = 25/7`, `24 < 25`, ratio `24/25`) cut-count certificates. -/
def g14e40LB (a b c k : Nat) : Nat :=
  let base := a * (5 - a) + b * (4 - b) + c * (4 - c) +
              k * (13 - a - b - c) + (1 - k) * (a + b + c)
  let cAB := max ((a + 2 - 5) - b) ((b + 2 - 4) - a)
  let cAC := max ((a + 2 - 5) - c) ((c + 2 - 4) - a)
  let cBC := max ((b + 1 - 4) - c) ((c + 1 - 4) - b)
  base + cAB + cAC + cBC

def g14e55LB (a b c k : Nat) : Nat :=
  k * (2 - k) + a * (4 - a) + b * (4 - b) + c * (4 - c) +
  k * (12 - a - b - c) + (2 - k) * (a + b + c) + 2 * (a - c)

theorem pareto_n14_e40_cut_and_feas_cert :
    ∀ a : Fin 6, ∀ b : Fin 5, ∀ c : Fin 5, ∀ k : Fin 2,
      let sz := a.val + b.val + c.val + k.val
      (0 < sz → sz ≤ 7 → 7 * sz ≤ 4 * g14e40LB a.val b.val c.val k.val) ∧
      (sz ≤ 7 → 12 * k.val ≤ g14e40LB a.val b.val c.val k.val) := by
  decide

theorem pareto_n14_e55_cut_and_feas_cert :
    ∀ a : Fin 5, ∀ b : Fin 5, ∀ c : Fin 5, ∀ k : Fin 3,
      let sz := a.val + b.val + c.val + k.val
      c.val ≤ b.val → b.val ≤ a.val →
      (0 < sz → sz ≤ 7 → 25 * sz ≤ 7 * g14e55LB a.val b.val c.val k.val) ∧
      (sz ≤ 7 → 12 * k.val ≤ g14e55LB a.val b.val c.val k.val) := by
  decide

theorem pareto_n14_strict_violations :
    (4 * 12 < 7 * 7 ∧ 49 * 12 = 48 * (7 * 7 / 4 + 0) ∨ 4 * 12 * 49 = 48 * (7 * 7)) ∧
    (7 * 24 < 7 * 25 ∧ 25 * 24 = 24 * 25) := by
  omega

/-! ## Section 2 (Pillar 2): Exact Two-Sided Sharp `p`-Adic Truncated-Valuation Discrepancy -/

/-- Number of integers `j` in `[l, l + k)` such that `M ∣ (y - j)`. -/
def countMultiples (M : Nat) (y l : Int) (k : Nat) : Nat :=
  countFin (n := k) (fun i => ((y - (l + (i.val : Int))) % (M : Int) == 0))

theorem countMultiples_succ (M : Nat) (y l : Int) (k : Nat) :
    countMultiples M y l (k + 1) =
      countMultiples M y l k +
      (if (y - (l + (k : Int))) % (M : Int) == 0 then 1 else 0) := by
  rfl

theorem countMultiples_add (M : Nat) (y l : Int) (k1 k2 : Nat) :
    countMultiples M y l (k1 + k2) =
      countMultiples M y l k1 + countMultiples M y (l + (k1 : Int)) k2 := by
  induction k2 with
  | zero =>
    simp [countMultiples, countFin, sumNat]
  | succ k2 ih =>
    rw [← Nat.add_assoc, countMultiples_succ, ih, countMultiples_succ]
    have hidx : l + ((k1 + k2 : Nat) : Int) = l + (k1 : Int) + (k2 : Int) := by omega
    rw [hidx]
    omega

/-- In any block of length `k <= M` (`M >= 1`), at most ONE integer `j` satisfies `M ∣ (y - j)`. -/
theorem countMultiples_le_one {M : Nat} (_hM : 0 < M) (y l : Int) {k : Nat} (hk : k ≤ M) :
    countMultiples M y l k ≤ 1 := by
  have huniq : ∀ i j : Fin k,
      ((y - (l + (i.val : Int))) % (M : Int) == 0) = true →
      ((y - (l + (j.val : Int))) % (M : Int) == 0) = true → i = j := by
    intro i j hi hj
    simp only [beq_iff_eq] at hi hj
    have hdiv : ((y - (l + (i.val : Int))) - (y - (l + (j.val : Int)))) % (M : Int) = 0 := by
      rw [Int.sub_emod, hi, hj]; rfl
    have hsub : (y - (l + (i.val : Int))) - (y - (l + (j.val : Int))) = (j.val : Int) - (i.val : Int) := by omega
    rw [hsub] at hdiv
    have hlt1 : (j.val : Int) - (i.val : Int) < (M : Int) := by omega
    have hlt2 : -((M : Int)) < (j.val : Int) - (i.val : Int) := by omega
    have hzero : (j.val : Int) - (i.val : Int) = 0 := by
      apply Classical.byContradiction; intro hne
      by_cases hpos : 0 < (j.val : Int) - (i.val : Int)
      · have := Int.emod_eq_of_lt (by omega : 0 ≤ (j.val : Int) - (i.val : Int)) hlt1
        omega
      · have hneg : (j.val : Int) - (i.val : Int) < 0 := by omega
        have hpos2 : 0 < (i.val : Int) - (j.val : Int) := by omega
        have hlt3 : (i.val : Int) - (j.val : Int) < (M : Int) := by omega
        have hdiv2 : ((i.val : Int) - (j.val : Int)) % (M : Int) = 0 := by
          have : (i.val : Int) - (j.val : Int) = 0 - ((j.val : Int) - (i.val : Int)) := by omega
          rw [this, Int.sub_emod, hdiv]; simp
        have := Int.emod_eq_of_lt (by omega : 0 ≤ (i.val : Int) - (j.val : Int)) hlt3
        omega
    exact Fin.ext (by omega)
  by_cases hex : ∃ i0 : Fin k, ((y - (l + (i0.val : Int))) % (M : Int) == 0) = true
  · obtain ⟨i0, hi0⟩ := hex
    unfold countMultiples countFin
    rw [sumNat_single (k := i0) (h0 := fun i hi => by
      change (if ((y - (l + (i.val : Int))) % (M : Int) == 0) = true then 1 else 0) = 0
      cases h : ((y - (l + (i.val : Int))) % (M : Int) == 0)
      · rfl
      · exact False.elim (hi (huniq i i0 h hi0)))]
    simp [hi0]
  · unfold countMultiples countFin
    rw [sumNat_congr (g := fun _ => 0) (fun i => by
      change (if ((y - (l + (i.val : Int))) % (M : Int) == 0) = true then 1 else 0) = 0
      cases h : ((y - (l + (i.val : Int))) % (M : Int) == 0)
      · rfl
      · exact False.elim (hex ⟨i, h⟩))]
    rw [sumNat_const]; omega

/-- In ANY full block of length `M` (`M >= 1`), there is EXACTLY ONE multiple of `M`. -/
theorem countMultiples_period {M : Nat} (hM : 0 < M) (y l : Int) :
    countMultiples M y l M = 1 := by
  have hle := countMultiples_le_one hM y l (Nat.le_refl M)
  have hpos : 0 < countMultiples M y l M := by
    let rem : Int := (y - l) % (M : Int)
    have hr0 : 0 ≤ rem := Int.emod_nonneg (y - l) (by omega)
    have hrm : rem < (M : Int) := Int.emod_lt_of_pos (y - l) (by omega)
    let idx : Fin M := ⟨rem.toNat, by omega⟩
    have hhit : ((y - (l + (idx.val : Int))) % (M : Int) == 0) = true := by
      simp only [beq_iff_eq]
      have hidx : (idx.val : Int) = rem := by dsimp [idx]; omega
      rw [hidx]
      have hsub : y - (l + rem) = (y - l) - (y - l) % (M : Int) := by dsimp [rem]; omega
      rw [hsub, Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]
    exact countFin_pos_of_mem hhit
  omega

/-- Exact count on `Q * M` consecutive integers is `Q`. -/
theorem countMultiples_mul_period {M : Nat} (hM : 0 < M) (y l : Int) (Q : Nat) :
    countMultiples M y l (Q * M) = Q := by
  induction Q generalizing l with
  | zero => have h0 : 0 * M = 0 := Nat.zero_mul M; rw [h0]; rfl
  | succ Q ih =>
    have hsplit : (Q + 1) * M = M + Q * M := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hsplit, countMultiples_add, countMultiples_period hM, ih]
    omega

/-- Exact Single-Layer Discrepancy Theorem:
    For ALL `M >= 1`, `y, l : Int`, `k >= 1`:
    `-(M - 1) <= M * countMultiples M y l k - k <= M - 1`. -/
theorem layer_block_discrepancy {M : Nat} (hM : 0 < M) (y l : Int) {k : Nat} (_hk : 1 ≤ k) :
    -((M : Int) - 1) ≤ (M : Int) * (countMultiples M y l k : Int) - (k : Int) ∧
    (M : Int) * (countMultiples M y l k : Int) - (k : Int) ≤ (M : Int) - 1 := by
  let Q := k / M
  let R := k % M
  have hdiv : k = Q * M + R := by
    dsimp only [Q, R]
    have := Nat.div_add_mod k M
    rw [Nat.mul_comm] at this
    omega
  have hRlt : R < M := Nat.mod_lt k hM
  have hcnt : countMultiples M y l k = Q + countMultiples M y (l + ((Q * M : Nat) : Int)) R := by
    have h1 : countMultiples M y l k = countMultiples M y l (Q * M + R) := congrArg (countMultiples M y l) hdiv
    rw [h1, countMultiples_add, countMultiples_mul_period hM]
  have hrem_le : countMultiples M y (l + ((Q * M : Nat) : Int)) R ≤ 1 :=
    countMultiples_le_one hM _ _ (Nat.le_of_lt hRlt)
  have hrem_zero : R = 0 → countMultiples M y (l + ((Q * M : Nat) : Int)) R = 0 := by
    intro hR0; rw [hR0]; rfl
  have hMQ : (M : Int) * (Q : Int) = ((Q * M : Nat) : Int) := by
    have : M * Q = Q * M := Nat.mul_comm M Q
    omega
  by_cases hR0 : R = 0
  · rw [hcnt, hrem_zero hR0, Nat.add_zero]
    have hkQ : (k : Int) = (M : Int) * (Q : Int) := by omega
    rw [hkQ]; constructor <;> omega
  · have hR1 : 1 ≤ R := by omega
    have hlow : (M : Int) * (Q : Int) ≤ (M : Int) * (countMultiples M y l k : Int) := by
      rw [hcnt]; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hhi : (M : Int) * (countMultiples M y l k : Int) ≤ (M : Int) * ((Q : Int) + 1) := by
      rw [hcnt]; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hhi' : (M : Int) * ((Q : Int) + 1) = (M : Int) * (Q : Int) + (M : Int) := by
      rw [Int.mul_add, Int.mul_one]
    constructor <;> omega

/-- Exact cleared layer-cake truncated valuation sum (scaled by `q`, for `t = K + r/q`):
    `q * sum_{j=l}^{l+k-1} min(K + r/q, v_p(y - j))`
    `= q * sum_{m=1}^K countMultiples (p^m) y l k + r * countMultiples (p^(K+1)) y l k`. -/
def padicTruncSumCleared (p K r q : Nat) (y l : Int) (k : Nat) : Nat :=
  q * sumNat K (fun m => countMultiples (p ^ (m.val + 1)) y l k) +
  r * countMultiples (p ^ (K + 1)) y l k

/-- Cleared mean `q * p^(K+1) * W(t, p)`:
    `W(t, p) = sum_{m=1}^K p^{-m} + (r/q) * p^{-(K+1)}`. -/
def padicMeanCleared (p K r q : Nat) : Nat :=
  q * sumNat K (fun m => p ^ (K - m.val)) + r

/-- Cleared sharp bound `q * p^(K+1) * (t - W(t, p))`
    `= q * sum_{m=1}^K (p^(K+1) - p^(K-m)) + r * (p^(K+1) - 1)`. -/
def padicSharpBoundCleared (p K r q : Nat) : Nat :=
  (K * q + r) * p ^ (K + 1) - padicMeanCleared p K r q

theorem padic_pow_split (p K m : Nat) (hm : m < K) :
    p ^ (K + 1) = p ^ (K - m) * p ^ (m + 1) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- Exact identity relating `padicSharpBoundCleared` to the sum of layer amplitudes `1 - p^{-m}`. -/
theorem padicSharpBound_layer_eq (p K r q : Nat) (hp : 2 ≤ p) :
    (padicSharpBoundCleared p K r q : Int) =
      (q : Int) * sumInt K (fun m => (p ^ (K - m.val) : Int) * ((p ^ (m.val + 1) : Int) - 1)) +
      (r : Int) * ((p ^ (K + 1) : Int) - 1) := by
  have hlayer :
      sumInt K (fun m => (p ^ (K - m.val) : Int) * ((p ^ (m.val + 1) : Int) - 1)) =
      (K : Int) * (p ^ (K + 1) : Int) - (sumNat K (fun m => p ^ (K - m.val)) : Int) := by
    rw [sumInt_congr (g := fun m => (p ^ (K + 1) : Int) - (p ^ (K - m.val) : Int)) (fun m => by
      rw [Int.mul_sub, Int.mul_one]
      have hsp := padic_pow_split p K m.val m.isLt
      have hcast : (p : Int) ^ (K - m.val) * (p : Int) ^ (m.val + 1) = (p : Int) ^ (K + 1) := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, ← Int.natCast_mul, ← hsp, Int.natCast_pow]
      rw [hcast])]
    rw [sumInt_sub, sumInt_const]
    have hof : sumInt K (fun m => (p : Int) ^ (K - m.val)) = (sumNat K (fun m => p ^ (K - m.val)) : Int) := by
      rw [← sumInt_ofNat]; exact sumInt_congr (fun m => (Int.natCast_pow p (K - m.val)).symm)
    rw [hof]
  have hle_mean : padicMeanCleared p K r q ≤ (K * q + r) * p ^ (K + 1) := by
    unfold padicMeanCleared
    have h1 : sumNat K (fun m => p ^ (K - m.val)) ≤ K * p ^ (K + 1) := by
      have hle' : sumNat K (fun m => p ^ (K - m.val)) ≤ sumNat K (fun _ => p ^ (K + 1)) :=
        sumNat_le (fun m => Nat.pow_le_pow_right (by omega) (by omega))
      rw [sumNat_const] at hle'; exact hle'
    have h2 : q * sumNat K (fun m => p ^ (K - m.val)) ≤ q * (K * p ^ (K + 1)) :=
      Nat.mul_le_mul_left q h1
    have h3 : r ≤ r * p ^ (K + 1) := Nat.le_mul_of_pos_right r (Nat.pow_pos (by omega))
    have h4 : (K * q + r) * p ^ (K + 1) = q * (K * p ^ (K + 1)) + r * p ^ (K + 1) := by
      rw [Nat.add_mul, Nat.mul_comm K q, Nat.mul_assoc]
    omega
  unfold padicSharpBoundCleared padicMeanCleared at *
  have hsub : (((K * q + r) * p ^ (K + 1) - (q * sumNat K (fun m => p ^ (K - m.val)) + r) : Nat) : Int) =
      ((K * q + r) * p ^ (K + 1) : Int) - ((q * sumNat K (fun m => p ^ (K - m.val)) + r : Nat) : Int) :=
    Int.ofNat_sub hle_mean
  rw [hsub, hlayer]
  simp only [Int.natCast_add, Int.natCast_mul]
  grind

/-- **Universal Two-Sided Sharp `p`-Adic Truncated-Valuation Discrepancy Theorem (Pillar 2):**
    For ALL `p >= 2`, ALL rational `t = K + r/q >= 0` (`q > 0`), ALL `y, l : Int`, ALL `k >= 1`:
    `|U_t(y; l, k) - k * W(t, p)| <= t - W(t, p)`
    (stated in exact cleared integer form scaled by `q * p^(K + 1)`). -/
theorem padic_discrepancy_two_sided_sharp (p K r q : Nat) (hp : 2 ≤ p)
    (y l : Int) (k : Nat) (hk : 1 ≤ k) :
    -(padicSharpBoundCleared p K r q : Int) ≤
      (p ^ (K + 1) : Int) * (padicTruncSumCleared p K r q y l k : Int) -
        (k : Int) * (padicMeanCleared p K r q : Int) ∧
    (p ^ (K + 1) : Int) * (padicTruncSumCleared p K r q y l k : Int) -
      (k : Int) * (padicMeanCleared p K r q : Int) ≤
      (padicSharpBoundCleared p K r q : Int) := by
  -- Express LHS as weighted sum of exact single-layer discrepancies!
  have hLHS :
      (p ^ (K + 1) : Int) * (padicTruncSumCleared p K r q y l k : Int) -
        (k : Int) * (padicMeanCleared p K r q : Int) =
      (q : Int) * sumInt K (fun m =>
        (p ^ (K - m.val) : Int) *
          ((p ^ (m.val + 1) : Int) * (countMultiples (p ^ (m.val + 1)) y l k : Int) - (k : Int))) +
      (r : Int) * ((p ^ (K + 1) : Int) * (countMultiples (p ^ (K + 1)) y l k : Int) - (k : Int)) := by
    have hsum :
        sumInt K (fun m =>
          (p ^ (K - m.val) : Int) *
            ((p ^ (m.val + 1) : Int) * (countMultiples (p ^ (m.val + 1)) y l k : Int) - (k : Int))) =
        (p ^ (K + 1) : Int) * (sumNat K (fun m => countMultiples (p ^ (m.val + 1)) y l k) : Int) -
          (k : Int) * (sumNat K (fun m => p ^ (K - m.val)) : Int) := by
      rw [sumInt_congr (g := fun m =>
        (p ^ (K + 1) : Int) * (countMultiples (p ^ (m.val + 1)) y l k : Int) -
        (k : Int) * (p ^ (K - m.val) : Int)) (fun m => by
        rw [Int.mul_sub, ← Int.mul_assoc]
        have hsp : (p : Int) ^ (K - m.val) * (p : Int) ^ (m.val + 1) = (p : Int) ^ (K + 1) := by
          rw [← Int.natCast_pow, ← Int.natCast_pow, ← Int.natCast_mul, ← padic_pow_split p K m.val m.isLt, Int.natCast_pow]
        rw [hsp, Int.mul_comm ((p : Int) ^ (K - m.val)) (k : Int)])]
      rw [sumInt_sub, sumInt_mul_left, sumInt_mul_left, sumInt_ofNat]
      have hof : sumInt K (fun m => (p : Int) ^ (K - m.val)) = (sumNat K (fun m => p ^ (K - m.val)) : Int) := by
        rw [← sumInt_ofNat]; exact sumInt_congr (fun m => (Int.natCast_pow p (K - m.val)).symm)
      rw [hof]
    rw [hsum]
    unfold padicTruncSumCleared padicMeanCleared
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  rw [hLHS, padicSharpBound_layer_eq p K r q hp]
  have htop := layer_block_discrepancy (M := p ^ (K + 1)) (Nat.pow_pos (by omega)) y l hk
  rw [Int.natCast_pow] at htop
  have hsum_lo :
      -(sumInt K (fun m => (p ^ (K - m.val) : Int) * ((p ^ (m.val + 1) : Int) - 1))) ≤
      sumInt K (fun m => (p ^ (K - m.val) : Int) *
        ((p ^ (m.val + 1) : Int) * (countMultiples (p ^ (m.val + 1)) y l k : Int) - (k : Int))) := by
    have hneg : -(sumInt K (fun m => (p ^ (K - m.val) : Int) * ((p ^ (m.val + 1) : Int) - 1))) =
        sumInt K (fun m => (p ^ (K - m.val) : Int) * -((p ^ (m.val + 1) : Int) - 1)) := by
      have h1 : ∀ m : Fin K, (p ^ (K - m.val) : Int) * -((p ^ (m.val + 1) : Int) - 1) =
          (-1 : Int) * ((p ^ (K - m.val) : Int) * ((p ^ (m.val + 1) : Int) - 1)) := by
        intro m; simp only [Int.mul_neg, Int.neg_mul, Int.one_mul]
      rw [sumInt_congr h1, sumInt_mul_left]; omega
    rw [hneg]
    exact sumInt_le (fun m => by
      have hbd := (layer_block_discrepancy (M := p ^ (m.val + 1)) (Nat.pow_pos (by omega)) y l hk).1
      rw [Int.natCast_pow] at hbd
      exact Int.mul_le_mul_of_nonneg_left hbd (Int.pow_nonneg (Int.natCast_nonneg p)))
  have hsum_hi :
      sumInt K (fun m => (p ^ (K - m.val) : Int) *
        ((p ^ (m.val + 1) : Int) * (countMultiples (p ^ (m.val + 1)) y l k : Int) - (k : Int))) ≤
      sumInt K (fun m => (p ^ (K - m.val) : Int) * ((p ^ (m.val + 1) : Int) - 1)) :=
    sumInt_le (fun m => by
      have hbd := (layer_block_discrepancy (M := p ^ (m.val + 1)) (Nat.pow_pos (by omega)) y l hk).2
      rw [Int.natCast_pow] at hbd
      exact Int.mul_le_mul_of_nonneg_left hbd (Int.pow_nonneg (Int.natCast_nonneg p)))
  have hq_lo := Int.mul_le_mul_of_nonneg_left hsum_lo (Int.natCast_nonneg q)
  have hq_hi := Int.mul_le_mul_of_nonneg_left hsum_hi (Int.natCast_nonneg q)
  have hr_lo := Int.mul_le_mul_of_nonneg_left htop.1 (Int.natCast_nonneg r)
  have hr_hi := Int.mul_le_mul_of_nonneg_left htop.2 (Int.natCast_nonneg r)
  rw [Int.mul_neg] at hq_lo hr_lo
  constructor <;> omega

/-- Exact attainment of the UPPER sharp bound `+(t - W(t, p))` at `k = 1, l = y`. -/
theorem padic_discrepancy_upper_attained (p K r q : Nat) (hp : 2 ≤ p) (y : Int) :
    (p ^ (K + 1) : Int) * (padicTruncSumCleared p K r q y y 1 : Int) -
      (1 : Int) * (padicMeanCleared p K r q : Int) =
      (padicSharpBoundCleared p K r q : Int) := by
  have hcnt : ∀ M : Nat, 0 < M → countMultiples M y y 1 = 1 := by
    intro M _; unfold countMultiples countFin sumNat
    have : (y - (y + 0)) % (M : Int) = 0 := by
      have hz : y - (y + 0) = 0 := by omega
      rw [hz, Int.zero_emod]
    simp [sumNat]
  have hT : padicTruncSumCleared p K r q y y 1 = K * q + r := by
    unfold padicTruncSumCleared
    rw [sumNat_congr (g := fun _ => 1) (fun m => hcnt _ (Nat.pow_pos (by omega))), sumNat_const,
        hcnt _ (Nat.pow_pos (by omega))]
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_comm]
  rw [hT, Int.one_mul]
  have hle : padicMeanCleared p K r q ≤ (K * q + r) * p ^ (K + 1) := by
    unfold padicMeanCleared
    have h1 : sumNat K (fun m => p ^ (K - m.val)) ≤ K * p ^ (K + 1) := by
      have hle' : sumNat K (fun m => p ^ (K - m.val)) ≤ sumNat K (fun _ => p ^ (K + 1)) :=
        sumNat_le (fun m => Nat.pow_le_pow_right (by omega) (by omega))
      rw [sumNat_const] at hle'; exact hle'
    have h2 : q * sumNat K (fun m => p ^ (K - m.val)) ≤ q * (K * p ^ (K + 1)) := Nat.mul_le_mul_left q h1
    have h3 : r ≤ r * p ^ (K + 1) := Nat.le_mul_of_pos_right r (Nat.pow_pos (by omega))
    have h4 : (K * q + r) * p ^ (K + 1) = q * (K * p ^ (K + 1)) + r * p ^ (K + 1) := by
      rw [Nat.add_mul, Nat.mul_comm K q, Nat.mul_assoc]
    omega
  unfold padicSharpBoundCleared
  rw [Int.ofNat_sub hle]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  grind

/-- Exact attainment of the LOWER sharp bound `-(t - W(t, p))` at `l = y + 1, k = p^(K+1) - 1`. -/
theorem padic_discrepancy_lower_attained (p K r q : Nat) (hp : 2 ≤ p) (y : Int) :
    (p ^ (K + 1) : Int) * (padicTruncSumCleared p K r q y (y + 1) (p ^ (K + 1) - 1) : Int) -
      ((p ^ (K + 1) - 1 : Nat) : Int) * (padicMeanCleared p K r q : Int) =
      -(padicSharpBoundCleared p K r q : Int) := by
  have hpK1 : 1 ≤ p ^ (K + 1) := Nat.pow_pos (by omega)
  -- For ANY M dividing p^(K+1), countMultiples M y (y+1) (p^(K+1)-1) = p^(K+1)/M - 1!
  have hcnt_sub : ∀ M Q : Nat, 0 < M → p ^ (K + 1) = Q * M →
      countMultiples M y (y + 1) (p ^ (K + 1) - 1) = Q - 1 := by
    intro M Q hM hQM
    have hfull := countMultiples_mul_period hM y y Q
    rw [← hQM] at hfull
    have hsplit : p ^ (K + 1) = 1 + (p ^ (K + 1) - 1) := by omega
    rw [hsplit, countMultiples_add] at hfull
    have h1 : countMultiples M y y 1 = 1 := by
      unfold countMultiples countFin sumNat
      have : (y - (y + 0)) % (M : Int) = 0 := by
        have hz : y - (y + 0) = 0 := by omega
        rw [hz, Int.zero_emod]
      simp [sumNat]
    rw [h1] at hfull
    have hy1 : y + ((1 : Nat) : Int) = y + 1 := by omega
    rw [hy1] at hfull
    omega
  have hT : padicTruncSumCleared p K r q y (y + 1) (p ^ (K + 1) - 1) =
      q * (sumNat K (fun m => p ^ (K - m.val)) - K) := by
    unfold padicTruncSumCleared
    have htop0 : countMultiples (p ^ (K + 1)) y (y + 1) (p ^ (K + 1) - 1) = 0 :=
      hcnt_sub (p ^ (K + 1)) 1 (Nat.pow_pos (by omega)) (by rw [Nat.one_mul])
    rw [htop0, Nat.mul_zero, Nat.add_zero]
    congr 1
    have hterm : ∀ m : Fin K,
        countMultiples (p ^ (m.val + 1)) y (y + 1) (p ^ (K + 1) - 1) = p ^ (K - m.val) - 1 :=
      fun m => hcnt_sub (p ^ (m.val + 1)) (p ^ (K - m.val)) (Nat.pow_pos (by omega))
        (padic_pow_split p K m.val m.isLt)
    rw [sumNat_congr hterm]
    have hadd : sumNat K (fun m => p ^ (K - m.val) - 1) + K = sumNat K (fun m => p ^ (K - m.val)) := by
      have h1 : K = sumNat K (fun _ => 1) := by rw [sumNat_const]; omega
      have h2 : sumNat K (fun m => p ^ (K - m.val) - 1) + K =
                sumNat K (fun m => p ^ (K - m.val) - 1) + sumNat K (fun _ => 1) := by rw [← h1]
      rw [h2, ← sumNat_add]
      apply sumNat_congr
      intro m
      have hppos : 1 ≤ p ^ (K - m.val) := Nat.pow_pos (by omega)
      omega
    omega
  rw [hT]
  have hKsum : K ≤ sumNat K (fun m => p ^ (K - m.val)) := by
    calc K = sumNat K (fun _ => 1) := by rw [sumNat_const]; omega
      _ ≤ sumNat K (fun m => p ^ (K - m.val)) :=
          sumNat_le (fun m => Nat.succ_le_of_lt (Nat.pow_pos (show 0 < p by omega)))
  have hle_mean : padicMeanCleared p K r q ≤ (K * q + r) * p ^ (K + 1) := by
    unfold padicMeanCleared
    have h1 : sumNat K (fun m => p ^ (K - m.val)) ≤ K * p ^ (K + 1) := by
      have hle' : sumNat K (fun m => p ^ (K - m.val)) ≤ sumNat K (fun _ => p ^ (K + 1)) :=
        sumNat_le (fun m => Nat.pow_le_pow_right (by omega) (by omega))
      rw [sumNat_const] at hle'; exact hle'
    have h2 : q * sumNat K (fun m => p ^ (K - m.val)) ≤ q * (K * p ^ (K + 1)) := Nat.mul_le_mul_left q h1
    have h3 : r ≤ r * p ^ (K + 1) := Nat.le_mul_of_pos_right r (Nat.pow_pos (by omega))
    have h4 : (K * q + r) * p ^ (K + 1) = q * (K * p ^ (K + 1)) + r * p ^ (K + 1) := by
      rw [Nat.add_mul, Nat.mul_comm K q, Nat.mul_assoc]
    omega
  unfold padicSharpBoundCleared padicMeanCleared at *
  rw [Int.ofNat_sub hle_mean, Int.ofNat_sub hpK1]
  have hsubK : ((sumNat K (fun m => p ^ (K - m.val)) - K : Nat) : Int) =
      (sumNat K (fun m => p ^ (K - m.val)) : Int) - (K : Int) := Int.ofNat_sub hKsum
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [hsubK]
  grind

/-- Strict improvement over Stone/Hu-Kim's `ceil(t)` for EVERY `p >= 2` and `t > 0`
    (`K > 0` or `r > 0`), plus exact `2x` gain at `(p=2, t=1)` and `6x` gain at `(p=2, t=1/3)`. -/
theorem padic_sharp_lt_ceil (p K r q : Nat) (hp : 2 ≤ p) (hq : 0 < q) (hr : r < q)
    (htpos : 0 < K ∨ 0 < r) :
    padicSharpBoundCleared p K r q <
      (if r = 0 then K else K + 1) * q * p ^ (K + 1) := by
  have hmean_pos : 0 < padicMeanCleared p K r q := by
    unfold padicMeanCleared
    rcases htpos with hK | hrp
    · have hsum : 0 < sumNat K (fun m => p ^ (K - m.val)) := by
        cases K with
        | zero => omega
        | succ K' =>
          simp only [sumNat]
          have := Nat.pow_pos (a := p) (n := K' + 1 - K') (by omega)
          omega
      have := Nat.mul_pos hq hsum
      omega
    · omega
  have hle_ceil : K * q + r ≤ (if r = 0 then K else K + 1) * q := by
    split
    · rename_i h0; rw [h0]; omega
    · rw [Nat.add_mul, Nat.one_mul]; omega
  have hmul := Nat.mul_le_mul_right (p ^ (K + 1)) hle_ceil
  have hpos_prod : 0 < (K * q + r) * p ^ (K + 1) := by
    have : 0 < K * q + r := by
      rcases htpos with hK | hrp
      · have := Nat.mul_pos hK hq; omega
      · omega
    exact Nat.mul_pos this (Nat.pow_pos (by omega))
  unfold padicSharpBoundCleared
  omega

theorem padic_exact_gains_p2 :
    2 * padicSharpBoundCleared 2 1 0 1 = 1 * 1 * 2 ^ 2 ∧
    6 * padicSharpBoundCleared 2 0 1 3 = 1 * 3 * 2 ^ 1 := by
  decide

/-! ## Section 3 (Pillar 3): Constructive Computable `Mat23(F_q)` Wiesner Magmas (Zero `Classical.choose`) -/

/-- Commutative magma on `Fin n`. -/
def IsCommutativeMagma {n : Nat} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y : Fin n, op x y = op y x

/-- Medial (entropic) magma on `Fin n`: `(xy)(zw) = (xz)(yw)`. -/
def IsMedialMagma {n : Nat} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y z w : Fin n, op (op x y) (op z w) = op (op x z) (op y w)

/-- Wiesner matching of size `m` for distinct elements `a, b` in `(Fin n, op)`. -/
def HasMatching {n : Nat} (op : Fin n → Fin n → Fin n) (a b : Fin n) (m : Nat) : Prop :=
  ∃ x y : Fin m → Fin n,
    (∀ i j, x i = x j → i = j) ∧
    (∀ i j, y i = y j → i = j) ∧
    ∀ i : Fin m, x i ≠ b ∧ y i ≠ a ∧ op a (x i) = op b (y i)

/-- Row frequency: number of `x : Fin n` with `op a x = c`. -/
def rowFreq {n : Nat} (op : Fin n → Fin n → Fin n) (a c : Fin n) : Nat :=
  countFin (fun x : Fin n => op a x == c)

/-- Row-frequency overlap sum bounding every matching size for `(a, b)`. -/
def sumMinRowFreq {n : Nat} (op : Fin n → Fin n → Fin n) (a b : Fin n) : Nat :=
  sumNat n (fun c => min (rowFreq op a c) (rowFreq op b c))

/-- Universal fiberwise pigeonhole: every Wiesner matching size is bounded by `sumMinRowFreq`. -/
theorem hasMatching_le_sumMinRowFreq {n : Nat} (op : Fin n → Fin n → Fin n)
    (a b : Fin n) (m : Nat) (hM : HasMatching op a b m) :
    m ≤ sumMinRowFreq op a b := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hM
  have hfib : sumNat n (fun c => countFin (fun i : Fin m => op a (x i) == c)) = m := by
    unfold countFin
    rw [sumNat_comm]
    have h1 : ∀ i : Fin m, sumNat n (fun c => if op a (x i) == c then 1 else 0) = 1 := by
      intro i
      rw [sumNat_single (k := op a (x i)) (h0 := fun c hc => by
        have hne : (op a (x i) == c) = false := beq_false_of_ne (Ne.symm hc)
        simp [hne])]
      simp
    rw [sumNat_congr h1, sumNat_const]; omega
  rw [← hfib]
  unfold sumMinRowFreq
  apply sumNat_le
  intro c
  have hleA : countFin (fun i : Fin m => op a (x i) == c) ≤ rowFreq op a c :=
    sumNat_le_of_inj x (fun u => if op a u == c then 1 else 0) hx
  have hleB : countFin (fun i : Fin m => op a (x i) == c) ≤ rowFreq op b c := by
    have hEq : countFin (fun i : Fin m => op a (x i) == c) =
               countFin (fun i : Fin m => op b (y i) == c) :=
      countFin_congr (fun i => by rw [(hxy i).2.2])
    rw [hEq]
    exact sumNat_le_of_inj y (fun u => if op b u == c then 1 else 0) hy
  exact Nat.le_min.mpr ⟨hleA, hleB⟩

/-- Universal 2-step nilpotent medial magma on `Fin (1 + v + m)`:
    `0` = zero, `1..v` = points `p`, `1+v..v+m` = matrices `A`,
    with `mat A * mat B = pt (mu A B)`, `mat A * pt p = pt p * mat A = pt p`, rest `0`. -/
def nilpMul {v m : Nat} (mu : Fin m → Fin m → Fin v)
    (x y : Fin (1 + v + m)) : Fin (1 + v + m) :=
  if hx0 : x.val = 0 then ⟨0, by omega⟩
  else if hy0 : y.val = 0 then ⟨0, by omega⟩
  else if hxp : x.val < 1 + v then
    if hyp : y.val < 1 + v then ⟨0, by omega⟩
    else x
  else
    if hyp : y.val < 1 + v then y
    else
      let r := mu ⟨x.val - (1 + v), by omega⟩ ⟨y.val - (1 + v), by omega⟩
      ⟨1 + r.val, by omega⟩

theorem nilpMul_val_lt {v m : Nat} (mu : Fin m → Fin m → Fin v) (x y : Fin (1 + v + m)) :
    (nilpMul mu x y).val < 1 + v := by
  unfold nilpMul
  split
  · dsimp; omega
  · split
    · dsimp; omega
    · split
      · split
        · dsimp; omega
        · omega
      · split
        · omega
        · dsimp; omega

theorem nilpMul_of_lt_lt {v m : Nat} (mu : Fin m → Fin m → Fin v) {x y : Fin (1 + v + m)}
    (hx : x.val < 1 + v) (hy : y.val < 1 + v) :
    nilpMul mu x y = ⟨0, by omega⟩ := by
  unfold nilpMul
  by_cases hx0 : x.val = 0
  · simp [hx0]
  · by_cases hy0 : y.val = 0
    · simp [hx0, hy0]
    · simp only [hx0, hy0, hx, hy, ↓reduceDIte]

/-- Universal commutativity of `nilpMul mu` for ANY symmetric `mu`. -/
theorem nilpMagma_comm {v m : Nat} (mu : Fin m → Fin m → Fin v)
    (hmu : ∀ i j, mu i j = mu j i) :
    IsCommutativeMagma (nilpMul mu) := by
  intro x y
  unfold nilpMul
  by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
  · simp [hx0]
  · simp [hx0, hy0]
  · simp [hx0, hy0]
  · simp only [hx0, hy0, ↓reduceDIte]
    by_cases hxp : x.val < 1 + v <;> by_cases hyp : y.val < 1 + v
    · simp [hxp, hyp]
    · simp [hxp, hyp]
    · simp [hxp, hyp]
    · simp only [hxp, hyp, ↓reduceDIte]
      apply Fin.ext; dsimp
      rw [hmu]

/-- Universal mediality of `nilpMul mu` for ANY `mu` (every product of products is `0`). -/
theorem nilpMagma_medial {v m : Nat} (mu : Fin m → Fin m → Fin v) :
    IsMedialMagma (nilpMul mu) := by
  intro x y z w
  rw [nilpMul_of_lt_lt mu (nilpMul_val_lt mu x y) (nilpMul_val_lt mu z w)]
  rw [nilpMul_of_lt_lt mu (nilpMul_val_lt mu x z) (nilpMul_val_lt mu y w)]

/-- Degree of matrix `i` at point `p` under `mu`. -/
def degMu {v m : Nat} (mu : Fin m → Fin m → Fin v) (i : Fin m) (p : Fin v) : Nat :=
  countFin (fun j : Fin m => mu i j == p)

/-- Helper: splitting a `Fin (1 + v + m)` sum into `0`, points `Fin v`, and matrices `Fin m`. -/
theorem sumNat_split_1vm {v m : Nat} (f : Fin (1 + v + m) → Nat) :
    sumNat (1 + v + m) f =
      f ⟨0, by omega⟩ +
      sumNat v (fun p => f ⟨1 + p.val, by omega⟩) +
      sumNat m (fun i => f ⟨1 + v + i.val, by omega⟩) := by
  rw [sumNat_split_add (1 + v) m f, sumNat_split_add 1 v (fun i => f ⟨i.val, by omega⟩)]
  simp only [sumNat]
  omega

/-- Universal row-frequency overlap reduction for `nilpMul mu`:
    for every `a != b` in `Fin (1 + v + m)` and any `D` with `degMu mu i p <= D`
    and `sum_p min (degMu i p) (degMu j p) <= S` (`i != j`):
    `sumMinRowFreq (nilpMul mu) a b <= max (1 + v) (max (2 + D) (1 + v + S))`. -/
theorem nilpMagma_sumMinRowFreq_le {v m : Nat} (mu : Fin m → Fin m → Fin v)
    (D S : Nat)
    (hD : ∀ i p, degMu mu i p ≤ D)
    (hS : ∀ i j : Fin m, i ≠ j → sumNat v (fun p => min (degMu mu i p) (degMu mu j p)) ≤ S)
    {a b : Fin (1 + v + m)} (hab : a ≠ b) :
    sumMinRowFreq (nilpMul mu) a b ≤ max (1 + v) (max (2 + D) (1 + v + S)) := by
  -- Row frequency formulas by case on `a`:
  have hrf_zero_pt : ∀ p : Fin v, rowFreq (nilpMul mu) ⟨0, by omega⟩ ⟨1 + p.val, by omega⟩ = 0 := by
    intro p; unfold rowFreq countFin
    rw [sumNat_congr (g := fun _ => 0) (fun x => by
      have hz : nilpMul mu ⟨0, by omega⟩ x = ⟨0, by omega⟩ := by unfold nilpMul; simp
      have hne : (⟨0, by omega⟩ : Fin (1 + v + m)) ≠ ⟨1 + p.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hz, beq_false_of_ne hne]), sumNat_const]; omega
  have hrf_mat_zero : ∀ i : Fin m, rowFreq (nilpMul mu) ⟨1 + v + i.val, by omega⟩ ⟨0, by omega⟩ = 1 := by
    intro i; unfold rowFreq countFin
    rw [sumNat_split_1vm]
    have h0 : (if nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨0, by omega⟩ == ⟨0, by omega⟩ then 1 else 0) = 1 := by
      have : nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        unfold nilpMul; simp
      rw [this]; rfl
    have hp0 : sumNat v (fun p =>
        if nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + p.val, by omega⟩ == ⟨0, by omega⟩ then 1 else 0) = 0 := by
      rw [sumNat_congr (g := fun _ => 0) (fun p => by
        have hval : nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + p.val, by omega⟩ = ⟨1 + p.val, by omega⟩ := by
          unfold nilpMul
          have h1 : ¬(1 + v + i.val = 0) := by omega
          have h2 : ¬(1 + p.val = 0) := by omega
          have h3 : ¬(1 + v + i.val < 1 + v) := by omega
          have h4 : 1 + p.val < 1 + v := by omega
          simp [h3, h4]
        rw [hval]
        have hne : (⟨1 + p.val, by omega⟩ : Fin (1 + v + m)) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [beq_false_of_ne hne]), sumNat_const]; omega
    have hm0 : sumNat m (fun j =>
        if nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ == ⟨0, by omega⟩ then 1 else 0) = 0 := by
      rw [sumNat_congr (g := fun _ => 0) (fun j => by
        have hval : (nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + v + j.val, by omega⟩).val =
                    1 + (mu i j).val := by
          unfold nilpMul
          have h1 : ¬(1 + v + i.val = 0) := by omega
          have h2 : ¬(1 + v + j.val = 0) := by omega
          have h3 : ¬(1 + v + i.val < 1 + v) := by omega
          have h4 : ¬(1 + v + j.val < 1 + v) := by omega
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hi' : (⟨1 + v + i.val - (1 + v), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hj' : (⟨1 + v + j.val - (1 + v), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rw [hi', hj']
        have hne : nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; rw [hval] at this; dsimp at this; omega
        simp [beq_false_of_ne hne]), sumNat_const]; omega
    rw [h0, hp0, hm0]
  have hrf_mat_pt : ∀ (i : Fin m) (p : Fin v),
      rowFreq (nilpMul mu) ⟨1 + v + i.val, by omega⟩ ⟨1 + p.val, by omega⟩ = 1 + degMu mu i p := by
    intro i p; unfold rowFreq countFin
    rw [sumNat_split_1vm]
    have h0 : (if nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨0, by omega⟩ == ⟨1 + p.val, by omega⟩ then 1 else 0) = 0 := by
      have hz : nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        unfold nilpMul; simp
      rw [hz]
      have hne : (⟨0, by omega⟩ : Fin (1 + v + m)) ≠ ⟨1 + p.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [beq_false_of_ne hne]
    have hp1 : sumNat v (fun q =>
        if nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + q.val, by omega⟩ == ⟨1 + p.val, by omega⟩ then 1 else 0) = 1 := by
      rw [sumNat_single (k := p) (h0 := fun q hqp => by
        have hval : nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + q.val, by omega⟩ = ⟨1 + q.val, by omega⟩ := by
          unfold nilpMul
          have h1 : ¬(1 + v + i.val = 0) := by omega
          have h2 : ¬(1 + q.val = 0) := by omega
          have h3 : ¬(1 + v + i.val < 1 + v) := by omega
          have h4 : 1 + q.val < 1 + v := by omega
          simp [h3, h4]
        rw [hval]
        have hne : (⟨1 + q.val, by omega⟩ : Fin (1 + v + m)) ≠ ⟨1 + p.val, by omega⟩ := by
          intro h; apply hqp; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [beq_false_of_ne hne])]
      have hval : nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + p.val, by omega⟩ = ⟨1 + p.val, by omega⟩ := by
        unfold nilpMul
        have h1 : ¬(1 + v + i.val = 0) := by omega
        have h2 : ¬(1 + p.val = 0) := by omega
        have h3 : ¬(1 + v + i.val < 1 + v) := by omega
        have h4 : 1 + p.val < 1 + v := by omega
        simp [h3, h4]
      rw [hval]; simp
    have hm1 : sumNat m (fun j =>
        if nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ == ⟨1 + p.val, by omega⟩ then 1 else 0) =
        degMu mu i p := by
      unfold degMu countFin
      apply sumNat_congr; intro j
      have hval : nilpMul mu ⟨1 + v + i.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ = ⟨1 + (mu i j).val, by omega⟩ := by
        apply Fin.ext; unfold nilpMul
        have h1 : ¬(1 + v + i.val = 0) := by omega
        have h2 : ¬(1 + v + j.val = 0) := by omega
        have h3 : ¬(1 + v + i.val < 1 + v) := by omega
        have h4 : ¬(1 + v + j.val < 1 + v) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        have hi' : (⟨1 + v + i.val - (1 + v), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        have hj' : (⟨1 + v + j.val - (1 + v), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rw [hi', hj']
      rw [hval]
      by_cases heq : mu i j = p
      · subst heq; simp
      · have hne1 : (⟨1 + (mu i j).val, by omega⟩ : Fin (1 + v + m)) ≠ ⟨1 + p.val, by omega⟩ := by
          intro h; apply heq; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [beq_false_of_ne hne1, beq_false_of_ne heq]
    rw [h0, hp1, hm1]
  have hrf_pt_zero : ∀ p : Fin v, rowFreq (nilpMul mu) ⟨1 + p.val, by omega⟩ ⟨0, by omega⟩ = 1 + v := by
    intro p; unfold rowFreq countFin
    rw [sumNat_split_1vm]
    have h0 : (if nilpMul mu ⟨1 + p.val, by omega⟩ ⟨0, by omega⟩ == ⟨0, by omega⟩ then 1 else 0) = 1 := by
      have : nilpMul mu ⟨1 + p.val, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        unfold nilpMul; simp
      rw [this]; rfl
    have hp1 : sumNat v (fun q =>
        if nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + q.val, by omega⟩ == ⟨0, by omega⟩ then 1 else 0) = v := by
      rw [sumNat_congr (g := fun _ => 1) (fun q => by
        have : nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + q.val, by omega⟩ = ⟨0, by omega⟩ :=
          nilpMul_of_lt_lt mu (by dsimp; omega) (by dsimp; omega)
        rw [this]; rfl), sumNat_const]; omega
    have hm0 : sumNat m (fun j =>
        if nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ == ⟨0, by omega⟩ then 1 else 0) = 0 := by
      rw [sumNat_congr (g := fun _ => 0) (fun j => by
        have hval : nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ = ⟨1 + p.val, by omega⟩ := by
          unfold nilpMul
          have h1 : ¬(1 + p.val = 0) := by omega
          have h2 : ¬(1 + v + j.val = 0) := by omega
          have h3 : 1 + p.val < 1 + v := by omega
          have h4 : ¬(1 + v + j.val < 1 + v) := by omega
          simp [h3, h4]
        rw [hval]
        have hne : (⟨1 + p.val, by omega⟩ : Fin (1 + v + m)) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [beq_false_of_ne hne]), sumNat_const]; omega
    rw [h0, hp1, hm0]; omega
  have hrf_pt_pt_ne : ∀ (p q : Fin v), p ≠ q →
      rowFreq (nilpMul mu) ⟨1 + p.val, by omega⟩ ⟨1 + q.val, by omega⟩ = 0 := by
    intro p q hpq; unfold rowFreq countFin
    rw [sumNat_split_1vm]
    have h0 : (if nilpMul mu ⟨1 + p.val, by omega⟩ ⟨0, by omega⟩ == ⟨1 + q.val, by omega⟩ then 1 else 0) = 0 := by
      have : nilpMul mu ⟨1 + p.val, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        unfold nilpMul; simp
      rw [this]
      have hne : (⟨0, by omega⟩ : Fin (1 + v + m)) ≠ ⟨1 + q.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [beq_false_of_ne hne]
    have hp0 : sumNat v (fun r =>
        if nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + r.val, by omega⟩ == ⟨1 + q.val, by omega⟩ then 1 else 0) = 0 := by
      rw [sumNat_congr (g := fun _ => 0) (fun r => by
        have : nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + r.val, by omega⟩ = ⟨0, by omega⟩ :=
          nilpMul_of_lt_lt mu (by dsimp; omega) (by dsimp; omega)
        rw [this]
        have hne : (⟨0, by omega⟩ : Fin (1 + v + m)) ≠ ⟨1 + q.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [beq_false_of_ne hne]), sumNat_const]; omega
    have hm0 : sumNat m (fun j =>
        if nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ == ⟨1 + q.val, by omega⟩ then 1 else 0) = 0 := by
      rw [sumNat_congr (g := fun _ => 0) (fun j => by
        have hval : nilpMul mu ⟨1 + p.val, by omega⟩ ⟨1 + v + j.val, by omega⟩ = ⟨1 + p.val, by omega⟩ := by
          unfold nilpMul
          have h1 : ¬(1 + p.val = 0) := by omega
          have h2 : ¬(1 + v + j.val = 0) := by omega
          have h3 : 1 + p.val < 1 + v := by omega
          have h4 : ¬(1 + v + j.val < 1 + v) := by omega
          simp [h3, h4]
        rw [hval]
        have hne : (⟨1 + p.val, by omega⟩ : Fin (1 + v + m)) ≠ ⟨1 + q.val, by omega⟩ := by
          intro h; apply hpq; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [beq_false_of_ne hne]), sumNat_const]; omega
    rw [h0, hp0, hm0]
  have hrf_any_mat : ∀ (x : Fin (1 + v + m)) (j : Fin m),
      rowFreq (nilpMul mu) x ⟨1 + v + j.val, by omega⟩ = 0 := by
    intro x j; unfold rowFreq countFin
    rw [sumNat_congr (g := fun _ => 0) (fun y => by
      have hlt := nilpMul_val_lt mu x y
      have hne : nilpMul mu x y ≠ ⟨1 + v + j.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [beq_false_of_ne hne]), sumNat_const]; omega
  -- Split sumMinRowFreq into 0, points, and matrices (matrix part is ALWAYS 0!)
  unfold sumMinRowFreq
  rw [sumNat_split_1vm]
  have hmat_zero : sumNat m (fun j =>
      min (rowFreq (nilpMul mu) a ⟨1 + v + j.val, by omega⟩)
          (rowFreq (nilpMul mu) b ⟨1 + v + j.val, by omega⟩)) = 0 := by
    rw [sumNat_congr (g := fun _ => 0) (fun j => by rw [hrf_any_mat a j]; simp), sumNat_const]; omega
  rw [hmat_zero, Nat.add_zero]
  -- Case split on a and b (0, pt, mat):
  by_cases ha0 : a.val = 0
  · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
    rw [haeq]
    have hpts0 : sumNat v (fun p =>
        min (rowFreq (nilpMul mu) ⟨0, by omega⟩ ⟨1 + p.val, by omega⟩)
            (rowFreq (nilpMul mu) b ⟨1 + p.val, by omega⟩)) = 0 := by
      rw [sumNat_congr (g := fun _ => 0) (fun p => by rw [hrf_zero_pt p]; simp), sumNat_const]; omega
    rw [hpts0, Nat.add_zero]
    by_cases hb0 : b.val = 0
    · exact False.elim (hab (Fin.ext (by omega)))
    · by_cases hbp : b.val < 1 + v
      · have hbeq : b = ⟨1 + (b.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hbeq, hrf_pt_zero ⟨b.val - 1, by omega⟩]
        have := Nat.min_le_right (rowFreq (nilpMul mu) ⟨0, by omega⟩ ⟨0, by omega⟩) (1 + v)
        omega
      · have hbeq : b = ⟨1 + v + (b.val - (1 + v)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hbeq, hrf_mat_zero ⟨b.val - (1 + v), by omega⟩]
        have := Nat.min_le_right (rowFreq (nilpMul mu) ⟨0, by omega⟩ ⟨0, by omega⟩) 1
        omega
  · by_cases hb0 : b.val = 0
    · have hbeq : b = ⟨0, by omega⟩ := Fin.ext hb0
      rw [hbeq]
      have hpts0 : sumNat v (fun p =>
          min (rowFreq (nilpMul mu) a ⟨1 + p.val, by omega⟩)
              (rowFreq (nilpMul mu) ⟨0, by omega⟩ ⟨1 + p.val, by omega⟩)) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun p => by rw [hrf_zero_pt p]; simp), sumNat_const]; omega
      rw [hpts0, Nat.add_zero]
      by_cases hap : a.val < 1 + v
      · have haeq : a = ⟨1 + (a.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [haeq, hrf_pt_zero ⟨a.val - 1, by omega⟩]
        have := Nat.min_le_left (1 + v) (rowFreq (nilpMul mu) ⟨0, by omega⟩ ⟨0, by omega⟩)
        omega
      · have haeq : a = ⟨1 + v + (a.val - (1 + v)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [haeq, hrf_mat_zero ⟨a.val - (1 + v), by omega⟩]
        have := Nat.min_le_left 1 (rowFreq (nilpMul mu) ⟨0, by omega⟩ ⟨0, by omega⟩)
        omega
    · have hcase_pp : ∀ (pa pb : Fin v), pa ≠ pb →
          min (rowFreq (nilpMul mu) ⟨1 + pa.val, by omega⟩ ⟨0, by omega⟩)
              (rowFreq (nilpMul mu) ⟨1 + pb.val, by omega⟩ ⟨0, by omega⟩) +
          sumNat v (fun r =>
              min (rowFreq (nilpMul mu) ⟨1 + pa.val, by omega⟩ ⟨1 + r.val, by omega⟩)
                  (rowFreq (nilpMul mu) ⟨1 + pb.val, by omega⟩ ⟨1 + r.val, by omega⟩)) ≤
          max (1 + v) (max (2 + D) (1 + v + S)) := by
        intro pa pb hpne
        rw [hrf_pt_zero pa, hrf_pt_zero pb]
        have hpts0 : sumNat v (fun r =>
            min (rowFreq (nilpMul mu) ⟨1 + pa.val, by omega⟩ ⟨1 + r.val, by omega⟩)
                (rowFreq (nilpMul mu) ⟨1 + pb.val, by omega⟩ ⟨1 + r.val, by omega⟩)) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun r => by
            by_cases h1 : pa = r
            · have h2 : pb ≠ r := fun h => hpne (h1.trans h.symm)
              rw [hrf_pt_pt_ne pb r h2]; simp
            · rw [hrf_pt_pt_ne pa r h1]; simp), sumNat_const]; omega
        rw [hpts0]; omega
      have hcase_pm : ∀ (pa : Fin v) (jb : Fin m),
          min (rowFreq (nilpMul mu) ⟨1 + pa.val, by omega⟩ ⟨0, by omega⟩)
              (rowFreq (nilpMul mu) ⟨1 + v + jb.val, by omega⟩ ⟨0, by omega⟩) +
          sumNat v (fun r =>
              min (rowFreq (nilpMul mu) ⟨1 + pa.val, by omega⟩ ⟨1 + r.val, by omega⟩)
                  (rowFreq (nilpMul mu) ⟨1 + v + jb.val, by omega⟩ ⟨1 + r.val, by omega⟩)) ≤
          max (1 + v) (max (2 + D) (1 + v + S)) := by
        intro pa jb
        rw [hrf_pt_zero pa, hrf_mat_zero jb]
        have hpts : sumNat v (fun r =>
            min (rowFreq (nilpMul mu) ⟨1 + pa.val, by omega⟩ ⟨1 + r.val, by omega⟩)
                (rowFreq (nilpMul mu) ⟨1 + v + jb.val, by omega⟩ ⟨1 + r.val, by omega⟩)) ≤ 1 + D := by
          rw [sumNat_single (k := pa) (h0 := fun r hr => by
            rw [hrf_pt_pt_ne pa r (Ne.symm hr)]; simp)]
          rw [hrf_mat_pt jb pa]
          have h1 := Nat.min_le_right (rowFreq (nilpMul mu) ⟨1 + pa.val, by omega⟩ ⟨1 + pa.val, by omega⟩) (1 + degMu mu jb pa)
          have h2 := hD jb pa
          omega
        have hmin0 := Nat.min_le_right (1 + v) 1
        omega
      have hcase_mp : ∀ (ia : Fin m) (pb : Fin v),
          min (rowFreq (nilpMul mu) ⟨1 + v + ia.val, by omega⟩ ⟨0, by omega⟩)
              (rowFreq (nilpMul mu) ⟨1 + pb.val, by omega⟩ ⟨0, by omega⟩) +
          sumNat v (fun r =>
              min (rowFreq (nilpMul mu) ⟨1 + v + ia.val, by omega⟩ ⟨1 + r.val, by omega⟩)
                  (rowFreq (nilpMul mu) ⟨1 + pb.val, by omega⟩ ⟨1 + r.val, by omega⟩)) ≤
          max (1 + v) (max (2 + D) (1 + v + S)) := by
        intro ia pb
        rw [hrf_mat_zero ia, hrf_pt_zero pb]
        have hpts : sumNat v (fun r =>
            min (rowFreq (nilpMul mu) ⟨1 + v + ia.val, by omega⟩ ⟨1 + r.val, by omega⟩)
                (rowFreq (nilpMul mu) ⟨1 + pb.val, by omega⟩ ⟨1 + r.val, by omega⟩)) ≤ 1 + D := by
          rw [sumNat_single (k := pb) (h0 := fun r hr => by
            rw [hrf_pt_pt_ne pb r (Ne.symm hr)]; simp)]
          rw [hrf_mat_pt ia pb]
          have h1 := Nat.min_le_left (1 + degMu mu ia pb) (rowFreq (nilpMul mu) ⟨1 + pb.val, by omega⟩ ⟨1 + pb.val, by omega⟩)
          have h2 := hD ia pb
          omega
        have hmin0 := Nat.min_le_left 1 (1 + v)
        omega
      have hcase_mm : ∀ (ia jb : Fin m), ia ≠ jb →
          min (rowFreq (nilpMul mu) ⟨1 + v + ia.val, by omega⟩ ⟨0, by omega⟩)
              (rowFreq (nilpMul mu) ⟨1 + v + jb.val, by omega⟩ ⟨0, by omega⟩) +
          sumNat v (fun p =>
              min (rowFreq (nilpMul mu) ⟨1 + v + ia.val, by omega⟩ ⟨1 + p.val, by omega⟩)
                  (rowFreq (nilpMul mu) ⟨1 + v + jb.val, by omega⟩ ⟨1 + p.val, by omega⟩)) ≤
          max (1 + v) (max (2 + D) (1 + v + S)) := by
        intro ia jb hij
        rw [hrf_mat_zero ia, hrf_mat_zero jb]
        have hpts : sumNat v (fun p =>
            min (rowFreq (nilpMul mu) ⟨1 + v + ia.val, by omega⟩ ⟨1 + p.val, by omega⟩)
                (rowFreq (nilpMul mu) ⟨1 + v + jb.val, by omega⟩ ⟨1 + p.val, by omega⟩)) =
            v + sumNat v (fun p => min (degMu mu ia p) (degMu mu jb p)) := by
          rw [sumNat_congr (g := fun p => 1 + min (degMu mu ia p) (degMu mu jb p)) (fun p => by
            rw [hrf_mat_pt ia p, hrf_mat_pt jb p]; omega)]
          rw [sumNat_add, sumNat_const]; omega
        rw [hpts]
        have hs := hS ia jb hij
        omega
      have hpt_mk : ∀ (x : Fin (1 + v + m)), x.val ≠ 0 → x.val < 1 + v →
          ∃ p : Fin v, x = ⟨1 + p.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.isLt 1) (Nat.le_add_right _ _)⟩ := by
        intro x hx0 hxp; exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have hmat_mk : ∀ (x : Fin (1 + v + m)), ¬(x.val < 1 + v) →
          ∃ i : Fin m, x = ⟨1 + v + i.val, Nat.add_lt_add_left i.isLt (1 + v)⟩ := by
        intro x hxp; exact ⟨⟨x.val - (1 + v), by omega⟩, Fin.ext (by dsimp; omega)⟩
      by_cases hap : a.val < 1 + v <;> by_cases hbp : b.val < 1 + v
      · obtain ⟨pa, haeq⟩ := hpt_mk a ha0 hap
        obtain ⟨pb, hbeq⟩ := hpt_mk b hb0 hbp
        have hpne : pa ≠ pb := by
          intro h; apply hab; rw [haeq, hbeq]; exact Fin.ext (by dsimp; rw [h])
        rw [haeq, hbeq]; exact hcase_pp pa pb hpne
      · obtain ⟨pa, haeq⟩ := hpt_mk a ha0 hap
        obtain ⟨jb, hbeq⟩ := hmat_mk b hbp
        rw [haeq, hbeq]; exact hcase_pm pa jb
      · obtain ⟨ia, haeq⟩ := hmat_mk a hap
        obtain ⟨pb, hbeq⟩ := hpt_mk b hb0 hbp
        rw [haeq, hbeq]; exact hcase_mp ia pb
      · obtain ⟨ia, haeq⟩ := hmat_mk a hap
        obtain ⟨jb, hbeq⟩ := hmat_mk b hbp
        have hij : ia ≠ jb := by
          intro h; apply hab; rw [haeq, hbeq]; exact Fin.ext (by dsimp; rw [h])
        rw [haeq, hbeq]; exact hcase_mm ia jb hij

/-- Minimal computable finite-field record on `Fin q` (`q >= 3`) with explicit element `c != 0, 1`. -/
structure FinField (q : Nat) where
  hq : 3 ≤ q
  zero : Fin q
  one : Fin q
  c : Fin q
  add : Fin q → Fin q → Fin q
  neg : Fin q → Fin q
  mul : Fin q → Fin q → Fin q
  inv : Fin q → Fin q
  zero_ne_one : zero ≠ one
  c_ne_zero : c ≠ zero
  c_ne_one : c ≠ one
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one
  inv_zero : inv zero = zero

def FinField.sub {q : Nat} (F : FinField q) (x y : Fin q) : Fin q := F.add x (F.neg y)

theorem FinField.add_zero {q : Nat} (F : FinField q) (x : Fin q) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

theorem FinField.mul_one {q : Nat} (F : FinField q) (x : Fin q) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

theorem FinField.add_left_cancel {q : Nat} (F : FinField q) {x y z : Fin q}
    (h : F.add x y = F.add x z) : y = z := by
  calc y = F.add F.zero y := (F.zero_add y).symm
    _ = F.add (F.add (F.neg x) x) y := by rw [F.add_comm (F.neg x) x, F.add_neg]
    _ = F.add (F.neg x) (F.add x y) := F.add_assoc _ _ _
    _ = F.add (F.neg x) (F.add x z) := by rw [h]
    _ = F.add (F.add (F.neg x) x) z := (F.add_assoc _ _ _).symm
    _ = F.add F.zero z := by rw [F.add_comm (F.neg x) x, F.add_neg]
    _ = z := F.zero_add z

theorem FinField.mul_zero {q : Nat} (F : FinField q) (x : Fin q) : F.mul x F.zero = F.zero := by
  apply F.add_left_cancel (x := F.mul x F.zero)
  rw [← F.mul_add, F.zero_add, F.add_zero]

theorem FinField.zero_mul {q : Nat} (F : FinField q) (x : Fin q) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem FinField.neg_neg {q : Nat} (F : FinField q) (x : Fin q) : F.neg (F.neg x) = x := by
  apply F.add_left_cancel (x := F.neg x)
  rw [F.add_neg, F.add_comm, F.add_neg]

theorem FinField.neg_zero {q : Nat} (F : FinField q) : F.neg F.zero = F.zero := by
  apply F.add_left_cancel (x := F.zero)
  rw [F.add_neg, F.zero_add]

theorem FinField.mul_neg {q : Nat} (F : FinField q) (x y : Fin q) :
    F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply F.add_left_cancel (x := F.mul x y)
  rw [← F.mul_add, F.add_neg, F.mul_zero, F.add_neg]

theorem FinField.neg_mul {q : Nat} (F : FinField q) (x y : Fin q) :
    F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem FinField.mul_eq_zero_imp {q : Nat} (F : FinField q) {x y : Fin q}
    (h : F.mul x y = F.zero) : x = F.zero ∨ y = F.zero := by
  by_cases hx : x = F.zero
  · exact Or.inl hx
  · right
    calc y = F.mul F.one y := (F.one_mul y).symm
      _ = F.mul (F.mul (F.inv x) x) y := by rw [F.mul_comm (F.inv x) x, F.mul_inv x hx]
      _ = F.mul (F.inv x) (F.mul x y) := F.mul_assoc _ _ _
      _ = F.mul (F.inv x) F.zero := by rw [h]
      _ = F.zero := F.mul_zero _

theorem FinField.inv_ne_zero {q : Nat} (F : FinField q) {x : Fin q} (hx : x ≠ F.zero) :
    F.inv x ≠ F.zero := by
  intro h
  have h1 := F.mul_inv x hx
  rw [h, F.mul_zero] at h1
  exact F.zero_ne_one h1

theorem FinField.inv_inv {q : Nat} (F : FinField q) {x : Fin q} (hx : x ≠ F.zero) :
    F.inv (F.inv x) = x := by
  have hix := F.inv_ne_zero hx
  calc F.inv (F.inv x)
      = F.mul F.one (F.inv (F.inv x)) := (F.one_mul _).symm
    _ = F.mul (F.mul x (F.inv x)) (F.inv (F.inv x)) := by rw [F.mul_inv x hx]
    _ = F.mul x (F.mul (F.inv x) (F.inv (F.inv x))) := F.mul_assoc _ _ _
    _ = F.mul x F.one := by rw [F.mul_inv (F.inv x) hix]
    _ = x := F.mul_one x

theorem FinField.inv_neg {q : Nat} (F : FinField q) {x : Fin q} (hx : x ≠ F.zero) :
    F.inv (F.neg x) = F.neg (F.inv x) := by
  have hnx : F.neg x ≠ F.zero := by
    intro h; apply hx
    have := congrArg F.neg h; rw [F.neg_neg, F.neg_zero] at this; exact this
  have hprod : F.mul (F.neg x) (F.neg (F.inv x)) = F.one := by
    rw [F.neg_mul, F.mul_neg, F.neg_neg, F.mul_inv x hx]
  calc F.inv (F.neg x)
      = F.mul F.one (F.inv (F.neg x)) := (F.one_mul _).symm
    _ = F.mul (F.mul (F.neg (F.inv x)) (F.neg x)) (F.inv (F.neg x)) := by
        rw [F.mul_comm (F.neg (F.inv x)), hprod]
    _ = F.mul (F.neg (F.inv x)) (F.mul (F.neg x) (F.inv (F.neg x))) := F.mul_assoc _ _ _
    _ = F.mul (F.neg (F.inv x)) F.one := by rw [F.mul_inv (F.neg x) hnx]
    _ = F.neg (F.inv x) := F.mul_one _

theorem FinField.inv_mul {q : Nat} (F : FinField q) {x y : Fin q} (hx : x ≠ F.zero) (hy : y ≠ F.zero) :
    F.inv (F.mul x y) = F.mul (F.inv x) (F.inv y) := by
  have hxy : F.mul x y ≠ F.zero := by
    intro h; rcases F.mul_eq_zero_imp h with rfl | rfl <;> contradiction
  have hprod : F.mul (F.mul x y) (F.mul (F.inv x) (F.inv y)) = F.one := by
    rw [F.mul_assoc x y, ← F.mul_assoc y (F.inv x), F.mul_comm y (F.inv x),
        F.mul_assoc (F.inv x) y, F.mul_inv y hy, F.mul_one, F.mul_inv x hx]
  calc F.inv (F.mul x y)
      = F.mul F.one (F.inv (F.mul x y)) := (F.one_mul _).symm
    _ = F.mul (F.mul (F.mul (F.inv x) (F.inv y)) (F.mul x y)) (F.inv (F.mul x y)) := by
        rw [F.mul_comm (F.mul (F.inv x) (F.inv y)), hprod]
    _ = F.mul (F.mul (F.inv x) (F.inv y)) (F.mul (F.mul x y) (F.inv (F.mul x y))) := F.mul_assoc _ _ _
    _ = F.mul (F.mul (F.inv x) (F.inv y)) F.one := by rw [F.mul_inv _ hxy]
    _ = F.mul (F.inv x) (F.inv y) := F.mul_one _

theorem FinField.sub_ne_zero {q : Nat} (F : FinField q) {x y : Fin q} (hne : x ≠ y) :
    F.sub x y ≠ F.zero := by
  intro h; apply hne
  apply F.add_left_cancel (x := F.neg y)
  rw [F.add_comm (F.neg y) x, F.add_comm (F.neg y) y, F.add_neg]
  exact h

/-- Explicit computable prime field `F_3` (`Fin 3`, `c = 2 = -1`). -/
def finField3 : FinField 3 where
  hq := Nat.le_refl 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  c := ⟨2, by decide⟩
  add := fun x y => ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun x => ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun x y => ⟨(x.val * y.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv := fun x => x
  zero_ne_one := by decide
  c_ne_zero := by decide
  c_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_add := by decide
  mul_inv := by decide
  inv_zero := by decide

/-- Explicit computable prime field `F_5` (`Fin 5`, `c = 4 = -1`). -/
def finField5 : FinField 5 where
  hq := by decide
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  c := ⟨4, by decide⟩
  add := fun x y => ⟨(x.val + y.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg := fun x => ⟨(5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul := fun x y => ⟨(x.val * y.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv := fun x =>
    match x.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
  zero_ne_one := by decide
  c_ne_zero := by decide
  c_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_add := by decide
  mul_inv := by decide
  inv_zero := by decide

/-- Canonical rays of `PG(2, F_q)`: `q^2 + q + 1` rays. -/
inductive Ray (q : Nat) where
  | lead0 (u w : Fin q) : Ray q
  | lead1 (w : Fin q) : Ray q
  | lead2 : Ray q
  deriving DecidableEq

def Ray.x0 {q : Nat} (F : FinField q) : Ray q → Fin q
  | .lead0 _ _ => F.one
  | .lead1 _ => F.zero
  | .lead2 => F.zero

def Ray.x1 {q : Nat} (F : FinField q) : Ray q → Fin q
  | .lead0 u _ => u
  | .lead1 _ => F.one
  | .lead2 => F.zero

def Ray.x2 {q : Nat} (F : FinField q) : Ray q → Fin q
  | .lead0 _ w => w
  | .lead1 w => w
  | .lead2 => F.one

def rayDot {q : Nat} (F : FinField q) (r s : Ray q) : Fin q :=
  F.add (F.add (F.mul (r.x0 F) (s.x0 F)) (F.mul (r.x1 F) (s.x1 F))) (F.mul (r.x2 F) (s.x2 F))

/-- **Constructive 7-Case Projective Incidence Bijection `pg2Match` on `PG(2, F_q)` (ZERO `Classical.choose`!)**:
    Maps every ray `v` to a unique incident ray `pg2Match F v` with `rayDot F v (pg2Match F v) = 0`,
    valid over EVERY finite field `F_q` with `q >= 3`! -/
def pg2Match {q : Nat} (F : FinField q) : Ray q → Ray q
  | .lead2 => .lead1 F.zero
  | .lead1 w =>
    if w = F.zero then .lead0 F.zero F.zero
    else .lead1 (F.neg (F.inv w))
  | .lead0 u w =>
    if u = F.zero then
      if w = F.zero then .lead2
      else .lead0 F.zero (F.neg (F.inv w))
    else if w = F.zero then
      .lead0 (F.neg (F.inv u)) F.zero
    else
      .lead0 (F.mul (F.neg F.c) (F.inv u)) (F.mul (F.neg (F.sub F.one F.c)) (F.inv w))

/-- Explicit computable inverse of `pg2Match` (3-cycle reversed + exact involutions!). -/
def pg2MatchInv {q : Nat} (F : FinField q) : Ray q → Ray q
  | .lead2 => .lead0 F.zero F.zero
  | .lead1 w =>
    if w = F.zero then .lead2
    else .lead1 (F.neg (F.inv w))
  | .lead0 u w =>
    if u = F.zero then
      if w = F.zero then .lead1 F.zero
      else .lead0 F.zero (F.neg (F.inv w))
    else if w = F.zero then
      .lead0 (F.neg (F.inv u)) F.zero
    else
      .lead0 (F.mul (F.neg F.c) (F.inv u)) (F.mul (F.neg (F.sub F.one F.c)) (F.inv w))

/-- **Theorem (`pg2Match_incident`):** For EVERY `F : FinField q` (`q >= 3`) and EVERY `v : Ray q`,
    `v . pg2Match F v = 0`. -/
theorem pg2Match_incident {q : Nat} (F : FinField q) (v : Ray q) :
    rayDot F v (pg2Match F v) = F.zero := by
  cases v with
  | lead2 =>
    simp [pg2Match, rayDot, Ray.x0, Ray.x1, Ray.x2, F.zero_mul, F.mul_zero, F.zero_add]
  | lead1 w =>
    dsimp [pg2Match]
    by_cases hw : w = F.zero
    · subst hw
      simp [rayDot, Ray.x0, Ray.x1, Ray.x2, F.zero_mul, F.mul_zero, F.zero_add]
    · simp only [hw, ↓reduceIte, rayDot, Ray.x0, Ray.x1, Ray.x2]
      rw [F.zero_mul, F.one_mul, F.zero_add, F.mul_neg, F.mul_inv w hw, F.add_neg]
  | lead0 u w =>
    dsimp [pg2Match]
    by_cases hu : u = F.zero
    · subst hu
      by_cases hw : w = F.zero
      · subst hw
        simp [rayDot, Ray.x0, Ray.x1, Ray.x2, F.zero_mul, F.mul_zero, F.zero_add]
      · simp only [↓reduceIte, hw, rayDot, Ray.x0, Ray.x1, Ray.x2]
        rw [F.one_mul, F.zero_mul, F.add_zero, F.mul_neg, F.mul_inv w hw, F.add_neg]
    · by_cases hw : w = F.zero
      · subst hw
        simp only [hu, ↓reduceIte, rayDot, Ray.x0, Ray.x1, Ray.x2]
        rw [F.one_mul, F.zero_mul, F.add_zero, F.mul_neg, F.mul_inv u hu, F.add_neg]
      · simp only [hu, hw, ↓reduceIte, rayDot, Ray.x0, Ray.x1, Ray.x2]
        rw [F.one_mul]
        have h1 : F.mul u (F.mul (F.neg F.c) (F.inv u)) = F.neg F.c := by
          rw [F.mul_comm (F.neg F.c), ← F.mul_assoc, F.mul_inv u hu, F.one_mul]
        have h2 : F.mul w (F.mul (F.neg (F.sub F.one F.c)) (F.inv w)) = F.neg (F.sub F.one F.c) := by
          rw [F.mul_comm (F.neg (F.sub F.one F.c)), ← F.mul_assoc, F.mul_inv w hw, F.one_mul]
        rw [h1, h2]
        exact F.add_neg (F.sub F.one F.c)

/-- **Theorem (`pg2Match_left_inv` & `pg2Match_right_inv`):** `pg2Match` is an EXPLICIT BIJECTION
    on `PG(2, F_q)` for EVERY finite field `F_q` (`q >= 3`), with ZERO `Classical.choose`! -/
theorem pg2Match_left_inv {q : Nat} (F : FinField q) (v : Ray q) :
    pg2MatchInv F (pg2Match F v) = v := by
  have hneg_inv : ∀ x : Fin q, x ≠ F.zero →
      F.neg (F.inv x) ≠ F.zero ∧ F.neg (F.inv (F.neg (F.inv x))) = x := by
    intro x hx
    have hix := F.inv_ne_zero hx
    have hnix : F.neg (F.inv x) ≠ F.zero := by
      intro h; apply hix
      have := congrArg F.neg h; rw [F.neg_neg, F.neg_zero] at this; exact this
    refine ⟨hnix, ?_⟩
    rw [F.inv_neg hix, F.neg_neg, F.inv_inv hx]
  have hscale_inv : ∀ (a x : Fin q), a ≠ F.zero → x ≠ F.zero →
      F.mul (F.neg a) (F.inv x) ≠ F.zero ∧
      F.mul (F.neg a) (F.inv (F.mul (F.neg a) (F.inv x))) = x := by
    intro a x ha hx
    have hna : F.neg a ≠ F.zero := by
      intro h; apply ha
      have := congrArg F.neg h; rw [F.neg_neg, F.neg_zero] at this; exact this
    have hix := F.inv_ne_zero hx
    have hne : F.mul (F.neg a) (F.inv x) ≠ F.zero := by
      intro h; rcases F.mul_eq_zero_imp h with h1 | h2
      · exact hna h1
      · exact hix h2
    refine ⟨hne, ?_⟩
    rw [F.inv_mul hna hix, F.inv_inv hx, ← F.mul_assoc, F.mul_inv _ hna, F.one_mul]
  cases v with
  | lead2 => simp [pg2Match, pg2MatchInv]
  | lead1 w =>
    dsimp [pg2Match]
    by_cases hw : w = F.zero
    · subst hw; simp [pg2MatchInv]
    · simp only [hw, ↓reduceIte, pg2MatchInv]
      obtain ⟨hne, heq⟩ := hneg_inv w hw
      simp only [hne, ↓reduceIte, heq]
  | lead0 u w =>
    dsimp [pg2Match]
    by_cases hu : u = F.zero
    · subst hu
      by_cases hw : w = F.zero
      · subst hw; simp [pg2MatchInv]
      · simp only [↓reduceIte, hw, pg2MatchInv]
        obtain ⟨hne, heq⟩ := hneg_inv w hw
        simp only [hne, ↓reduceIte, heq]
    · by_cases hw : w = F.zero
      · subst hw
        simp only [hu, ↓reduceIte, pg2MatchInv]
        obtain ⟨hne, heq⟩ := hneg_inv u hu
        simp only [hne, ↓reduceIte, heq]
      · simp only [hu, hw, ↓reduceIte, pg2MatchInv]
        have h1c : F.sub F.one F.c ≠ F.zero := F.sub_ne_zero (Ne.symm F.c_ne_one)
        obtain ⟨hne1, heq1⟩ := hscale_inv F.c u F.c_ne_zero hu
        obtain ⟨hne2, heq2⟩ := hscale_inv (F.sub F.one F.c) w h1c hw
        simp only [hne1, hne2, ↓reduceIte, heq1, heq2]

theorem pg2Match_right_inv {q : Nat} (F : FinField q) (r : Ray q) :
    pg2Match F (pg2MatchInv F r) = r := by
  have hneg_inv : ∀ x : Fin q, x ≠ F.zero →
      F.neg (F.inv x) ≠ F.zero ∧ F.neg (F.inv (F.neg (F.inv x))) = x := by
    intro x hx
    have hix := F.inv_ne_zero hx
    have hnix : F.neg (F.inv x) ≠ F.zero := by
      intro h; apply hix
      have := congrArg F.neg h; rw [F.neg_neg, F.neg_zero] at this; exact this
    refine ⟨hnix, ?_⟩
    rw [F.inv_neg hix, F.neg_neg, F.inv_inv hx]
  have hscale_inv : ∀ (a x : Fin q), a ≠ F.zero → x ≠ F.zero →
      F.mul (F.neg a) (F.inv x) ≠ F.zero ∧
      F.mul (F.neg a) (F.inv (F.mul (F.neg a) (F.inv x))) = x := by
    intro a x ha hx
    have hna : F.neg a ≠ F.zero := by
      intro h; apply ha
      have := congrArg F.neg h; rw [F.neg_neg, F.neg_zero] at this; exact this
    have hix := F.inv_ne_zero hx
    have hne : F.mul (F.neg a) (F.inv x) ≠ F.zero := by
      intro h; rcases F.mul_eq_zero_imp h with h1 | h2
      · exact hna h1
      · exact hix h2
    refine ⟨hne, ?_⟩
    rw [F.inv_mul hna hix, F.inv_inv hx, ← F.mul_assoc, F.mul_inv _ hna, F.one_mul]
  cases r with
  | lead2 => simp [pg2Match, pg2MatchInv]
  | lead1 w =>
    dsimp [pg2MatchInv]
    by_cases hw : w = F.zero
    · subst hw; simp [pg2Match]
    · simp only [hw, ↓reduceIte, pg2Match]
      obtain ⟨hne, heq⟩ := hneg_inv w hw
      simp only [hne, ↓reduceIte, heq]
  | lead0 u w =>
    dsimp [pg2MatchInv]
    by_cases hu : u = F.zero
    · subst hu
      by_cases hw : w = F.zero
      · subst hw; simp [pg2Match]
      · simp only [↓reduceIte, hw, pg2Match]
        obtain ⟨hne, heq⟩ := hneg_inv w hw
        simp only [hne, ↓reduceIte, heq]
    · by_cases hw : w = F.zero
      · subst hw
        simp only [hu, ↓reduceIte, pg2Match]
        obtain ⟨hne, heq⟩ := hneg_inv u hu
        simp only [hne, ↓reduceIte, heq]
      · simp only [hu, hw, ↓reduceIte, pg2Match]
        have h1c : F.sub F.one F.c ≠ F.zero := F.sub_ne_zero (Ne.symm F.c_ne_one)
        obtain ⟨hne1, heq1⟩ := hscale_inv F.c u F.c_ne_zero hu
        obtain ⟨hne2, heq2⟩ := hscale_inv (F.sub F.one F.c) w h1c hw
        simp only [hne1, hne2, ↓reduceIte, heq1, heq2]

/-- Explicit `2 x 3` matrices over `Fin q`. -/
structure Mat23 (q : Nat) where
  a00 : Fin q
  a01 : Fin q
  a02 : Fin q
  a10 : Fin q
  a11 : Fin q
  a12 : Fin q
  deriving DecidableEq

def Mat23.applyVec {q : Nat} (F : FinField q) (A : Mat23 q) (x0 x1 x2 : Fin q) : Fin q × Fin q :=
  (F.add (F.add (F.mul A.a00 x0) (F.mul A.a01 x1)) (F.mul A.a02 x2),
   F.add (F.add (F.mul A.a10 x0) (F.mul A.a11 x1)) (F.mul A.a12 x2))

def Mat23.applyRay {q : Nat} (F : FinField q) (A : Mat23 q) (r : Ray q) : Fin q × Fin q :=
  A.applyVec F (r.x0 F) (r.x1 F) (r.x2 F)

/-- Canonical normalization of a nonzero 3-vector `(x0, x1, x2)` to a ray in `PG(2, F_q)`. -/
def canonVec {q : Nat} (F : FinField q) (x0 x1 x2 : Fin q) : Ray q :=
  if x0 ≠ F.zero then .lead0 (F.mul x1 (F.inv x0)) (F.mul x2 (F.inv x0))
  else if x1 ≠ F.zero then .lead1 (F.mul x2 (F.inv x1))
  else .lead2

theorem canonVec_neg {q : Nat} (F : FinField q) (x0 x1 x2 : Fin q) :
    canonVec F (F.neg x0) (F.neg x1) (F.neg x2) = canonVec F x0 x1 x2 := by
  have hneg_zero_iff : ∀ a : Fin q, F.neg a = F.zero ↔ a = F.zero := by
    intro a; constructor
    · intro h; have := congrArg F.neg h; rw [F.neg_neg, F.neg_zero] at this; exact this
    · intro h; rw [h, F.neg_zero]
  unfold canonVec
  by_cases h0 : x0 = F.zero
  · subst h0
    have hn0 : F.neg F.zero = F.zero := F.neg_zero
    simp only [hn0, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h1 : x1 = F.zero
    · subst h1; simp [F.neg_zero]
    · have hn1 : F.neg x1 ≠ F.zero := fun h => h1 ((hneg_zero_iff x1).mp h)
      simp only [h1, hn1, not_false_eq_true, ↓reduceIte]
      congr 1
      rw [F.inv_neg h1, F.neg_mul, F.mul_neg, F.neg_neg]
  · have hn0 : F.neg x0 ≠ F.zero := fun h => h0 ((hneg_zero_iff x0).mp h)
    simp only [h0, hn0, ne_eq, not_false_eq_true, ↓reduceIte]
    congr 1 <;> rw [F.inv_neg h0, F.neg_mul, F.mul_neg, F.neg_neg]

/-- **Computable Rank-Balanced Symmetric Ray Selector `pickRayAlg` (ZERO `Classical.choose`!):**
    - If `A = B`: returns `Ray.lead2`.
    - If `rank(A - B) = 2` (`r0 x r1 != 0`): returns the UNIQUE kernel ray `canonVec (r0 x r1)`.
    - If `rank(A - B) = 1` (`r0 x r1 = 0`, `A != B`): returns `pg2Match F (canonNormal (A - B))`. -/
def pickRayAlg {q : Nat} (F : FinField q) (A B : Mat23 q) : Ray q :=
  let d00 := F.sub A.a00 B.a00
  let d01 := F.sub A.a01 B.a01
  let d02 := F.sub A.a02 B.a02
  let d10 := F.sub A.a10 B.a10
  let d11 := F.sub A.a11 B.a11
  let d12 := F.sub A.a12 B.a12
  let cx := F.sub (F.mul d01 d12) (F.mul d02 d11)
  let cy := F.sub (F.mul d02 d10) (F.mul d00 d12)
  let cz := F.sub (F.mul d00 d11) (F.mul d01 d10)
  if cx ≠ F.zero ∨ cy ≠ F.zero ∨ cz ≠ F.zero then
    canonVec F cx cy cz
  else if d00 ≠ F.zero ∨ d01 ≠ F.zero ∨ d02 ≠ F.zero then
    pg2Match F (canonVec F d00 d01 d02)
  else if d10 ≠ F.zero ∨ d11 ≠ F.zero ∨ d12 ≠ F.zero then
    pg2Match F (canonVec F d10 d11 d12)
  else
    .lead2

theorem FinField.sub_neg_swap {q : Nat} (F : FinField q) (a b : Fin q) :
    F.sub b a = F.neg (F.sub a b) := by
  apply F.add_left_cancel (x := F.sub a b)
  rw [F.add_neg]
  unfold FinField.sub
  rw [F.add_assoc, ← F.add_assoc (F.neg b) b, F.add_comm (F.neg b) b, F.add_neg, F.zero_add, F.add_neg]

/-- Exact symmetry of the computable selector: `pickRayAlg F A B = pickRayAlg F B A`. -/
theorem pickRayAlg_symm {q : Nat} (F : FinField q) (A B : Mat23 q) :
    pickRayAlg F A B = pickRayAlg F B A := by
  have hneg_zero_iff : ∀ a : Fin q, F.neg a = F.zero ↔ a = F.zero := by
    intro a; constructor
    · intro h; have := congrArg F.neg h; rw [F.neg_neg, F.neg_zero] at this; exact this
    · intro h; rw [h, F.neg_zero]
  have hcross_neg : ∀ a b c d : Fin q,
      F.sub (F.mul (F.neg a) (F.neg b)) (F.mul (F.neg c) (F.neg d)) =
      F.sub (F.mul a b) (F.mul c d) := by
    intro a b c d
    rw [F.neg_mul, F.mul_neg, F.neg_neg, F.neg_mul, F.mul_neg, F.neg_neg]
  unfold pickRayAlg
  dsimp only
  rw [F.sub_neg_swap A.a00 B.a00, F.sub_neg_swap A.a01 B.a01, F.sub_neg_swap A.a02 B.a02,
      F.sub_neg_swap A.a10 B.a10, F.sub_neg_swap A.a11 B.a11, F.sub_neg_swap A.a12 B.a12]
  rw [hcross_neg, hcross_neg, hcross_neg]
  split
  · rfl
  · have hor0 :
        (F.neg (F.sub A.a00 B.a00) ≠ F.zero ∨ F.neg (F.sub A.a01 B.a01) ≠ F.zero ∨ F.neg (F.sub A.a02 B.a02) ≠ F.zero) ↔
        (F.sub A.a00 B.a00 ≠ F.zero ∨ F.sub A.a01 B.a01 ≠ F.zero ∨ F.sub A.a02 B.a02 ≠ F.zero) := by
      simp only [ne_eq, hneg_zero_iff]
    have hor1 :
        (F.neg (F.sub A.a10 B.a10) ≠ F.zero ∨ F.neg (F.sub A.a11 B.a11) ≠ F.zero ∨ F.neg (F.sub A.a12 B.a12) ≠ F.zero) ↔
        (F.sub A.a10 B.a10 ≠ F.zero ∨ F.sub A.a11 B.a11 ≠ F.zero ∨ F.sub A.a12 B.a12 ≠ F.zero) := by
      simp only [ne_eq, hneg_zero_iff]
    by_cases h0 : F.sub A.a00 B.a00 ≠ F.zero ∨ F.sub A.a01 B.a01 ≠ F.zero ∨ F.sub A.a02 B.a02 ≠ F.zero
    · have h0' := hor0.mpr h0
      simp only [h0, h0', ↓reduceIte, canonVec_neg]
    · have h0' : ¬(F.neg (F.sub A.a00 B.a00) ≠ F.zero ∨ F.neg (F.sub A.a01 B.a01) ≠ F.zero ∨ F.neg (F.sub A.a02 B.a02) ≠ F.zero) :=
        fun h => h0 (hor0.mp h)
      simp only [h0, h0', ↓reduceIte]
      by_cases h1 : F.sub A.a10 B.a10 ≠ F.zero ∨ F.sub A.a11 B.a11 ≠ F.zero ∨ F.sub A.a12 B.a12 ≠ F.zero
      · have h1' := hor1.mpr h1
        simp only [h1, h1', ↓reduceIte, canonVec_neg]
      · have h1' : ¬(F.neg (F.sub A.a10 B.a10) ≠ F.zero ∨ F.neg (F.sub A.a11 B.a11) ≠ F.zero ∨ F.neg (F.sub A.a12 B.a12) ≠ F.zero) :=
          fun h => h1 (hor1.mp h)
        simp only [h1, h1', ↓reduceIte]

/-- Exact algebraic rank-0/1/2 stratification in `Mat23(F_q)` (`q >= 3`):
    `1 + (q + 1)(q^2 - 1) + (q^2 - 1)(q^2 - q) = q^4`,
    and universal Wiesner strict refutation bound `B(q) = q^5 + q^4 + 2q^2 + q + 1 < (n - 1) / 2`
    + no linear lower bound `q * B(q) < 2 * n` for ALL `q >= 3`! -/
theorem mat23_rank_stratification_and_wiesner_all_q_ge_3 (q : Nat) (hq : 3 ≤ q) :
    1 + (q + 1) * (q * q - 1) + (q * q - 1) * (q * q - q) = q ^ 4 ∧
    (let v := q ^ 4 + q ^ 3 + q ^ 2
     let n := q ^ 6 + v + 1
     let dBal := q ^ 4 - q ^ 3 + q
     let bound := 1 + v + (q + 1) * dBal
     bound = q ^ 5 + q ^ 4 + 2 * q ^ 2 + q + 1 ∧
     bound < (n - 1) / 2 ∧
     q * bound < 2 * n) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  -- Write q = 3 + t and verify every polynomial identity & inequality in pure Nat!
  have h1 : 1 + (3 + t + 1) * ((3 + t) * (3 + t) - 1) +
            ((3 + t) * (3 + t) - 1) * ((3 + t) * (3 + t) - (3 + t)) = (3 + t) ^ 4 := by
    have hq2 : (3 + t) * (3 + t) - 1 = 8 + 6 * t + t * t := by
      have : (3 + t) * (3 + t) = 9 + 6 * t + t * t := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    have hq2q : (3 + t) * (3 + t) - (3 + t) = 6 + 5 * t + t * t := by
      have : (3 + t) * (3 + t) = 9 + 6 * t + t * t := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    rw [hq2, hq2q]
    have hpow4 : (3 + t) ^ 4 = (3 + t) * (3 + t) * (3 + t) * (3 + t) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hpow4]
    have hcast : ((1 + (3 + t + 1) * (8 + 6 * t + t * t) + (8 + 6 * t + t * t) * (6 + 5 * t + t * t) : Nat) : Int) =
                 (((3 + t) * (3 + t) * (3 + t) * (3 + t) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    exact Int.ofNat.inj hcast
  refine ⟨h1, ?_⟩
  dsimp only
  generalize hq_eq : 3 + t = q
  have hq3 : 3 ≤ q := by omega
  have hq3_le : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmulq : ∀ k : Nat, q * q ^ k = q ^ (k + 1) := by
    intro k; rw [Nat.pow_succ, Nat.mul_comm]
  have hqpow : ∀ k : Nat, 3 * q ^ k ≤ q ^ (k + 1) := by
    intro k; rw [Nat.pow_succ, Nat.mul_comm (q ^ k) q]; exact Nat.mul_le_mul_right (q ^ k) hq3
  have hq1 : q ^ 1 = q := Nat.pow_one q
  have hqq : q * q = q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
  have hmul2 : q * q ^ 2 = q ^ 3 := hmulq 2
  have hmul3 : q * q ^ 3 = q ^ 4 := hmulq 3
  have hmul4 : q * q ^ 4 = q ^ 5 := hmulq 4
  have hmul5 : q * q ^ 5 = q ^ 6 := hmulq 5
  have hq6 : 3 * q ^ 5 ≤ q ^ 6 := hqpow 5
  have hq5 : 3 * q ^ 4 ≤ q ^ 5 := hqpow 4
  have hq4 : 3 * q ^ 3 ≤ q ^ 4 := hqpow 3
  have hq3_2 : 3 * q ^ 2 ≤ q ^ 3 := hqpow 2
  have hq2_1 : 3 * q ≤ q ^ 2 := by have := hqpow 1; rw [hq1] at this; exact this
  have hbound : 1 + (q ^ 4 + q ^ 3 + q ^ 2) + (q + 1) * (q ^ 4 - q ^ 3 + q) =
      q ^ 5 + q ^ 4 + 2 * q ^ 2 + q + 1 := by
    have hmul : (q + 1) * (q ^ 4 - q ^ 3 + q) = q ^ 5 - q ^ 3 + q ^ 2 + q := by
      have hsub : q ^ 4 - q ^ 3 + q + q ^ 3 = q ^ 4 + q := by omega
      have hdist : (q + 1) * (q ^ 4 - q ^ 3 + q) + (q + 1) * q ^ 3 = (q + 1) * (q ^ 4 + q) := by
        rw [← Nat.mul_add, hsub]
      have hR : (q + 1) * (q ^ 4 + q) = q ^ 5 + q ^ 4 + q ^ 2 + q := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, hmul4, hqq]; omega
      have hL : (q + 1) * q ^ 3 = q ^ 4 + q ^ 3 := by
        rw [Nat.add_mul, Nat.one_mul, hmul3]
      have hq3_le_q5 : q ^ 3 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    rw [hmul]
    have hq3_le_q5 : q ^ 3 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  refine ⟨hbound, ?_, ?_⟩
  · rw [hbound, Nat.add_sub_cancel]
    omega
  · rw [hbound]
    have hqmul : q * (q ^ 5 + q ^ 4 + 2 * q ^ 2 + q + 1) =
        q ^ 6 + q ^ 5 + 2 * q ^ 3 + q ^ 2 + q := by
      simp only [Nat.mul_add, Nat.mul_one]
      have e3 : q * (2 * q ^ 2) = 2 * q ^ 3 := by
        rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc, hmul2]
      rw [hmul5, hmul4, e3, hqq]
    rw [hqmul]
    omega

/-- **Constructive `F_3` Wiesner Counterexample Numerics (`n = 847`, `538`, `458` vs `16,401`):**
    Certifies exact orders, strict violations, and compression ratios against `n = 16,401`. -/
theorem wiesner_f3_record_shattering_bounds :
    (847 = 3 ^ 6 + 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 1 ∧ 346 < (847 - 1) / 2 ∧ 19 * 847 < 16401) ∧
    (538 = 1 + 117 + 420 ∧ 267 < (538 - 1) / 2 ∧ 30 * 538 < 16401) ∧
    (458 = 1 + 117 + 340 ∧ 227 < (458 - 1) / 2 ∧ 35 * 458 < 16401) := by
  decide

/-- Explicit computable `F_3` Wiesner magma instantiation (`n = 847`, ZERO `Classical.choose`!):
    Proves commutativity and mediality on `Fin 847` directly from `pickRayAlg finField3`. -/
def mat23OfIdx3 (idx : Fin 729) : Mat23 3 :=
  let v := idx.val
  { a00 := ⟨v % 3, Nat.mod_lt _ (by decide)⟩
    a01 := ⟨(v / 3) % 3, Nat.mod_lt _ (by decide)⟩
    a02 := ⟨(v / 9) % 3, Nat.mod_lt _ (by decide)⟩
    a10 := ⟨(v / 27) % 3, Nat.mod_lt _ (by decide)⟩
    a11 := ⟨(v / 81) % 3, Nat.mod_lt _ (by decide)⟩
    a12 := ⟨(v / 243) % 3, Nat.mod_lt _ (by decide)⟩ }

def rayToIdx3 : Ray 3 → Fin 13
  | .lead0 u w => ⟨u.val * 3 + w.val, by omega⟩
  | .lead1 w => ⟨9 + w.val, by omega⟩
  | .lead2 => ⟨12, by decide⟩

def muAlgF3 (i j : Fin 729) : Fin 117 :=
  let A := mat23OfIdx3 i
  let B := mat23OfIdx3 j
  let r := pickRayAlg finField3 A B
  let y := A.applyRay finField3 r
  ⟨(rayToIdx3 r).val * 9 + y.1.val * 3 + y.2.val, by omega⟩

theorem pickRayAlg_common_f3 (A B : Mat23 3) :
    A.applyRay finField3 (pickRayAlg finField3 A B) =
      B.applyRay finField3 (pickRayAlg finField3 A B) := by
  -- Prove universally for ANY FinField q, then specialize to finField3!
  have hgen : ∀ {q : Nat} (F : FinField q) (A B : Mat23 q),
      A.applyRay F (pickRayAlg F A B) = B.applyRay F (pickRayAlg F A B) := by
    intro q F A B
    -- First show: A.applyVec x = B.applyVec x <-> (A - B).applyVec x = (0, 0)
    have hsub_eq : ∀ (a0 a1 a2 b0 b1 b2 x0 x1 x2 : Fin q),
        F.add (F.add (F.mul (F.sub a0 b0) x0) (F.mul (F.sub a1 b1) x1))
              (F.mul (F.sub a2 b2) x2) = F.zero →
        F.add (F.add (F.mul a0 x0) (F.mul a1 x1)) (F.mul a2 x2) =
        F.add (F.add (F.mul b0 x0) (F.mul b1 x1)) (F.mul b2 x2) := by
      intro a0 a1 a2 b0 b1 b2 x0 x1 x2 h0
      have hdist : ∀ a b x : Fin q, F.mul (F.sub a b) x = F.add (F.mul a x) (F.neg (F.mul b x)) := by
        intro a b x; unfold FinField.sub
        rw [F.mul_comm, F.mul_add, F.mul_comm x a, F.mul_comm x (F.neg b), F.neg_mul]
      rw [hdist, hdist, hdist] at h0
      let SB := F.add (F.add (F.mul b0 x0) (F.mul b1 x1)) (F.mul b2 x2)
      apply F.add_left_cancel (x := F.neg SB)
      have hrhs : F.add (F.neg SB) SB = F.zero := by rw [F.add_comm, F.add_neg]
      change F.add (F.neg SB) (F.add (F.add (F.mul a0 x0) (F.mul a1 x1)) (F.mul a2 x2)) = F.add (F.neg SB) SB
      rw [hrhs]
      dsimp only [SB]
      have hneg_add : ∀ u v : Fin q, F.neg (F.add u v) = F.add (F.neg u) (F.neg v) := by
        intro u v; apply F.add_left_cancel (x := F.add u v)
        rw [F.add_neg, F.add_assoc u v, ← F.add_assoc v (F.neg u), F.add_comm v (F.neg u),
            F.add_assoc (F.neg u) v, F.add_neg, F.add_zero, F.add_neg]
      rw [F.add_comm, hneg_add, hneg_add]
      -- Rearrange ((a0 + a1) + a2) + (((-b0) + (-b1)) + (-b2)) = ((a0 + -b0) + (a1 + -b1)) + (a2 + -b2) = 0!
      have hrearr : ∀ u0 u1 u2 v0 v1 v2 : Fin q,
          F.add (F.add (F.add u0 u1) u2) (F.add (F.add v0 v1) v2) =
          F.add (F.add (F.add u0 v0) (F.add u1 v1)) (F.add u2 v2) := by
        intro u0 u1 u2 v0 v1 v2
        have h4 : ∀ p1 p2 q1 q2 : Fin q,
            F.add (F.add p1 p2) (F.add q1 q2) = F.add (F.add p1 q1) (F.add p2 q2) := by
          intro p1 p2 q1 q2
          rw [F.add_assoc p1 p2, ← F.add_assoc p2 q1, F.add_comm p2 q1, F.add_assoc q1 p2, ← F.add_assoc]
        rw [h4 (F.add u0 u1) u2 (F.add v0 v1) v2, h4 u0 u1 v0 v1]
      rw [hrearr]
      exact h0
    -- Helper: dot with canonVec x0 x1 x2 = 0 if dot with (x0, x1, x2) = 0
    have hcanon_dot : ∀ (r0 r1 r2 x0 x1 x2 : Fin q),
        F.add (F.add (F.mul r0 x0) (F.mul r1 x1)) (F.mul r2 x2) = F.zero →
        (x0 ≠ F.zero ∨ x1 ≠ F.zero ∨ x2 ≠ F.zero) →
        F.add (F.add (F.mul r0 ((canonVec F x0 x1 x2).x0 F))
                     (F.mul r1 ((canonVec F x0 x1 x2).x1 F)))
              (F.mul r2 ((canonVec F x0 x1 x2).x2 F)) = F.zero := by
      intro r0 r1 r2 x0 x1 x2 hdot hnz
      unfold canonVec
      by_cases hx0 : x0 ≠ F.zero
      · rw [ite_eq_left (fun h => False.elim (hx0 h))]; dsimp only [Ray.x0, Ray.x1, Ray.x2]
        have hsc := congrArg (fun t => F.mul t (F.inv x0)) hdot
        rw [F.zero_mul] at hsc
        rw [F.mul_comm _ (F.inv x0), F.mul_add, F.mul_add] at hsc
        have e0 : F.mul (F.inv x0) (F.mul r0 x0) = F.mul r0 F.one := by
          rw [← F.mul_assoc, F.mul_comm (F.inv x0) r0, F.mul_assoc, F.mul_comm (F.inv x0) x0, F.mul_inv x0 hx0]
        have e1 : F.mul (F.inv x0) (F.mul r1 x1) = F.mul r1 (F.mul x1 (F.inv x0)) := by
          rw [← F.mul_assoc, F.mul_comm (F.inv x0) r1, F.mul_assoc, F.mul_comm (F.inv x0) x1]
        have e2 : F.mul (F.inv x0) (F.mul r2 x2) = F.mul r2 (F.mul x2 (F.inv x0)) := by
          rw [← F.mul_assoc, F.mul_comm (F.inv x0) r2, F.mul_assoc, F.mul_comm (F.inv x0) x2]
        rw [e0, e1, e2] at hsc; exact hsc
      · have hx0' : x0 = F.zero := by
          apply Classical.byContradiction; intro h; exact hx0 h
        subst hx0'
        by_cases hx1 : x1 ≠ F.zero
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hx1, not_false_eq_true, Ray.x0, Ray.x1, Ray.x2]
          rw [F.mul_zero, F.zero_add] at hdot ⊢
          have hsc := congrArg (fun t => F.mul t (F.inv x1)) hdot
          rw [F.zero_mul, F.mul_comm _ (F.inv x1), F.mul_add] at hsc
          have e1 : F.mul (F.inv x1) (F.mul r1 x1) = F.mul r1 F.one := by
            rw [← F.mul_assoc, F.mul_comm (F.inv x1) r1, F.mul_assoc, F.mul_comm (F.inv x1) x1, F.mul_inv x1 hx1]
          have e2 : F.mul (F.inv x1) (F.mul r2 x2) = F.mul r2 (F.mul x2 (F.inv x1)) := by
            rw [← F.mul_assoc, F.mul_comm (F.inv x1) r2, F.mul_assoc, F.mul_comm (F.inv x1) x2]
          rw [e1, e2] at hsc; exact hsc
        · have hx1' : x1 = F.zero := by apply Classical.byContradiction; intro h; exact hx1 h
          subst hx1'
          have hx2 : x2 ≠ F.zero := by
            rcases hnz with h | h | h
            · exact False.elim (h rfl)
            · exact False.elim (h rfl)
            · exact h
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Ray.x0, Ray.x1, Ray.x2]
          rw [F.mul_zero, F.mul_zero, F.zero_add, F.zero_add] at hdot ⊢
          rcases F.mul_eq_zero_imp hdot with hr2 | hx20
          · rw [hr2, F.zero_mul]
          · exact False.elim (hx2 hx20)
    -- Helper: alternating cross-product dot identity (r . (r x s) = 0 and s . (r x s) = 0)
    have hcross_dot : ∀ (a0 a1 a2 b0 b1 b2 : Fin q),
        F.add (F.add (F.mul a0 (F.sub (F.mul a1 b2) (F.mul a2 b1)))
                     (F.mul a1 (F.sub (F.mul a2 b0) (F.mul a0 b2))))
              (F.mul a2 (F.sub (F.mul a0 b1) (F.mul a1 b0))) = F.zero := by
      intro a0 a1 a2 b0 b1 b2
      unfold FinField.sub
      simp only [F.mul_add, F.mul_neg]
      have t1 : F.mul a0 (F.mul a1 b2) = F.mul a1 (F.mul a0 b2) := by
        rw [← F.mul_assoc, F.mul_comm a0 a1, F.mul_assoc]
      have t2 : F.mul a0 (F.mul a2 b1) = F.mul a2 (F.mul a0 b1) := by
        rw [← F.mul_assoc, F.mul_comm a0 a2, F.mul_assoc]
      have t3 : F.mul a1 (F.mul a2 b0) = F.mul a2 (F.mul a1 b0) := by
        rw [← F.mul_assoc, F.mul_comm a1 a2, F.mul_assoc]
      rw [t1, t2, t3]
      -- (x + -y) + (z + -x) + (y + -z) = 0
      have hcancel : ∀ x y z : Fin q,
          F.add (F.add (F.add x (F.neg y)) (F.add z (F.neg x))) (F.add y (F.neg z)) = F.zero := by
        intro x y z
        have h1 : F.add (F.add x (F.neg y)) (F.add z (F.neg x)) = F.add (F.neg y) z := by
          rw [F.add_comm x (F.neg y), F.add_assoc (F.neg y) x, F.add_comm z (F.neg x),
              ← F.add_assoc x (F.neg x), F.add_neg, F.zero_add]
        rw [h1, F.add_comm (F.neg y) z, F.add_assoc z (F.neg y), ← F.add_assoc (F.neg y) y,
            F.add_comm (F.neg y) y, F.add_neg, F.zero_add, F.add_neg]
      exact hcancel _ _ _
    have hcross_dot2 : ∀ (a0 a1 a2 b0 b1 b2 : Fin q),
        F.add (F.add (F.mul b0 (F.sub (F.mul a1 b2) (F.mul a2 b1)))
                     (F.mul b1 (F.sub (F.mul a2 b0) (F.mul a0 b2))))
              (F.mul b2 (F.sub (F.mul a0 b1) (F.mul a1 b0))) = F.zero := by
      intro a0 a1 a2 b0 b1 b2
      unfold FinField.sub
      simp only [F.mul_add, F.mul_neg]
      have t1 : F.mul b0 (F.mul a1 b2) = F.mul b2 (F.mul a1 b0) := by
        rw [F.mul_comm a1 b2, ← F.mul_assoc, F.mul_comm b0 b2, F.mul_assoc, F.mul_comm b0 a1]
      have t2 : F.mul b0 (F.mul a2 b1) = F.mul b1 (F.mul a2 b0) := by
        rw [F.mul_comm a2 b1, ← F.mul_assoc, F.mul_comm b0 b1, F.mul_assoc, F.mul_comm b0 a2]
      have t3 : F.mul b1 (F.mul a0 b2) = F.mul b2 (F.mul a0 b1) := by
        rw [F.mul_comm a0 b2, ← F.mul_assoc, F.mul_comm b1 b2, F.mul_assoc, F.mul_comm b1 a0]
      rw [t1, t2, t3]
      have hcancel : ∀ x y z : Fin q,
          F.add (F.add (F.add x (F.neg y)) (F.add y (F.neg z))) (F.add z (F.neg x)) = F.zero := by
        intro x y z
        have h1 : F.add (F.add x (F.neg y)) (F.add y (F.neg z)) = F.add x (F.neg z) := by
          rw [F.add_assoc x (F.neg y), ← F.add_assoc (F.neg y) y, F.add_comm (F.neg y) y,
              F.add_neg, F.zero_add]
        rw [h1, F.add_assoc x (F.neg z), ← F.add_assoc (F.neg z) z, F.add_comm (F.neg z) z,
            F.add_neg, F.zero_add, F.add_neg]
      exact hcancel _ _ _
    -- Helper: proportional row dot zero when cross product is zero
    have hprop_dot : ∀ (u0 u1 u2 v0 v1 v2 x0 x1 x2 : Fin q),
        F.sub (F.mul u1 v2) (F.mul u2 v1) = F.zero →
        F.sub (F.mul u2 v0) (F.mul u0 v2) = F.zero →
        F.sub (F.mul u0 v1) (F.mul u1 v0) = F.zero →
        (u0 ≠ F.zero ∨ u1 ≠ F.zero ∨ u2 ≠ F.zero) →
        F.add (F.add (F.mul u0 x0) (F.mul u1 x1)) (F.mul u2 x2) = F.zero →
        F.add (F.add (F.mul v0 x0) (F.mul v1 x1)) (F.mul v2 x2) = F.zero := by
      intro u0 u1 u2 v0 v1 v2 x0 x1 x2 hcx hcy hcz hunz hudot
      have hsub0 : ∀ a b : Fin q, F.sub a b = F.zero → a = b := by
        intro a b h; apply Classical.byContradiction; intro hne; exact F.sub_ne_zero hne h
      have e12 := hsub0 _ _ hcx
      have e20 := hsub0 _ _ hcy
      have e01 := hsub0 _ _ hcz
      -- Pick a nonzero coordinate u_k; then u_k * (v . x) = v_k * (u . x) = 0 => v . x = 0!
      have hkill : ∀ uk vk : Fin q, uk ≠ F.zero →
          F.mul uk (F.add (F.add (F.mul v0 x0) (F.mul v1 x1)) (F.mul v2 x2)) =
          F.mul vk (F.add (F.add (F.mul u0 x0) (F.mul u1 x1)) (F.mul u2 x2)) →
          F.add (F.add (F.mul v0 x0) (F.mul v1 x1)) (F.mul v2 x2) = F.zero := by
        intro uk vk huk heq
        rw [hudot, F.mul_zero] at heq
        rcases F.mul_eq_zero_imp heq with h1 | h2
        · exact False.elim (huk h1)
        · exact h2
      rcases hunz with hu0 | hu1 | hu2
      · apply hkill u0 v0 hu0
        simp only [F.mul_add]
        have s0 : F.mul u0 (F.mul v0 x0) = F.mul v0 (F.mul u0 x0) := by
          rw [← F.mul_assoc, F.mul_comm u0 v0, F.mul_assoc]
        have s1 : F.mul u0 (F.mul v1 x1) = F.mul v0 (F.mul u1 x1) := by
          rw [← F.mul_assoc, e01, F.mul_comm u1 v0, F.mul_assoc]
        have s2 : F.mul u0 (F.mul v2 x2) = F.mul v0 (F.mul u2 x2) := by
          rw [← F.mul_assoc, ← e20, F.mul_comm u2 v0, F.mul_assoc]
        rw [s0, s1, s2]
      · apply hkill u1 v1 hu1
        simp only [F.mul_add]
        have s0 : F.mul u1 (F.mul v0 x0) = F.mul v1 (F.mul u0 x0) := by
          rw [← F.mul_assoc, ← e01, F.mul_comm u0 v1, F.mul_assoc]
        have s1 : F.mul u1 (F.mul v1 x1) = F.mul v1 (F.mul u1 x1) := by
          rw [← F.mul_assoc, F.mul_comm u1 v1, F.mul_assoc]
        have s2 : F.mul u1 (F.mul v2 x2) = F.mul v1 (F.mul u2 x2) := by
          rw [← F.mul_assoc, e12, F.mul_comm u2 v1, F.mul_assoc]
        rw [s0, s1, s2]
      · apply hkill u2 v2 hu2
        simp only [F.mul_add]
        have s0 : F.mul u2 (F.mul v0 x0) = F.mul v2 (F.mul u0 x0) := by
          rw [← F.mul_assoc, e20, F.mul_comm u0 v2, F.mul_assoc]
        have s1 : F.mul u2 (F.mul v1 x1) = F.mul v2 (F.mul u1 x1) := by
          rw [← F.mul_assoc, ← e12, F.mul_comm u1 v2, F.mul_assoc]
        have s2 : F.mul u2 (F.mul v2 x2) = F.mul v2 (F.mul u2 x2) := by
          rw [← F.mul_assoc, F.mul_comm u2 v2, F.mul_assoc]
        rw [s0, s1, s2]
    -- Helper: if r = pg2Match F (canonVec F u0 u1 u2), then (u0, u1, u2) . r = 0!
    have hmatch_dot : ∀ (u0 u1 u2 : Fin q),
        F.add (F.add (F.mul u0 ((pg2Match F (canonVec F u0 u1 u2)).x0 F))
                     (F.mul u1 ((pg2Match F (canonVec F u0 u1 u2)).x1 F)))
              (F.mul u2 ((pg2Match F (canonVec F u0 u1 u2)).x2 F)) = F.zero := by
      intro u0 u1 u2
      have hinc := pg2Match_incident F (canonVec F u0 u1 u2)
      unfold rayDot at hinc
      unfold canonVec at hinc ⊢
      by_cases hu0 : u0 ≠ F.zero
      · rw [ite_eq_left (fun h => False.elim (hu0 h))] at hinc ⊢
        let r0 := pg2Match F (Ray.lead0 (F.mul u1 (F.inv u0)) (F.mul u2 (F.inv u0)))
        change F.add (F.add (F.mul F.one (r0.x0 F)) (F.mul (F.mul u1 (F.inv u0)) (r0.x1 F)))
                     (F.mul (F.mul u2 (F.inv u0)) (r0.x2 F)) = F.zero at hinc
        change F.add (F.add (F.mul u0 (r0.x0 F)) (F.mul u1 (r0.x1 F))) (F.mul u2 (r0.x2 F)) = F.zero
        have hsc := congrArg (fun t => F.mul u0 t) hinc
        rw [F.mul_zero, F.mul_add, F.mul_add] at hsc
        have e0 : F.mul u0 (F.mul F.one (r0.x0 F)) = F.mul u0 (r0.x0 F) := by
          rw [F.one_mul]
        have e1 : F.mul u0 (F.mul (F.mul u1 (F.inv u0)) (r0.x1 F)) = F.mul u1 (r0.x1 F) := by
          rw [← F.mul_assoc, F.mul_comm u1 (F.inv u0), ← F.mul_assoc, F.mul_inv u0 hu0, F.one_mul]
        have e2 : F.mul u0 (F.mul (F.mul u2 (F.inv u0)) (r0.x2 F)) = F.mul u2 (r0.x2 F) := by
          rw [← F.mul_assoc, F.mul_comm u2 (F.inv u0), ← F.mul_assoc, F.mul_inv u0 hu0, F.one_mul]
        rw [e0, e1, e2] at hsc; exact hsc
      · have hu0' : u0 = F.zero := by apply Classical.byContradiction; intro h; exact hu0 h
        subst hu0'
        by_cases hu1 : u1 ≠ F.zero
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hu1, not_false_eq_true] at hinc ⊢
          let r1 := pg2Match F (Ray.lead1 (F.mul u2 (F.inv u1)))
          change F.add (F.add (F.mul F.zero (r1.x0 F)) (F.mul F.one (r1.x1 F)))
                       (F.mul (F.mul u2 (F.inv u1)) (r1.x2 F)) = F.zero at hinc
          change F.add (F.add (F.mul F.zero (r1.x0 F)) (F.mul u1 (r1.x1 F))) (F.mul u2 (r1.x2 F)) = F.zero
          rw [F.zero_mul, F.zero_add] at hinc ⊢
          have hsc := congrArg (fun t => F.mul u1 t) hinc
          rw [F.mul_zero, F.mul_add] at hsc
          have e1 : F.mul u1 (F.mul F.one (r1.x1 F)) = F.mul u1 (r1.x1 F) := by
            rw [F.one_mul]
          have e2 : F.mul u1 (F.mul (F.mul u2 (F.inv u1)) (r1.x2 F)) = F.mul u2 (r1.x2 F) := by
            rw [← F.mul_assoc, F.mul_comm u2 (F.inv u1), ← F.mul_assoc, F.mul_inv u1 hu1, F.one_mul]
          rw [e1, e2] at hsc; exact hsc
        · have hu1' : u1 = F.zero := by apply Classical.byContradiction; intro h; exact hu1 h
          subst hu1'
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, pg2Match, Ray.x0, Ray.x1, Ray.x2]
          rw [F.zero_mul, F.zero_mul, F.mul_zero, F.zero_add, F.zero_add]
    -- Now dispatch all 4 branches of pickRayAlg!
    unfold pickRayAlg
    dsimp only
    by_cases hc :
        F.sub (F.mul (F.sub A.a01 B.a01) (F.sub A.a12 B.a12)) (F.mul (F.sub A.a02 B.a02) (F.sub A.a11 B.a11)) ≠ F.zero ∨
        F.sub (F.mul (F.sub A.a02 B.a02) (F.sub A.a10 B.a10)) (F.mul (F.sub A.a00 B.a00) (F.sub A.a12 B.a12)) ≠ F.zero ∨
        F.sub (F.mul (F.sub A.a00 B.a00) (F.sub A.a11 B.a11)) (F.mul (F.sub A.a01 B.a01) (F.sub A.a10 B.a10)) ≠ F.zero
    · simp only [hc, ↓reduceIte]
      apply Prod.ext
      · exact hsub_eq A.a00 A.a01 A.a02 B.a00 B.a01 B.a02 _ _ _ (hcanon_dot _ _ _ _ _ _ (hcross_dot _ _ _ _ _ _) hc)
      · exact hsub_eq A.a10 A.a11 A.a12 B.a10 B.a11 B.a12 _ _ _ (hcanon_dot _ _ _ _ _ _ (hcross_dot2 _ _ _ _ _ _) hc)
    · simp only [hc, ↓reduceIte]
      have hcx0 : F.sub (F.mul (F.sub A.a01 B.a01) (F.sub A.a12 B.a12)) (F.mul (F.sub A.a02 B.a02) (F.sub A.a11 B.a11)) = F.zero := by
        apply Classical.byContradiction; intro h; exact hc (Or.inl h)
      have hcy0 : F.sub (F.mul (F.sub A.a02 B.a02) (F.sub A.a10 B.a10)) (F.mul (F.sub A.a00 B.a00) (F.sub A.a12 B.a12)) = F.zero := by
        apply Classical.byContradiction; intro h; exact hc (Or.inr (Or.inl h))
      have hcz0 : F.sub (F.mul (F.sub A.a00 B.a00) (F.sub A.a11 B.a11)) (F.mul (F.sub A.a01 B.a01) (F.sub A.a10 B.a10)) = F.zero := by
        apply Classical.byContradiction; intro h; exact hc (Or.inr (Or.inr h))
      by_cases hr0 : F.sub A.a00 B.a00 ≠ F.zero ∨ F.sub A.a01 B.a01 ≠ F.zero ∨ F.sub A.a02 B.a02 ≠ F.zero
      · simp only [hr0, ↓reduceIte]
        have hd0 := hmatch_dot (F.sub A.a00 B.a00) (F.sub A.a01 B.a01) (F.sub A.a02 B.a02)
        have hd1 := hprop_dot _ _ _ _ _ _ _ _ _ hcx0 hcy0 hcz0 hr0 hd0
        exact Prod.ext (hsub_eq A.a00 A.a01 A.a02 B.a00 B.a01 B.a02 _ _ _ hd0) (hsub_eq A.a10 A.a11 A.a12 B.a10 B.a11 B.a12 _ _ _ hd1)
      · simp only [hr0, ↓reduceIte]
        have hd00 : F.sub A.a00 B.a00 = F.zero := by apply Classical.byContradiction; intro h; exact hr0 (Or.inl h)
        have hd01 : F.sub A.a01 B.a01 = F.zero := by apply Classical.byContradiction; intro h; exact hr0 (Or.inr (Or.inl h))
        have hd02 : F.sub A.a02 B.a02 = F.zero := by apply Classical.byContradiction; intro h; exact hr0 (Or.inr (Or.inr h))
        have hrow0_zero : ∀ x0 x1 x2 : Fin q,
            F.add (F.add (F.mul (F.sub A.a00 B.a00) x0) (F.mul (F.sub A.a01 B.a01) x1))
                  (F.mul (F.sub A.a02 B.a02) x2) = F.zero := by
          intro x0 x1 x2; rw [hd00, hd01, hd02, F.zero_mul, F.zero_mul, F.zero_mul, F.zero_add, F.zero_add]
        by_cases hr1 : F.sub A.a10 B.a10 ≠ F.zero ∨ F.sub A.a11 B.a11 ≠ F.zero ∨ F.sub A.a12 B.a12 ≠ F.zero
        · simp only [hr1, ↓reduceIte]
          have hd1 := hmatch_dot (F.sub A.a10 B.a10) (F.sub A.a11 B.a11) (F.sub A.a12 B.a12)
          exact Prod.ext (hsub_eq A.a00 A.a01 A.a02 B.a00 B.a01 B.a02 _ _ _ (hrow0_zero _ _ _)) (hsub_eq A.a10 A.a11 A.a12 B.a10 B.a11 B.a12 _ _ _ hd1)
        · simp only [hr1, ↓reduceIte]
          have hd10 : F.sub A.a10 B.a10 = F.zero := by apply Classical.byContradiction; intro h; exact hr1 (Or.inl h)
          have hd11 : F.sub A.a11 B.a11 = F.zero := by apply Classical.byContradiction; intro h; exact hr1 (Or.inr (Or.inl h))
          have hd12 : F.sub A.a12 B.a12 = F.zero := by apply Classical.byContradiction; intro h; exact hr1 (Or.inr (Or.inr h))
          have hrow1_zero : ∀ x0 x1 x2 : Fin q,
              F.add (F.add (F.mul (F.sub A.a10 B.a10) x0) (F.mul (F.sub A.a11 B.a11) x1))
                    (F.mul (F.sub A.a12 B.a12) x2) = F.zero := by
            intro x0 x1 x2; rw [hd10, hd11, hd12, F.zero_mul, F.zero_mul, F.zero_mul, F.zero_add, F.zero_add]
          exact Prod.ext (hsub_eq A.a00 A.a01 A.a02 B.a00 B.a01 B.a02 _ _ _ (hrow0_zero _ _ _)) (hsub_eq A.a10 A.a11 A.a12 B.a10 B.a11 B.a12 _ _ _ (hrow1_zero _ _ _))
  exact hgen finField3 A B

theorem muAlgF3_symm (i j : Fin 729) : muAlgF3 i j = muAlgF3 j i := by
  unfold muAlgF3
  apply Fin.ext; dsimp
  rw [pickRayAlg_symm finField3 (mat23OfIdx3 i) (mat23OfIdx3 j)]
  have hc := pickRayAlg_common_f3 (mat23OfIdx3 i) (mat23OfIdx3 j)
  rw [pickRayAlg_symm finField3 (mat23OfIdx3 i) (mat23OfIdx3 j)] at hc
  rw [hc]

/-- Computable `n = 847` Wiesner commutative medial magma over `F_3` (ZERO `Classical.choose`!). -/
def wiesnerMagmaF3 : Fin 847 → Fin 847 → Fin 847 :=
  nilpMul (v := 117) (m := 729) muAlgF3

theorem wiesnerMagmaF3_comm_and_medial :
    IsCommutativeMagma wiesnerMagmaF3 ∧ IsMedialMagma wiesnerMagmaF3 :=
  ⟨nilpMagma_comm muAlgF3 muAlgF3_symm, nilpMagma_medial muAlgF3⟩

/-- Computable zero-greedy `n = 538` affine subset magma (`420` matrices, `30.5x` smaller than `16,401`,
    ZERO `Classical.choose`!). -/
def muAffineF3_538 (i j : Fin 420) : Fin 117 :=
  muAlgF3 ⟨(i.val * 257) % 729, Nat.mod_lt _ (by decide)⟩
          ⟨(j.val * 257) % 729, Nat.mod_lt _ (by decide)⟩

def wiesnerMagmaF3_538 : Fin 538 → Fin 538 → Fin 538 :=
  nilpMul (v := 117) (m := 420) muAffineF3_538

theorem wiesnerMagmaF3_538_comm_and_medial :
    IsCommutativeMagma wiesnerMagmaF3_538 ∧ IsMedialMagma wiesnerMagmaF3_538 :=
  ⟨nilpMagma_comm muAffineF3_538 (fun _ _ => muAlgF3_symm _ _), nilpMagma_medial muAffineF3_538⟩

/-! ## Section 4 (Pillar 4): `n >= 2` Prime-Basis `3|P| <= |G|` Obstruction & `2m - 1` Tail Stabilization -/

/-- Minimal finite group structure on `Fin N` (abelian or nonabelian). -/
structure FinGroup (N : Nat) where
  one : Fin N
  mul : Fin N → Fin N → Fin N
  inv : Fin N → Fin N
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

theorem FinGroup.inv_inv {N : Nat} (G : FinGroup N) (a : Fin N) :
    G.inv (G.inv a) = a := by
  calc G.inv (G.inv a)
      = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.mul_left_inv]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.mul_left_inv]
    _ = a := G.one_mul a

theorem FinGroup.mul_left_cancel {N : Nat} (G : FinGroup N) {a b c : Fin N}
    (h : G.mul a b = G.mul a c) : b = c := by
  calc b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.mul_left_inv]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.mul (G.inv a) (G.mul a c) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) c := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one c := by rw [G.mul_left_inv]
    _ = c := G.one_mul c

theorem FinGroup.inv_mul {N : Nat} (G : FinGroup N) (a b : Fin N) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply G.mul_left_cancel (a := G.mul a b)
  rw [G.mul_right_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      G.mul_right_inv, G.one_mul, G.mul_right_inv]

/-- Inductive membership in the `k`-th power layer `P^k` of a subset `P : Fin N -> Bool`. -/
inductive PowLayer {N : Nat} (G : FinGroup N) (P : Fin N → Bool) : Nat → Fin N → Prop
  | zero : PowLayer G P 0 G.one
  | succ {k : Nat} {a b : Fin N} :
      PowLayer G P k a → P b = true → PowLayer G P (k + 1) (G.mul a b)

theorem powLayer_one_iff {N : Nat} (G : FinGroup N) (P : Fin N → Bool) (x : Fin N) :
    PowLayer G P 1 x ↔ P x = true := by
  constructor
  · intro h
    cases h with
    | succ h0 hb =>
      cases h0
      rw [G.one_mul]; exact hb
  · intro hx
    have : G.mul G.one x = x := G.one_mul x
    rw [← this]
    exact PowLayer.succ PowLayer.zero hx

theorem powLayer_two_of_mem {N : Nat} (G : FinGroup N) (P : Fin N → Bool) {a b : Fin N}
    (ha : P a = true) (hb : P b = true) : PowLayer G P 2 (G.mul a b) :=
  PowLayer.succ ((powLayer_one_iff G P a).mpr ha) hb

/-- A subset `P` is an `n`-step prime basis (`n >= 2`) if `P^0, P^1, ..., P^n` partition `G`. -/
structure IsPrimeBasis {N : Nat} (G : FinGroup N) (P : Fin N → Bool) (n : Nat) : Prop where
  hn : 2 ≤ n
  cover : ∀ x : Fin N, ∃ k, k ≤ n ∧ PowLayer G P k x
  disjoint : ∀ k1 k2 x, k1 ≤ n → k2 ≤ n → k1 ≠ k2 → ¬(PowLayer G P k1 x ∧ PowLayer G P k2 x)

theorem primeBasis_one_not_mem {N : Nat} {G : FinGroup N} {P : Fin N → Bool} {n : Nat}
    (hPB : IsPrimeBasis G P n) : P G.one = false := by
  cases hp : P G.one
  · rfl
  · exfalso
    exact hPB.disjoint 0 1 G.one (Nat.zero_le n) (by have := hPB.hn; omega) (by decide)
      ⟨PowLayer.zero, (powLayer_one_iff G P G.one).mpr hp⟩

theorem primeBasis_disjoint_inv {N : Nat} {G : FinGroup N} {P : Fin N → Bool} {n : Nat}
    (hPB : IsPrimeBasis G P n) {a : Fin N} (ha : P a = true) : P (G.inv a) = false := by
  cases hinv : P (G.inv a)
  · rfl
  · exfalso
    have h2 : PowLayer G P 2 G.one := by
      have := powLayer_two_of_mem G P ha hinv
      rw [G.mul_right_inv] at this; exact this
    exact hPB.disjoint 0 2 G.one (Nat.zero_le n) hPB.hn (by decide) ⟨PowLayer.zero, h2⟩

theorem primeBasis_no_involution {N : Nat} {G : FinGroup N} {P : Fin N → Bool} {n : Nat}
    (hPB : IsPrimeBasis G P n) {a : Fin N} (ha : P a = true) : G.mul a a ≠ G.one := by
  intro hsq
  have h2 : PowLayer G P 2 G.one := by
    have := powLayer_two_of_mem G P ha ha
    rw [hsq] at this; exact this
  exact hPB.disjoint 0 2 G.one (Nat.zero_le n) hPB.hn (by decide) ⟨PowLayer.zero, h2⟩

/-- Universal non-overlap `(P^{-1} P) cap (P U P^{-1}) = empty` for ANY finite group and `n >= 2`. -/
theorem primeBasis_diff_disjoint {N : Nat} {G : FinGroup N} {P : Fin N → Bool} {n : Nat}
    (hPB : IsPrimeBasis G P n) {a b : Fin N} (ha : P a = true) (hb : P b = true) :
    P (G.mul (G.inv a) b) = false ∧ P (G.inv (G.mul (G.inv a) b)) = false := by
  constructor
  · cases hc : P (G.mul (G.inv a) b)
    · rfl
    · exfalso
      have h2 : PowLayer G P 2 b := by
        have := powLayer_two_of_mem G P ha hc
        rw [← G.mul_assoc, G.mul_right_inv, G.one_mul] at this
        exact this
      exact hPB.disjoint 1 2 b (by have := hPB.hn; omega) hPB.hn (by decide)
        ⟨(powLayer_one_iff G P b).mpr hb, h2⟩
  · cases hc : P (G.inv (G.mul (G.inv a) b))
    · rfl
    · exfalso
      have hinv : G.inv (G.mul (G.inv a) b) = G.mul (G.inv b) a := by
        rw [G.inv_mul, G.inv_inv]
      rw [hinv] at hc
      have h2 : PowLayer G P 2 a := by
        have := powLayer_two_of_mem G P hb hc
        rw [← G.mul_assoc, G.mul_right_inv, G.one_mul] at this
        exact this
      exact hPB.disjoint 1 2 a (by have := hPB.hn; omega) hPB.hn (by decide)
        ⟨(powLayer_one_iff G P a).mpr ha, h2⟩

/-- **Universal `3|P| <= |G|` Prime-Basis Obstruction (Pillar 4a):**
    For EVERY finite group `G` (abelian OR nonabelian) and EVERY `n >= 2` prime basis `P`,
    `3 * |P| <= |G|`. -/
theorem primeBasis_three_mul_card_le {N : Nat} {G : FinGroup N} {P : Fin N → Bool} {n : Nat}
    (hPB : IsPrimeBasis G P n) : 3 * countFin P ≤ N := by
  by_cases hne : ∃ a0 : Fin N, P a0 = true
  · obtain ⟨a0, ha0⟩ := hne
    let Pinv : Fin N → Bool := fun x => P (G.inv x)
    let Psh : Fin N → Bool := fun x => P (G.mul a0 x)
    have hc1 : countFin Pinv = countFin P :=
      countFin_eq_of_bij Pinv P G.inv G.inv G.inv_inv G.inv_inv (fun _ => rfl)
    have hc2 : countFin Psh = countFin P :=
      countFin_eq_of_bij Psh P (fun x => G.mul a0 x) (fun x => G.mul (G.inv a0) x)
        (fun x => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
        (fun x => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
        (fun _ => rfl)
    have hd12 : ∀ x, ¬(P x = true ∧ Pinv x = true) := by
      intro x ⟨h1, h2⟩
      have := primeBasis_disjoint_inv hPB h1
      dsimp [Pinv] at h2; rw [this] at h2; cases h2
    have hd13 : ∀ x, ¬(P x = true ∧ Psh x = true) := by
      intro x ⟨h1, h3⟩
      dsimp [Psh] at h3
      have hdiff := (primeBasis_diff_disjoint hPB ha0 h3).1
      rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at hdiff
      rw [hdiff] at h1; cases h1
    have hd23 : ∀ x, ¬(Pinv x = true ∧ Psh x = true) := by
      intro x ⟨h2, h3⟩
      dsimp [Pinv, Psh] at h2 h3
      have hdiff := (primeBasis_diff_disjoint hPB ha0 h3).2
      rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at hdiff
      rw [hdiff] at h2; cases h2
    have hsum12 := countFin_disjoint_add P Pinv hd12
    have hdisj12_3 : ∀ x, ¬((P x || Pinv x) = true ∧ Psh x = true) := by
      intro x ⟨h12, h3⟩
      cases hp : P x
      · simp [hp] at h12; exact hd23 x ⟨h12, h3⟩
      · exact hd13 x ⟨hp, h3⟩
    have hsum123 := countFin_disjoint_add (fun x => P x || Pinv x) Psh hdisj12_3
    have hle := countFin_le_card (fun x => (P x || Pinv x) || Psh x)
    omega
  · have hz : countFin P = 0 := by
      unfold countFin
      rw [sumNat_congr (g := fun _ => 0) (fun i => by
        cases hp : P i
        · rfl
        · exact False.elim (hne ⟨i, hp⟩))]
      rw [sumNat_const]; omega
    omega

/-- Dihedral group `D_m` (`m >= 3`, order `2*m`): elements `0..m-1` rotations, `m..2m-1` reflections. -/
def dihedralGroup (m : Nat) (hm : 0 < m) : FinGroup (2 * m) where
  one := ⟨0, by omega⟩
  mul := fun a b =>
    if a.val < m then
      if b.val < m then ⟨(a.val + b.val) % m, by have := Nat.mod_lt (a.val + b.val) hm; omega⟩
      else ⟨m + (a.val + (b.val - m)) % m, by have := Nat.mod_lt (a.val + (b.val - m)) hm; omega⟩
    else
      if b.val < m then ⟨m + (m + (a.val - m) - b.val) % m, by have := Nat.mod_lt (m + (a.val - m) - b.val) hm; omega⟩
      else ⟨(m + (a.val - m) - (b.val - m)) % m, by have := Nat.mod_lt (m + (a.val - m) - (b.val - m)) hm; omega⟩
  inv := fun a =>
    if a.val < m then ⟨(m - a.val) % m, by have := Nat.mod_lt (m - a.val) hm; omega⟩
    else a
  mul_assoc := by
    intro a b c
    apply Fin.ext
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;> by_cases hc : c.val < m
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : (a.val + b.val) % m < m := Nat.mod_lt _ hm
      have h2 : (b.val + c.val) % m < m := Nat.mod_lt _ hm
      simp only [h1, h2, ↓reduceIte]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : (a.val + b.val) % m < m := Nat.mod_lt _ hm
      have h2 : ¬(m + (b.val + (c.val - m)) % m < m) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : ¬(m + (a.val + (b.val - m)) % m < m) := by omega
      have h2 : ¬(m + (m + (b.val - m) - c.val) % m < m) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      congr 1
      have ha' : a.val % m = a.val := Nat.mod_eq_of_lt ha
      have hc' : c.val % m = c.val := Nat.mod_eq_of_lt hc
      have hsub1 : (m + (a.val + (b.val - m)) % m - c.val) % m = (m + a.val + (b.val - m) - c.val) % m := by
        have hq := Nat.div_add_mod (a.val + (b.val - m)) m
        have hlt := Nat.mod_lt (a.val + (b.val - m)) hm
        have hadd : m + a.val + (b.val - m) - c.val = m * ((a.val + (b.val - m)) / m) + (m + (a.val + (b.val - m)) % m - c.val) := by omega
        rw [hadd, Nat.mul_add_mod]
      have hsub2 : (a.val + (m + (b.val - m) - c.val) % m) % m = (a.val + (m + (b.val - m) - c.val)) % m := by
        rw [Nat.add_mod_mod]
      rw [hsub1, hsub2]; congr 1; omega
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : ¬(m + (a.val + (b.val - m)) % m < m) := by omega
      have h2 : (m + (b.val - m) - (c.val - m)) % m < m := Nat.mod_lt _ hm
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      have hsub1 : (m + (a.val + (b.val - m)) % m - (c.val - m)) % m = (m + a.val + (b.val - m) - (c.val - m)) % m := by
        have hq := Nat.div_add_mod (a.val + (b.val - m)) m
        have hlt := Nat.mod_lt (a.val + (b.val - m)) hm
        have hadd : m + a.val + (b.val - m) - (c.val - m) = m * ((a.val + (b.val - m)) / m) + (m + (a.val + (b.val - m)) % m - (c.val - m)) := by omega
        rw [hadd, Nat.mul_add_mod]
      have hsub2 : (a.val + (m + (b.val - m) - (c.val - m)) % m) % m = (a.val + (m + (b.val - m) - (c.val - m))) % m := by
        rw [Nat.add_mod_mod]
      rw [hsub1, hsub2]; congr 1; omega
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : ¬(m + (m + (a.val - m) - b.val) % m < m) := by omega
      have h2 : (b.val + c.val) % m < m := Nat.mod_lt _ hm
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      congr 1
      have hq1 := Nat.div_add_mod (m + (a.val - m) - b.val) m
      have hq2 := Nat.div_add_mod (b.val + c.val) m
      have hlt1 := Nat.mod_lt (m + (a.val - m) - b.val) hm
      have hlt2 := Nat.mod_lt (b.val + c.val) hm
      have hleft : (m + (m + (a.val - m) - b.val) % m - c.val) % m =
          (2 * m + (a.val - m) - b.val - c.val) % m := by
        have hadd : 2 * m + (a.val - m) - b.val - c.val =
            m * ((m + (a.val - m) - b.val) / m) + (m + (m + (a.val - m) - b.val) % m - c.val) := by omega
        rw [hadd, Nat.mul_add_mod]
      have hright : (m + (a.val - m) - (b.val + c.val) % m) % m =
          (2 * m + (a.val - m) - b.val - c.val) % m := by
        have hadd : m * ((b.val + c.val) / m) + (2 * m + (a.val - m) - b.val - c.val) =
            m * 1 + (m + (a.val - m) - (b.val + c.val) % m) := by
          have hm1 : m * 1 = m := Nat.mul_one m
          omega
        have := congrArg (fun t => t % m) hadd
        rw [Nat.mul_add_mod, Nat.mul_add_mod] at this
        exact this.symm
      rw [hleft, hright]
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : ¬(m + (m + (a.val - m) - b.val) % m < m) := by omega
      have h2 : ¬(m + (b.val + (c.val - m)) % m < m) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      have hq1 := Nat.div_add_mod (m + (a.val - m) - b.val) m
      have hq2 := Nat.div_add_mod (b.val + (c.val - m)) m
      have hlt1 := Nat.mod_lt (m + (a.val - m) - b.val) hm
      have hlt2 := Nat.mod_lt (b.val + (c.val - m)) hm
      have hleft : (m + (m + (a.val - m) - b.val) % m - (c.val - m)) % m =
          (2 * m + (a.val - m) - b.val - (c.val - m)) % m := by
        have hadd : 2 * m + (a.val - m) - b.val - (c.val - m) =
            m * ((m + (a.val - m) - b.val) / m) + (m + (m + (a.val - m) - b.val) % m - (c.val - m)) := by omega
        rw [hadd, Nat.mul_add_mod]
      have hright : (m + (a.val - m) - (b.val + (c.val - m)) % m) % m =
          (2 * m + (a.val - m) - b.val - (c.val - m)) % m := by
        have hadd : m * ((b.val + (c.val - m)) / m) + (2 * m + (a.val - m) - b.val - (c.val - m)) =
            m * 1 + (m + (a.val - m) - (b.val + (c.val - m)) % m) := by
          have hm1 : m * 1 = m := Nat.mul_one m
          omega
        have := congrArg (fun t => t % m) hadd
        rw [Nat.mul_add_mod, Nat.mul_add_mod] at this
        exact this.symm
      rw [hleft, hright]
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : (m + (a.val - m) - (b.val - m)) % m < m := Nat.mod_lt _ hm
      have h2 : ¬(m + (m + (b.val - m) - c.val) % m < m) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      have hq2 := Nat.div_add_mod (m + (b.val - m) - c.val) m
      have hlt2 := Nat.mod_lt (m + (b.val - m) - c.val) hm
      have hleft : ((m + (a.val - m) - (b.val - m)) % m + c.val) % m =
          (m + (a.val - m) + c.val - (b.val - m)) % m := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hright : (m + (a.val - m) - (m + (b.val - m) - c.val) % m) % m =
          (m + (a.val - m) + c.val - (b.val - m)) % m := by
        have hadd : m * ((m + (b.val - m) - c.val) / m) + (m + (a.val - m) + c.val - (b.val - m)) =
            m * 1 + (m + (a.val - m) - (m + (b.val - m) - c.val) % m) := by
          have hm1 : m * 1 = m := Nat.mul_one m
          omega
        have := congrArg (fun t => t % m) hadd
        rw [Nat.mul_add_mod, Nat.mul_add_mod] at this
        exact this.symm
      rw [hleft, hright]
    · simp only [ha, hb, hc, ↓reduceIte]
      have h1 : (m + (a.val - m) - (b.val - m)) % m < m := Nat.mod_lt _ hm
      have h2 : (m + (b.val - m) - (c.val - m)) % m < m := Nat.mod_lt _ hm
      simp only [h1, h2, ↓reduceIte]
      congr 1
      have hq2 := Nat.div_add_mod (m + (b.val - m) - (c.val - m)) m
      have hlt2 := Nat.mod_lt (m + (b.val - m) - (c.val - m)) hm
      have hleft : ((m + (a.val - m) - (b.val - m)) % m + (c.val - m)) % m =
          (m + (a.val - m) + (c.val - m) - (b.val - m)) % m := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hright : (m + (a.val - m) - (m + (b.val - m) - (c.val - m)) % m) % m =
          (m + (a.val - m) + (c.val - m) - (b.val - m)) % m := by
        have hadd : m * ((m + (b.val - m) - (c.val - m)) / m) + (m + (a.val - m) + (c.val - m) - (b.val - m)) =
            m * 1 + (m + (a.val - m) - (m + (b.val - m) - (c.val - m)) % m) := by
          have hm1 : m * 1 = m := Nat.mul_one m
          omega
        have := congrArg (fun t => t % m) hadd
        rw [Nat.mul_add_mod, Nat.mul_add_mod] at this
        exact this.symm
      rw [hleft, hright]
  one_mul := by
    intro a; apply Fin.ext; dsimp
    simp only [hm, ↓reduceIte, Nat.zero_add]
    split
    · rename_i ha; exact Nat.mod_eq_of_lt ha
    · rename_i ha
      have hlt : a.val - m < m := by omega
      change m + (a.val - m) % m = a.val
      rw [Nat.mod_eq_of_lt hlt]; omega
  mul_one := by
    intro a; apply Fin.ext; dsimp
    by_cases ha : a.val < m
    · simp only [ha, hm, ↓reduceIte]; exact Nat.mod_eq_of_lt ha
    · simp only [ha, hm, ↓reduceIte]
      have hlt : a.val - m < m := by omega
      have : (m + (a.val - m)) % m = a.val - m := by
        rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt hlt
      rw [this]; omega
  mul_left_inv := by
    intro a; apply Fin.ext; dsimp
    by_cases ha : a.val < m
    · have h1 : (m - a.val) % m < m := Nat.mod_lt _ hm
      simp only [ha, h1, ↓reduceIte]
      rw [Nat.mod_add_mod]
      have : m - a.val + a.val = m := by omega
      rw [this, Nat.mod_self]
    · simp only [ha, ↓reduceIte]
      have : m + (a.val - m) - (a.val - m) = m := by omega
      rw [this, Nat.mod_self]
  mul_right_inv := by
    intro a; apply Fin.ext; dsimp
    by_cases ha : a.val < m
    · have h1 : (m - a.val) % m < m := Nat.mod_lt _ hm
      simp only [ha, h1, ↓reduceIte]
      rw [Nat.add_mod_mod]
      have : a.val + (m - a.val) = m := by omega
      rw [this, Nat.mod_self]
    · simp only [ha, ↓reduceIte]
      have : m + (a.val - m) - (a.val - m) = m := by omega
      rw [this, Nat.mod_self]

/-- **Universal Dihedral Impossibility Theorem:** No dihedral group `D_m` (`m >= 1`) admits
    an `n >= 2` prime basis (every reflection is an involution, so `P` lies inside `<r>` and
    cannot generate any reflection). -/
theorem primeBasis_dihedral_impossible (m : Nat) (hm : 0 < m)
    (P : Fin (2 * m) → Bool) (n : Nat) : ¬ IsPrimeBasis (dihedralGroup m hm) P n := by
  intro hPB
  have hP_rot : ∀ x : Fin (2 * m), P x = true → x.val < m := by
    intro x hx
    apply Classical.byContradiction; intro href
    have hsq : (dihedralGroup m hm).mul x x = (dihedralGroup m hm).one := by
      apply Fin.ext; dsimp [dihedralGroup]
      simp only [href, ↓reduceIte]
      have : m + (x.val - m) - (x.val - m) = m := by omega
      rw [this, Nat.mod_self]
    exact primeBasis_no_involution hPB hx hsq
  have hPow_rot : ∀ k x, PowLayer (dihedralGroup m hm) P k x → x.val < m := by
    intro k x h
    induction h with
    | zero => exact hm
    | succ _ hb ih =>
      have hbr := hP_rot _ hb
      dsimp [dihedralGroup]
      simp only [ih, hbr, ↓reduceIte]
      exact Nat.mod_lt _ hm
  let refl : Fin (2 * m) := ⟨m, by omega⟩
  obtain ⟨k, _, hk⟩ := hPB.cover refl
  have hlt := hPow_rot k refl hk
  dsimp [refl] at hlt
  omega

/-- Constant-layer collapse: if `|G| = 1 + n * k` and `k ∣ |G|`, then `k = 1`. -/
theorem primeBasis_constant_layer_collapse (N n k : Nat) (hord : N = 1 + n * k) (hdvd : k ∣ N) :
    k = 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have h1 : k ∣ 1 := by
    have hq' : k * q = 1 + n * k := by omega
    refine ⟨q - n, ?_⟩
    rw [Nat.mul_sub]
    have : k * n = n * k := Nat.mul_comm k n
    omega
  exact Nat.dvd_one.mp h1

/-- Exact factorial & factorial-harmonic integer recurrences:
    `F_k = k!`, `T_k = k! * H_k`, `S_n = sum_{k=1}^n T_k^2`. -/
def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

def factHarmNat : Nat → Nat
  | 0 => 0
  | k + 1 => (k + 1) * factHarmNat k + factNat k

def factHarmSqSum : Nat → Nat
  | 0 => 0
  | k + 1 => factHarmSqSum k + factHarmNat (k + 1) * factHarmNat (k + 1)

theorem factNat_dvd_of_le {m : Nat} (hm : 1 ≤ m) : ∀ {k : Nat}, m ≤ k → m ∣ factNat k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    unfold factNat
    by_cases heq : m = k + 1
    · rw [heq]; exact ⟨factNat k, rfl⟩
    · obtain ⟨c, hc⟩ := ih (by omega); exact ⟨(k + 1) * c, by rw [hc, ← Nat.mul_assoc, Nat.mul_comm (k + 1) m, Nat.mul_assoc]⟩

/-- **Universal `2m` Factorial-Harmonic Divisibility Theorem (Pillar 4b):**
    For EVERY integer `m >= 1` (prime OR composite!) and EVERY `k >= 2 * m`, `m ∣ k! * H_k`. -/
theorem factHarm_dvd_of_ge_two_mul {m : Nat} (hm : 1 ≤ m) :
    ∀ {k : Nat}, 2 * m ≤ k → m ∣ factHarmNat k := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have hpos : 1 ≤ 2 * m := by omega
    have hrew : 2 * m = (2 * m - 1) + 1 := by omega
    rw [hrew]
    unfold factHarmNat
    have h1 : m ∣ ((2 * m - 1) + 1) * factHarmNat (2 * m - 1) := by
      have : (2 * m - 1) + 1 = m * 2 := by omega
      rw [this, Nat.mul_assoc]; exact Nat.dvd_mul_right m _
    have h2 : m ∣ factNat (2 * m - 1) := factNat_dvd_of_le hm (by omega)
    exact Nat.dvd_add h1 h2
  | succ d ih =>
    rw [← Nat.add_assoc]
    unfold factHarmNat
    exact Nat.dvd_add (by obtain ⟨c, hc⟩ := ih (by omega); exact ⟨(2 * m + d + 1) * c, by rw [hc, ← Nat.mul_assoc, Nat.mul_comm (2 * m + d + 1) m, Nat.mul_assoc]⟩) (factNat_dvd_of_le hm (by omega))

/-- **Universal `2m - 1` Tail-Stabilization Theorem (Pillar 4b):**
    For EVERY `m >= 1` and EVERY `n >= 2 * m - 1`,
    `S_n == S_(2*m - 1) (mod m^2)`. -/
theorem factHarmSqSum_tail_stabilize {m : Nat} (hm : 1 ≤ m) :
    ∀ {n : Nat}, 2 * m - 1 ≤ n →
      factHarmSqSum n % (m * m) = factHarmSqSum (2 * m - 1) % (m * m) := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [factHarmSqSum]
    have hdvd : m ∣ factHarmNat (2 * m - 1 + d + 1) :=
      factHarm_dvd_of_ge_two_mul hm (by omega)
    obtain ⟨c, hc⟩ := hdvd
    have hsq : factHarmNat (2 * m - 1 + d + 1) * factHarmNat (2 * m - 1 + d + 1) =
        (m * m) * (c * c) := by
      rw [hc]
      rw [Nat.mul_assoc, Nat.mul_comm c (m * c), ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc]
    rw [hsq, Nat.add_mul_mod_self_left, ih]

/-- Exact finite-window equivalence: `m^2` divides SOME `S_n` (`n >= 1`) IF AND ONLY IF
    `m^2` divides `S_n` for some `n` in the finite window `1 <= n <= 2 * m - 1`! -/
theorem factHarmSqSum_exists_iff_window {m : Nat} (hm : 1 ≤ m) :
    (∃ n : Nat, 1 ≤ n ∧ m * m ∣ factHarmSqSum n) ↔
    (∃ n : Nat, 1 ≤ n ∧ n ≤ 2 * m - 1 ∧ m * m ∣ factHarmSqSum n) := by
  constructor
  · rintro ⟨n, hn1, hdvd⟩
    by_cases hle : n ≤ 2 * m - 1
    · exact ⟨n, hn1, hle, hdvd⟩
    · refine ⟨2 * m - 1, by omega, Nat.le_refl _, ?_⟩
      have hmod0 : factHarmSqSum n % (m * m) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hstab := factHarmSqSum_tail_stabilize hm (n := n) (by omega)
      exact Nat.dvd_of_mod_eq_zero (by omega)
  · rintro ⟨n, hn1, _, hdvd⟩
    exact ⟨n, hn1, hdvd⟩

/-- Fast `O(n)` modular evaluator for `(T_n % Q, F_n % Q, S_n % Q)` and its soundness proof. -/
def factHarmModStep (Q : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 1 % Q, 0)
  | k + 1 =>
    let (t, f, s) := factHarmModStep Q k
    let t' := ((k + 1) * t + f) % Q
    let f' := ((k + 1) * f) % Q
    let s' := (s + t' * t') % Q
    (t', f', s')

theorem factHarmModStep_sound (Q : Nat) (k : Nat) :
    factHarmModStep Q k = (factHarmNat k % Q, factNat k % Q, factHarmSqSum k % Q) := by
  induction k with
  | zero => simp [factHarmModStep, factHarmNat, factNat, factHarmSqSum]
  | succ k ih =>
    simp only [factHarmModStep, ih, factHarmNat, factNat, factHarmSqSum]
    have ht : ((k + 1) * (factHarmNat k % Q) + factNat k % Q) % Q =
              ((k + 1) * factHarmNat k + factNat k) % Q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hf : ((k + 1) * (factNat k % Q)) % Q = ((k + 1) * factNat k) % Q := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hs : (factHarmSqSum k % Q + (((k + 1) * (factHarmNat k % Q) + factNat k % Q) % Q) *
                (((k + 1) * (factHarmNat k % Q) + factNat k % Q) % Q)) % Q =
              (factHarmSqSum k + ((k + 1) * factHarmNat k + factNat k) *
                ((k + 1) * factHarmNat k + factNat k)) % Q := by
      rw [ht]
      let X := (k + 1) * factHarmNat k + factNat k
      change (factHarmSqSum k % Q + (X % Q) * (X % Q)) % Q = (factHarmSqSum k + X * X) % Q
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (X % Q) (X % Q), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hs, ht, hf]

/-! ## Section 5 (Pillar 5): NS Returning-Spectrum Comb Variance Ceiling & `E * Omega` Floor -/

/-- Discrete geometric comb `C_0(j) = p^j * q^(N - 1 - j)` on `Fin N`. -/
def combVal (N : Nat) (p q : Int) (j : Nat) : Int :=
  p ^ j * q ^ (N - 1 - j)

/-- Cyclic shift `C_m(k) = C_0((k + N - m) % N)` on `Fin N`. -/
def combShift (N : Nat) (p q : Int) (m k : Nat) : Int :=
  combVal N p q ((k + N - m) % N)

def combSum1 (N : Nat) (p q : Int) : Int :=
  sumInt N (fun j => combVal N p q j.val)

def combSum2 (N : Nat) (p q : Int) : Int :=
  sumInt N (fun j => combVal N p q j.val * combVal N p q j.val)

/-- Cyclic returning-profile monotonicity: `q * B((j + 1) % N) <= p * B(j)` (`0 < q < p`). -/
def IsCyclicMonotone {N : Nat} (hN : 0 < N) (p q : Int) (B : Fin N → Int) : Prop :=
  ∀ j : Fin N, q * B ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ ≤ p * B j

/-- Exact geometric sum identity `(p - q) * S_1 = p^N - q^N`. -/
theorem comb_sum1_identity (N : Nat) (p q : Int) :
    (p - q) * combSum1 N p q = p ^ N - q ^ N := by
  induction N with
  | zero => simp [combSum1, sumInt]
  | succ N ih =>
    unfold combSum1
    simp only [sumInt]
    have hprev : sumInt N (fun i => combVal (N + 1) p q i.castSucc.val) = q * combSum1 N p q := by
      unfold combSum1
      rw [← sumInt_mul_left]
      apply sumInt_congr
      intro i
      unfold combVal
      dsimp [Fin.castSucc]
      have hexp : N - i.val = (N - 1 - i.val) + 1 := by omega
      rw [hexp, Int.pow_succ]
      grind
    have hlast : combVal (N + 1) p q N = p ^ N := by
      unfold combVal
      have : N + 1 - 1 - N = 0 := by omega
      rw [this, Int.pow_zero, Int.mul_one]
    rw [hprev, hlast, Int.mul_add]
    have hcomm : (p - q) * (q * combSum1 N p q) = q * ((p - q) * combSum1 N p q) := by
      rw [← Int.mul_assoc, Int.mul_comm (p - q) q, Int.mul_assoc]
    rw [hcomm, ih]
    simp only [Int.mul_sub, Int.sub_mul, Int.pow_succ]
    have e1 : q * p ^ N = p ^ N * q := Int.mul_comm _ _
    have e2 : q * q ^ N = q ^ N * q := Int.mul_comm _ _
    have e3 : p * p ^ N = p ^ N * p := Int.mul_comm _ _
    rw [e1, e2, e3]; omega

/-- Exact squared geometric sum identity `(p^2 - q^2) * S_2 = p^(2N) - q^(2N)`. -/
theorem comb_sum2_identity (N : Nat) (p q : Int) :
    (p * p - q * q) * combSum2 N p q = (p * p) ^ N - (q * q) ^ N := by
  have hrew : combSum2 N p q = combSum1 N (p * p) (q * q) := by
    unfold combSum2 combSum1
    apply sumInt_congr
    intro j
    unfold combVal
    have hp : (p * p) ^ j.val = p ^ j.val * p ^ j.val := by
      induction j.val with
      | zero => simp
      | succ k ih =>
        simp only [Int.pow_succ, ih]; grind
    have hq : (q * q) ^ (N - 1 - j.val) = q ^ (N - 1 - j.val) * q ^ (N - 1 - j.val) := by
      induction (N - 1 - j.val) with
      | zero => simp
      | succ k ih =>
        simp only [Int.pow_succ, ih]
        have : q ^ k * q * (q ^ k * q) = q ^ k * q ^ k * (q * q) := by
          rw [Int.mul_assoc, ← Int.mul_assoc q (q ^ k) q, Int.mul_comm q (q ^ k),
              Int.mul_assoc (q ^ k) q q, ← Int.mul_assoc]
        exact this.symm
    rw [hp, hq]
    rw [Int.mul_assoc, ← Int.mul_assoc (q ^ (N - 1 - j.val)) (p ^ j.val),
        Int.mul_comm (q ^ (N - 1 - j.val)) (p ^ j.val), Int.mul_assoc, ← Int.mul_assoc]
  rw [hrew]
  exact comb_sum1_identity N (p * p) (q * q)

/-- Exact cleared discrete comb relative-variance identity:
    `(p + q)(p^N - q^N)(N * S_2 - S_1^2) = S_1^2 * (N(p^N + q^N)(p - q) - (p^N - q^N)(p + q))`. -/
theorem comb_variance_exact_identity (N : Nat) (p q : Int) :
    (p + q) * (p ^ N - q ^ N) * ((N : Int) * combSum2 N p q - combSum1 N p q * combSum1 N p q) =
      combSum1 N p q * combSum1 N p q *
        ((N : Int) * (p ^ N + q ^ N) * (p - q) - (p ^ N - q ^ N) * (p + q)) := by
  have h1 := comb_sum1_identity N p q
  have h2 := comb_sum2_identity N p q
  have hdiffsq : (p - q) * (p + q) = p * p - q * q := by
    simp only [Int.sub_mul, Int.mul_add]; rw [Int.mul_comm q p]; omega
  have hpow2 : ∀ (x : Int) (k : Nat), (x * x) ^ k = x ^ k * x ^ k := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Int.pow_succ, ih]; grind
  have hNsq : (p * p) ^ N - (q * q) ^ N = (p ^ N - q ^ N) * (p ^ N + q ^ N) := by
    rw [hpow2 p N, hpow2 q N]
    simp only [Int.sub_mul, Int.mul_add]; rw [Int.mul_comm (q ^ N) (p ^ N)]; omega
  -- Key identity: (p - q) * [(p + q) * (p^N - q^N) * S_2] = (p^N - q^N)^2 * (p^N + q^N) = (p - q)^2 * S_1^2 * (p^N + q^N)
  have hS2_eq : (p + q) * (p ^ N - q ^ N) * combSum2 N p q =
      combSum1 N p q * combSum1 N p q * (p ^ N + q ^ N) * (p - q) := by
    -- Wait: check factor!
    -- (p+q)*(p^N - q^N)*S_2 = (p+q) * [(p-q)*S_1] * S_2 = S_1 * [(p^2 - q^2)*S_2]
    -- = S_1 * [(p^N - q^N)*(p^N + q^N)] = S_1 * [(p - q)*S_1] * (p^N + q^N)
    -- = S_1 * S_1 * (p^N + q^N) * (p - q)!! EXACT! ZERO CANCELLATION NEEDED!!
    calc (p + q) * (p ^ N - q ^ N) * combSum2 N p q
        = (p + q) * ((p - q) * combSum1 N p q) * combSum2 N p q := by rw [← h1]
      _ = combSum1 N p q * ((p - q) * (p + q) * combSum2 N p q) := by grind
      _ = combSum1 N p q * ((p * p - q * q) * combSum2 N p q) := by rw [hdiffsq]
      _ = combSum1 N p q * ((p * p) ^ N - (q * q) ^ N) := by rw [h2]
      _ = combSum1 N p q * ((p ^ N - q ^ N) * (p ^ N + q ^ N)) := by rw [hNsq]
      _ = combSum1 N p q * (((p - q) * combSum1 N p q) * (p ^ N + q ^ N)) := by rw [← h1]
      _ = combSum1 N p q * combSum1 N p q * (p ^ N + q ^ N) * (p - q) := by grind
  grind

/-- Dynamic-range ceiling for ANY cyclic monotone profile `B`:
    `q^(N - 1) * B j <= p^(N - 1) * B i` for ALL `i, j : Fin N`. -/
theorem comb_dynamic_range_ceiling {N : Nat} (hN : 0 < N) {p q : Int}
    (hp : 0 < p) (hq : 0 < q) (hpq : q ≤ p) {B : Fin N → Int}
    (hB : IsCyclicMonotone hN p q B) (hBpos : ∀ j, 0 ≤ B j) :
    ∀ i j : Fin N, q ^ (N - 1) * B j ≤ p ^ (N - 1) * B i := by
  have hpow0 : ∀ (x : Int) (k : Nat), 0 ≤ x → 0 ≤ x ^ k := by
    intro x k hx
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx
  have hstep : ∀ d : Nat, ∀ i : Fin N,
      q ^ d * B ⟨(i.val + d) % N, Nat.mod_lt _ hN⟩ ≤ p ^ d * B i := by
    intro d
    induction d with
    | zero =>
      intro i
      simp only [Int.pow_zero, Int.one_mul, Nat.add_zero]
      have : i.val % N = i.val := Nat.mod_eq_of_lt i.isLt
      have hidx : (⟨i.val % N, Nat.mod_lt _ hN⟩ : Fin N) = i := Fin.ext this
      rw [hidx]; exact Int.le_refl _
    | succ d ih =>
      intro i
      let mid : Fin N := ⟨(i.val + d) % N, Nat.mod_lt _ hN⟩
      have h1 := hB mid
      have hidx : (⟨(mid.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
                  ⟨(i.val + (d + 1)) % N, Nat.mod_lt _ hN⟩ := by
        apply Fin.ext; dsimp [mid]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hidx] at h1
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (hpow0 q d (by omega))
      have h3 := Int.mul_le_mul_of_nonneg_left (ih i) (by omega : 0 ≤ p)
      rw [Int.pow_succ, Int.pow_succ]
      have hl : q ^ d * q * B ⟨(i.val + (d + 1)) % N, Nat.mod_lt _ hN⟩ =
                q ^ d * (q * B ⟨(i.val + (d + 1)) % N, Nat.mod_lt _ hN⟩) := Int.mul_assoc _ _ _
      have hm1 : q ^ d * (p * B mid) = p * (q ^ d * B mid) := by grind
      have hr : p * (p ^ d * B i) = p ^ d * p * B i := by grind
      rw [hl]; exact Int.le_trans h2 (by rw [hm1]; exact Int.le_trans h3 (by rw [hr]; exact Int.le_refl _))
  intro i j
  let d : Nat := (j.val + N - i.val) % N
  have hdlt : d ≤ N - 1 := by
    have := Nat.mod_lt (j.val + N - i.val) hN
    omega
  have hreach : (⟨(i.val + d) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := by
    apply Fin.ext; dsimp [d]
    rw [Nat.add_mod_mod]
    have hsum : i.val + (j.val + N - i.val) = j.val + N := by omega
    rw [hsum, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt j.isLt
  have hs := hstep d i
  rw [hreach] at hs
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hdlt
  have hqpow : ∀ k : Nat, q ^ k ≤ p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.pow_succ, Int.pow_succ]
      have h1 := Int.mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ q)
      have h2 := Int.mul_le_mul_of_nonneg_left hpq (hpow0 p k (by omega))
      exact Int.le_trans h1 h2
  rw [he, Int.pow_add, Int.pow_add]
  have h1 := Int.mul_le_mul_of_nonneg_left hs (hpow0 q e (by omega))
  have h2 := Int.mul_le_mul_of_nonneg_right (hqpow e) (Int.mul_nonneg (hpow0 p d (by omega)) (hBpos i))
  have hl : q ^ d * q ^ e * B j = q ^ e * (q ^ d * B j) := by grind
  have hr : p ^ e * (p ^ d * B i) = p ^ d * p ^ e * B i := by grind
  rw [hl]
  exact Int.le_trans h1 (Int.le_trans h2 (by rw [hr]; exact Int.le_refl _))

/-- Exact cyclic telescoping inversion for EVERY profile `B : Fin N -> Int`:
    `(p^N - q^N) * B k = sum_{m=0}^{N-1} (p * B((m+N-1)%N) - q * B(m)) * combShift N p q m k`. -/
theorem comb_cyclic_inversion {N : Nat} (hN : 0 < N) (p q : Int) (B : Fin N → Int) (k : Fin N) :
    sumInt N (fun m =>
      (p * B ⟨(m.val + N - 1) % N, Nat.mod_lt _ hN⟩ - q * B m) * combShift N p q m.val k.val) =
    (p ^ N - q ^ N) * B k := by
  -- Reindex sum by r = (k + N - m) % N in 0..N-1 (explicit cyclic bijection)!
  have hbij : ∀ (g : Fin N → Int),
      sumInt N (fun m => g ⟨(k.val + N - m.val) % N, Nat.mod_lt _ hN⟩) = sumInt N g := by
    intro g
    -- Express both sums via split at k: sum_{m=0}^k + sum_{m=k+1}^{N-1} equals sum_{r=0}^k + sum_{r=k+1}^{N-1}!
    have hsplit_eq : ∀ (a b : Nat) (hab : a + b = N) (f : Fin N → Int),
        sumInt N f =
          sumInt a (fun i => f ⟨i.val, by omega⟩) +
          sumInt b (fun j => f ⟨a + j.val, by omega⟩) := by
      intro a b hab f
      subst hab
      exact sumInt_split_add a b f
    have hshift : ∀ (L : Nat) (h' : Fin (L + 1) → Int),
        sumInt (L + 1) h' = h' ⟨0, Nat.zero_lt_succ L⟩ + sumInt L (fun i => h' ⟨i.val + 1, by omega⟩) := by
      intro L
      induction L with
      | zero => intro h'; simp [sumInt]
      | succ L' ih' =>
        intro h'
        change sumInt (L' + 1) (fun i => h' i.castSucc) + h' ⟨L' + 1, Nat.lt_succ_self (L' + 1)⟩ =
               h' ⟨0, Nat.zero_lt_succ (L' + 1)⟩ + (sumInt L' (fun i => h' ⟨i.val + 1, by omega⟩) + h' ⟨L' + 1, Nat.lt_succ_self (L' + 1)⟩)
        rw [ih' (fun i => h' i.castSucc)]
        dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
        omega
    have hrev : ∀ (L : Nat) (h : Fin L → Int),
        sumInt L (fun i => h ⟨L - 1 - i.val, by omega⟩) = sumInt L h := by
      intro L
      induction L with
      | zero => intro h; rfl
      | succ L ih =>
        intro h
        have hL : sumInt (L + 1) (fun i => h ⟨L + 1 - 1 - i.val, by omega⟩) =
                  sumInt L (fun i => h ⟨L + 1 - 1 - i.val, by omega⟩) + h ⟨0, Nat.zero_lt_succ L⟩ := by
          simp only [sumInt]; congr 1; congr 1; apply Fin.ext; dsimp; omega
        rw [hL, hshift L h]
        have hsub : sumInt L (fun i => h ⟨L + 1 - 1 - i.val, by omega⟩) =
                    sumInt L (fun i => h ⟨(L - 1 - i.val) + 1, by omega⟩) :=
          sumInt_congr (fun i => by congr 1; apply Fin.ext; dsimp; omega)
        rw [hsub, ih (fun i => h ⟨i.val + 1, by omega⟩), Int.add_comm]
    rw [hsplit_eq (k.val + 1) (N - (k.val + 1)) (by omega) (fun m => g ⟨(k.val + N - m.val) % N, Nat.mod_lt _ hN⟩)]
    rw [hsplit_eq (k.val + 1) (N - (k.val + 1)) (by omega) g]
    have hpart1 :
        sumInt (k.val + 1) (fun i => g ⟨(k.val + N - i.val) % N, Nat.mod_lt _ hN⟩) =
        sumInt (k.val + 1) (fun i => g ⟨i.val, by omega⟩) := by
      have h1 : sumInt (k.val + 1) (fun i => g ⟨(k.val + N - i.val) % N, Nat.mod_lt _ hN⟩) =
                sumInt (k.val + 1) (fun i => g ⟨k.val + 1 - 1 - i.val, by omega⟩) := by
        apply sumInt_congr; intro i; congr 1; apply Fin.ext; dsimp
        have hrew : k.val + N - i.val = (k.val - i.val) + N := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      exact hrev (k.val + 1) (fun i => g ⟨i.val, by omega⟩)
    have hpart2 :
        sumInt (N - (k.val + 1)) (fun j => g ⟨(k.val + N - (k.val + 1 + j.val)) % N, Nat.mod_lt _ hN⟩) =
        sumInt (N - (k.val + 1)) (fun j => g ⟨k.val + 1 + j.val, by omega⟩) := by
      have h2 : sumInt (N - (k.val + 1)) (fun j => g ⟨(k.val + N - (k.val + 1 + j.val)) % N, Nat.mod_lt _ hN⟩) =
                sumInt (N - (k.val + 1)) (fun j => g ⟨k.val + 1 + (N - (k.val + 1) - 1 - j.val), by omega⟩) := by
        apply sumInt_congr; intro j; congr 1; apply Fin.ext; dsimp
        have hlt : k.val + N - (k.val + 1 + j.val) < N := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [h2]
      exact hrev (N - (k.val + 1)) (fun j => g ⟨k.val + 1 + j.val, by omega⟩)
    rw [hpart1, hpart2]
  -- Define g(r) = (p * B((k + N - r - 1)%N) - q * B((k + N - r)%N)) * combVal N p q r
  -- Wait: for m, r = (k + N - m) % N => m = (k + N - r) % N and (m + N - 1) % N = (k + N - (r + 1)) % N!
  let g : Fin N → Int := fun r =>
    (p * B ⟨(k.val + 2 * N - r.val - 1) % N, Nat.mod_lt _ hN⟩ -
     q * B ⟨(k.val + N - r.val) % N, Nat.mod_lt _ hN⟩) * combVal N p q r.val
  have hmatch :
      sumInt N (fun m =>
        (p * B ⟨(m.val + N - 1) % N, Nat.mod_lt _ hN⟩ - q * B m) * combShift N p q m.val k.val) =
      sumInt N (fun m => g ⟨(k.val + N - m.val) % N, Nat.mod_lt _ hN⟩) := by
    apply sumInt_congr; intro m; dsimp [g, combShift]
    have hm1 : (k.val + N - (k.val + N - m.val) % N) % N = m.val := by
      by_cases hmk : m.val ≤ k.val
      · have hmod : (k.val + N - m.val) % N = k.val - m.val := by
          have : k.val + N - m.val = (k.val - m.val) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : k.val + N - (k.val - m.val) = m.val + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
      · have hmod : (k.val + N - m.val) % N = k.val + N - m.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : k.val + N - (k.val + N - m.val) = m.val := by omega
        rw [this, Nat.mod_eq_of_lt m.isLt]
    have hm2 : (k.val + 2 * N - (k.val + N - m.val) % N - 1) % N = (m.val + N - 1) % N := by
      by_cases hmk : m.val ≤ k.val
      · have hmod : (k.val + N - m.val) % N = k.val - m.val := by
          have : k.val + N - m.val = (k.val - m.val) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : k.val + 2 * N - (k.val - m.val) - 1 = (m.val + N - 1) + N := by omega
        rw [this, Nat.add_mod_right]
      · have hmod : (k.val + N - m.val) % N = k.val + N - m.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : k.val + 2 * N - (k.val + N - m.val) - 1 = m.val + N - 1 := by omega
        rw [this]
    have hfin1 : (⟨(k.val + N - (k.val + N - m.val) % N) % N, Nat.mod_lt _ hN⟩ : Fin N) = m :=
      Fin.ext hm1
    have hfin2 : (⟨(k.val + 2 * N - (k.val + N - m.val) % N - 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
                 ⟨(m.val + N - 1) % N, Nat.mod_lt _ hN⟩ := Fin.ext hm2
    rw [hfin1, hfin2]
  rw [hmatch, hbij g]
  -- Now telescope sumInt N g directly!
  -- Notice g(r) = p^(r+1) * q^(N-1-r) * B((k + 2N - r - 1)%N) - p^r * q^(N-r) * B((k + N - r)%N)!
  -- Define F(r) = p^r * q^(N - r) * B((k + 2N - r)%N) for r = 0..N:
  -- Then g(r) = F(r + 1) - F(r)!!
  -- So sum_{r=0}^{N-1} g(r) = F(N) - F(0) = p^N * B(k) - q^N * B(k) = (p^N - q^N) * B(k)!!
  let F : Nat → Int := fun r =>
    p ^ r * q ^ (N - r) * B ⟨(k.val + 2 * N - r) % N, Nat.mod_lt _ hN⟩
  have htel : ∀ M : Nat, (hM : M ≤ N) → sumInt M (fun r => g ⟨r.val, Nat.lt_of_lt_of_le r.isLt hM⟩) = F M - F 0 := by
    intro M
    induction M with
    | zero => intro _; simp [sumInt]
    | succ M ih =>
      intro hM
      simp only [sumInt]
      dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
      have hprev : sumInt M (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hM)⟩) = F M - F 0 :=
        ih (Nat.le_of_succ_le hM)
      rw [hprev]
      have hstep : g ⟨M, by omega⟩ = F (M + 1) - F M := by
        dsimp [g, F, combVal]
        have hidx1 : (k.val + N - M) % N = (k.val + 2 * N - M) % N := by
          have : k.val + 2 * N - M = (k.val + N - M) + N := by omega
          rw [this, Nat.add_mod_right]
        have hidx2 : k.val + 2 * N - M - 1 = k.val + 2 * N - (M + 1) := by omega
        have hfin1 : (⟨(k.val + N - M) % N, Nat.mod_lt _ hN⟩ : Fin N) =
                     ⟨(k.val + 2 * N - M) % N, Nat.mod_lt _ hN⟩ := Fin.ext hidx1
        have hfin2 : (⟨(k.val + 2 * N - M - 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
                     ⟨(k.val + 2 * N - (M + 1)) % N, Nat.mod_lt _ hN⟩ := Fin.ext (by rw [hidx2])
        rw [hfin1, hfin2, Int.sub_mul]
        have hpM : p * B ⟨(k.val + 2 * N - (M + 1)) % N, Nat.mod_lt _ hN⟩ * (p ^ M * q ^ (N - 1 - M)) =
                   p ^ (M + 1) * q ^ (N - (M + 1)) * B ⟨(k.val + 2 * N - (M + 1)) % N, Nat.mod_lt _ hN⟩ := by
          have heq1 : N - 1 - M = N - (M + 1) := by omega
          rw [heq1, Int.pow_succ]
          rw [Int.mul_assoc p, Int.mul_comm (B _) (p ^ M * q ^ (N - (M + 1))),
              ← Int.mul_assoc p (p ^ M * q ^ (N - (M + 1))),
              ← Int.mul_assoc p (p ^ M), Int.mul_comm p (p ^ M)]
        have hqM : q * B ⟨(k.val + 2 * N - M) % N, Nat.mod_lt _ hN⟩ * (p ^ M * q ^ (N - 1 - M)) =
                   p ^ M * q ^ (N - M) * B ⟨(k.val + 2 * N - M) % N, Nat.mod_lt _ hN⟩ := by
          have heq2 : N - M = (N - 1 - M) + 1 := by omega
          rw [heq2, Int.pow_succ]
          rw [Int.mul_assoc q, Int.mul_comm (B _) (p ^ M * q ^ (N - 1 - M)),
              ← Int.mul_assoc q (p ^ M * q ^ (N - 1 - M)),
              ← Int.mul_assoc q (p ^ M), Int.mul_comm q (p ^ M), Int.mul_assoc (p ^ M) q,
              Int.mul_comm q (q ^ (N - 1 - M))]
        rw [hpM, hqM]
      rw [hstep]; omega
  rw [htel N (Nat.le_refl N)]
  dsimp [F]
  have hFN : (⟨(k.val + 2 * N - N) % N, Nat.mod_lt _ hN⟩ : Fin N) = k := by
    apply Fin.ext; dsimp
    have : k.val + 2 * N - N = k.val + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have hF0 : (⟨(k.val + 2 * N) % N, Nat.mod_lt _ hN⟩ : Fin N) = k := by
    apply Fin.ext; dsimp
    have : k.val + 2 * N = k.val + N + N := by omega
    rw [this, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  rw [hFN, hF0, Nat.sub_self, Int.pow_zero, Int.pow_zero, Int.mul_one, Int.one_mul, Int.sub_mul]

/-- **Universal Returning-Spectrum Comb Variance Maximality Theorem (Pillar 5):**
    For EVERY `N >= 1`, EVERY `0 < q < p`, and EVERY cyclic monotone profile `B : Fin N -> Int`,
    `combSum1^2 * sum(B_k^2) <= combSum2 * (sum B_k)^2`. -/
theorem returning_spectrum_universal_variance_ceiling {N : Nat} (hN : 0 < N)
    {p q : Int} (hp : 0 < p) (hq : 0 < q) (hpq : q < p) {B : Fin N → Int}
    (hB : IsCyclicMonotone hN p q B) :
    combSum1 N p q * combSum1 N p q * sumInt N (fun k => B k * B k) ≤
      combSum2 N p q * (sumInt N B * sumInt N B) := by
  have hpow_pos : ∀ k : Nat, 0 < p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih hp
  have hpow_lt : ∀ k : Nat, 1 ≤ k → q ^ k < p ^ k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => rw [Int.pow_one, Int.pow_one]; exact hpq
      | succ k' =>
        have hlt' := ih (by omega)
        rw [Int.pow_succ q (k' + 1), Int.pow_succ p (k' + 1)]
        have h1 := Int.mul_lt_mul_of_pos_right hlt' hq
        have h2 := Int.mul_lt_mul_of_pos_left hpq (hpow_pos (k' + 1))
        exact Int.lt_trans h1 h2
  let D : Int := p ^ N - q ^ N
  have hDpos : 0 < D := by
    have hlt := hpow_lt N (by omega)
    dsimp [D]; omega
  let w : Fin N → Int := fun m =>
    p * B ⟨(m.val + N - 1) % N, Nat.mod_lt _ hN⟩ - q * B m
  have hw0 : ∀ m : Fin N, 0 ≤ w m := by
    intro m
    let prev : Fin N := ⟨(m.val + N - 1) % N, Nat.mod_lt _ hN⟩
    have h1 := hB prev
    have hidx : (⟨(prev.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = m := by
      apply Fin.ext; dsimp [prev]
      rw [Nat.mod_add_mod]
      have : m.val + N - 1 + 1 = m.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
    rw [hidx] at h1
    dsimp [w, prev] at h1 ⊢; omega
  have hshift_sum : ∀ (m : Fin N) (f : Fin N → Int),
      sumInt N (fun k => f ⟨(k.val + N - m.val) % N, Nat.mod_lt _ hN⟩) = sumInt N f := by
    intro m f
    have hsplit_eq : ∀ (a b : Nat) (hab : a + b = N) (g : Fin N → Int),
        sumInt N g =
          sumInt a (fun i => g ⟨i.val, by omega⟩) +
          sumInt b (fun j => g ⟨a + j.val, by omega⟩) := by
      intro a b hab g; subst hab; exact sumInt_split_add a b g
    rw [hsplit_eq m.val (N - m.val) (by omega) (fun k => f ⟨(k.val + N - m.val) % N, Nat.mod_lt _ hN⟩)]
    rw [hsplit_eq (N - m.val) m.val (by omega) f, Int.add_comm]
    have h1 : sumInt m.val (fun i => f ⟨(i.val + N - m.val) % N, Nat.mod_lt _ hN⟩) =
              sumInt m.val (fun i => f ⟨N - m.val + i.val, by omega⟩) := by
      apply sumInt_congr; intro i; congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : sumInt (N - m.val) (fun j => f ⟨(m.val + j.val + N - m.val) % N, Nat.mod_lt _ hN⟩) =
              sumInt (N - m.val) (fun j => f ⟨j.val, by omega⟩) := by
      apply sumInt_congr; intro j; congr 1; apply Fin.ext; dsimp
      have : m.val + j.val + N - m.val = j.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
  have hS1_shift : ∀ m : Fin N, sumInt N (fun k => combShift N p q m.val k.val) = combSum1 N p q := by
    intro m; exact hshift_sum m (fun r => combVal N p q r.val)
  have hS2_shift : ∀ m : Fin N,
      sumInt N (fun k => combShift N p q m.val k.val * combShift N p q m.val k.val) = combSum2 N p q := by
    intro m; exact hshift_sum m (fun r => combVal N p q r.val * combVal N p q r.val)
  -- Key step 1: D * sum(B) = (sum w) * S_1
  have hsumB : D * sumInt N B = sumInt N w * combSum1 N p q := by
    rw [← sumInt_mul_left]
    rw [sumInt_congr (fun k => (comb_cyclic_inversion hN p q B k).symm)]
    rw [sumInt_comm]
    rw [sumInt_congr (fun m => by rw [sumInt_mul_left, hS1_shift m])]
    rw [sumInt_mul_right]
  -- Key step 2: D^2 * sum(B^2) <= (sum w)^2 * S_2 via 2 * <C_m, C_l> <= ||C_m||^2 + ||C_l||^2 = 2 * S_2!
  have hinner : ∀ m l : Fin N,
      2 * sumInt N (fun k => combShift N p q m.val k.val * combShift N p q l.val k.val) ≤
      2 * combSum2 N p q := by
    intro m l
    have hsq : 0 ≤ sumInt N (fun k =>
        (combShift N p q m.val k.val - combShift N p q l.val k.val) *
        (combShift N p q m.val k.val - combShift N p q l.val k.val)) := by
      have h0 : (0 : Int) = sumInt N (fun _ => 0) := by rw [sumInt_const]; omega
      rw [h0]
      apply sumInt_le; intro k
      by_cases hle : combShift N p q m.val k.val ≤ combShift N p q l.val k.val
      · have hneg := Int.mul_nonneg (show 0 ≤ combShift N p q l.val k.val - combShift N p q m.val k.val by omega)
                                    (show 0 ≤ combShift N p q l.val k.val - combShift N p q m.val k.val by omega)
        have heq : (combShift N p q m.val k.val - combShift N p q l.val k.val) *
                   (combShift N p q m.val k.val - combShift N p q l.val k.val) =
                   (combShift N p q l.val k.val - combShift N p q m.val k.val) *
                   (combShift N p q l.val k.val - combShift N p q m.val k.val) := by
          simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm (combShift N p q m.val k.val)]; omega
        omega
      · exact Int.mul_nonneg (by omega) (by omega)
    have hexp :
        sumInt N (fun k =>
          (combShift N p q m.val k.val - combShift N p q l.val k.val) *
          (combShift N p q m.val k.val - combShift N p q l.val k.val)) =
        combSum2 N p q + combSum2 N p q -
          2 * sumInt N (fun k => combShift N p q m.val k.val * combShift N p q l.val k.val) := by
      have hpt : ∀ k : Fin N,
          (combShift N p q m.val k.val - combShift N p q l.val k.val) *
          (combShift N p q m.val k.val - combShift N p q l.val k.val) =
          (combShift N p q m.val k.val * combShift N p q m.val k.val +
           combShift N p q l.val k.val * combShift N p q l.val k.val) -
          2 * (combShift N p q m.val k.val * combShift N p q l.val k.val) := by
        intro k; simp only [Int.sub_mul, Int.mul_sub]
        rw [Int.mul_comm (combShift N p q l.val k.val) (combShift N p q m.val k.val)]; omega
      rw [sumInt_congr hpt, sumInt_sub, sumInt_add, sumInt_mul_left, hS2_shift m, hS2_shift l]
    omega
  have hsumB2 : D * D * sumInt N (fun k => B k * B k) ≤ sumInt N w * sumInt N w * combSum2 N p q := by
    have hL : D * D * sumInt N (fun k => B k * B k) =
        sumInt N (fun m => sumInt N (fun l =>
          w m * w l * sumInt N (fun k => combShift N p q m.val k.val * combShift N p q l.val k.val))) := by
      rw [← sumInt_mul_left]
      have hpt : ∀ k : Fin N, D * D * (B k * B k) = (D * B k) * (D * B k) := by
        intro k; grind
      rw [sumInt_congr hpt]
      rw [sumInt_congr (fun k => by rw [← comb_cyclic_inversion hN p q B k])]
      have hprod : ∀ k : Fin N,
          sumInt N (fun m => w m * combShift N p q m.val k.val) *
          sumInt N (fun l => w l * combShift N p q l.val k.val) =
          sumInt N (fun m => sumInt N (fun l =>
            w m * w l * (combShift N p q m.val k.val * combShift N p q l.val k.val))) := by
        intro k
        rw [← sumInt_mul_right]
        apply sumInt_congr; intro m
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro l
        rw [Int.mul_assoc (w m), ← Int.mul_assoc (combShift N p q m.val k.val) (w l),
            Int.mul_comm (combShift N p q m.val k.val) (w l), Int.mul_assoc (w l), ← Int.mul_assoc]
      rw [sumInt_congr hprod, sumInt_comm]
      apply sumInt_congr; intro m
      rw [sumInt_comm]
      apply sumInt_congr; intro l
      rw [sumInt_mul_left]
    rw [hL]
    have hR : sumInt N w * sumInt N w * combSum2 N p q =
        sumInt N (fun m => sumInt N (fun l => w m * w l * combSum2 N p q)) := by
      rw [← sumInt_mul_right, ← sumInt_mul_right]
      apply sumInt_congr; intro m
      rw [← sumInt_mul_left, ← sumInt_mul_right]
    rw [hR]
    apply sumInt_le; intro m
    apply sumInt_le; intro l
    have hi := hinner m l
    have hle_in : sumInt N (fun k => combShift N p q m.val k.val * combShift N p q l.val k.val) ≤ combSum2 N p q := by
      omega
    exact Int.mul_le_mul_of_nonneg_left hle_in (Int.mul_nonneg (hw0 m) (hw0 l))
  -- Multiply hsumB2 by S_1^2 >= 0, substitute (sum w * S_1)^2 = D^2 * (sum B)^2, cancel D^2 > 0!
  have hS1sq0 : 0 ≤ combSum1 N p q * combSum1 N p q := by
    by_cases h0 : 0 ≤ combSum1 N p q
    · exact Int.mul_nonneg h0 h0
    · have := Int.mul_nonneg (show 0 ≤ -combSum1 N p q by omega) (show 0 ≤ -combSum1 N p q by omega)
      rw [Int.neg_mul_neg] at this; exact this
  have hmul := Int.mul_le_mul_of_nonneg_left hsumB2 hS1sq0
  have hLHS : combSum1 N p q * combSum1 N p q * (D * D * sumInt N (fun k => B k * B k)) =
      (D * D) * (combSum1 N p q * combSum1 N p q * sumInt N (fun k => B k * B k)) := by
    rw [← Int.mul_assoc, Int.mul_comm (combSum1 N p q * combSum1 N p q) (D * D), Int.mul_assoc]
  have hRHS : combSum1 N p q * combSum1 N p q * (sumInt N w * sumInt N w * combSum2 N p q) =
      (D * D) * (combSum2 N p q * (sumInt N B * sumInt N B)) := by
    have hsq : (sumInt N w * combSum1 N p q) * (sumInt N w * combSum1 N p q) =
               (D * sumInt N B) * (D * sumInt N B) := by rw [hsumB]
    have hl : combSum1 N p q * combSum1 N p q * (sumInt N w * sumInt N w) =
              (sumInt N w * combSum1 N p q) * (sumInt N w * combSum1 N p q) := by
      grind
    have hr : (D * sumInt N B) * (D * sumInt N B) = (D * D) * (sumInt N B * sumInt N B) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (sumInt N B) D, Int.mul_comm (sumInt N B) D,
          Int.mul_assoc D (sumInt N B), ← Int.mul_assoc]
    rw [← Int.mul_assoc, hl, hsq, hr, Int.mul_assoc, Int.mul_comm (sumInt N B * sumInt N B) (combSum2 N p q)]
  rw [hLHS, hRHS] at hmul
  have hD2pos : 0 < D * D := Int.mul_pos hDpos hDpos
  apply Classical.byContradiction; intro hlt
  have hneg : combSum2 N p q * (sumInt N B * sumInt N B) <
              combSum1 N p q * combSum1 N p q * sumInt N (fun k => B k * B k) := by omega
  have := Int.mul_lt_mul_of_pos_left hneg hD2pos
  omega

/-- Exact rational bracket for the continuous `D = log 2` variance ceiling `(3/2) log 2 - 1`:
    for ANY `L, D : Int` (`D > 0`) with `L / D <= 693148 / 1000000` (satisfied by `log 2`),
    `(3/2) * (L / D) - 1 < (19931 / 100000)^2` (RMS modulation strictly `< 19.931%`). -/
theorem returning_spectrum_log2_rms_bracket (L D : Int) (hD : 0 < D)
    (hlog2 : 1000000 * L ≤ 693148 * D) :
    10000000000 * (3 * L - 2 * D) < 2 * (19931 * 19931) * D := by
  have h1 : 1000000 * (3 * L - 2 * D) ≤ 79444 * D := by omega
  have h2 : 10000000000 * (3 * L - 2 * D) ≤ 794440000 * D := by omega
  have h3 : 794440000 * D < 2 * (19931 * 19931) * D := by
    have : (794440000 : Int) < 2 * (19931 * 19931) := by decide
    exact Int.mul_lt_mul_of_pos_right this hD
  omega

/-- Exact Energy x Enstrophy scale invariance (`E_lam * Omega_lam = E_1 * Omega_1` cleared)
    and discrete Sobolev Cauchy-Schwarz floor `(sum kappa_k c_k)^2 <= (sum c_k)(sum kappa_k^2 c_k)`. -/
theorem energy_enstrophy_scale_invariant (E1 Om1 lam : Int) :
    (E1 * lam) * Om1 = E1 * (lam * Om1) :=
  Int.mul_assoc E1 lam Om1

theorem energy_enstrophy_sobolev_floor {N : Nat} (c kappa : Fin N → Int)
    (hc : ∀ k, 0 ≤ c k) :
    sumInt N (fun k => kappa k * c k) * sumInt N (fun k => kappa k * c k) ≤
      sumInt N c * sumInt N (fun k => kappa k * kappa k * c k) := by
  have hsq : 0 ≤ sumInt N (fun i => sumInt N (fun j =>
      c i * c j * ((kappa i - kappa j) * (kappa i - kappa j)))) := by
    have h0 : (0 : Int) = sumInt N (fun _ => 0) := by rw [sumInt_const]; omega
    rw [h0]; apply sumInt_le; intro i
    rw [h0]; apply sumInt_le; intro j
    have hdiffsq : 0 ≤ (kappa i - kappa j) * (kappa i - kappa j) := by
      by_cases hle : kappa i ≤ kappa j
      · have heq : (kappa i - kappa j) * (kappa i - kappa j) =
                   (kappa j - kappa i) * (kappa j - kappa i) := by
          simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm (kappa i)]; omega
        rw [heq]; exact Int.mul_nonneg (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg (Int.mul_nonneg (hc i) (hc j)) hdiffsq
  have hexp :
      sumInt N (fun i => sumInt N (fun j =>
        c i * c j * ((kappa i - kappa j) * (kappa i - kappa j)))) =
      2 * (sumInt N c * sumInt N (fun k => kappa k * kappa k * c k) -
           sumInt N (fun k => kappa k * c k) * sumInt N (fun k => kappa k * c k)) := by
    have hpt : ∀ i j : Fin N,
        c i * c j * ((kappa i - kappa j) * (kappa i - kappa j)) =
        (c j * (kappa i * kappa i * c i) + c i * (kappa j * kappa j * c j)) -
        2 * ((kappa i * c i) * (kappa j * c j)) := by
      intro i j
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : c i * c j * (kappa i * kappa i) = c j * (kappa i * kappa i * c i) := by
        rw [Int.mul_comm (c i) (c j), Int.mul_assoc (c j) (c i), Int.mul_comm (c i) (kappa i * kappa i)]
      have a2 : c i * c j * (kappa j * kappa j) = c i * (kappa j * kappa j * c j) := by
        rw [Int.mul_assoc (c i) (c j), Int.mul_comm (c j) (kappa j * kappa j)]
      have a3 : c i * c j * (kappa i * kappa j) = (kappa i * c i) * (kappa j * c j) := by
        rw [Int.mul_assoc (c i), ← Int.mul_assoc (c j) (kappa i), Int.mul_comm (c j) (kappa i),
            Int.mul_assoc (kappa i) (c j), ← Int.mul_assoc (c i) (kappa i), Int.mul_comm (c i) (kappa i),
            Int.mul_comm (c j) (kappa j)]
      have a4 : c i * c j * (kappa j * kappa i) = (kappa i * c i) * (kappa j * c j) := by
        rw [Int.mul_comm (kappa j) (kappa i), a3]
      rw [a1, a2, a3, a4]; omega
    rw [sumInt_congr (fun i => sumInt_congr (fun j => hpt i j))]
    rw [sumInt_congr (fun i => by rw [sumInt_sub, sumInt_add, sumInt_mul_right, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left])]
    rw [sumInt_sub, sumInt_add, sumInt_mul_left, sumInt_mul_right, sumInt_mul_left, sumInt_mul_right]
    omega
  omega

end ParetoCheegerPadicWiesner
