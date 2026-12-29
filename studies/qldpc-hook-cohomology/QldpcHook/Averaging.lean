import QldpcHook.LiftedProduct
import QldpcHook.Schedule

/-!
# The averaging theorem

Weigh every gate by `1`, `0` or `-1` according to whether it is early, middle or late, and add up the
products of weights over all corners of all squares.  Grouped by squares the sum is nonnegative; grouped
by vertices it is nonpositive as soon as every vertex idles in at most one round.  So all vertex terms
vanish.  This settles the least depth of every regular lifted product, except when both weights are odd
and squares collide, and it restricts the hook errors of every shallow schedule.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

section
variable {r c p r' c' q : Nat} {G : Type} [FinGrp G] [DecidableEq G]

/-- Every row and every column of the matrix has exactly `m` terms. -/
def Regular (A : Proto r c p G) (m : Nat) : Prop :=
  (∀ i, (sum (fins p) fun s => ind (decide (A.row s = i))) = m) ∧
    ∀ j, (sum (fins p) fun s => ind (decide (A.col s = j))) = m

/-! ### Loads of the four kinds of vertices -/

variable (D : Nat) (A : Proto r c p G) (B : Proto r' c' q G) (σ : Gate r c p r' c' q × G → Nat)

/-- Early minus late gates of the X-check `(i, k, g)` that come from `A`. -/
def loadXA (i : Fin r) (k : Fin r') (g : G) : Int :=
  load D (fins p) (fun s => decide (A.row s = i)) fun s => σ (.xl s k, g)
/-- Early minus late gates of the X-check `(i, k, g)` that come from `B`. -/
def loadXB (i : Fin r) (k : Fin r') (g : G) : Int :=
  load D (fins q) (fun t => decide (B.row t = k)) fun t => σ (.xr t i, g)
/-- Early minus late gates of the Z-check `(j, l, h)` that come from `A`. -/
def loadZA (j : Fin c) (l : Fin c') (h : G) : Int :=
  load D (fins p) (fun s => decide (A.col s = j)) fun s => σ (.zr s l, h)
/-- Early minus late gates of the Z-check `(j, l, h)` that come from `B`. -/
def loadZB (j : Fin c) (l : Fin c') (h : G) : Int :=
  load D (fins q) (fun t => decide (B.col t = l)) fun t => σ (.zl t j, h)
/-- Early minus late X gates at the left data qubit `(j, k, u)`. -/
def loadLA (j : Fin c) (k : Fin r') (u : G) : Int :=
  load D (fins p) (fun s => decide (A.col s = j)) fun s => σ (.xl s k, (A.volt s)⁻¹ᵍ * u)
/-- Early minus late Z gates at the left data qubit `(j, k, u)`. -/
def loadLB (j : Fin c) (k : Fin r') (u : G) : Int :=
  load D (fins q) (fun t => decide (B.row t = k)) fun t => σ (.zl t j, u * B.volt t)
/-- Early minus late Z gates at the right data qubit `(i, l, u)`. -/
def loadRA (i : Fin r) (l : Fin c') (u : G) : Int :=
  load D (fins p) (fun s => decide (A.row s = i)) fun s => σ (.zr s l, A.volt s * u)
/-- Early minus late X gates at the right data qubit `(i, l, u)`. -/
def loadRB (i : Fin r) (l : Fin c') (u : G) : Int :=
  load D (fins q) (fun t => decide (B.col t = l)) fun t => σ (.xr t i, u * (B.volt t)⁻¹ᵍ)

variable {D A B σ}

/-! ### Collecting products by squares -/

/-- A sum of products of two fibre sums is a sum over pairs. -/
theorem fibre_product {a b : Nat} (ρ : Fin p → Fin a) (κ : Fin q → Fin b) (F : Fin p → Fin b → Nat)
    (H : Fin q → Fin a → Nat) :
    (isum (fins a) fun i => isum (fins b) fun k =>
      load D (fins p) (fun s => decide (ρ s = i)) (fun s => F s k) *
        load D (fins q) (fun t => decide (κ t = k)) fun t => H t i) =
      isum (fins p) fun s => isum (fins q) fun t => eps D (F s (κ t)) * eps D (H t (ρ s)) := by
  have e1 : ∀ i k, load D (fins p) (fun s => decide (ρ s = i)) (fun s => F s k) *
      load D (fins q) (fun t => decide (κ t = k)) (fun t => H t i) =
      isum (fins p) fun s => isum (fins q) fun t =>
        if ρ s = i then (if κ t = k then eps D (F s k) * eps D (H t i) else 0) else 0 := by
    intro i k
    unfold load
    rw [← isum_mul]
    refine isum_ext fun s => ?_
    rw [← mul_isum]
    refine isum_ext fun t => ?_
    by_cases h1 : ρ s = i
    · by_cases h2 : κ t = k
      · simp only [h1, h2, decide_true, ↓reduceIte]
      · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
  rw [isum_ext fun i => isum_ext fun k => e1 i k, isum_ext fun i => isum_comm (fins b) (fins p) _, isum_comm]
  refine isum_ext fun s => ?_
  rw [isum_ext fun i => isum_comm (fins b) (fins q) _, isum_comm]
  refine isum_ext fun t => ?_
  rw [isum_single (nodup_fins a) (mem_fins (ρ s))]
  · rw [isum_single (nodup_fins b) (mem_fins (κ t))]
    · simp only [↓reduceIte]
    · intro k _ hk
      simp only [hk.symm, ↓reduceIte]
  · intro i _ hi
    exact isum_eq_zero fun k _ => by simp only [hi.symm, ↓reduceIte]

/-- Moving the sum over the group inside and changing the variable for each pair of terms. -/
theorem collect (F : Fin p → Fin q → G → Int) (φ ψ : Fin p → Fin q → G → G) (h1 : ∀ s t g, ψ s t (φ s t g) = g)
    (h2 : ∀ s t g, φ s t (ψ s t g) = g) :
    (isum (FinGrp.elems (G := G)) fun u => isum (fins p) fun s => isum (fins q) fun t => F s t u) =
      isum (fins p) fun s => isum (fins q) fun t => isum FinGrp.elems fun g => F s t (φ s t g) := by
  rw [isum_comm]
  refine isum_ext fun s => ?_
  rw [isum_comm]
  exact isum_ext fun t => (isum_reindex (φ s t) (ψ s t) (h1 s t) (h2 s t) (F s t)).symm

/-- **The averaging identity.**  In a paired collision-free schedule the products of the two loads, added
over all checks and all data qubits, have a nonnegative total. -/
theorem total_nonneg (hq : SquarePaired A B σ) (hp : (lp A B).Proper σ) :
    0 ≤ ((isum FinGrp.elems fun g => isum (fins r) fun i => isum (fins r') fun k =>
          loadXA D A σ i k g * loadXB D B σ i k g) +
        (isum FinGrp.elems fun h => isum (fins c) fun j => isum (fins c') fun l =>
          loadZA D A σ j l h * loadZB D B σ j l h)) +
      ((isum FinGrp.elems fun u => isum (fins c) fun j => isum (fins r') fun k =>
          loadLA D A σ j k u * loadLB D B σ j k u) +
        (isum FinGrp.elems fun u => isum (fins r) fun i => isum (fins c') fun l =>
          loadRA D A σ i l u * loadRB D B σ i l u)) := by
  have eX : (isum (FinGrp.elems (G := G)) fun g => isum (fins r) fun i => isum (fins r') fun k =>
      loadXA D A σ i k g * loadXB D B σ i k g) = isum (fins p) fun s => isum (fins q) fun t =>
        isum FinGrp.elems fun g => eps D (σ (.xl s (B.row t), g)) * eps D (σ (.xr t (A.row s), g)) :=
    (isum_ext fun g => fibre_product A.row B.row (fun s k => σ (.xl s k, g)) fun t i => σ (.xr t i, g)).trans
      (collect _ (fun _ _ g => g) (fun _ _ g => g) (fun _ _ _ => rfl) fun _ _ _ => rfl)
  have eZ : (isum (FinGrp.elems (G := G)) fun h => isum (fins c) fun j => isum (fins c') fun l =>
      loadZA D A σ j l h * loadZB D B σ j l h) = isum (fins p) fun s => isum (fins q) fun t =>
        isum FinGrp.elems fun g => eps D (σ (.zr s (B.col t), far A B s t g)) *
          eps D (σ (.zl t (A.col s), far A B s t g)) :=
    (isum_ext fun h => fibre_product A.col B.col (fun s l => σ (.zr s l, h)) fun t j => σ (.zl t j, h)).trans
      (collect _ (fun s t g => far A B s t g) (fun s t h => (A.volt s)⁻¹ᵍ * (h * (B.volt t)⁻¹ᵍ))
        (fun s t g => by unfold far; rw [mul_inv_cancel_right, inv_mul_cancel])
        fun s t h => by unfold far; rw [mul_inv_cancel, inv_mul_cancel_right])
  have eL : (isum (FinGrp.elems (G := G)) fun u => isum (fins c) fun j => isum (fins r') fun k =>
      loadLA D A σ j k u * loadLB D B σ j k u) = isum (fins p) fun s => isum (fins q) fun t =>
        isum FinGrp.elems fun g => eps D (σ (.xl s (B.row t), g)) *
          eps D (σ (.zl t (A.col s), far A B s t g)) := by
    refine (isum_ext fun u => fibre_product A.col B.row (fun s k => σ (.xl s k, (A.volt s)⁻¹ᵍ * u))
      fun t j => σ (.zl t j, u * B.volt t)).trans ((collect _ (fun s _ g => A.volt s * g)
        (fun s _ u => (A.volt s)⁻¹ᵍ * u) (fun s _ g => inv_mul_cancel _ g) fun s _ g => mul_inv_cancel _ g).trans ?_)
    exact isum_ext fun s => isum_ext fun t => isum_ext fun g => by rw [inv_mul_cancel]; rfl
  have eR : (isum (FinGrp.elems (G := G)) fun u => isum (fins r) fun i => isum (fins c') fun l =>
      loadRA D A σ i l u * loadRB D B σ i l u) = isum (fins p) fun s => isum (fins q) fun t =>
        isum FinGrp.elems fun g => eps D (σ (.zr s (B.col t), far A B s t g)) *
          eps D (σ (.xr t (A.row s), g)) := by
    refine (isum_ext fun u => fibre_product A.row B.col (fun s l => σ (.zr s l, A.volt s * u))
      fun t i => σ (.xr t i, u * (B.volt t)⁻¹ᵍ)).trans ((collect _ (fun _ t g => g * B.volt t)
        (fun _ t u => u * (B.volt t)⁻¹ᵍ) (fun _ t g => mul_inv_cancel_right g _)
        fun _ t g => inv_mul_cancel_right g _).trans ?_)
    exact isum_ext fun s => isum_ext fun t => isum_ext fun g => by
      rw [mul_inv_cancel_right, ← assoc]; rfl
  rw [eX, eZ, eL, eR, ← isum_add, ← isum_add, ← isum_add]
  refine isum_nonneg fun s _ => ?_
  rw [← isum_add, ← isum_add, ← isum_add]
  refine isum_nonneg fun t _ => ?_
  rw [← isum_add, ← isum_add, ← isum_add]
  refine isum_nonneg fun g _ => ?_
  have hL : σ (.xl s (B.row t), g) ≠ σ (.zl t (A.col s), far A B s t g) :=
    hp _ _ (fun h => by cases (Prod.mk.inj h).1) (Or.inr (Prod.ext rfl (mul_inv_cancel_right _ _).symm))
  have hR : σ (.xr t (A.row s), g) ≠ σ (.zr s (B.col t), far A B s t g) :=
    hp _ _ (fun h => by cases (Prod.mk.inj h).1) (Or.inr (Prod.ext rfl (by
      show g * B.volt t = (A.volt s)⁻¹ᵍ * (A.volt s * g * B.volt t)
      rw [assoc, inv_mul_cancel])))
  have h := square_nonneg (D := D) hL hR (hq s t g)
  refine Int.le_trans h (Int.le_of_eq ?_)
  generalize eps D (σ (.xl s (B.row t), g)) = x, eps D (σ (.xr t (A.row s), g)) = x',
    eps D (σ (.zl t (A.col s), far A B s t g)) = z, eps D (σ (.zr s (B.col t), far A B s t g)) = z'
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_comm (z' * x') (z' * z)]
  exact int_add_swap _ _ _ _

/-! ### Bounds at each vertex -/

section
variable {m n : Nat}

/-- The bounds for the loads `a` and `b` of a vertex with `m + n` gates. -/
def Bound (D m n : Nat) (a b : Int) : Prop :=
  a + b + ((m + n : Nat) : Int) ≤ D ∧ ((m + n : Nat) : Int) ≤ (D : Int) + (a + b)

theorem boundX (hA : Regular A m) (hB : Regular B n) (hp : (lp A B).Proper σ) (hD : Depth σ D) (i k g) :
    Bound D m n (loadXA D A σ i k g) (loadXB D B σ i k g) := by
  refine vertex_bound _ _ _ _ (hA.1 i) (hB.1 k) (fun _ => hD _) (fun _ => hD _) ?_ ?_ ?_
  · intro s s' h h' he
    refine Decidable.byContradiction fun hne => hp (.xl s k, g) (.xl s' k, g) (fun e => ?_) (Or.inl ⟨rfl, ?_⟩) he
    · exact hne (Gate.xl.inj (Prod.mk.inj e).1).1
    · show ((Sum.inl (A.row s, k), g) : Chk r c r' c' × G) = (Sum.inl (A.row s', k), g)
      rw [of_decide_eq_true h, of_decide_eq_true h']
  · intro t t' h h' he
    refine Decidable.byContradiction fun hne => hp (.xr t i, g) (.xr t' i, g) (fun e => ?_) (Or.inl ⟨rfl, ?_⟩) he
    · exact hne (Gate.xr.inj (Prod.mk.inj e).1).1
    · show ((Sum.inl (i, B.row t), g) : Chk r c r' c' × G) = (Sum.inl (i, B.row t'), g)
      rw [of_decide_eq_true h, of_decide_eq_true h']
  · intro s t h h'
    refine hp (.xl s k, g) (.xr t i, g) (fun e => by cases (Prod.mk.inj e).1) (Or.inl ⟨rfl, ?_⟩)
    show ((Sum.inl (A.row s, k), g) : Chk r c r' c' × G) = (Sum.inl (i, B.row t), g)
    rw [of_decide_eq_true h, of_decide_eq_true h']

theorem boundZ (hA : Regular A m) (hB : Regular B n) (hp : (lp A B).Proper σ) (hD : Depth σ D) (j l g) :
    Bound D m n (loadZA D A σ j l g) (loadZB D B σ j l g) := by
  refine vertex_bound _ _ _ _ (hA.2 j) (hB.2 l) (fun _ => hD _) (fun _ => hD _) ?_ ?_ ?_
  · intro s s' h h' he
    refine Decidable.byContradiction fun hne => hp (.zr s l, g) (.zr s' l, g) (fun e => ?_) (Or.inl ⟨rfl, ?_⟩) he
    · exact hne (Gate.zr.inj (Prod.mk.inj e).1).1
    · show ((Sum.inr (A.col s, l), g) : Chk r c r' c' × G) = (Sum.inr (A.col s', l), g)
      rw [of_decide_eq_true h, of_decide_eq_true h']
  · intro t t' h h' he
    refine Decidable.byContradiction fun hne => hp (.zl t j, g) (.zl t' j, g) (fun e => ?_) (Or.inl ⟨rfl, ?_⟩) he
    · exact hne (Gate.zl.inj (Prod.mk.inj e).1).1
    · show ((Sum.inr (j, B.col t), g) : Chk r c r' c' × G) = (Sum.inr (j, B.col t'), g)
      rw [of_decide_eq_true h, of_decide_eq_true h']
  · intro s t h h'
    refine hp (.zr s l, g) (.zl t j, g) (fun e => by cases (Prod.mk.inj e).1) (Or.inl ⟨rfl, ?_⟩)
    show ((Sum.inr (A.col s, l), g) : Chk r c r' c' × G) = (Sum.inr (j, B.col t), g)
    rw [of_decide_eq_true h, of_decide_eq_true h']

theorem boundL (hA : Regular A m) (hB : Regular B n) (hp : (lp A B).Proper σ) (hD : Depth σ D) (j k u) :
    Bound D m n (loadLA D A σ j k u) (loadLB D B σ j k u) := by
  have qa : ∀ s, A.col s = j → (lp A B).qub (.xl s k, (A.volt s)⁻¹ᵍ * u) = (.inl (j, k), u) := fun s h => by
    show ((Sum.inl (A.col s, k), A.volt s * ((A.volt s)⁻¹ᵍ * u)) : Dat r c r' c' × G) = _
    rw [h, mul_inv_cancel]
  have qb : ∀ t, B.row t = k → (lp A B).qub (.zl t j, u * B.volt t) = (.inl (j, k), u) := fun t h => by
    show ((Sum.inl (j, B.row t), u * B.volt t * (B.volt t)⁻¹ᵍ) : Dat r c r' c' × G) = _
    rw [h, mul_inv_cancel_right]
  refine vertex_bound _ _ _ _ (hA.2 j) (hB.1 k) (fun _ => hD _) (fun _ => hD _) ?_ ?_ ?_
  · intro s s' h h' he
    refine Decidable.byContradiction fun hne => hp (.xl s k, _) (.xl s' k, _) (fun e => ?_) (Or.inr ?_) he
    · exact hne (Gate.xl.inj (Prod.mk.inj e).1).1
    · rw [qa s (of_decide_eq_true h), qa s' (of_decide_eq_true h')]
  · intro t t' h h' he
    refine Decidable.byContradiction fun hne => hp (.zl t j, _) (.zl t' j, _) (fun e => ?_) (Or.inr ?_) he
    · exact hne (Gate.zl.inj (Prod.mk.inj e).1).1
    · rw [qb t (of_decide_eq_true h), qb t' (of_decide_eq_true h')]
  · intro s t h h'
    refine hp (.xl s k, _) (.zl t j, _) (fun e => by cases (Prod.mk.inj e).1) (Or.inr ?_)
    rw [qa s (of_decide_eq_true h), qb t (of_decide_eq_true h')]

theorem boundR (hA : Regular A m) (hB : Regular B n) (hp : (lp A B).Proper σ) (hD : Depth σ D) (i l u) :
    Bound D m n (loadRA D A σ i l u) (loadRB D B σ i l u) := by
  have qa : ∀ s, A.row s = i → (lp A B).qub (.zr s l, A.volt s * u) = (.inr (i, l), u) := fun s h => by
    show ((Sum.inr (A.row s, l), (A.volt s)⁻¹ᵍ * (A.volt s * u)) : Dat r c r' c' × G) = _
    rw [h, inv_mul_cancel]
  have qb : ∀ t, B.col t = l → (lp A B).qub (.xr t i, u * (B.volt t)⁻¹ᵍ) = (.inr (i, l), u) := fun t h => by
    show ((Sum.inr (i, B.col t), u * (B.volt t)⁻¹ᵍ * B.volt t) : Dat r c r' c' × G) = _
    rw [h, inv_mul_cancel_right]
  refine vertex_bound _ _ _ _ (hA.1 i) (hB.2 l) (fun _ => hD _) (fun _ => hD _) ?_ ?_ ?_
  · intro s s' h h' he
    refine Decidable.byContradiction fun hne => hp (.zr s l, _) (.zr s' l, _) (fun e => ?_) (Or.inr ?_) he
    · exact hne (Gate.zr.inj (Prod.mk.inj e).1).1
    · rw [qa s (of_decide_eq_true h), qa s' (of_decide_eq_true h')]
  · intro t t' h h' he
    refine Decidable.byContradiction fun hne => hp (.xr t i, _) (.xr t' i, _) (fun e => ?_) (Or.inr ?_) he
    · exact hne (Gate.xr.inj (Prod.mk.inj e).1).1
    · rw [qb t (of_decide_eq_true h), qb t' (of_decide_eq_true h')]
  · intro s t h h'
    refine hp (.zr s l, _) (.xr t i, _) (fun e => by cases (Prod.mk.inj e).1) (Or.inr ?_)
    rw [qa s (of_decide_eq_true h), qb t (of_decide_eq_true h')]

theorem Bound.within {a b : Int} (h : Bound D m n a b) (hD : D ≤ m + n + 1) : a + b ≤ 1 ∧ -1 ≤ a + b := by
  have hD : (D : Int) ≤ ((m + n : Nat) : Int) + 1 := Int.ofNat_le.mpr hD
  have h1 := Int.le_trans h.1 hD
  have h2 := Int.le_trans h.2 (Int.add_le_add_right hD _)
  rw [Int.add_comm] at h1
  rw [Int.add_assoc] at h2
  have h2 : ((m + n : Nat) : Int) + 0 ≤ ((m + n : Nat) : Int) + (1 + (a + b)) := by rw [Int.add_zero]; exact h2
  exact ⟨Int.le_of_add_le_add_left h1, by
    have h3 := Int.add_le_add_left (Int.le_of_add_le_add_left h2) (-1)
    rw [Int.add_zero, ← Int.add_assoc] at h3
    refine Int.le_trans h3 (Int.le_of_eq ?_)
    rw [show (-1 : Int) + 1 = 0 from rfl, Int.zero_add]⟩

theorem Bound.exact {a b : Int} (h : Bound D m n a b) (hD : D = m + n) : a + b = 0 := by
  subst hD
  have h1 := h.1
  have h2 := h.2
  rw [Int.add_comm] at h1
  have h1 : ((m + n : Nat) : Int) + (a + b) ≤ ((m + n : Nat) : Int) + 0 := by rw [Int.add_zero]; exact h1
  have h2 : ((m + n : Nat) : Int) + 0 ≤ ((m + n : Nat) : Int) + (a + b) := by rw [Int.add_zero]; exact h2
  exact Int.le_antisymm (Int.le_of_add_le_add_left h1) (Int.le_of_add_le_add_left h2)

/-- **The averaging theorem.**  Let every row and column of `A` have `m` terms and every row and column of
`B` have `n` terms.  In a collision-free paired schedule of depth at most `m + n + 1`, every check has
either as many early as late gates from `A`, or as many early as late gates from `B`. -/
theorem checks_balanced (hA : Regular A m) (hB : Regular B n) (hq : SquarePaired A B σ)
    (hp : (lp A B).Proper σ) (hD : Depth σ D) (hmn : D ≤ m + n + 1) :
    (∀ i k g, loadXA D A σ i k g * loadXB D B σ i k g = 0) ∧
      ∀ j l h, loadZA D A σ j l h * loadZB D B σ j l h = 0 := by
  have np : ∀ {a b : Int}, Bound D m n a b → a * b ≤ 0 := fun h =>
    prod_nonpos (h.within hmn).1 (h.within hmn).2
  have hT := total_nonneg (D := D) hq hp
  have nX := fun g (_ : g ∈ FinGrp.elems (G := G)) => isum_nonpos (l := fins r) fun i _ =>
    isum_nonpos (l := fins r') fun k _ => np (boundX hA hB hp hD i k g)
  have nZ := fun g (_ : g ∈ FinGrp.elems (G := G)) => isum_nonpos (l := fins c) fun j _ =>
    isum_nonpos (l := fins c') fun l _ => np (boundZ hA hB hp hD j l g)
  have sX := isum_nonpos nX
  have sZ := isum_nonpos nZ
  have sL := isum_nonpos fun g (_ : g ∈ FinGrp.elems (G := G)) => isum_nonpos (l := fins c) fun j _ =>
    isum_nonpos (l := fins r') fun k _ => np (boundL hA hB hp hD j k g)
  have sR := isum_nonpos fun g (_ : g ∈ FinGrp.elems (G := G)) => isum_nonpos (l := fins r) fun i _ =>
    isum_nonpos (l := fins c') fun l _ => np (boundR hA hB hp hD i l g)
  have split : ∀ {x y w : Int}, x ≤ 0 → y ≤ 0 → w ≤ 0 → 0 ≤ (x + y) + w → 0 ≤ x ∧ 0 ≤ y := by
    intro x y w hx hy hw h
    have h1 : 0 ≤ x + y := Int.le_trans h (Int.le_trans (Int.add_le_add_left hw _) (Int.le_of_eq (Int.add_zero _)))
    exact ⟨Int.le_trans h1 (Int.le_trans (Int.add_le_add_left hy _) (Int.le_of_eq (Int.add_zero _))),
      Int.le_trans h1 (Int.le_trans (Int.add_le_add_right hx _) (Int.le_of_eq (Int.zero_add _)))⟩
  have hs := split sX sZ (Int.add_nonpos sL sR) hT
  constructor
  · intro i k g
    have h1 := isum_terms_zero nX hs.1 g (FinGrp.complete g)
    have h2 := isum_terms_zero (fun i _ => isum_nonpos (l := fins r') fun k _ => np (boundX hA hB hp hD i k g))
      (Int.le_of_eq h1.symm) i (mem_fins i)
    exact isum_terms_zero (fun k _ => np (boundX hA hB hp hD i k g)) (Int.le_of_eq h2.symm) k (mem_fins k)
  · intro j l g
    have h1 := isum_terms_zero nZ hs.2 g (FinGrp.complete g)
    have h2 := isum_terms_zero (fun j _ => isum_nonpos (l := fins c') fun l _ => np (boundZ hA hB hp hD j l g))
      (Int.le_of_eq h1.symm) j (mem_fins j)
    exact isum_terms_zero (fun l _ => np (boundZ hA hB hp hD j l g)) (Int.le_of_eq h2.symm) l (mem_fins l)

theorem both_zero {a b : Int} (h : a + b = 0) (h' : a * b = 0) : a = 0 ∧ b = 0 := by
  rcases Int.mul_eq_zero.mp h' with h1 | h1
  · rw [h1, Int.zero_add] at h; exact ⟨h1, h⟩
  · rw [h1, Int.add_zero] at h; exact ⟨h, h1⟩

/-- **Degree-optimal schedules are balanced.**  At depth `m + n` every check has as many early as late
gates from `A`, and as many early as late gates from `B`. -/
theorem saturated_balanced (hA : Regular A m) (hB : Regular B n) (hq : SquarePaired A B σ)
    (hp : (lp A B).Proper σ) (hD : Depth σ (m + n)) :
    (∀ i k g, loadXA (m + n) A σ i k g = 0 ∧ loadXB (m + n) B σ i k g = 0) ∧
      ∀ j l h, loadZA (m + n) A σ j l h = 0 ∧ loadZB (m + n) B σ j l h = 0 := by
  have h := checks_balanced hA hB hq hp hD (Nat.le_succ _)
  exact ⟨fun i k g => both_zero ((boundX hA hB hp hD i k g).exact rfl) (h.1 i k g),
    fun j l g => both_zero ((boundZ hA hB hp hD j l g).exact rfl) (h.2 j l g)⟩

/-- Every schedule has depth at least `m + n`. -/
theorem degree_le_depth (hA : Regular A m) (hB : Regular B n) (hp : (lp A B).Proper σ) (hD : Depth σ D)
    (i : Fin r) (k : Fin r') : m + n ≤ D := by
  have h := boundX hA hB hp hD i k one
  have h1 := Int.add_le_add h.1 h.2
  generalize loadXA D A σ i k one + loadXB D B σ i k one = x at h1
  have e1 : x + ((m + n : Nat) : Int) + ((m + n : Nat) : Int) = x + ((m + n + (m + n) : Nat) : Int) := by
    rw [Int.add_assoc]; rfl
  have e2 : (D : Int) + ((D : Int) + x) = x + ((D + D : Nat) : Int) := by
    rw [← Int.add_assoc, Int.add_comm]; rfl
  rw [e1, e2] at h1
  have h2 := Int.ofNat_le.mp (Int.le_of_add_le_add_left h1)
  rw [← Nat.two_mul, ← Nat.two_mul] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

/-- **The parity obstruction for all odd weights.**  If `m` and `n` are both odd, no collision-free paired
schedule of depth `m + n` exists, for any finite group and any matrix shape. -/
theorem no_paired_schedule_odd (hA : Regular A m) (hB : Regular B n) (hm : m % 2 = 1) (hn : n % 2 = 1)
    (hq : SquarePaired A B σ) (hp : (lp A B).Proper σ) (i : Fin r) (k : Fin r') : ¬ Depth σ (m + n) := by
  intro hD
  have h := ((saturated_balanced hA hB hq hp hD).1 i k one).1
  have h1 := even_of_load_zero (by rw [Nat.add_mod, hm, hn]) h
  rw [hA.1 i, hm] at h1
  exact absurd h1 (by decide)

/-- **Exact depth of regular lifted products.**  Let `A` and `B` be matrices over `F₂[G]`, for any finite
group `G`, whose rows and columns have `m` and `n` terms, and let no two squares join the same pair of
checks.  Then a collision-free commuting schedule of depth `D`, translation-invariant or not, exists if
and only if `m + n + (m n mod 2) ≤ D`.  The colourings exist by Kőnig's theorem. -/
theorem lp_exact_depth (hr : 0 < r) (hr' : 0 < r') (hA : Regular A m) (hB : Regular B n) (hf : SquareFree A B)
    {α : Fin p → Fin m} {β : Fin q → Fin n} (hα : Colours A α) (hβ : Colours B β) (D : Nat) :
    Schedulable (lp A B) D ↔ m + n + m * n % 2 ≤ D := by
  constructor
  · rintro ⟨σ, hp, hD, hc⟩
    have h0 := degree_le_depth hA hB hp hD ⟨0, hr⟩ ⟨0, hr'⟩
    rcases mod_two_cases (m * n) with h | h
    · rw [h]; exact h0
    · rw [h]
      refine Nat.lt_of_le_of_ne h0 fun e => ?_
      subst e
      have hm : m % 2 = 1 := by
        rcases mod_two_cases m with h1 | h1
        · rw [Nat.mul_mod, h1, Nat.zero_mul] at h; exact absurd h (by decide)
        · exact h1
      have hn : n % 2 = 1 := by
        rcases mod_two_cases n with h1 | h1
        · rw [Nat.mul_mod, h1, Nat.mul_zero] at h; exact absurd h (by decide)
        · exact h1
      exact no_paired_schedule_odd hA hB hm hn (paired_of_commutes hf hc) hp ⟨0, hr⟩ ⟨0, hr'⟩ hD
  · intro h
    obtain ⟨τ, h1, h2, h3⟩ := (universal_depth m n D).mpr h
    obtain ⟨g1, g2, g3⟩ := colour_schedule (A := A) (B := B) hα hβ h1 h2 h3
    exact ⟨_, g1, g2, g3⟩

/-- **Breaking the symmetry never helps here.**  Under the same assumptions, if any schedule of depth `D`
exists, there is one that gives all copies of a gate the same round. -/
theorem lp_label_suffices (hr : 0 < r) (hr' : 0 < r') (hA : Regular A m) (hB : Regular B n) (hf : SquareFree A B)
    {α : Fin p → Fin m} {β : Fin q → Fin n} (hα : Colours A α) (hβ : Colours B β) (D : Nat) :
    Schedulable (lp A B) D ↔ ∃ τ : Gate r c p r' c' q → Nat, (lp A B).Proper (pull G τ) ∧ Depth τ D ∧
      (lp A B).Commutes (pull G τ) := by
  constructor
  · intro h
    obtain ⟨τ, h1, h2, h3⟩ := (universal_depth m n D).mpr ((lp_exact_depth hr hr' hA hB hf hα hβ D).mp h)
    obtain ⟨g1, g2, g3⟩ := colour_schedule (A := A) (B := B) hα hβ h1 h2 h3
    exact ⟨_, g1, fun e => g2 (e, one), g3⟩
  · rintro ⟨τ, h1, h2, h3⟩
    exact ⟨_, h1, fun e => h2 e.1, h3⟩

/-! ### Consequences for hook errors -/

/-- The check `(i, k, g)` of X type performs all its `A` gates before all its `B` gates, or the other way
round. -/
def XBlock (A : Proto r c p G) (B : Proto r' c' q G) (σ : Gate r c p r' c' q × G → Nat) (i : Fin r) (k : Fin r')
    (g : G) : Prop :=
  (∀ s t, A.row s = i → B.row t = k → σ (.xl s k, g) < σ (.xr t i, g)) ∨
    ∀ s t, A.row s = i → B.row t = k → σ (.xr t i, g) < σ (.xl s k, g)

/-- The same for the Z-check `(j, l, h)`. -/
def ZBlock (A : Proto r c p G) (B : Proto r' c' q G) (σ : Gate r c p r' c' q × G → Nat) (j : Fin c) (l : Fin c')
    (h : G) : Prop :=
  (∀ s t, A.col s = j → B.col t = l → σ (.zr s l, h) < σ (.zl t j, h)) ∨
    ∀ s t, A.col s = j → B.col t = l → σ (.zl t j, h) < σ (.zr s l, h)

theorem not_separated {a b : Nat} {P : Fin a → Bool} {R : Fin b → Bool} {f : Fin a → Nat} {g : Fin b → Nat}
    {m n : Nat} (hP : (sum (fins a) fun s => ind (P s)) = m) (hR : (sum (fins b) fun t => ind (R t)) = n)
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h1 : load D (fins a) P f + load D (fins b) R g ≤ 1)
    (h2 : -1 ≤ load D (fins a) P f + load D (fins b) R g)
    (h0 : load D (fins a) P f * load D (fins b) R g = 0) :
    ¬ ∀ s t, P s = true → R t = true → f s < g t := by
  intro h
  by_cases hall : ∀ s, P s = true → part D (f s) = 0
  · have e : load D (fins a) P f = (m : Int) := by
      rw [load_const fun s _ => hall s, hP]; exact Int.mul_one _
    rw [e] at h1 h0
    rcases Int.mul_eq_zero.mp h0 with h3 | h3
    · rw [Int.ofNat.inj h3] at hm; exact absurd hm (by decide)
    · rw [h3, Int.add_zero] at h1
      exact absurd (Nat.le_trans hm (Int.ofNat_le.mp h1)) (by decide)
  · obtain ⟨s, hs⟩ : ∃ s, ¬ (P s = true → part D (f s) = 0) := by
      refine Decidable.byContradiction fun hn => hall fun s => ?_
      exact Decidable.byContradiction fun h => hn ⟨s, h⟩
    have hsP : P s = true := Decidable.byContradiction fun h => hs fun h' => absurd h' h
    have hs0 : part D (f s) ≠ 0 := fun h => hs fun _ => h
    have hall : ∀ t, R t = true → part D (g t) = 2 := by
      intro t ht
      have hlt := h s t hsP ht
      have hle : part D (f s) ≤ part D (g t) := part_mono (Nat.le_of_lt hlt)
      have hmid : ¬ (part D (f s) = 1 ∧ part D (g t) = 1) := fun hh =>
        Nat.ne_of_lt hlt (part_mid_unique hh.1 hh.2)
      revert hs0 hle hmid
      generalize part D (f s) = x, part D (g t) = y
      revert x y; decide
    have e : load D (fins b) R g = (n : Int) * -1 := by
      rw [load_const fun t _ => hall t, hR]; rfl
    rw [e] at h2 h0
    rcases Int.mul_eq_zero.mp h0 with h3 | h3
    · rw [h3, Int.zero_add, Int.mul_neg, Int.mul_one] at h2
      exact absurd (Nat.le_trans hn (Int.ofNat_le.mp (Int.neg_le_neg_iff.mp h2))) (by decide)
    · rw [Int.mul_neg, Int.mul_one] at h3
      have h3 := Int.neg_eq_zero.mp h3
      rw [Int.ofNat.inj h3] at hn; exact absurd hn (by decide)

/-- **One block-ordered check costs two rounds.**  Let `m, n ≥ 2`.  If a single check of a collision-free
paired schedule performs all gates of one block before all gates of the other block, the depth is at
least `m + n + 2`.  So in every schedule of depth `m + n` or `m + n + 1` every check mixes its blocks. -/
theorem block_order_depth (hA : Regular A m) (hB : Regular B n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hq : SquarePaired A B σ) (hp : (lp A B).Proper σ) (hD : Depth σ D)
    (h : (∃ i k g, XBlock A B σ i k g) ∨ ∃ j l g, ZBlock A B σ j l g) : m + n + 2 ≤ D := by
  refine Nat.lt_of_not_le fun hmn => ?_
  have hb := checks_balanced hA hB hq hp hD hmn
  rcases h with ⟨i, k, g, h⟩ | ⟨j, l, g, h⟩
  · have hw := (boundX hA hB hp hD i k g).within hmn
    rcases h with h | h
    · exact not_separated (hA.1 i) (hB.1 k) hm hn hw.1 hw.2 (hb.1 i k g)
        fun s t hs ht => h s t (of_decide_eq_true hs) (of_decide_eq_true ht)
    · refine not_separated (hB.1 k) (hA.1 i) hn hm (Int.add_comm _ _ ▸ hw.1) (Int.add_comm _ _ ▸ hw.2)
        ((Int.mul_comm _ _).trans (hb.1 i k g)) fun t s ht hs => h s t (of_decide_eq_true hs) (of_decide_eq_true ht)
  · have hw := (boundZ hA hB hp hD j l g).within hmn
    rcases h with h | h
    · exact not_separated (hA.2 j) (hB.2 l) hm hn hw.1 hw.2 (hb.2 j l g)
        fun s t hs ht => h s t (of_decide_eq_true hs) (of_decide_eq_true ht)
    · refine not_separated (hB.2 l) (hA.2 j) hn hm (Int.add_comm _ _ ▸ hw.1) (Int.add_comm _ _ ▸ hw.2)
        ((Int.mul_comm _ _).trans (hb.2 j l g)) fun t s ht hs => h s t (of_decide_eq_true hs) (of_decide_eq_true ht)

end

end

end QldpcHook
