import Eim1Cert.Det
/-!
# How many stories the clock readings allow

Every vertex `v < n` has a list `P v` of possible parents. A parent `u ≥ n` is a root.
A policy picks one parent for each vertex. It is valid when every chain of parents ends in a root.
-/
namespace Eim1.Trees
open Eim1

/-- The chain of parents from `v` ends in a root. -/
inductive Reach (n : Nat) (f : Nat → Nat) : Nat → Prop
  | root {v} : n ≤ f v → Reach n f v
  | step {v} : Reach n f (f v) → Reach n f v

/-- The row `e_v - e_u`. -/
def edge (v u : Nat) : Nat → Int := fun j => ident v j - ident u j
/-- The matrix of one policy. -/
def pick (f : Nat → Nat) : Mat := fun v => edge v (f v)

/-- Everything that pointed at `w` now points past it. -/
def redirect (g : Nat → Nat) (w v : Nat) : Nat := if g v = w then g w else g v

/-- Remove the vertices `w, w+1, ...` in turn. A vertex that points at itself lies on a cycle. -/
def go : Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _ => true
  | k + 1, w, g => if g w = w then false else go k (w + 1) (redirect g w)
/-- Does every chain of parents end in a root? -/
def valid (n : Nat) (f : Nat → Nat) : Bool := go n 0 f

theorem edge_add (k w x j : Nat) : edge k w j + edge w x j = edge k x j := by
  unfold edge; generalize ident k j = a; generalize ident w j = b; generalize ident x j = c
  ring_int [a, b, c]

theorem redirect_det {n w : Nat} (g : Nat → Nat) (hw : w < n) (h : g w ≠ w) :
    det n (pick (redirect g w)) = det n (pick g) := by
  let part (k v : Nat) : Nat := if v < k then redirect g w v else g v
  have key : ∀ k, k ≤ n → det n (pick (part k)) = det n (pick g) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (Nat.le_of_succ_le hk)]
      have other : ∀ v, v ≠ k → part (k + 1) v = part k v := by
        intro v hv
        show (if v < k + 1 then _ else _) = if v < k then _ else _
        cases Nat.lt_or_ge v k with
        | inl q => simp only [q, Nat.lt_succ_of_lt q, ↓reduceIte]
        | inr q =>
          have q1 : ¬ v < k := Nat.not_lt.mpr q
          have q2 : ¬ v < k + 1 := fun x => hv (Nat.le_antisymm (Nat.le_of_lt_succ x) q)
          simp only [q1, q2, ↓reduceIte]
      have at1 : part (k + 1) k = redirect g w k := by
        show (if k < k + 1 then _ else _) = _; simp only [Nat.lt_succ_self, ↓reduceIte]
      have at0 : part k k = g k := by
        show (if k < k then _ else _) = _; simp only [Nat.lt_irrefl, ↓reduceIte]
      by_cases e : g k = w
      · have kw : k ≠ w := fun q => h (q ▸ e)
        have pw : part k w = g w := by
          show (if w < k then redirect g w w else g w) = _
          unfold redirect; simp only [h, ↓reduceIte, ite_self]
        rw [← det_add_row (pick (part k)) (v := k) (w := w) hk hw kw]
        apply det_congr; intro i j _
        by_cases ik : i = k
        · rw [ik, setRow_at]
          show edge k (part (k + 1) k) j = edge k (part k k) j + edge w (part k w) j
          rw [at0, at1, pw, e, edge_add]; unfold redirect; simp only [e, ↓reduceIte]
        · rw [setRow_ne _ _ ik]; show edge i (part (k + 1) i) j = edge i (part k i) j; rw [other i ik]
      · apply det_congr; intro i j _
        show edge i (part (k + 1) i) j = edge i (part k i) j
        by_cases ik : i = k
        · rw [ik, at0, at1]; unfold redirect; simp only [e, ↓reduceIte]
        · rw [other i ik]
  have := key n (Nat.le_refl n)
  rw [← this]
  apply det_congr; intro i j hi
  show edge i (redirect g w i) j = edge i (if i < n then redirect g w i else g i) j
  simp only [hi, ↓reduceIte]

theorem cycle_det {n w : Nat} (g : Nat → Nat) (hw : w < n) (h : g w = w) : det n (pick g) = 0 := by
  rw [← det_row_zero (pick g) hw]
  apply det_congr; intro i j _
  by_cases e : i = w
  · rw [e, setRow_at]; show edge w (g w) j = 0; rw [h]; exact Int.sub_self _
  · rw [setRow_ne _ _ e]

theorem past {n w : Nat} {g : Nat → Nat} (hw : w < n) (h : g w ≠ w) (low : ∀ v, v < n → w ≤ g v) :
    ∀ v, v < n → w + 1 ≤ redirect g w v := by
  intro v hv; unfold redirect
  by_cases e : g v = w
  · simp only [e, ↓reduceIte]; exact Nat.lt_of_le_of_ne (low w hw) (Ne.symm h)
  · simp only [e, ↓reduceIte]; exact Nat.lt_of_le_of_ne (low v hv) (Ne.symm e)

/-- One policy contributes 1 if it is valid and 0 otherwise. -/
theorem go_det {n} : ∀ k w (g : Nat → Nat), w + k = n → (∀ v, v < n → w ≤ g v) →
    det n (pick g) = if go k w g = true then 1 else 0
  | 0, w, g, e, low => by
    have e : w = n := e
    simp only [go, ↓reduceIte]
    rw [← det_ident n]
    apply det_congr_lt; intro i j hi hj
    have : ident (g i) j = 0 := by
      have q : ¬ g i = j := fun q => Nat.not_lt.mpr (low i hi) (by rw [q, e]; exact hj)
      unfold ident; simp only [q, ↓reduceIte]
    show ident i j - ident (g i) j = ident i j
    rw [this, Int.sub_zero]
  | k + 1, w, g, e, low => by
    have hw : w < n := e ▸ Nat.lt_add_of_pos_right (Nat.succ_pos k)
    unfold go
    by_cases h : g w = w
    · simp only [h, ↓reduceIte]; exact cycle_det g hw h
    · simp only [h, ↓reduceIte]
      rw [← redirect_det g hw h]
      exact go_det k (w + 1) _ (by rw [← e, Nat.add_right_comm]; rfl) (past hw h low)

theorem not_reach_self {n w : Nat} {g : Nat → Nat} (hw : w < n) (h : g w = w) : ¬ Reach n g w := by
  intro r
  generalize e : w = x at r
  induction r with
  | root q => rw [← e, h] at q; exact absurd hw (Nat.not_lt.mpr q)
  | step _ ih => rw [← e, h] at ih; exact ih rfl

theorem reach_redirect {n w v : Nat} {g : Nat → Nat} (hw : w < n) (h : g w ≠ w) : Reach n g v → Reach n (redirect g w) v := by
  have gw : redirect g w w = g w := by unfold redirect; simp only [h, ↓reduceIte]
  intro r
  induction r with
  | @root v q =>
    apply Reach.root; unfold redirect
    by_cases e : g v = w
    · rw [e] at q; exact absurd hw (Nat.not_lt.mpr q)
    · simp only [e, ↓reduceIte]; exact q
  | @step v _ ih =>
    by_cases e : g v = w
    · rw [e] at ih
      have gv : redirect g w v = g w := by unfold redirect; simp only [e, ↓reduceIte]
      cases ih with
      | root q => exact .root (by rw [gv, ← gw]; exact q)
      | step q => exact .step (by rw [gv, ← gw]; exact q)
    · have gv : redirect g w v = g v := by unfold redirect; simp only [e, ↓reduceIte]
      exact .step (by rw [gv]; exact ih)

theorem reach_of_redirect {n w v : Nat} {g : Nat → Nat} : Reach n (redirect g w) v → Reach n g v := by
  intro r
  induction r with
  | @root v q =>
    unfold redirect at q
    by_cases e : g v = w
    · simp only [e, ↓reduceIte] at q; exact .step (by rw [e]; exact .root q)
    · simp only [e, ↓reduceIte] at q; exact .root q
  | @step v _ ih =>
    unfold redirect at ih
    by_cases e : g v = w
    · simp only [e, ↓reduceIte] at ih; exact .step (by rw [e]; exact .step ih)
    · simp only [e, ↓reduceIte] at ih; exact .step ih

theorem go_iff {n} : ∀ k w (g : Nat → Nat), w + k = n → (∀ v, v < n → w ≤ g v) →
    (go k w g = true ↔ ∀ v, v < n → Reach n g v)
  | 0, w, g, e, low => ⟨fun _ v hv => .root (e ▸ low v hv), fun _ => rfl⟩
  | k + 1, w, g, e, low => by
    have hw : w < n := e ▸ Nat.lt_add_of_pos_right (Nat.succ_pos k)
    unfold go
    by_cases h : g w = w
    · simp only [h, ↓reduceIte]
      exact ⟨fun q => (by cases q), fun q => absurd (q w hw) (not_reach_self hw h)⟩
    · simp only [h, ↓reduceIte]
      rw [go_iff k (w + 1) _ (by rw [← e, Nat.add_right_comm]; rfl) (past hw h low)]
      exact ⟨fun q v hv => reach_of_redirect (q v hv), fun q v hv => reach_redirect hw h (q v hv)⟩

/-- The test is right. -/
theorem valid_iff (n : Nat) (f : Nat → Nat) : valid n f = true ↔ ∀ v, v < n → Reach n f v :=
  go_iff n 0 f (Nat.zero_add n) fun _ _ => Nat.zero_le _

/-! ### Summing over policies -/

def lsum : List Nat → (Nat → Int) → Int
  | [], _ => 0
  | u :: us, f => f u + lsum us f

/-- The matrix `L`. Its row at `v` is the sum of `e_v - e_u` over the possible parents `u`. -/
def lap (P : Nat → List Nat) : Mat := fun v j => lsum (P v) fun u => edge v u j

def upd (f : Nat → Nat) (k u v : Nat) : Nat := if v = k then u else f v

/-- All ways to choose parents for the vertices below `k`. The others keep the value of `f`. -/
def policies (P : Nat → List Nat) : Nat → (Nat → Nat) → List (Nat → Nat)
  | 0, f => [f]
  | k + 1, f => (P k).flatMap fun u => policies P k (upd f k u)

def count (t : (Nat → Nat) → Bool) : List (Nat → Nat) → Nat
  | [] => 0
  | f :: fs => (if t f = true then 1 else 0) + count t fs

theorem count_append (t) : ∀ a b, count t (a ++ b) = count t a + count t b
  | [], b => (Nat.zero_add _).symm
  | f :: a, b => by show _ + count t (a ++ b) = _; rw [count_append t a b, ← Nat.add_assoc]; rfl

theorem count_flat (t) (g : Nat → List (Nat → Nat)) : ∀ us : List Nat,
    ((count t (us.flatMap g) : Nat) : Int) = lsum us fun u => (count t (g u) : Int)
  | [] => rfl
  | u :: us => by
    show ((count t (g u ++ us.flatMap g) : Nat) : Int) = _
    rw [count_append, Int.natCast_add, count_flat t g us]; rfl

theorem det_row_sum {n} (M : Mat) {v} (hv : v < n) (r : Nat → Nat → Int) : ∀ us : List Nat,
    det n (setRow M v fun j => lsum us fun u => r u j) = lsum us fun u => det n (setRow M v (r u))
  | [] => det_row_zero M hv
  | u :: us => by
    show det n (setRow M v fun j => r u j + lsum us fun u => r u j) = _ + _
    rw [det_row_add M _ _ hv, det_row_sum M hv r us]

theorem lsum_congr {f g : Nat → Int} : ∀ us : List Nat, (∀ u, u ∈ us → f u = g u) → lsum us f = lsum us g
  | [], _ => rfl
  | u :: us, h => by simp only [lsum]; rw [h u (.head _), lsum_congr us fun x hx => h x (.tail _ hx)]

/-- Rows below `k` are full, the others follow `f`. -/
def mixed (P : Nat → List Nat) (k : Nat) (f : Nat → Nat) : Mat :=
  fun v j => if v < k then lap P v j else edge v (f v) j

theorem mixed_count {n} (P : Nat → List Nat) : ∀ k f, k ≤ n →
    det n (mixed P k f) = (count (valid n) (policies P k f) : Int)
  | 0, f, _ => by
    have : det n (mixed P 0 f) = det n (pick f) := det_congr fun i j _ => by
      unfold mixed; simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
    rw [this, go_det n 0 f (Nat.zero_add n) fun _ _ => Nat.zero_le _]
    show _ = (((if valid n f = true then 1 else 0) + 0 : Nat) : Int)
    unfold valid
    by_cases h : go n 0 f = true
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h]; rfl
  | k + 1, f, hk => by
    have hk' : k < n := hk
    have e : det n (mixed P (k + 1) f) = det n (setRow (mixed P k f) k fun j => lsum (P k) fun u => edge k u j) := by
      apply det_congr; intro i j _
      by_cases h : i = k
      · rw [h, setRow_at]; unfold mixed; simp only [Nat.lt_succ_self, ↓reduceIte]; rfl
      · rw [setRow_ne _ _ h]; unfold mixed
        cases Nat.lt_or_ge i k with
        | inl q => simp only [q, Nat.lt_succ_of_lt q, ↓reduceIte]
        | inr q =>
          have q1 : ¬ i < k := Nat.not_lt.mpr q
          have q2 : ¬ i < k + 1 := fun x => h (Nat.le_antisymm (Nat.le_of_lt_succ x) q)
          simp only [q1, q2, ↓reduceIte]
    rw [e, det_row_sum _ hk' fun u j => edge k u j]
    show _ = ((count (valid n) ((P k).flatMap fun u => policies P k (upd f k u)) : Nat) : Int)
    rw [count_flat]
    apply lsum_congr; intro u _
    rw [← mixed_count P k (upd f k u) (Nat.le_of_succ_le hk)]
    apply det_congr; intro i j _
    by_cases h : i = k
    · rw [h, setRow_at]; unfold mixed upd; simp only [Nat.lt_irrefl, ↓reduceIte]
    · rw [setRow_ne _ _ h]; unfold mixed upd; simp only [h, ↓reduceIte]

/-- **The number of valid policies is a determinant.** -/
theorem tree_count (n : Nat) (P : Nat → List Nat) (f : Nat → Nat) :
    det n (lap P) = (count (valid n) (policies P n f) : Int) := by
  rw [← mixed_count P n f (Nat.le_refl n)]
  apply det_congr; intro i j hi
  unfold mixed; simp only [hi, ↓reduceIte]

/-- The list holds exactly the choices of an allowed parent for each vertex below `k`. -/
theorem mem_policies (P : Nat → List Nat) : ∀ k f g,
    g ∈ policies P k f ↔ (∀ v, v < k → g v ∈ P v) ∧ ∀ v, k ≤ v → g v = f v
  | 0, f, g => by
    constructor
    · intro h
      cases h with
      | head => exact ⟨fun v hv => absurd hv (Nat.not_lt_zero v), fun _ _ => rfl⟩
      | tail _ h => cases h
    · intro h; have : g = f := funext fun v => h.2 v (Nat.zero_le v)
      rw [this]; exact .head _
  | k + 1, f, g => by
    show g ∈ (P k).flatMap _ ↔ _
    rw [List.mem_flatMap]
    constructor
    · intro ⟨u, hu, h⟩
      have ⟨h1, h2⟩ := (mem_policies P k _ g).mp h
      have gk : g k = u := (h2 k (Nat.le_refl k)).trans (by unfold upd; simp only [↓reduceIte])
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · by_cases e : v = k
        · rw [e, gk]; exact hu
        · exact h1 v (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hv) e)
      · rw [h2 v (Nat.le_of_succ_le hv)]; unfold upd
        have : ¬ v = k := fun e => absurd hv (Nat.not_le.mpr (e ▸ Nat.lt_succ_self v))
        simp only [this, ↓reduceIte]
    · intro ⟨h1, h2⟩
      refine ⟨g k, h1 k (Nat.lt_succ_self k), (mem_policies P k _ g).mpr ⟨fun v hv => h1 v (Nat.lt_succ_of_lt hv), fun v hv => ?_⟩⟩
      unfold upd
      by_cases e : v = k
      · simp only [e, ↓reduceIte]
      · simp only [e, ↓reduceIte]; exact h2 v (Nat.lt_of_le_of_ne hv (Ne.symm e))

def prod : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prod n f * f n

theorem count_all (t) : ∀ fs, (∀ f, f ∈ fs → t f = true) → count t fs = fs.length
  | [], _ => rfl
  | f :: fs, h => by
    show _ + count t fs = fs.length + 1
    rw [count_all t fs fun g hg => h g (.tail _ hg), h f (.head _)]
    simp only [↓reduceIte]; exact Nat.add_comm _ _

theorem length_flat {g : Nat → List (Nat → Nat)} {c : Nat} : ∀ us : List Nat, (∀ u, (g u).length = c) →
    (us.flatMap g).length = c * us.length
  | [], _ => rfl
  | u :: us, h => by
    show (g u ++ us.flatMap g).length = c * (us.length + 1)
    rw [List.length_append, h u, length_flat us h, Nat.mul_succ, Nat.add_comm]

theorem policies_length (P : Nat → List Nat) : ∀ k f, (policies P k f).length = prod k fun v => (P v).length
  | 0, _ => rfl
  | k + 1, _ => length_flat (P k) fun _ => policies_length P k _

/-- **Without cycles the count is a product.** If each possible parent comes earlier or is a
root, every policy is valid. -/
theorem tree_count_acyclic (n : Nat) (P : Nat → List Nat) (h : ∀ v, v < n → ∀ u, u ∈ P v → u < v ∨ n ≤ u) :
    det n (lap P) = ((prod n fun v => (P v).length : Nat) : Int) := by
  rw [tree_count n P id, ← policies_length P n id, count_all]
  intro f hf
  rw [valid_iff]
  have hf := ((mem_policies P n id f).mp hf).1
  exact strong fun v ih hv => by
    cases h v hv (f v) (hf v hv) with
    | inr q => exact .root q
    | inl q => exact .step (ih _ q (Nat.lt_trans q hv))

/-- Two vertices that may each follow the root `2` or one another have three valid stories out of four. -/
theorem two_way_street :
    det 2 (lap fun v => if v = 0 then [2, 1] else [2, 0]) = 3 := by decide +kernel

end Eim1.Trees
