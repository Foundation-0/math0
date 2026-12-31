/-
  Eim1CodingBounds.lean -- standalone, imports nothing beyond the default `Init` prelude.
  Integer/combinatorial kernels of the theorems proved in PROOFS_AND_BOUNDS.md.
  No `sorry`, no user-declared axioms, no `native_decide`.
-/
namespace Eim1

/-! ## Problem 1: exact two-level crossover -/

/-- `F` = number of empty windows, `Z` = number of empty bytes (`q = Z/(TC)`, `f₀ = F/T`).
    Dividing the right side by `T*C` gives `8q + f₀ > 1 + 1/C`. -/
theorem two_level_crossover (T C F Z : Int) :
    T + (T - F) * C + 8 * (T * C - Z) < 8 * (T * C) ↔ T + T * C < 8 * Z + F * C := by
  rw [Int.sub_mul]; omega

/-- The same crossover for an arbitrary folding block-size `m`. -/
theorem two_level_crossover_m (m T C F Z : Int) :
    T + (T - F) * C + m * (T * C - Z) < m * (T * C) ↔ T + T * C < m * Z + F * C := by
  rw [Int.sub_mul, Int.mul_sub]; omega

/-! ## Problem 2: Lindley FIFO overflow-carry -/

/-- Occupancy bits emitted from initial backlog `q`. -/
def occ : Nat → List Nat → List Nat
  | _, [] => []
  | q, a :: as => min 1 (q + a) :: occ (q + a - 1) as

/-- Final backlog. -/
def backlog : Nat → List Nat → Nat
  | q, [] => q
  | q, a :: as => backlog (q + a - 1) as

/-- Conservation: emitted bits + final backlog = initial backlog + arrivals. -/
theorem fifo_conservation (as : List Nat) :
    ∀ q, (occ q as).sum + backlog q as = q + as.sum := by
  induction as with
  | nil => intro q; simp [occ, backlog]
  | cons a as ih =>
    intro q
    have h := ih (q + a - 1)
    simp only [occ, backlog, List.sum_cons]
    omega

theorem fifo_conservation_drained (as : List Nat) (h : backlog 0 as = 0) :
    (occ 0 as).sum = as.sum := by
  have := fifo_conservation as 0; omega

/-- Fiber of an all-ones block: the output from backlog `q` is all ones iff every prefix
    satisfies the ballot (Dyck/Lukasiewicz) inequality `j ≤ q + a₁ + ... + a_j`. -/
theorem occ_all_ones_iff (as : List Nat) :
    ∀ q, (∀ y ∈ occ q as, y = 1) ↔ ∀ j, j ≤ as.length → j ≤ q + (as.take j).sum := by
  induction as with
  | nil => intro q; simp [occ]
  | cons a as ih =>
    intro q
    simp only [occ, List.mem_cons, forall_eq_or_imp]
    rw [ih (q + a - 1)]
    constructor
    · intro ⟨h1, h2⟩ j hj
      cases j with
      | zero => exact Nat.zero_le _
      | succ j =>
        have := h2 j (by simpa using hj)
        simp only [List.take_succ_cons, List.sum_cons]
        omega
    · intro h
      have h1 := h 1 (by simp)
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at h1
      refine ⟨by omega, ?_⟩
      intro j hj
      have := h (j + 1) (by simpa using hj)
      simp only [List.take_succ_cons, List.sum_cons] at this
      omega

/-! ## Problem 3: characteristic root and finite-horizon trees -/

/-- `u² · P_k(u) = -(u-2)²` after substituting `u^(k+1) = 4`, homogenised with `u = a/b`. -/
theorem root_identity (a b : Int) : 4 * a * b - 4 * b ^ 2 - a ^ 2 = -(a - 2 * b) ^ 2 := by
  grind

/-- Rational-sandwich form of `P_k(4^{1/(k+1)}) < 0`, for every exponent `n = k-1`:
    a positive rational `a/b ≠ 2` with `(a/b)^(n+2) ≤ 4` satisfies `(a/b)^(n+1) - (a/b)^n < 1`,
    i.e. `a^n (a-b) < b^(n+1)`.  (`4^{1/(k+1)}` is the supremum of such rationals.) -/
theorem Pk_neg_of_pow_le (n a b : Nat) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ 2 * b)
    (h : a ^ (n + 2) ≤ 4 * b ^ (n + 2)) : a ^ n * (a - b) < b ^ (n + 1) := by
  by_cases hab : a ≤ b
  · rw [Nat.sub_eq_zero_of_le hab, Nat.mul_zero]
    exact Nat.pow_pos hb
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have hd : b + d - b = d := by omega
    rw [hd]
    have hne' : d ≠ b := by omega
    -- 4 b d < (b+d)^2
    have key : 4 * b * d < (b + d) * (b + d) := by
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · obtain ⟨e, rfl⟩ : ∃ e, b = d + e := ⟨b - d, by omega⟩
        have he : 0 < e * e := Nat.mul_pos (by omega) (by omega)
        grind
      · obtain ⟨e, rfl⟩ : ∃ e, d = b + e := ⟨d - b, by omega⟩
        have he : 0 < e * e := Nat.mul_pos (by omega) (by omega)
        grind
    have hp : 0 < (b + d) ^ n := Nat.pow_pos ha
    have h1 : (b + d) ^ n * (4 * b * d) < (b + d) ^ n * ((b + d) * (b + d)) :=
      Nat.mul_lt_mul_of_pos_left key hp
    have h2 : (b + d) ^ (n + 2) = (b + d) ^ n * ((b + d) * (b + d)) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    have h3 : b ^ (n + 2) = b ^ (n + 1) * b := Nat.pow_succ ..
    have h4 : (4 * b) * ((b + d) ^ n * d) < (4 * b) * b ^ (n + 1) := by
      calc (4 * b) * ((b + d) ^ n * d) = (b + d) ^ n * (4 * b * d) := by
            ac_rfl
        _ < (b + d) ^ (n + 2) := by rw [h2]; exact h1
        _ ≤ 4 * b ^ (n + 2) := h
        _ = (4 * b) * b ^ (n + 1) := by
            rw [h3]; ac_rfl
    exact Nat.lt_of_mul_lt_mul_left h4

/-- Finite binary prefix trees. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

def Tree.leaves : Tree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

/-- Every root-to-leaf cost is at most `b` (edge costs `c₁ ≤ c₂`). -/
def Tree.Fits (c1 c2 : Nat) : Nat → Tree → Prop
  | _, .leaf => True
  | b, .node l r => c2 ≤ b ∧ l.Fits c1 c2 (b - c1) ∧ r.Fits c1 c2 (b - c2)

/-- The finite-horizon dynamic program, with explicit recursion fuel. -/
def dp (c1 c2 : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | f + 1, b => if c2 ≤ b then dp c1 c2 f (b - c1) + dp c1 c2 f (b - c2) else 1

theorem dp_pos (c1 c2 : Nat) : ∀ f b, 1 ≤ dp c1 c2 f b := by
  intro f
  induction f with
  | zero => intro b; exact Nat.le_refl 1
  | succ f ih =>
    intro b; simp only [dp]; split
    · have := ih (b - c1); omega
    · exact Nat.le_refl 1

/-- Upper bound: no feasible tree beats the DP value. -/
theorem dp_upper (c1 c2 : Nat) (h1 : 1 ≤ c1) (h12 : c1 ≤ c2) (t : Tree) :
    ∀ f b, b ≤ f → t.Fits c1 c2 b → t.leaves ≤ dp c1 c2 f b := by
  induction t with
  | leaf => intro f b _ _; exact dp_pos c1 c2 f b
  | node l r ihl ihr =>
    intro f b hf ht
    obtain ⟨hc, hl, hr⟩ := ht
    cases f with
    | zero => omega
    | succ f =>
      have e1 := ihl f (b - c1) (by omega) hl
      have e2 := ihr f (b - c2) (by omega) hr
      simp only [dp, Tree.leaves, hc, ↓reduceIte]
      omega

/-- Attainment: some feasible tree has exactly the DP number of leaves. -/
theorem dp_attained (c1 c2 : Nat) :
    ∀ f b, ∃ t : Tree, t.Fits c1 c2 b ∧ t.leaves = dp c1 c2 f b := by
  intro f
  induction f with
  | zero => intro b; exact ⟨.leaf, trivial, rfl⟩
  | succ f ih =>
    intro b
    by_cases hc : c2 ≤ b
    · obtain ⟨l, hl, el⟩ := ih (b - c1)
      obtain ⟨r, hr, er⟩ := ih (b - c2)
      exact ⟨.node l r, ⟨hc, hl, hr⟩, by simp only [Tree.leaves, dp, hc, ↓reduceIte, el, er]⟩
    · exact ⟨.leaf, trivial, by simp only [Tree.leaves, dp, hc, ↓reduceIte]⟩

/-! ## Problem 4: window-coalesced waves -/

/-- `⌈h/W⌉`. -/
def cdiv (h W : Nat) : Nat := (h + W - 1) / W

/-- Number of waves for a list of layer sizes. -/
def waves (W : Nat) : List Nat → Nat
  | [] => 0
  | h :: hs => cdiv h W + waves W hs

theorem cdiv_mul_le (h W : Nat) : W * cdiv h W ≤ h + W - 1 := Nat.mul_div_le _ _

/-- `W·N ≤ E + R(W-1)`: total work plus per-layer rounding loss. -/
theorem waves_le (W : Nat) (hW : 1 ≤ W) (hs : List Nat) :
    W * waves W hs ≤ hs.sum + hs.length * (W - 1) := by
  induction hs with
  | nil => simp [waves]
  | cons h hs ih =>
    have := cdiv_mul_le h W
    simp only [waves, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

/-- The `2 - 1/W` competitive bound: if `D` waves suffice offline (`R ≤ D`, `E ≤ W·D`),
    then `W·N ≤ (2W-1)·D`. -/
theorem competitive_upper (W D : Nat) (hW : 1 ≤ W) (hs : List Nat)
    (hR : hs.length ≤ D) (hE : hs.sum ≤ W * D) :
    W * waves W hs ≤ (2 * W - 1) * D := by
  have h1 := waves_le W hW hs
  have h2 : hs.length * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right _ hR
  have h3 : (2 * W - 1) * D = W * D + D * (W - 1) := by
    obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
    have e1 : 2 * (w + 1) - 1 = (w + 1) + w := by omega
    have e2 : w + 1 - 1 = w := by omega
    rw [e1, e2, Nat.add_mul, Nat.mul_comm w D]
  omega

/-- Tight witness layers: `W-1` layers of size `W+1`, then one of size `1`. -/
def witness (W : Nat) : List Nat := List.replicate (W - 1) (W + 1) ++ [1]

/-- For `2 ≤ W ≤ 8` the witness has `W` layers, `W²` events and `2W-1` waves. -/
theorem witness_tight : ∀ W, W < 9 → 2 ≤ W →
    (witness W).length = W ∧ (witness W).sum = W * W ∧ waves W (witness W) = 2 * W - 1 := by
  decide

/-- Per-layer inequality behind the Gini bound: with `d = 2W`, `e = 2 - g`, a layer needing
    `k+1` waves (`k ≥ 1`) obeys `k (d+e)² ≤ (kd+e)²` once `e² ≤ k d²`. -/
theorem gini_layer (k d e : Int) (hk : 1 ≤ k) (h : e * e ≤ k * (d * d)) :
    k * ((d + e) * (d + e)) ≤ (k * d + e) * (k * d + e) := by
  have h1 : 0 ≤ (k - 1) * (k * (d * d) - e * e) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : (k * d + e) * (k * d + e) - k * ((d + e) * (d + e))
      = (k - 1) * (k * (d * d) - e * e) := by grind
  omega

end Eim1

#print axioms Eim1.two_level_crossover
#print axioms Eim1.two_level_crossover_m
#print axioms Eim1.fifo_conservation
#print axioms Eim1.fifo_conservation_drained
#print axioms Eim1.occ_all_ones_iff
#print axioms Eim1.root_identity
#print axioms Eim1.Pk_neg_of_pow_le
#print axioms Eim1.dp_upper
#print axioms Eim1.dp_attained
#print axioms Eim1.waves_le
#print axioms Eim1.competitive_upper
#print axioms Eim1.witness_tight
#print axioms Eim1.gini_layer
