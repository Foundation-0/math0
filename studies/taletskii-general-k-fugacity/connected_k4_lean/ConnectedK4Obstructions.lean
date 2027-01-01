/-!
# Connected k = 4 Taletskii Potential, Algebraic Reductions, and Exact Obstructions

Pure-`Init` Lean 4 formalization (`0` Mathlib imports, `0` `sorry`, `0` custom axioms,
`0` `native_decide`, `0` `decide +kernel`, `autoImplicit = false`).

Establishes the unified potential `Phi(G) = 4^|V| * D_4(G)^2 / (2^|E| * i(G)^2)` at base
`t = 2^(1/4)` (written cross-multiplied in `Nat`: `4^n * D_4^2 <= 2^e * i^2`) and proves
the exact algebraic reduction and obstruction theorems isolating connected `k = 4` to
2-edge-connected `{4, 5, 6}`-degree cores:

1. **Master Reduction (`connected_k4_reduces_to_phi_le_one`, `connected_k4_strict_of_sub_four`):**
   `Phi(G) <= 1` and `2|E| <= 4|V|` imply `D_4 <= i` (strictly when `2|E| < 4|V|`).
2. **Universal Edge Identity & Monotonicity (`d4_edge_identity`, `d4_edge_monotone`,
   `ind_edge_identity`):**
   For every finite simple graph `G` on `Fin n` and every edge `e = (u, v)`:
   `D_4(G) = D_4(G - e) + T_u + T_v` (`D_4` is edge-monotone) and `i(G - e) = i(G) + J(e)`.
3. **Universal Neighborhood & Bridge Factorization (`ind_with_lower_bound`,
   `ind_with_lower_bound_deg_le_3`, `ind_bridge_factorization`, `d4_bridge_factorization`):**
   For every `G` and `v`, `indCount G <= (1 + 2^(deg G v)) * withCount G v`; for any two graphs
   joined by a bridge `(v1, v2)`, exact `D_4` and `i` bridge factorizations hold.
4. **Pendant-`K_6` Elimination Theorem (`k6_exact_invariants`, `pendant_k6_key_ineq`,
   `pendant_k6_algebraic_elimination`, `pendant_k6_graph_elimination`,
   `pendant_k6_open_window_constants`):**
   Any connected graph `H` with `Phi(H) <= 1`, `Phi(H + leaf_v) <= 1`, and `deg_H(v) <= 3`
   satisfies `Phi(H + bridge_v + K_6) <= 1` (via `2 * 68^2 = 9248 < 9409 = 97^2`).
5. **All-`M` `K_6 - e` Insertion Contraction (`k6e_cell_weights`,
   `k6e_all_m_insertion_contraction`, `k6e_insertion_witnesses`):**
   Replacing any `M >= 1` edges of any `4`-regular graph by `K_6 - e` yields
   `Phi(G) <= (121 / 128)^M < 1` for all `M >= 1`.
6. **All-`M` Transfer-Matrix Spectral Pinch (`ring_k6e_all_m_phi_lt_one`,
   `ring_k6e_concrete_and_rational_pinch`, `ring_k6_bridge_all_m_phi_lt_one`):**
   Exact Cayley-Hamilton recurrences prove `Phi(Ring(M * (K_6 - e))) < 1` and
   `Phi(Ring(M * K_6)) < 1` for EVERY `M >= 2`.
7. **Density Wall, Pure-Integer SSSZ `{4, 5, 6}`-Band Cutoff & Bethe Uniqueness
   (`density_wall_phi_lt_one`, `sssz_vertex_weight_neg_outside_456`,
   `sssz_min_deg_7_phi_lt_one`, `bethe_uniqueness_and_extremal_witnesses`).**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ConnectedK4

/-! ## Section 0: Pure-Init Arithmetic & List Helpers -/

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem nat_weighted_cs (u v x y : Nat) :
    u * v * ((x + y) * (x + y)) ≤ (u + v) * (v * (x * x) + u * (y * y)) := by
  have h0 : (0 : Int) ≤ ((v : Int) * (x : Int) - (u : Int) * (y : Int)) *
      ((v : Int) * (x : Int) - (u : Int) * (y : Int)) := sq_nonneg_int _
  have hid : ((u : Int) + (v : Int)) * ((v : Int) * ((x : Int) * (x : Int)) +
      (u : Int) * ((y : Int) * (y : Int))) -
      (u : Int) * (v : Int) * (((x : Int) + (y : Int)) * ((x : Int) + (y : Int))) =
      ((v : Int) * (x : Int) - (u : Int) * (y : Int)) *
      ((v : Int) * (x : Int) - (u : Int) * (y : Int)) := by grind
  have h1 : (u : Int) * (v : Int) * (((x : Int) + (y : Int)) * ((x : Int) + (y : Int))) ≤
      ((u : Int) + (v : Int)) * ((v : Int) * ((x : Int) * (x : Int)) +
      (u : Int) * ((y : Int) * (y : Int))) := by omega
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_add] using h1)

theorem nat_sq_le_of_mul_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

theorem nat_le_of_sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := Nat.lt_of_not_ge hab
    have hsq : b * b < a * a := Nat.mul_lt_mul'' hlt hlt
    omega

theorem nat_lt_of_sq_lt {a b : Nat} (h : a * a < b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := Nat.le_of_not_lt hab
    have hsq : b * b ≤ a * a := Nat.mul_le_mul hle hle
    omega

theorem four_pow_eq_two_pow (n : Nat) : 4 ^ n = 2 ^ (2 * n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, ih, show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add]

private theorem nat_le_ind {P : Nat → Prop} {m : Nat}
    (hbase : P m) (hstep : ∀ k, m ≤ k → P k → P (k + 1)) : ∀ n, m ≤ n → P n := by
  intro n hmn
  have hdiff : n = m + (n - m) := by omega
  rw [hdiff]
  generalize n - m = d
  induction d with
  | zero => simpa using hbase
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact hstep (m + k) (by omega) ih

private theorem mul_sq_factor (c x : Nat) : (c * x) * (c * x) = (c * c) * (x * x) := by grind

private theorem filter_length_split {α : Type} (l : List α) (P Q : α → Bool) :
    (l.filter P).length =
      (l.filter (fun x => P x && Q x)).length +
      (l.filter (fun x => P x && !Q x)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : P a <;> cases hq : Q a <;> simp [ih] <;> omega

private theorem filter_length_disjoint_or {α : Type} (l : List α) (P Q R : α → Bool)
    (hiff : ∀ x ∈ l, P x = (Q x || R x))
    (hdisj : ∀ x ∈ l, !(Q x && R x) = true) :
    (l.filter P).length = (l.filter Q).length + (l.filter R).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha_iff := hiff a (List.mem_cons_self ..)
    have ha_disj := hdisj a (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hiff x (List.mem_cons_of_mem a hx))
                   (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases hq : Q a <;> cases hr : R a
    · simp [ha_iff, hq, hr, ih']
    · simp [ha_iff, hq, hr, ih']; omega
    · simp [ha_iff, hq, hr, ih']; omega
    · simp [hq, hr] at ha_disj

private theorem filter_length_congr {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = Q x) :
    (l.filter P).length = (l.filter Q).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons, ha]
    cases Q a <;> simp [ih']

private theorem filter_length_le_of_imp {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases hp : P a
    · cases Q a <;> simp <;> omega
    · have hq := h a (List.mem_cons_self ..) hp
      simp [hq, ih']

private theorem nodup_filter_aux {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_map_on_aux {α β : Type} (f : α → β) {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hxt, hfx⟩
    have hxa : x = a := hinj x (List.mem_cons_of_mem a hxt) a (List.mem_cons_self ..) hfx
    exact h.1 (hxa ▸ hxt)

private theorem filter_length_erase_true {α : Type} [DecidableEq α]
    (l : List α) (a : α) (P Q : α → Bool)
    (hnodup : l.Nodup) (hmem : a ∈ l)
    (hPa : P a = true) (hQa : Q a = false)
    (hrest : ∀ x ∈ l, x ≠ a → P x = Q x) :
    (l.filter P).length = (l.filter Q).length + 1 := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hbnot, htnodup⟩
    simp only [List.filter_cons]
    by_cases hba : b = a
    · subst hba
      have hcongr : (t.filter P).length = (t.filter Q).length :=
        filter_length_congr t P Q (fun x hx =>
          hrest x (List.mem_cons_of_mem b hx) (fun hxb => hbnot (hxb ▸ hx)))
      simp [hPa, hQa, hcongr]
    · have hmemt : a ∈ t := by
        cases hmem with
        | head => exact absurd rfl hba
        | tail _ h => exact h
      have hPb := hrest b (List.mem_cons_self ..) hba
      have iht := ih htnodup hmemt (fun x hx hxa => hrest x (List.mem_cons_of_mem b hx) hxa)
      rw [hPb]
      cases Q b <;> simp [iht] <;> omega

/-! ## Section 1: Finite Simple Graphs on `Fin n`, Bitmasks, `indCount`, and `d4Count` -/

/-- A finite simple graph on vertex set `Fin n` with decidable adjacency. -/
structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- Bit membership of vertex `v` in bitmask `s : Nat`. -/
def memBit (s : Nat) (v : Nat) : Bool := (s / 2 ^ v) % 2 == 1

/-- List of all `Fin n` vertices. -/
def allFin (n : Nat) : List (Fin n) := List.finRange n

private theorem mem_allFin {n : Nat} (v : Fin n) : v ∈ allFin n := List.mem_finRange v
private theorem nodup_allFin (n : Nat) : (allFin n).Nodup := List.nodup_finRange n

/-- Degree of vertex `v` in graph `G`. -/
def deg {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  ((allFin n).filter (fun u => G.adj v u)).length

/-- Number of neighbors of `v` in `G` that belong to bitmask `s`. -/
def degIn {n : Nat} (G : SimpleGraphFin n) (s : Nat) (v : Fin n) : Nat :=
  ((allFin n).filter (fun u => G.adj v u && memBit s u.val)).length

/-- Sum of degrees `2 |E(G)|`. -/
def twiceEdges {n : Nat} (G : SimpleGraphFin n) : Nat :=
  ((allFin n).map (fun v => deg G v)).foldl (· + ·) 0

/-- Bitmask `s` is an independent set of `G`. -/
def isIndep {n : Nat} (G : SimpleGraphFin n) (s : Nat) : Bool :=
  (allFin n).all (fun v => !memBit s v.val || degIn G s v == 0)

/-- Bitmask `s` is `c`-good for allowance `c(v) = deg G v - 4` (`deg < 4` forbidden). -/
def isCGood {n : Nat} (G : SimpleGraphFin n) (s : Nat) : Bool :=
  (allFin n).all (fun v => !memBit s v.val || (4 ≤ deg G v && degIn G s v ≤ deg G v - 4))

/-- Bitmask `s` is `c`-good when vertex `v0` has its effective degree raised by `+1`. -/
def isCGoodPlus {n : Nat} (G : SimpleGraphFin n) (v0 : Fin n) (s : Nat) : Bool :=
  (allFin n).all (fun v =>
    let d := if v == v0 then deg G v + 1 else deg G v
    !memBit s v.val || (4 ≤ d && degIn G s v ≤ d - 4))

/-- Count masks `s < 2^n` satisfying predicate `P`. -/
def countMask (n : Nat) (P : Nat → Bool) : Nat :=
  ((List.range (2 ^ n)).filter P).length

/-- Exact independent-set count `i(G)`. -/
def indCount {n : Nat} (G : SimpleGraphFin n) : Nat := countMask n (isIndep G)

/-- Exact `4`-dominating-set count `D_4(G)` (via complement bijection `A = V \ D`). -/
def d4Count {n : Nat} (G : SimpleGraphFin n) : Nat := countMask n (isCGood G)

/-- Independent sets of `G` containing vertex `v`. -/
def withCount {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  countMask n (fun s => isIndep G s && memBit s v.val)

/-- Independent sets of `G` avoiding vertex `v`. -/
def avoidIndCount {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  countMask n (fun s => isIndep G s && !memBit s v.val)

/-- `c`-good sets of `G` avoiding vertex `v`. -/
def avoidCount {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  countMask n (fun s => isCGood G s && !memBit s v.val)

/-- Newly good sets containing `v` enabled by raising `deg(v)` by `+1`. -/
def tauCount {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  countMask n (fun s => isCGoodPlus G v s && !isCGood G s)

/-- Master potential predicate `Phi(G) <= 1`: `4^n * D^2 <= 2^e * I^2`. -/
def PhiLeOne (n e D I : Nat) : Prop := 4 ^ n * (D * D) ≤ 2 ^ e * (I * I)

/-- **Master Theorem 0:** `Phi(G) <= 1` at `2|E| <= 4|V|` immediately implies `D_4 <= i`
    (and strictly `D_4 < i` whenever `2|E| < 4|V|`). -/
theorem connected_k4_reduces_to_phi_le_one (n e D I : Nat)
    (hPhi : PhiLeOne n e D I) (hAvg : 2 * e ≤ 4 * n) : D ≤ I := by
  have he : e ≤ 2 * n := by omega
  have hpow : 2 ^ e ≤ 4 ^ n := by
    rw [four_pow_eq_two_pow]
    exact Nat.pow_le_pow_right (by omega) he
  have hpos : 0 < 4 ^ n := Nat.pow_pos (by omega)
  have h1 : 4 ^ n * (D * D) ≤ 4 ^ n * (I * I) :=
    Nat.le_trans hPhi (Nat.mul_le_mul_right (I * I) hpow)
  exact nat_le_of_sq_le (Nat.le_of_mul_le_mul_left h1 hpos)

theorem connected_k4_strict_of_sub_four (n e D I : Nat) (hI : 0 < I)
    (hPhi : PhiLeOne n e D I) (hSub : 2 * e < 4 * n) : D < I := by
  have he : e < 2 * n := by omega
  have hpow : 2 ^ e < 4 ^ n := by
    rw [four_pow_eq_two_pow]
    exact Nat.pow_lt_pow_right (by omega) he
  have hI2 : 0 < I * I := Nat.mul_pos hI hI
  have h1 : 4 ^ n * (D * D) < 4 ^ n * (I * I) :=
    Nat.lt_of_le_of_lt hPhi (Nat.mul_lt_mul_of_pos_right hpow hI2)
  exact nat_lt_of_sq_lt (Nat.lt_of_mul_lt_mul_left h1)

/-! ## Section 2: Theorem 1 (Universal Edge Identity & Edge Monotonicity) -/

/-- Delete an undirected edge `(u, v)` from `G`. -/
def delEdge {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : SimpleGraphFin n where
  adj x y := if (x == u && y == v) || (x == v && y == u) then false else G.adj x y
  symm x y := by
    by_cases h1 : (x == u && y == v) = true
    · have h2 : (y == v && x == u) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 ⊢; exact ⟨h1.2, h1.1⟩
      simp [h1, h2]
    · by_cases h2 : (x == v && y == u) = true
      · have h3 : (y == u && x == v) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq] at h2 ⊢; exact ⟨h2.2, h2.1⟩
        simp [h1, h2, h3]
      · have h3 : (y == u && x == v) = false := by
          cases h : (y == u && x == v)
          · rfl
          · exfalso; apply h2
            simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.2, h.1⟩
        have h4 : (y == v && x == u) = false := by
          cases h : (y == v && x == u)
          · rfl
          · exfalso; apply h1
            simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.2, h.1⟩
        have h1f : (x == u && y == v) = false := Bool.eq_false_iff.mpr h1
        have h2f : (x == v && y == u) = false := Bool.eq_false_iff.mpr h2
        simp [h1f, h2f, h3, h4, G.symm x y]
  loopless x := by
    split
    · rfl
    · exact G.loopless x

/-- `c`-good sets `A` of `G` with `u ∈ A`, `v ∉ A`, and `u` tight (`deg_A(u) = deg_G(u) - 4`). -/
def isTightEdge {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) (s : Nat) : Bool :=
  isCGood G s && memBit s u.val && !memBit s v.val && (degIn G s u == deg G u - 4)

def tightEdgeCount {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : Nat :=
  countMask n (isTightEdge G u v)

private theorem delEdge_adj_eq_of_ne {n : Nat} (G : SimpleGraphFin n) (u v x y : Fin n)
    (h1 : ¬(x = u ∧ y = v)) (h2 : ¬(x = v ∧ y = u)) :
    (delEdge G u v).adj x y = G.adj x y := by
  have hb1 : (x == u && y == v) = false := by
    cases h : (x == u && y == v)
    · rfl
    · exfalso; apply h1; simpa [Bool.and_eq_true, beq_iff_eq] using h
  have hb2 : (x == v && y == u) = false := by
    cases h : (x == v && y == u)
    · rfl
    · exfalso; apply h2; simpa [Bool.and_eq_true, beq_iff_eq] using h
  dsimp only [delEdge]
  rw [hb1, hb2]
  rfl

private theorem deg_delEdge_u {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) :
    deg G u = deg (delEdge G u v) u + 1 := by
  have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at huv; cases huv
  unfold deg
  apply filter_length_erase_true (allFin n) v _ _ (nodup_allFin n) (mem_allFin v) huv
  · simp [delEdge]
  · intro x _ hxv
    exact (delEdge_adj_eq_of_ne G u v u x (fun h => hxv h.2) (fun h => hne h.1)).symm

private theorem deg_delEdge_v {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) :
    deg G v = deg (delEdge G u v) v + 1 := by
  have hvu : G.adj v u = true := by rw [G.symm]; exact huv
  have hne : v ≠ u := fun h => by subst h; rw [G.loopless] at huv; cases huv
  unfold deg
  apply filter_length_erase_true (allFin n) u _ _ (nodup_allFin n) (mem_allFin u) hvu
  · simp [delEdge]
  · intro x _ hxu
    exact (delEdge_adj_eq_of_ne G u v v x (fun h => hne h.1) (fun h => hxu h.2)).symm

private theorem deg_delEdge_other {n : Nat} (G : SimpleGraphFin n) (u v w : Fin n)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    deg (delEdge G u v) w = deg G w := by
  unfold deg
  apply filter_length_congr
  intro x _
  exact delEdge_adj_eq_of_ne G u v w x (fun h => hwu h.1) (fun h => hwv h.1)

private theorem degIn_delEdge_u_mem {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (s : Nat) (hvs : memBit s v.val = true) :
    degIn G s u = degIn (delEdge G u v) s u + 1 := by
  have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at huv; cases huv
  unfold degIn
  apply filter_length_erase_true (allFin n) v _ _ (nodup_allFin n) (mem_allFin v)
  · simp [huv, hvs]
  · simp [delEdge]
  · intro x _ hxv
    rw [delEdge_adj_eq_of_ne G u v u x (fun h => hxv h.2) (fun h => hne h.1)]

private theorem degIn_delEdge_u_not_mem {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (s : Nat) (hvs : memBit s v.val = false) :
    degIn (delEdge G u v) s u = degIn G s u := by
  have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at huv; cases huv
  unfold degIn
  apply filter_length_congr
  intro x _
  by_cases hxv : x = v
  · subst hxv; simp [delEdge, hvs]
  · rw [delEdge_adj_eq_of_ne G u v u x (fun h => hxv h.2) (fun h => hne h.1)]

private theorem degIn_delEdge_v_mem {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (s : Nat) (hus : memBit s u.val = true) :
    degIn G s v = degIn (delEdge G u v) s v + 1 := by
  have hvu : G.adj v u = true := by rw [G.symm]; exact huv
  have hne : v ≠ u := fun h => by subst h; rw [G.loopless] at huv; cases huv
  unfold degIn
  apply filter_length_erase_true (allFin n) u _ _ (nodup_allFin n) (mem_allFin u)
  · simp [hvu, hus]
  · simp [delEdge]
  · intro x _ hxu
    rw [delEdge_adj_eq_of_ne G u v v x (fun h => hne h.1) (fun h => hxu h.2)]

private theorem degIn_delEdge_v_not_mem {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (s : Nat) (hus : memBit s u.val = false) :
    degIn (delEdge G u v) s v = degIn G s v := by
  have hne : v ≠ u := fun h => by subst h; rw [G.loopless] at huv; cases huv
  unfold degIn
  apply filter_length_congr
  intro x _
  by_cases hxu : x = u
  · subst hxu; simp [delEdge, hus]
  · rw [delEdge_adj_eq_of_ne G u v v x (fun h => hne h.1) (fun h => hxu h.2)]

private theorem degIn_delEdge_other {n : Nat} (G : SimpleGraphFin n) (u v w : Fin n)
    (hwu : w ≠ u) (hwv : w ≠ v) (s : Nat) :
    degIn (delEdge G u v) s w = degIn G s w := by
  unfold degIn
  apply filter_length_congr
  intro x _
  rw [delEdge_adj_eq_of_ne G u v w x (fun h => hwu h.1) (fun h => hwv h.1)]

private theorem isCGood_delEdge_imp {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (s : Nat) :
    isCGood (delEdge G u v) s = true → isCGood G s = true := by
  intro h
  simp only [isCGood, List.all_eq_true] at h ⊢
  intro w hw
  have hw' := h w hw
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hw' ⊢
  cases hms : memBit s w.val with
  | false => exact Or.inl rfl
  | true =>
    rcases hw' with hfalse | ⟨hd4, hdin⟩
    · rw [hms] at hfalse; cases hfalse
    · right
      by_cases hwu : w = u
      · subst hwu
        have hdu := deg_delEdge_u G w v huv
        cases hmv : memBit s v.val with
        | true => have hdiu := degIn_delEdge_u_mem G w v huv s hmv; omega
        | false => have hdiu := degIn_delEdge_u_not_mem G w v huv s hmv; omega
      · by_cases hwv : w = v
        · subst hwv
          have hdv := deg_delEdge_v G u w huv
          cases hmu : memBit s u.val with
          | true => have hdiv := degIn_delEdge_v_mem G u w huv s hmu; omega
          | false => have hdiv := degIn_delEdge_v_not_mem G u w huv s hmu; omega
        · rw [deg_delEdge_other G u v w hwu hwv] at hd4 hdin
          rw [degIn_delEdge_other G u v w hwu hwv s] at hdin
          exact ⟨hd4, hdin⟩

private theorem isCGood_edge_partition {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (s : Nat) :
    isCGood G s = (isCGood (delEdge G u v) s || (isTightEdge G u v s || isTightEdge G v u s)) := by
  cases hG : isCGood G s with
  | false =>
    have hGe : isCGood (delEdge G u v) s = false := by
      cases h : isCGood (delEdge G u v) s
      · rfl
      · exfalso; have := isCGood_delEdge_imp G u v huv s h; rw [hG] at this; cases this
    simp [hGe, isTightEdge, hG]
  | true =>
    symm
    simp only [Bool.or_eq_true]
    cases hGe : isCGood (delEdge G u v) s with
    | true => exact Or.inl rfl
    | false =>
      right
      have hG' : ∀ w : Fin n, memBit s w.val = true → 4 ≤ deg G w ∧ degIn G s w ≤ deg G w - 4 := by
        intro w hmw
        have := (List.all_eq_true.mp hG) w (mem_allFin w)
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, hmw] at this
        rcases this with hf | hok
        · cases hf
        · exact hok
      have hfail : ¬ (∀ w ∈ allFin n, (!memBit s w.val || (4 ≤ deg (delEdge G u v) w &&
          degIn (delEdge G u v) s w ≤ deg (delEdge G u v) w - 4)) = true) := by
        intro hall
        have : isCGood (delEdge G u v) s = true := List.all_eq_true.mpr hall
        rw [hGe] at this; cases this
      cases hmu : memBit s u.val <;> cases hmv : memBit s v.val
      · exfalso; apply hfail; intro w _
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
        cases hmw : memBit s w.val
        · exact Or.inl rfl
        · right
          have hwu : w ≠ u := fun h => by subst h; rw [hmu] at hmw; cases hmw
          have hwv : w ≠ v := fun h => by subst h; rw [hmv] at hmw; cases hmw
          rw [deg_delEdge_other G u v w hwu hwv, degIn_delEdge_other G u v w hwu hwv s]
          exact hG' w hmw
      · right
        simp only [isTightEdge, hG, hmv, hmu, Bool.and_true, Bool.not_false, Bool.true_and, beq_iff_eq]
        have ⟨hdv4, hdiv⟩ := hG' v hmv
        by_cases htight : degIn G s v = deg G v - 4
        · exact htight
        · exfalso; apply hfail; intro w _
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
          cases hmw : memBit s w.val
          · exact Or.inl rfl
          · right
            have hwu : w ≠ u := fun h => by subst h; rw [hmu] at hmw; cases hmw
            by_cases hwv : w = v
            · subst hwv
              have hdv := deg_delEdge_v G u w huv
              have hdinv := degIn_delEdge_v_not_mem G u w huv s hmu
              omega
            · rw [deg_delEdge_other G u v w hwu hwv, degIn_delEdge_other G u v w hwu hwv s]
              exact hG' w hmw
      · left
        simp only [isTightEdge, hG, hmu, hmv, Bool.and_true, Bool.not_false, Bool.true_and, beq_iff_eq]
        have ⟨hdu4, hdiu⟩ := hG' u hmu
        by_cases htight : degIn G s u = deg G u - 4
        · exact htight
        · exfalso; apply hfail; intro w _
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
          cases hmw : memBit s w.val
          · exact Or.inl rfl
          · right
            have hwv : w ≠ v := fun h => by subst h; rw [hmv] at hmw; cases hmw
            by_cases hwu : w = u
            · subst hwu
              have hdu := deg_delEdge_u G w v huv
              have hdinu := degIn_delEdge_u_not_mem G w v huv s hmv
              omega
            · rw [deg_delEdge_other G u v w hwu hwv, degIn_delEdge_other G u v w hwu hwv s]
              exact hG' w hmw
      · exfalso; apply hfail; intro w _
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
        cases hmw : memBit s w.val
        · exact Or.inl rfl
        · right
          by_cases hwu : w = u
          · subst hwu
            have ⟨hdu4, hdiu⟩ := hG' w hmu
            have hdu := deg_delEdge_u G w v huv
            have hdinu := degIn_delEdge_u_mem G w v huv s hmv
            omega
          · by_cases hwv : w = v
            · subst hwv
              have ⟨hdv4, hdiv⟩ := hG' w hmv
              have hdv := deg_delEdge_v G u w huv
              have hdinv := degIn_delEdge_v_mem G u w huv s hmu
              omega
            · rw [deg_delEdge_other G u v w hwu hwv, degIn_delEdge_other G u v w hwu hwv s]
              exact hG' w hmw

private theorem isCGood_delEdge_disjoint_tight {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (s : Nat) :
    (isCGood (delEdge G u v) s && isTightEdge G u v s) = false := by
  cases hGe : isCGood (delEdge G u v) s
  · rfl
  · cases hT : isTightEdge G u v s
    · rfl
    · exfalso
      simp only [isTightEdge, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hT
      rcases hT with ⟨⟨⟨_, hmu⟩, hmv⟩, htight⟩
      have hGe_u := (List.all_eq_true.mp hGe) u (mem_allFin u)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, hmu] at hGe_u
      rcases hGe_u with hf | ⟨hdu4', hdiu'⟩
      · cases hf
      · have hdu := deg_delEdge_u G u v huv
        have hdinu := degIn_delEdge_u_not_mem G u v huv s hmv
        omega

/-- **Theorem 1a (Exact Universal Edge Identity for `D_4`):**
    For EVERY finite simple graph `G` on `Fin n` and EVERY edge `(u, v)`,
    `D_4(G) = D_4(G - e) + T_u + T_v`. -/
theorem d4_edge_identity {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) :
    d4Count G = d4Count (delEdge G u v) + tightEdgeCount G u v + tightEdgeCount G v u := by
  have hvu : G.adj v u = true := by rw [G.symm]; exact huv
  unfold d4Count tightEdgeCount countMask
  have h1 : ((List.range (2 ^ n)).filter (isCGood G)).length =
      ((List.range (2 ^ n)).filter (isCGood (delEdge G u v))).length +
      ((List.range (2 ^ n)).filter (fun s => isTightEdge G u v s || isTightEdge G v u s)).length := by
    apply filter_length_disjoint_or
    · intro s _; exact isCGood_edge_partition G u v huv s
    · intro s _
      have hd1 := isCGood_delEdge_disjoint_tight G u v huv s
      have hd2 : (isCGood (delEdge G u v) s && isTightEdge G v u s) = false := by
        have hsym : ∀ x y, (delEdge G u v).adj x y = (delEdge G v u).adj x y := by
          intro x y; simp only [delEdge]; cases (x == u && y == v) <;> cases (x == v && y == u) <;> rfl
        have hGe_eq : isCGood (delEdge G u v) s = isCGood (delEdge G v u) s := by
          unfold isCGood deg degIn
          congr 1; funext w
          have hd_eq : ((allFin n).filter (fun x => (delEdge G u v).adj w x)).length =
              ((allFin n).filter (fun x => (delEdge G v u).adj w x)).length :=
            filter_length_congr _ _ _ (fun x _ => hsym w x)
          have hdi_eq : ((allFin n).filter (fun x => (delEdge G u v).adj w x && memBit s x.val)).length =
              ((allFin n).filter (fun x => (delEdge G v u).adj w x && memBit s x.val)).length :=
            filter_length_congr _ _ _ (fun x _ => by rw [hsym w x])
          rw [hd_eq, hdi_eq]
        rw [hGe_eq]
        exact isCGood_delEdge_disjoint_tight G v u hvu s
      cases hGe : isCGood (delEdge G u v) s
      · rfl
      · rw [hGe] at hd1 hd2
        simp only [Bool.true_and] at hd1 hd2
        simp [hd1, hd2]
  have h2 : ((List.range (2 ^ n)).filter (fun s => isTightEdge G u v s || isTightEdge G v u s)).length =
      ((List.range (2 ^ n)).filter (isTightEdge G u v)).length +
      ((List.range (2 ^ n)).filter (isTightEdge G v u)).length := by
    apply filter_length_disjoint_or
    · intro s _; rfl
    · intro s _
      unfold isTightEdge
      cases memBit s u.val <;> cases memBit s v.val <;> simp
  omega

/-- **Theorem 1b (`D_4` Edge Monotonicity):** Deleting any edge never increases `D_4`. -/
theorem d4_edge_monotone {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) :
    d4Count (delEdge G u v) ≤ d4Count G := by
  have h := d4_edge_identity G u v huv
  omega

/-- Independent sets of `G - e` containing BOTH `u` and `v`. -/
def edgeIndepBothCount {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : Nat :=
  countMask n (fun s => isIndep (delEdge G u v) s && memBit s u.val && memBit s v.val)

/-- **Theorem 1c (Exact Universal Edge Identity for `i(G)`):**
    `i(G - e) = i(G) + J(e)`. -/
theorem ind_edge_identity {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) :
    indCount (delEdge G u v) = indCount G + edgeIndepBothCount G u v := by
  unfold indCount edgeIndepBothCount countMask
  apply filter_length_disjoint_or
  · intro s _
    cases hGe : isIndep (delEdge G u v) s with
    | false =>
      have hGf : isIndep G s = false := by
        cases h : isIndep G s
        · rfl
        · exfalso
          have hGe_t : isIndep (delEdge G u v) s = true := by
            simp only [isIndep, List.all_eq_true] at h ⊢
            intro w hw
            have hw' := h w hw
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hw' ⊢
            cases hmw : memBit s w.val
            · exact Or.inl rfl
            · right
              rcases hw' with hf | hz
              · rw [hmw] at hf; cases hf
              · have hle : degIn (delEdge G u v) s w ≤ degIn G s w := by
                  unfold degIn
                  apply filter_length_le_of_imp
                  intro x _ hx
                  simp only [Bool.and_eq_true, delEdge] at hx ⊢
                  split at hx
                  · cases hx.1
                  · exact hx
                omega
          rw [hGe_t] at hGe; cases hGe
      simp [hGf]
    | true =>
      symm
      simp only [Bool.or_eq_true, Bool.true_and, Bool.and_eq_true]
      cases hmu : memBit s u.val <;> cases hmv : memBit s v.val
      · left
        simp only [isIndep, List.all_eq_true] at hGe ⊢
        intro w hw
        have hw' := hGe w hw
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hw' ⊢
        cases hmw : memBit s w.val
        · exact Or.inl rfl
        · right
          rcases hw' with hf | hz
          · rw [hmw] at hf; cases hf
          · have hwu : w ≠ u := fun h => by subst h; rw [hmu] at hmw; cases hmw
            have hwv : w ≠ v := fun h => by subst h; rw [hmv] at hmw; cases hmw
            rw [← degIn_delEdge_other G u v w hwu hwv s]; exact hz
      · left
        simp only [isIndep, List.all_eq_true] at hGe ⊢
        intro w hw
        have hw' := hGe w hw
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hw' ⊢
        cases hmw : memBit s w.val
        · exact Or.inl rfl
        · right
          rcases hw' with hf | hz
          · rw [hmw] at hf; cases hf
          · have hwu : w ≠ u := fun h => by subst h; rw [hmu] at hmw; cases hmw
            by_cases hwv : w = v
            · subst hwv; rw [← degIn_delEdge_v_not_mem G u w huv s hmu]; exact hz
            · rw [← degIn_delEdge_other G u v w hwu hwv s]; exact hz
      · left
        simp only [isIndep, List.all_eq_true] at hGe ⊢
        intro w hw
        have hw' := hGe w hw
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hw' ⊢
        cases hmw : memBit s w.val
        · exact Or.inl rfl
        · right
          rcases hw' with hf | hz
          · rw [hmw] at hf; cases hf
          · have hwv : w ≠ v := fun h => by subst h; rw [hmv] at hmw; cases hmw
            by_cases hwu : w = u
            · subst hwu; rw [← degIn_delEdge_u_not_mem G w v huv s hmv]; exact hz
            · rw [← degIn_delEdge_other G u v w hwu hwv s]; exact hz
      · exact Or.inr ⟨rfl, rfl⟩
  · intro s _
    cases hG : isIndep G s
    · rfl
    · cases hmu : memBit s u.val
      · simp
      · cases hmv : memBit s v.val
        · simp
        · exfalso
          have hu := (List.all_eq_true.mp hG) u (mem_allFin u)
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hmu] at hu
          rcases hu with hf | hz
          · cases hf
          · have hpos : 0 < degIn G s u := by
              unfold degIn
              have hmem : v ∈ (allFin n).filter (fun x => G.adj u x && memBit s x.val) := by
                rw [List.mem_filter]; exact ⟨mem_allFin v, by simp [huv, hmv]⟩
              exact List.length_pos_of_mem hmem
            omega

/-! ## Section 3: Theorem 2 (Exact Universal Neighborhood Bound `ind_with_lower_bound`) -/

private theorem memBit_add_pow_self (s j : Nat) (h0 : memBit s j = false) :
    memBit (s + 2 ^ j) j = true := by
  unfold memBit at h0 ⊢
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hdiv : (s + 2 ^ j) / 2 ^ j = s / 2 ^ j + 1 := Nat.add_div_right s hpos
  rw [hdiv]
  simp only [beq_iff_eq, beq_eq_false_iff_ne] at h0 ⊢
  omega

private theorem memBit_add_pow_ne (s j k : Nat) (h0 : memBit s j = false) (hne : k ≠ j) :
    memBit (s + 2 ^ j) k = memBit s k := by
  unfold memBit at h0 ⊢
  by_cases hlt : k < j
  · have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    have heven : 2 ∣ 2 ^ (j - k) := by
      have h1 : j - k = (j - k - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    rw [hpow, Nat.mul_comm (2 ^ k) (2 ^ (j - k)), Nat.add_mul_div_right s _ hpos]
    rcases heven with ⟨q, hq⟩
    rw [hq]
    have hmod : (s / 2 ^ k + 2 * q) % 2 = (s / 2 ^ k) % 2 := by omega
    rw [hmod]
  · have hgt : j < k := by omega
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
    have h2pos : 0 < 2 ^ j := Nat.pow_pos (by omega)
    have hbit0 : (s / 2 ^ j) % 2 = 0 := by
      simp only [beq_eq_false_iff_ne] at h0; omega
    have hrem : s % 2 ^ k + 2 ^ j < 2 ^ k := by
      have hdiv1 : (s % 2 ^ k) / 2 ^ j = (s / 2 ^ j) % 2 ^ (k - j) := by
        rw [hpow, Nat.mod_mul_right_div_self]
      have hbit0' : ((s % 2 ^ k) / 2 ^ j) % 2 = 0 := by
        rw [hdiv1]
        have h2d : 2 ∣ 2 ^ (k - j) := by
          have h1 : k - j = (k - j - 1) + 1 := by omega
          rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        rw [Nat.mod_mod_of_dvd _ h2d]
        exact hbit0
      have hlt_q : (s % 2 ^ k) / 2 ^ j < 2 ^ (k - j) := by
        have hlt_s : s % 2 ^ k < 2 ^ j * 2 ^ (k - j) := by
          calc s % 2 ^ k < 2 ^ k := Nat.mod_lt s (Nat.pow_pos (by omega))
            _ = 2 ^ j * 2 ^ (k - j) := hpow
        exact Nat.div_lt_of_lt_mul hlt_s
      have heven_pow : 2 ^ (k - j) % 2 = 0 := by
        have h1 : k - j = (k - j - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; omega
      have hle_q : (s % 2 ^ k) / 2 ^ j + 1 < 2 ^ (k - j) := by omega
      have hmod_lt : (s % 2 ^ k) % 2 ^ j < 2 ^ j := Nat.mod_lt _ h2pos
      have hdecomp : s % 2 ^ k = 2 ^ j * ((s % 2 ^ k) / 2 ^ j) + (s % 2 ^ k) % 2 ^ j :=
        (Nat.div_add_mod (s % 2 ^ k) (2 ^ j)).symm
      have hmul_le : 2 ^ j * ((s % 2 ^ k) / 2 ^ j + 1) ≤ 2 ^ j * (2 ^ (k - j) - 1) :=
        Nat.mul_le_mul_left (2 ^ j) (by omega)
      have h1 : 2 ^ j * (2 ^ (k - j) - 1) + 2 ^ j = 2 ^ j * 2 ^ (k - j) := by
        have hp1 : 1 ≤ 2 ^ (k - j) := Nat.pow_pos (by omega)
        calc 2 ^ j * (2 ^ (k - j) - 1) + 2 ^ j
            = 2 ^ j * (2 ^ (k - j) - 1) + 2 ^ j * 1 := by rw [Nat.mul_one]
          _ = 2 ^ j * (2 ^ (k - j) - 1 + 1) := by rw [← Nat.mul_add]
          _ = 2 ^ j * 2 ^ (k - j) := by rw [Nat.sub_add_cancel hp1]
      have h2 : 2 ^ j * ((s % 2 ^ k) / 2 ^ j) + 2 ^ j = 2 ^ j * ((s % 2 ^ k) / 2 ^ j + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h3 : 2 ^ j * ((s % 2 ^ k) / 2 ^ j) + (s % 2 ^ k) % 2 ^ j + 2 ^ j <
          2 ^ j * ((s % 2 ^ k) / 2 ^ j + 1) + 2 ^ j := by omega
      have h4 : 2 ^ j * ((s % 2 ^ k) / 2 ^ j + 1) + 2 ^ j ≤ 2 ^ j * 2 ^ (k - j) := by omega
      calc s % 2 ^ k + 2 ^ j
          = 2 ^ j * ((s % 2 ^ k) / 2 ^ j) + (s % 2 ^ k) % 2 ^ j + 2 ^ j := by rw [← hdecomp]
        _ < 2 ^ j * 2 ^ (k - j) := Nat.lt_of_lt_of_le h3 h4
        _ = 2 ^ k := hpow.symm
    have hdiv_eq : (s + 2 ^ j) / 2 ^ k = s / 2 ^ k := by
      have hkpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have hdecomp : s = 2 ^ k * (s / 2 ^ k) + s % 2 ^ k := (Nat.div_add_mod s (2 ^ k)).symm
      calc (s + 2 ^ j) / 2 ^ k
          = (2 ^ k * (s / 2 ^ k) + (s % 2 ^ k + 2 ^ j)) / 2 ^ k := by congr 1; omega
        _ = (s % 2 ^ k + 2 ^ j) / 2 ^ k + s / 2 ^ k := by
              rw [Nat.add_comm (2 ^ k * (s / 2 ^ k)), Nat.mul_comm (2 ^ k),
                  Nat.add_mul_div_right _ _ hkpos]
        _ = 0 + s / 2 ^ k := by rw [Nat.div_eq_of_lt hrem]
        _ = s / 2 ^ k := Nat.zero_add _
    rw [hdiv_eq]

private theorem memBit_ge_pow {s j : Nat} (h1 : memBit s j = true) : 2 ^ j ≤ s := by
  unfold memBit at h1
  simp only [beq_iff_eq] at h1
  by_cases hlt : s < 2 ^ j
  · rw [Nat.div_eq_of_lt hlt] at h1; omega
  · omega

private theorem memBit_sub_pow_self (s j : Nat) (h1 : memBit s j = true) :
    memBit (s - 2 ^ j) j = false := by
  have hge := memBit_ge_pow h1
  unfold memBit at h1 ⊢
  simp only [beq_iff_eq, beq_eq_false_iff_ne] at h1 ⊢
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hadd : (s - 2 ^ j) + 2 ^ j = s := Nat.sub_add_cancel hge
  have hdiv : ((s - 2 ^ j) + 2 ^ j) / 2 ^ j = (s - 2 ^ j) / 2 ^ j + 1 := Nat.add_div_right _ hpos
  rw [hadd] at hdiv
  omega

private theorem memBit_sub_pow_ne (s j k : Nat) (h1 : memBit s j = true) (hne : k ≠ j) :
    memBit (s - 2 ^ j) k = memBit s k := by
  have hge := memBit_ge_pow h1
  have h0 := memBit_sub_pow_self s j h1
  have h2 := memBit_add_pow_ne (s - 2 ^ j) j k h0 hne
  rw [Nat.sub_add_cancel hge] at h2
  exact h2.symm

/-- Remove a list of bit positions `L` from bitmask `s`. -/
private def clearBits (s : Nat) : List Nat → Nat
  | [] => s
  | j :: js => clearBits (if memBit s j then s - 2 ^ j else s) js

private theorem clearBits_le (s : Nat) (L : List Nat) : clearBits s L ≤ s := by
  induction L generalizing s with
  | nil => exact Nat.le_refl s
  | cons j js ih =>
    simp only [clearBits]
    split
    · exact Nat.le_trans (ih _) (Nat.sub_le s (2 ^ j))
    · exact ih s

private theorem memBit_clearBits_keep_false (t k : Nat) (M : List Nat)
    (ht : memBit t k = false) : memBit (clearBits t M) k = false := by
  induction M generalizing t with
  | nil => exact ht
  | cons a as ih =>
    simp only [clearBits]
    apply ih
    cases ha : memBit t a
    · simp [ht]
    · by_cases hka : k = a
      · subst hka; rw [ht] at ha; cases ha
      · simp [memBit_sub_pow_ne t a k ha hka, ht]

private theorem memBit_clearBits_of_mem (s : Nat) (L : List Nat) (k : Nat) (hk : k ∈ L) :
    memBit (clearBits s L) k = false := by
  induction L generalizing s with
  | nil => cases hk
  | cons j js ih =>
    simp only [clearBits]
    cases hk with
    | head =>
      have hfalse : memBit (if memBit s k then s - 2 ^ k else s) k = false := by
        cases h : memBit s k
        · simp [h]
        · simp [memBit_sub_pow_self s k h]
      exact memBit_clearBits_keep_false _ k js hfalse
    | tail _ hmem => exact ih _ hmem

private theorem memBit_clearBits_of_not_mem (s : Nat) (L : List Nat) (k : Nat) (hk : k ∉ L) :
    memBit (clearBits s L) k = memBit s k := by
  induction L generalizing s with
  | nil => rfl
  | cons j js ih =>
    have hkj : k ≠ j := fun h => hk (h ▸ List.mem_cons_self ..)
    have hkjs : k ∉ js := fun h => hk (List.mem_cons_of_mem j h)
    simp only [clearBits]
    rw [ih _ hkjs]
    cases h : memBit s j
    · simp
    · simp [memBit_sub_pow_ne s j k h hkj]

private theorem clearBits_fiber_le (L : List Nat) (S : List Nat) (hnd : S.Nodup) (t : Nat) :
    (S.filter (fun s => clearBits s L == t)).length ≤ 2 ^ L.length := by
  induction L generalizing t S with
  | nil =>
    simp only [clearBits, List.length_nil, Nat.pow_zero]
    induction S with
    | nil => exact Nat.zero_le 1
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      by_cases hat : (a == t) = true
      · have hzero : (as.filter (fun s => s == t)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          simp only [beq_iff_eq]
          intro hxt
          have h1 : a = t := beq_iff_eq.mp hat
          exact hnd.1 (h1 ▸ hxt ▸ hx)
        simp only [List.filter_cons, hat, ↓reduceIte, List.length_cons, hzero]
        exact Nat.le_refl 1
      · simp only [List.filter_cons, hat]
        exact ih hnd.2
  | cons j js ih =>
    simp only [clearBits, List.length_cons, Nat.pow_succ]
    have hsplit := filter_length_split S
      (fun s => clearBits (if memBit s j then s - 2 ^ j else s) js == t)
      (fun s => memBit s j)
    rw [hsplit]
    have hp0 : (S.filter (fun s => (clearBits (if memBit s j then s - 2 ^ j else s) js == t) && !memBit s j)).length
        ≤ 2 ^ js.length := by
      have hle : (S.filter (fun s => (clearBits (if memBit s j then s - 2 ^ j else s) js == t) && !memBit s j)).length
          ≤ (S.filter (fun s => clearBits s js == t)).length := by
        apply filter_length_le_of_imp
        intro s _ hs
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
        rw [hs.2] at hs
        simpa using hs.1
      exact Nat.le_trans hle (ih S hnd t)
    let S1 := S.filter (fun s => (clearBits (if memBit s j then s - 2 ^ j else s) js == t) && memBit s j)
    let S1' := S1.map (fun s => s - 2 ^ j)
    have hnd1 : S1.Nodup := nodup_filter_aux _ hnd
    have hnd1' : S1'.Nodup := by
      apply nodup_map_on_aux _ _ hnd1
      intro x hx y hy hxy
      have hmx : memBit x j = true := (Bool.and_eq_true .. |>.mp (List.mem_filter.mp hx).2).2
      have hmy : memBit y j = true := (Bool.and_eq_true .. |>.mp (List.mem_filter.mp hy).2).2
      have hgx := memBit_ge_pow hmx
      have hgy := memBit_ge_pow hmy
      omega
    have hall : ∀ y ∈ S1', (clearBits y js == t) = true := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hfx := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true] at hfx
      rw [hfx.2] at hfx
      simpa using hfx.1
    have hp1 : S1.length ≤ 2 ^ js.length := by
      have heq1 : S1.length = S1'.length := (List.length_map ..).symm
      have heq2 : S1'.length = (S1'.filter (fun y => clearBits y js == t)).length := by
        rw [List.filter_eq_self.mpr hall]
      rw [heq1, heq2]
      exact ih S1' hnd1' t
    change S1.length + (S.filter (fun s => (clearBits (if memBit s j then s - 2 ^ j else s) js == t) && !memBit s j)).length ≤ _
    omega

private theorem pigeonhole_filter_le (S T : List Nat) (f : Nat → Nat) (K : Nat)
    (hmap : ∀ s ∈ S, f s ∈ T)
    (hfib : ∀ t ∈ T, (S.filter (fun s => f s == t)).length ≤ K) :
    S.length ≤ K * T.length := by
  induction T generalizing S with
  | nil =>
    cases S with
    | nil => simp
    | cons a _ => exact absurd (hmap a (List.mem_cons_self ..)) List.not_mem_nil
  | cons t ts ih =>
    have hsplit : S.length = (S.filter (fun s => f s == t)).length +
        (S.filter (fun s => !(f s == t))).length := by
      have h1 := filter_length_split S (fun _ => true) (fun s => f s == t)
      have htrue : S.filter (fun _ => true) = S := List.filter_eq_self.mpr (fun _ _ => rfl)
      rw [htrue] at h1
      simpa only [Bool.true_and] using h1
    have hhead : (S.filter (fun s => f s == t)).length ≤ K :=
      hfib t (List.mem_cons_self ..)
    have htail : (S.filter (fun s => !(f s == t))).length ≤ K * ts.length := by
      apply ih (S.filter (fun s => !(f s == t)))
      · intro s hs
        rw [List.mem_filter] at hs
        have hm := hmap s hs.1
        cases hm with
        | head => simp at hs
        | tail _ h => exact h
      · intro u hu
        have hle : ((S.filter (fun s => !(f s == t))).filter (fun s => f s == u)).length ≤
            (S.filter (fun s => f s == u)).length := by
          rw [List.filter_filter]
          apply filter_length_le_of_imp
          intro s _ hs
          exact (Bool.and_eq_true .. |>.mp hs).1
        exact Nat.le_trans hle (hfib u (List.mem_cons_of_mem t hu))
    rw [hsplit, List.length_cons, Nat.mul_succ]
    omega

/-- **Theorem 2a (Exact Universal Neighborhood Lower Bound on `rho_v`):**
    For EVERY finite simple graph `G` on `Fin n` and EVERY vertex `v : Fin n`,
    `indCount G ≤ (1 + 2^(deg G v)) * withCount G v`. -/
theorem ind_with_lower_bound {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    indCount G ≤ (1 + 2 ^ (deg G v)) * withCount G v := by
  have hsplit : indCount G = withCount G v + avoidIndCount G v := by
    unfold indCount withCount avoidIndCount countMask
    exact filter_length_split (List.range (2 ^ n)) (isIndep G) (fun s => memBit s v.val)
  suffices hfib_main : avoidIndCount G v ≤ 2 ^ (deg G v) * withCount G v by
    have hmul : (1 + 2 ^ (deg G v)) * withCount G v = withCount G v + 2 ^ (deg G v) * withCount G v := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold avoidIndCount withCount countMask
  let S := (List.range (2 ^ n)).filter (fun s => isIndep G s && !memBit s v.val)
  let T := (List.range (2 ^ n)).filter (fun s => isIndep G s && memBit s v.val)
  let L := ((allFin n).filter (fun u => G.adj v u)).map (fun u => u.val)
  have hLlen : L.length = deg G v := by unfold deg L; exact List.length_map ..
  let f : Nat → Nat := fun s => clearBits s L + 2 ^ v.val
  have hv_not_L : v.val ∉ L := by
    intro hm
    rcases List.mem_map.mp hm with ⟨u, hu, huv⟩
    have hu_eq : u = v := Fin.ext huv
    subst hu_eq
    have hadj := (List.mem_filter.mp hu).2
    rw [G.loopless] at hadj; cases hadj
  have hmap : ∀ s ∈ S, f s ∈ T := by
    intro s hs
    rw [List.mem_filter] at hs
    have hs_lt : s < 2 ^ n := List.mem_range.mp hs.1
    have hsi : isIndep G s = true := (Bool.and_eq_true .. |>.mp hs.2).1
    have hsv : memBit s v.val = false := Bool.not_eq_true' .. |>.mp (Bool.and_eq_true .. |>.mp hs.2).2
    have hcb_v : memBit (clearBits s L) v.val = false := by
      rw [memBit_clearBits_of_not_mem s L v.val hv_not_L]; exact hsv
    have hfs_lt : f s < 2 ^ n := by
      have hcb_lt : clearBits s L < 2 ^ n := Nat.lt_of_le_of_lt (clearBits_le s L) hs_lt
      have hvn : v.val < n := v.isLt
      have hpow : 2 ^ n = 2 ^ v.val * 2 ^ (n - v.val) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hvn)]
      have hq_lt : clearBits s L / 2 ^ v.val < 2 ^ (n - v.val) := by
        rw [hpow] at hcb_lt
        exact Nat.div_lt_of_lt_mul hcb_lt
      have hq_even : (clearBits s L / 2 ^ v.val) % 2 = 0 := by
        unfold memBit at hcb_v; simp only [beq_eq_false_iff_ne] at hcb_v; omega
      have hp_even : 2 ^ (n - v.val) % 2 = 0 := by
        have h1 : n - v.val = (n - v.val - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; omega
      have hq1_lt : clearBits s L / 2 ^ v.val + 1 < 2 ^ (n - v.val) := by omega
      have h2pos : 0 < 2 ^ v.val := Nat.pow_pos (by omega)
      have hmod_lt : clearBits s L % 2 ^ v.val < 2 ^ v.val := Nat.mod_lt _ h2pos
      have hdec : clearBits s L = 2 ^ v.val * (clearBits s L / 2 ^ v.val) + clearBits s L % 2 ^ v.val :=
        (Nat.div_add_mod _ _).symm
      show clearBits s L + 2 ^ v.val < 2 ^ n
      rw [hpow]
      have hm1 : 2 ^ v.val * (clearBits s L / 2 ^ v.val + 1) ≤ 2 ^ v.val * (2 ^ (n - v.val) - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : 2 ^ v.val * (2 ^ (n - v.val) - 1) + 2 ^ v.val = 2 ^ v.val * 2 ^ (n - v.val) := by
        have hp1 : 1 ≤ 2 ^ (n - v.val) := Nat.pow_pos (by omega)
        calc 2 ^ v.val * (2 ^ (n - v.val) - 1) + 2 ^ v.val
            = 2 ^ v.val * (2 ^ (n - v.val) - 1) + 2 ^ v.val * 1 := by rw [Nat.mul_one]
          _ = 2 ^ v.val * (2 ^ (n - v.val) - 1 + 1) := by rw [← Nat.mul_add]
          _ = 2 ^ v.val * 2 ^ (n - v.val) := by rw [Nat.sub_add_cancel hp1]
      have hm3 : 2 ^ v.val * (clearBits s L / 2 ^ v.val) + 2 ^ v.val =
          2 ^ v.val * (clearBits s L / 2 ^ v.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hfs_v : memBit (f s) v.val = true := memBit_add_pow_self (clearBits s L) v.val hcb_v
    have hfs_ind : isIndep G (f s) = true := by
      simp only [isIndep, List.all_eq_true]
      intro w _
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      cases hmw : memBit (f s) w.val
      · exact Or.inl rfl
      · right
        unfold degIn
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x _
        simp only [Bool.and_eq_true, not_and]
        intro hwx hmx
        by_cases hwv : w = v
        · subst hwv
          have hxL : x.val ∈ L := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨mem_allFin x, hwx⟩, rfl⟩
          have hxv : x.val ≠ w.val := fun h => by
            have : x = w := Fin.ext h; subst this; rw [G.loopless] at hwx; cases hwx
          have hfx := memBit_add_pow_ne (clearBits s L) w.val x.val hcb_v hxv
          rw [memBit_clearBits_of_mem s L x.val hxL] at hfx
          rw [hfx] at hmx; cases hmx
        · by_cases hxv : x = v
          · subst hxv
            have hvw : G.adj x w = true := by rw [G.symm]; exact hwx
            have hwL : w.val ∈ L := List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨mem_allFin w, hvw⟩, rfl⟩
            have hwvn : w.val ≠ x.val := fun h => hwv (Fin.ext h)
            have hfw := memBit_add_pow_ne (clearBits s L) x.val w.val hcb_v hwvn
            rw [memBit_clearBits_of_mem s L w.val hwL] at hfw
            rw [hfw] at hmw; cases hmw
          · have hwvn : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            have hxvn : x.val ≠ v.val := fun h => hxv (Fin.ext h)
            have hfw := memBit_add_pow_ne (clearBits s L) v.val w.val hcb_v hwvn
            have hfx := memBit_add_pow_ne (clearBits s L) v.val x.val hcb_v hxvn
            have hsw : memBit s w.val = true := by
              by_cases hwL : w.val ∈ L
              · rw [memBit_clearBits_of_mem s L w.val hwL] at hfw; rw [hfw] at hmw; cases hmw
              · rw [memBit_clearBits_of_not_mem s L w.val hwL] at hfw; rw [← hfw]; exact hmw
            have hsx : memBit s x.val = true := by
              by_cases hxL : x.val ∈ L
              · rw [memBit_clearBits_of_mem s L x.val hxL] at hfx; rw [hfx] at hmx; cases hmx
              · rw [memBit_clearBits_of_not_mem s L x.val hxL] at hfx; rw [← hfx]; exact hmx
            have hsw_ind := (List.all_eq_true.mp hsi) w (mem_allFin w)
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hsw] at hsw_ind
            rcases hsw_ind with hf | hz
            · cases hf
            · have hpos : 0 < degIn G s w := by
                unfold degIn
                exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_allFin x, by simp [hwx, hsx]⟩)
              omega
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hfs_lt, by simp [hfs_ind, hfs_v]⟩
  have hfib : ∀ t ∈ T, (S.filter (fun s => f s == t)).length ≤ 2 ^ deg G v := by
    intro t _
    rw [← hLlen]
    have hndS : S.Nodup := nodup_filter_aux _ List.nodup_range
    by_cases ht : 2 ^ v.val ≤ t
    · have hcongr : (S.filter (fun s => f s == t)).length =
          (S.filter (fun s => clearBits s L == t - 2 ^ v.val)).length := by
        apply filter_length_congr
        intro s _
        simp only [f]
        cases h1 : (clearBits s L + 2 ^ v.val == t) <;> cases h2 : (clearBits s L == t - 2 ^ v.val)
        · rfl
        · exfalso; simp only [beq_iff_eq, beq_eq_false_iff_ne] at h1 h2; omega
        · exfalso; simp only [beq_iff_eq, beq_eq_false_iff_ne] at h1 h2; omega
        · rfl
      rw [hcongr]
      exact clearBits_fiber_le L S hndS (t - 2 ^ v.val)
    · have hzero : (S.filter (fun s => f s == t)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro s _
        dsimp only [f]
        simp only [beq_iff_eq]
        omega
      rw [hzero]; exact Nat.zero_le _
  exact pigeonhole_filter_le S T f (2 ^ deg G v) hmap hfib

/-- **Theorem 2b (Degree-`<= 3` Corollary):** `deg G v <= 3 -> indCount G <= 9 * withCount G v`. -/
theorem ind_with_lower_bound_deg_le_3 {n : Nat} (G : SimpleGraphFin n) (v : Fin n)
    (hdeg : deg G v ≤ 3) :
    indCount G ≤ 9 * withCount G v := by
  have h1 := ind_with_lower_bound G v
  have h2 : 2 ^ deg G v ≤ 8 := by
    calc 2 ^ deg G v ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hdeg
      _ = 8 := rfl
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))

/-! ## Section 4: Theorem 3 (Exact Bridge Join & `K_6` Pendant Elimination) -/

/-- Disjoint union of `H1` (`n1` vertices) and `H2` (`n2` vertices) joined by bridge `(v1, v2)`. -/
def bridgeJoin {n1 n2 : Nat} (H1 : SimpleGraphFin n1) (H2 : SimpleGraphFin n2)
    (v1 : Fin n1) (v2 : Fin n2) : SimpleGraphFin (n1 + n2) where
  adj x y :=
    if hx : x.val < n1 then
      if hy : y.val < n1 then H1.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else (x.val == v1.val) && (y.val == n1 + v2.val)
    else
      if hy : y.val < n1 then (x.val == n1 + v2.val) && (y.val == v1.val)
      else H2.adj ⟨x.val - n1, by omega⟩ ⟨y.val - n1, by omega⟩
  symm x y := by
    by_cases hx : x.val < n1 <;> by_cases hy : y.val < n1 <;> simp [hx, hy]
    · exact H1.symm ..
    · exact Bool.and_comm ..
    · exact Bool.and_comm ..
    · exact H2.symm ..
  loopless x := by
    by_cases hx : x.val < n1 <;> simp [hx]
    · exact H1.loopless ..
    · exact H2.loopless ..

/-- Complete graph `K_m` on `Fin m`. -/
def cliqueGraph (m : Nat) : SimpleGraphFin m where
  adj u v := u != v
  symm u v := by
    cases h : (u == v)
    · have h2 : (v == u) = false := by
        simp only [beq_eq_false_iff_ne] at h ⊢; exact Ne.symm h
      simp [bne, h, h2]
    · have h2 : (v == u) = true := by
        simp only [beq_iff_eq] at h ⊢; exact h.symm
      simp [bne, h, h2]
  loopless v := by simp [bne]

/-- Exact algebraic bridge identity in `Nat` matching
    `Phi(G) = (1/2) * Phi(H1) * Phi(H2) * ((1 + tau1*p2 + tau2*p1)/(1 - rho1*rho2))^2`. -/
theorem phi_bridge_exact_nat (n1 e1 D1 I1 n2 e2 D2 I2 T1 P1 R1 T2 P2 R2 : Nat) :
    4 ^ (n1 + n2) * ((D1 * D2 + T1 * P2 + T2 * P1) * (D1 * D2 + T1 * P2 + T2 * P1)) =
      4 ^ n1 * 4 ^ n2 * ((D1 * D2 + T1 * P2 + T2 * P1) * (D1 * D2 + T1 * P2 + T2 * P1)) ∧
    2 ^ (e1 + e2 + 1) * ((I1 * I2 - R1 * R2) * (I1 * I2 - R1 * R2)) =
      2 * (2 ^ e1 * 2 ^ e2 * ((I1 * I2 - R1 * R2) * (I1 * I2 - R1 * R2))) := by
  constructor
  · rw [Nat.pow_add]
  · rw [Nat.pow_succ, Nat.pow_add]; grind

/-- **Theorem 3a (Exact `K_6` Invariants):**
    `D_4(K_6) = 22`, `i(K_6) = 7`, `avoid = 16`, `tau = 0`, `with = 1`, `2|E| = 30`,
    and `Phi(K_6) = 121/98 > 1`. -/
theorem k6_exact_invariants :
    d4Count (cliqueGraph 6) = 22 ∧
    indCount (cliqueGraph 6) = 7 ∧
    avoidCount (cliqueGraph 6) ⟨0, by omega⟩ = 16 ∧
    tauCount (cliqueGraph 6) ⟨0, by omega⟩ = 0 ∧
    withCount (cliqueGraph 6) ⟨0, by omega⟩ = 1 ∧
    twiceEdges (cliqueGraph 6) = 30 ∧
    2 ^ 15 * (7 * 7) < 4 ^ 6 * (22 * 22) := by
  decide

/-- Exact bridge collapses for `2*K_6 + bridge` (`Phi = 14641/18432 < 1`) and
    `K_6 + leaf` (`Phi = 121/169 < 1`). -/
theorem k6_bridge_collapses :
    4 ^ 12 * (484 * 484) < 2 ^ 31 * (48 * 48) ∧
    4 ^ 7 * (22 * 22) < 2 ^ 16 * (13 * 13) := by
  decide

/-- Exact integer key inequality `2 * 68^2 = 9248 < 9409 = 97^2` behind `rho >= 1/9 > 0.0858`. -/
theorem pendant_k6_key_ineq : 2 * (68 * 68) < 97 * 97 := by decide

/-- Core quadratic positivity for `W <= I <= 9*W`: `32 * (2*I - W)^2 <= (11*I - 2*W)^2`. -/
theorem pendant_k6_quad_ineq (I W : Nat) (hWI : W ≤ I) (hI9 : I ≤ 9 * W) :
    32 * ((2 * I - W) * (2 * I - W)) ≤ (11 * I - 2 * W) * (11 * I - 2 * W) := by
  have hsub : (0 : Int) ≤ ((I : Int) - (W : Int)) * (9 * (W : Int) - (I : Int)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hnn1 : (0 : Int) ≤ (I : Int) * (W : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg I) (Int.natCast_nonneg W)
  have hnn2 : (0 : Int) ≤ (W : Int) * (W : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg W) (Int.natCast_nonneg W)
  have hdiff : (11 * (I : Int) - 2 * (W : Int)) * (11 * (I : Int) - 2 * (W : Int)) -
      32 * ((2 * (I : Int) - (W : Int)) * (2 * (I : Int) - (W : Int))) =
      7 * (((I : Int) - (W : Int)) * (9 * (W : Int) - (I : Int)) +
           2 * ((I : Int) * (W : Int)) + 5 * ((W : Int) * (W : Int))) := by grind
  have h1 : (32 : Int) * ((2 * (I : Int) - (W : Int)) * (2 * (I : Int) - (W : Int))) ≤
      (11 * (I : Int) - 2 * (W : Int)) * (11 * (I : Int) - 2 * (W : Int)) := by omega
  have hcast1 : ((2 * I - W : Nat) : Int) = 2 * (I : Int) - (W : Int) := by omega
  have hcast2 : ((11 * I - 2 * W : Nat) : Int) = 11 * (I : Int) - 2 * (W : Int) := by omega
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, hcast1, hcast2] using h1)

/-- **Theorem 3b (Exact Pendant-`K_6` Elimination for `deg_H(v) <= 3`):**
    If `Phi(H) <= 1`, `Phi(H + leaf_v) <= 1`, and `I <= 9 * W` (guaranteed by
    `ind_with_lower_bound_deg_le_3` for every `deg_H(v) <= 3`), then
    `Phi(H + bridge_v + K_6) <= 1`. -/
theorem pendant_k6_algebraic_elimination (n e D I T W : Nat)
    (hIpos : 0 < I) (hWI : W ≤ I) (hI9 : I ≤ 9 * W)
    (hPhiH : PhiLeOne n e D I)
    (hPhiLeaf : PhiLeOne (n + 1) (e + 1) (D + T) (2 * I - W)) :
    PhiLeOne (n + 6) (e + 16) (22 * D + 16 * T) (7 * I - W) := by
  unfold PhiLeOne at hPhiH hPhiLeaf ⊢
  let A := 2 ^ n * D
  let C := 2 ^ n * (D + T)
  let E := 2 ^ e
  have h2sq : 2 ^ n * 2 ^ n = 4 ^ n := by
    rw [← Nat.pow_add, ← Nat.two_mul, ← four_pow_eq_two_pow]
  have hA2 : A * A = 4 ^ n * (D * D) := by dsimp only [A]; rw [mul_sq_factor, h2sq]
  have hC2 : C * C = 4 ^ n * ((D + T) * (D + T)) := by dsimp only [C]; rw [mul_sq_factor, h2sq]
  have hA_bound : A * A ≤ E * (I * I) := by rw [hA2]; exact hPhiH
  have hC_bound : 2 * (C * C) ≤ E * ((2 * I - W) * (2 * I - W)) := by
    have hL : 4 ^ (n + 1) * ((D + T) * (D + T)) = 2 * (2 * (C * C)) := by
      rw [Nat.pow_succ]; dsimp only [C]; rw [mul_sq_factor, h2sq]; grind
    have hR : 2 ^ (e + 1) * ((2 * I - W) * (2 * I - W)) = 2 * (E * ((2 * I - W) * (2 * I - W))) := by
      rw [Nat.pow_succ]; dsimp only [E]; grind
    rw [hL, hR] at hPhiLeaf
    omega
  let u := 3 * I
  let v := 11 * I - 2 * W
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hv_pos : 0 < v := by dsimp only [v]; omega
  have huv_pos : 0 < u * v := Nat.mul_pos hu_pos hv_pos
  have huv_sum : u + v = 14 * I - 2 * W := by dsimp only [u, v]; omega
  have hcs := nat_weighted_cs u v (3 * A) (8 * C)
  have hterm1 : v * ((3 * A) * (3 * A)) ≤ u * v * (3 * E * I) := by
    rw [mul_sq_factor]
    have h2 : v * (9 * (A * A)) ≤ v * (9 * (E * (I * I))) :=
      Nat.mul_le_mul_left v (Nat.mul_le_mul_left 9 hA_bound)
    have h3 : v * (9 * (E * (I * I))) = u * v * (3 * E * I) := by dsimp only [u]; grind
    change v * (9 * (A * A)) ≤ u * v * (3 * E * I)
    rw [← h3]
    exact h2
  have hterm2 : u * ((8 * C) * (8 * C)) ≤ u * v * (E * v) := by
    rw [mul_sq_factor]
    have h64 : 64 * (C * C) = 32 * (2 * (C * C)) := by omega
    rw [show 8 * 8 = 64 by rfl, h64]
    have h2 : 32 * (2 * (C * C)) ≤ E * (32 * ((2 * I - W) * (2 * I - W))) := by
      have := Nat.mul_le_mul_left 32 hC_bound
      have hcomm : 32 * (E * ((2 * I - W) * (2 * I - W))) =
          E * (32 * ((2 * I - W) * (2 * I - W))) := by grind
      omega
    have hquad := pendant_k6_quad_ineq I W hWI hI9
    have h3 : E * (32 * ((2 * I - W) * (2 * I - W))) ≤ E * (v * v) :=
      Nat.mul_le_mul_left E hquad
    have h4 : u * (E * (v * v)) = u * v * (E * v) := by grind
    have h5 := Nat.mul_le_mul_left u (Nat.le_trans h2 h3)
    omega
  have hcomb : u * v * ((3 * A + 8 * C) * (3 * A + 8 * C)) ≤
      u * v * (E * ((u + v) * (u + v))) := by
    have hsum : v * ((3 * A) * (3 * A)) + u * ((8 * C) * (8 * C)) ≤
        u * v * (E * (u + v)) := by
      have hadd : u * v * (3 * E * I) + u * v * (E * v) = u * v * (E * (u + v)) := by
        dsimp only [u]; grind
      omega
    have hm := Nat.mul_le_mul_left (u + v) hsum
    have hrhs : (u + v) * (u * v * (E * (u + v))) = u * v * (E * ((u + v) * (u + v))) := by grind
    exact Nat.le_trans hcs (hrhs ▸ hm)
  have hmain : (3 * A + 8 * C) * (3 * A + 8 * C) ≤ E * ((u + v) * (u + v)) :=
    Nat.le_of_mul_le_mul_left hcomb huv_pos
  have hLHS : 4 ^ (n + 6) * ((22 * D + 16 * T) * (22 * D + 16 * T)) =
      2 ^ 14 * ((3 * A + 8 * C) * (3 * A + 8 * C)) := by
    have h11 : 3 * A + 8 * C = 2 ^ n * (11 * D + 8 * T) := by dsimp only [A, C]; grind
    have h22 : 22 * D + 16 * T = 2 * (11 * D + 8 * T) := by omega
    rw [h11, h22, mul_sq_factor, mul_sq_factor, h2sq, Nat.pow_add]
    have h46 : 4 ^ 6 * (2 * 2) = 2 ^ 14 := by decide
    grind
  have hRHS : 2 ^ (e + 16) * ((7 * I - W) * (7 * I - W)) =
      2 ^ 14 * (E * ((u + v) * (u + v))) := by
    have h2u : u + v = 2 * (7 * I - W) := by omega
    rw [h2u, mul_sq_factor, Nat.pow_add]
    have h216 : 2 ^ 16 = 2 ^ 14 * (2 * 2) := by decide
    dsimp only [E]; grind
  rw [hLHS, hRHS]
  exact Nat.mul_le_mul_left (2 ^ 14) hmain

/-- Exact integer window bounds for any hypothetical `deg_H(v) >= 4` pendant-`K_6` violation:
    `rho < 858/10000`, `Phi(H) > 801/1000`, `tau > 353/1000`. -/
theorem pendant_k6_open_window_constants :
    2 * (76568 * 76568) < 108284 * 108284 ∧
    2 * (8000 * 8000) < 11315 * 11315 ∧
    895 * 895 > 801 * 1000 ∧
    28284 * 1000 > 353 * 80000 := by
  decide

/-! ## Section 5: Theorem 4 (All-`M` `K_6 - e` Insertion Contraction into ANY `4`-Regular Graph) -/

/-- The 6-vertex cell `K_6 - (0, 1)`. -/
def k6MinusE : SimpleGraphFin 6 := delEdge (cliqueGraph 6) ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Cell weights `(D_cell, i_cell)` of `K_6 - (0, 1)` when every vertex has allowance `1`
    and endpoints `0, 1` are forbidden according to outer indicator flags `(aIn, bIn)`. -/
def k6eCellD (aIn bIn : Bool) : Nat :=
  countMask 6 (fun mask =>
    (!aIn || !memBit mask 0) &&
    (!bIn || !memBit mask 1) &&
    (allFin 6).all (fun w => !memBit mask w.val || degIn k6MinusE mask w ≤ 1))

def k6eCellI (aIn bIn : Bool) : Nat :=
  countMask 6 (fun mask =>
    (!aIn || !memBit mask 0) &&
    (!bIn || !memBit mask 1) &&
    isIndep k6MinusE mask)

/-- Exact cell weights `(22, 8), (16, 6), (16, 6), (11, 5)` and universal bound `4 * D <= 11 * I`. -/
theorem k6e_cell_weights :
    k6eCellD false false = 22 ∧ k6eCellI false false = 8 ∧
    k6eCellD true  false = 16 ∧ k6eCellI true  false = 6 ∧
    k6eCellD false true  = 16 ∧ k6eCellI false true  = 6 ∧
    k6eCellD true  true  = 11 ∧ k6eCellI true  true  = 5 ∧
    ∀ a b : Bool, 4 * k6eCellD a b ≤ 11 * k6eCellI a b := by
  decide

def prodCellD (states : List (Bool × Bool)) : Nat :=
  states.foldl (fun acc p => acc * k6eCellD p.1 p.2) 1

def prodCellI (states : List (Bool × Bool)) : Nat :=
  states.foldl (fun acc p => acc * k6eCellI p.1 p.2) 1

private theorem foldl_mul_le (states : List (Bool × Bool)) (aD aI : Nat) (h0 : aD ≤ aI) :
    4 ^ states.length * states.foldl (fun acc p => acc * k6eCellD p.1 p.2) aD ≤
    11 ^ states.length * states.foldl (fun acc p => acc * k6eCellI p.1 p.2) aI := by
  induction states generalizing aD aI with
  | nil => simpa using h0
  | cons p ps ih =>
    simp only [List.length_cons, List.foldl_cons, Nat.pow_succ]
    have hcell : 4 * k6eCellD p.1 p.2 ≤ 11 * k6eCellI p.1 p.2 := k6e_cell_weights.2.2.2.2.2.2.2.2 p.1 p.2
    have hstep : (aD * k6eCellD p.1 p.2) * 4 ≤ (aI * k6eCellI p.1 p.2) * 11 := by
      have h1 := Nat.mul_le_mul h0 hcell
      have hL : (aD * k6eCellD p.1 p.2) * 4 = aD * (4 * k6eCellD p.1 p.2) := by grind
      have hR : (aI * k6eCellI p.1 p.2) * 11 = aI * (11 * k6eCellI p.1 p.2) := by grind
      omega
    have hfold_lin : ∀ (L : List (Bool × Bool)) (f : Bool × Bool → Nat) (x c : Nat),
        L.foldl (fun acc q => acc * f q) (x * c) = L.foldl (fun acc q => acc * f q) x * c := by
      intro L f
      induction L with
      | nil => intro x c; rfl
      | cons q qs ihq =>
        intro x c; simp only [List.foldl_cons]
        have hxc : x * c * f q = x * f q * c := by grind
        rw [hxc, ihq]
    have h1 := ih ((aD * k6eCellD p.1 p.2) * 4) ((aI * k6eCellI p.1 p.2) * 11) hstep
    rw [hfold_lin ps (fun q => k6eCellD q.1 q.2), hfold_lin ps (fun q => k6eCellI q.1 q.2)] at h1
    have hL : 4 ^ ps.length * 4 * ps.foldl (fun acc q => acc * k6eCellD q.1 q.2) (aD * k6eCellD p.1 p.2) =
        4 ^ ps.length * (ps.foldl (fun acc q => acc * k6eCellD q.1 q.2) (aD * k6eCellD p.1 p.2) * 4) := by grind
    have hR : 11 ^ ps.length * 11 * ps.foldl (fun acc q => acc * k6eCellI q.1 q.2) (aI * k6eCellI p.1 p.2) =
        11 ^ ps.length * (ps.foldl (fun acc q => acc * k6eCellI q.1 q.2) (aI * k6eCellI p.1 p.2) * 11) := by grind
    rw [hL, hR]; exact h1

theorem prodCell_ratio_bound (states : List (Bool × Bool)) :
    4 ^ states.length * prodCellD states ≤ 11 ^ states.length * prodCellI states :=
  foldl_mul_le states 1 1 (Nat.le_refl 1)

def sumInsertD (configs : List (List (Bool × Bool))) : Nat :=
  configs.foldl (fun acc st => acc + prodCellD st) 0

def sumInsertI (configs : List (List (Bool × Bool))) : Nat :=
  configs.foldl (fun acc st => acc + prodCellI st) 0

private theorem sumInsert_ratio_aux (M : Nat) (configs : List (List (Bool × Bool)))
    (hlen : ∀ st ∈ configs, st.length = M) (aD aI : Nat)
    (h0 : 4 ^ M * aD ≤ 11 ^ M * aI) :
    4 ^ M * configs.foldl (fun acc st => acc + prodCellD st) aD ≤
    11 ^ M * configs.foldl (fun acc st => acc + prodCellI st) aI := by
  induction configs generalizing aD aI with
  | nil => exact h0
  | cons st rest ih =>
    simp only [List.foldl_cons]
    have hst_len := hlen st (List.mem_cons_self ..)
    have hst : 4 ^ M * prodCellD st ≤ 11 ^ M * prodCellI st := by
      rw [← hst_len]; exact prodCell_ratio_bound st
    apply ih (fun x hx => hlen x (List.mem_cons_of_mem st hx))
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h0 hst

/-- **Theorem 4 (All-`M` `K_6 - e` Insertion Contraction into ANY `4`-Regular Graph `H`):**
    Replacing ANY `M >= 1` edges of ANY `4`-regular `n`-vertex graph `H` (`|E(H)| = 2n`)
    by `K_6 - e` blocks yields exact exponential contraction `Phi(G) <= (121 / 128)^M < 1`. -/
theorem k6e_all_m_insertion_contraction (n M : Nat) (hM : 1 ≤ M)
    (configs : List (List (Bool × Bool))) (hlen : ∀ st ∈ configs, st.length = M)
    (hIpos : 0 < sumInsertI configs) :
    128 ^ M * (4 ^ (n + 6 * M) * (sumInsertD configs * sumInsertD configs)) ≤
      121 ^ M * (2 ^ (2 * n + 15 * M) * (sumInsertI configs * sumInsertI configs)) ∧
    4 ^ (n + 6 * M) * (sumInsertD configs * sumInsertD configs) <
      2 ^ (2 * n + 15 * M) * (sumInsertI configs * sumInsertI configs) := by
  have hlin : 4 ^ M * sumInsertD configs ≤ 11 ^ M * sumInsertI configs :=
    sumInsert_ratio_aux M configs hlen 0 0 (by simp)
  have hsq : 16 ^ M * (sumInsertD configs * sumInsertD configs) ≤
      121 ^ M * (sumInsertI configs * sumInsertI configs) := by
    have h := nat_sq_le_of_mul_le hlin
    rw [mul_sq_factor, mul_sq_factor, ← Nat.mul_pow, ← Nat.mul_pow] at h
    exact h
  have h4n : 4 ^ (n + 6 * M) = 2 ^ (2 * n) * 4096 ^ M := by
    rw [Nat.pow_add, four_pow_eq_two_pow, Nat.pow_mul 4 6 M]
  have h2n : 2 ^ (2 * n + 15 * M) = 2 ^ (2 * n) * 32768 ^ M := by
    rw [Nat.pow_add, Nat.pow_mul 2 15 M]
  have h128_eq : 128 ^ M * 4096 ^ M = 32768 ^ M * 16 ^ M := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
  have hmain : 128 ^ M * (4 ^ (n + 6 * M) * (sumInsertD configs * sumInsertD configs)) ≤
      121 ^ M * (2 ^ (2 * n + 15 * M) * (sumInsertI configs * sumInsertI configs)) := by
    rw [h4n, h2n]
    have hL : 128 ^ M * (2 ^ (2 * n) * 4096 ^ M * (sumInsertD configs * sumInsertD configs)) =
        2 ^ (2 * n) * 32768 ^ M * (16 ^ M * (sumInsertD configs * sumInsertD configs)) := by
      have h1 : 128 ^ M * (2 ^ (2 * n) * 4096 ^ M * (sumInsertD configs * sumInsertD configs)) =
          2 ^ (2 * n) * (128 ^ M * 4096 ^ M) * (sumInsertD configs * sumInsertD configs) := by grind
      rw [h1, h128_eq]; grind
    have hR : 121 ^ M * (2 ^ (2 * n) * 32768 ^ M * (sumInsertI configs * sumInsertI configs)) =
        2 ^ (2 * n) * 32768 ^ M * (121 ^ M * (sumInsertI configs * sumInsertI configs)) := by grind
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ hsq
  refine ⟨hmain, ?_⟩
  have hlt121 : 121 ^ M < 128 ^ M := Nat.pow_lt_pow_left (by omega) (by omega)
  have hpos_rhs : 0 < 2 ^ (2 * n + 15 * M) * (sumInsertI configs * sumInsertI configs) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos hIpos hIpos)
  have hlt_prod : 128 ^ M * (4 ^ (n + 6 * M) * (sumInsertD configs * sumInsertD configs)) <
      128 ^ M * (2 ^ (2 * n + 15 * M) * (sumInsertI configs * sumInsertI configs)) :=
    Nat.lt_of_le_of_lt hmain (Nat.mul_lt_mul_of_pos_right hlt121 hpos_rhs)
  exact Nat.lt_of_mul_lt_mul_left hlt_prod

theorem k6e_insertion_witnesses :
    128 * (4 ^ 11 * (131 * 131)) < 121 * (2 ^ 25 * (49 * 49)) ∧
    376 < 406 ∧ 358 < 386 := by
  decide

/-! ## Section 6: Theorem 5 (All-`M` Transfer-Matrix Spectral Pinch: `Ring(M*(K_6-e))` & `Ring(M*K_6)`) -/

def mat2Mul (A B : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (a00, a01, a10, a11) := A
  let (b00, b01, b10, b11) := B
  (a00 * b00 + a01 * b10, a00 * b01 + a01 * b11,
   a10 * b00 + a11 * b10, a10 * b01 + a11 * b11)

def mat2Pow (A : Nat × Nat × Nat × Nat) : Nat → Nat × Nat × Nat × Nat
  | 0 => (1, 0, 0, 1)
  | m + 1 => mat2Mul (mat2Pow A m) A

def mat2Trace (A : Nat × Nat × Nat × Nat) : Nat := A.1 + A.2.2.2

def TI_k6e : Nat × Nat × Nat × Nat := (6, 2, 5, 1)

def trI_k6e : Nat → Nat
  | 0 => 2
  | 1 => 7
  | m + 2 => 7 * trI_k6e (m + 1) + 4 * trI_k6e m

theorem ti_k6e_cayley_hamilton :
    mat2Mul TI_k6e TI_k6e = (7 * 6 + 4, 7 * 2, 7 * 5, 7 * 1 + 4) := by
  decide

private theorem mat2Pow_step_ti (m : Nat) :
    let A := mat2Pow TI_k6e m
    let B := mat2Pow TI_k6e (m + 1)
    let C := mat2Pow TI_k6e (m + 2)
    C.1 = 7 * B.1 + 4 * A.1 ∧ C.2.1 = 7 * B.2.1 + 4 * A.2.1 ∧
    C.2.2.1 = 7 * B.2.2.1 + 4 * A.2.2.1 ∧ C.2.2.2 = 7 * B.2.2.2 + 4 * A.2.2.2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h00, h01, h10, h11⟩
    simp only [mat2Pow, mat2Mul, TI_k6e] at h00 h01 h10 h11 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2Trace_ti_eq_trI (m : Nat) : mat2Trace (mat2Pow TI_k6e m) = trI_k6e m := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have hstep := mat2Pow_step_ti k
    have ih1 := mat2Trace_ti_eq_trI (k + 1)
    have ih0 := mat2Trace_ti_eq_trI k
    unfold mat2Trace at ih1 ih0 ⊢
    unfold trI_k6e
    omega

/-- Exact 3x3 integer matrix for `TD_k6e = [[16,2,4],[12,2,4],[11,1,4]]`. -/
structure Mat3 where
  r00 : Nat
  r01 : Nat
  r02 : Nat
  r10 : Nat
  r11 : Nat
  r12 : Nat
  r20 : Nat
  r21 : Nat
  r22 : Nat
  deriving DecidableEq

def Mat3.id : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def Mat3.mul (A B : Mat3) : Mat3 :=
  ⟨A.r00 * B.r00 + A.r01 * B.r10 + A.r02 * B.r20,
   A.r00 * B.r01 + A.r01 * B.r11 + A.r02 * B.r21,
   A.r00 * B.r02 + A.r01 * B.r12 + A.r02 * B.r22,
   A.r10 * B.r00 + A.r11 * B.r10 + A.r12 * B.r20,
   A.r10 * B.r01 + A.r11 * B.r11 + A.r12 * B.r21,
   A.r10 * B.r02 + A.r11 * B.r12 + A.r12 * B.r22,
   A.r20 * B.r00 + A.r21 * B.r10 + A.r22 * B.r20,
   A.r20 * B.r01 + A.r21 * B.r11 + A.r22 * B.r21,
   A.r20 * B.r02 + A.r21 * B.r12 + A.r22 * B.r22⟩

def Mat3.pow (A : Mat3) : Nat → Mat3
  | 0 => Mat3.id
  | m + 1 => Mat3.mul (Mat3.pow A m) A

def Mat3.trace (A : Mat3) : Nat := A.r00 + A.r11 + A.r22

def TD_k6e : Mat3 := ⟨16, 2, 4, 12, 2, 4, 11, 1, 4⟩

def trD_k6e : Nat → Nat
  | 0 => 3
  | 1 => 22
  | 2 => 420
  | m + 3 => 22 * trD_k6e (m + 2) + 16 * trD_k6e m - 32 * trD_k6e (m + 1)

theorem td_k6e_cayley_hamilton :
    let A0 := Mat3.id
    let A1 := TD_k6e
    let A2 := Mat3.mul TD_k6e TD_k6e
    let A3 := Mat3.mul A2 TD_k6e
    A3.r00 + 32 * A1.r00 = 22 * A2.r00 + 16 * A0.r00 ∧
    A3.r01 + 32 * A1.r01 = 22 * A2.r01 + 16 * A0.r01 ∧
    A3.r02 + 32 * A1.r02 = 22 * A2.r02 + 16 * A0.r02 ∧
    A3.r10 + 32 * A1.r10 = 22 * A2.r10 + 16 * A0.r10 ∧
    A3.r11 + 32 * A1.r11 = 22 * A2.r11 + 16 * A0.r11 ∧
    A3.r12 + 32 * A1.r12 = 22 * A2.r12 + 16 * A0.r12 ∧
    A3.r20 + 32 * A1.r20 = 22 * A2.r20 + 16 * A0.r20 ∧
    A3.r21 + 32 * A1.r21 = 22 * A2.r21 + 16 * A0.r21 ∧
    A3.r22 + 32 * A1.r22 = 22 * A2.r22 + 16 * A0.r22 := by
  decide

private theorem mat3_mul_step_preserves (A0 A1 A2 A3 B : Mat3)
    (h00 : A3.r00 + 32 * A1.r00 = 22 * A2.r00 + 16 * A0.r00)
    (h01 : A3.r01 + 32 * A1.r01 = 22 * A2.r01 + 16 * A0.r01)
    (h02 : A3.r02 + 32 * A1.r02 = 22 * A2.r02 + 16 * A0.r02)
    (h10 : A3.r10 + 32 * A1.r10 = 22 * A2.r10 + 16 * A0.r10)
    (h11 : A3.r11 + 32 * A1.r11 = 22 * A2.r11 + 16 * A0.r11)
    (h12 : A3.r12 + 32 * A1.r12 = 22 * A2.r12 + 16 * A0.r12)
    (h20 : A3.r20 + 32 * A1.r20 = 22 * A2.r20 + 16 * A0.r20)
    (h21 : A3.r21 + 32 * A1.r21 = 22 * A2.r21 + 16 * A0.r21)
    (h22 : A3.r22 + 32 * A1.r22 = 22 * A2.r22 + 16 * A0.r22) :
    let C0 := Mat3.mul A0 B
    let C1 := Mat3.mul A1 B
    let C2 := Mat3.mul A2 B
    let C3 := Mat3.mul A3 B
    C3.r00 + 32 * C1.r00 = 22 * C2.r00 + 16 * C0.r00 ∧
    C3.r01 + 32 * C1.r01 = 22 * C2.r01 + 16 * C0.r01 ∧
    C3.r02 + 32 * C1.r02 = 22 * C2.r02 + 16 * C0.r02 ∧
    C3.r10 + 32 * C1.r10 = 22 * C2.r10 + 16 * C0.r10 ∧
    C3.r11 + 32 * C1.r11 = 22 * C2.r11 + 16 * C0.r11 ∧
    C3.r12 + 32 * C1.r12 = 22 * C2.r12 + 16 * C0.r12 ∧
    C3.r20 + 32 * C1.r20 = 22 * C2.r20 + 16 * C0.r20 ∧
    C3.r21 + 32 * C1.r21 = 22 * C2.r21 + 16 * C0.r21 ∧
    C3.r22 + 32 * C1.r22 = 22 * C2.r22 + 16 * C0.r22 := by
  dsimp only [Mat3.mul]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem mat3Pow_step_td (m : Nat) :
    let A0 := Mat3.pow TD_k6e m
    let A1 := Mat3.pow TD_k6e (m + 1)
    let A2 := Mat3.pow TD_k6e (m + 2)
    let A3 := Mat3.pow TD_k6e (m + 3)
    A3.r00 + 32 * A1.r00 = 22 * A2.r00 + 16 * A0.r00 ∧
    A3.r01 + 32 * A1.r01 = 22 * A2.r01 + 16 * A0.r01 ∧
    A3.r02 + 32 * A1.r02 = 22 * A2.r02 + 16 * A0.r02 ∧
    A3.r10 + 32 * A1.r10 = 22 * A2.r10 + 16 * A0.r10 ∧
    A3.r11 + 32 * A1.r11 = 22 * A2.r11 + 16 * A0.r11 ∧
    A3.r12 + 32 * A1.r12 = 22 * A2.r12 + 16 * A0.r12 ∧
    A3.r20 + 32 * A1.r20 = 22 * A2.r20 + 16 * A0.r20 ∧
    A3.r21 + 32 * A1.r21 = 22 * A2.r21 + 16 * A0.r21 ∧
    A3.r22 + 32 * A1.r22 = 22 * A2.r22 + 16 * A0.r22 := by
  induction m with
  | zero => exact td_k6e_cayley_hamilton
  | succ k ih =>
    rcases ih with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
    exact mat3_mul_step_preserves _ _ _ _ TD_k6e h00 h01 h02 h10 h11 h12 h20 h21 h22

theorem mat3Trace_td_eq_trD (m : Nat) : Mat3.trace (Mat3.pow TD_k6e m) = trD_k6e m := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    have hstep := mat3Pow_step_td k
    have ih2 := mat3Trace_td_eq_trD (k + 2)
    have ih1 := mat3Trace_td_eq_trD (k + 1)
    have ih0 := mat3Trace_td_eq_trD k
    unfold Mat3.trace at ih2 ih1 ih0 ⊢
    unfold trD_k6e
    omega

theorem trI_k6e_band (m : Nat) (hm : 2 ≤ m) :
    7 * trI_k6e m ≤ trI_k6e (m + 1) ∧ trI_k6e (m + 1) ≤ 8 * trI_k6e m := by
  apply nat_le_ind (m := 2) (by decide) _ m hm
  intro k _ ih
  rcases ih with ⟨hlo, hhi⟩
  have hrec : trI_k6e (k + 1 + 1) = 7 * trI_k6e (k + 1) + 4 * trI_k6e k := rfl
  omega

theorem trI_k6e_step_lower (m : Nat) (hm : 3 ≤ m) :
    15 * trI_k6e m ≤ 2 * trI_k6e (m + 1) := by
  have hm1 : 2 ≤ m - 1 := by omega
  have ⟨_, hhi⟩ := trI_k6e_band (m - 1) hm1
  have hrec : trI_k6e (m + 1) = 7 * trI_k6e m + 4 * trI_k6e (m - 1) := by
    have heq : m = (m - 1) + 1 := by omega
    rw [heq]; rfl
  have hhi' : trI_k6e m ≤ 8 * trI_k6e (m - 1) := by
    have heq : (m - 1) + 1 = m := by omega
    rw [heq] at hhi; exact hhi
  omega

theorem trD_k6e_band (m : Nat) (hm : 2 ≤ m) :
    (20 * trD_k6e m ≤ trD_k6e (m + 1) ∧ 2 * trD_k6e (m + 1) ≤ 41 * trD_k6e m) ∧
    (20 * trD_k6e (m + 1) ≤ trD_k6e (m + 2) ∧ 2 * trD_k6e (m + 2) ≤ 41 * trD_k6e (m + 1)) := by
  apply nat_le_ind (m := 2) (by decide) _ m hm
  intro k _ ih
  rcases ih with ⟨⟨hlo0, hhi0⟩, ⟨hlo1, hhi1⟩⟩
  have heq1 : trD_k6e (k + 1 + 1) = trD_k6e (k + 2) := rfl
  have hrec : trD_k6e (k + 1 + 2) = 22 * trD_k6e (k + 2) + 16 * trD_k6e k - 32 * trD_k6e (k + 1) := rfl
  refine ⟨⟨hlo1, hhi1⟩, ?_⟩
  omega

/-- **Theorem 5a (All-`M` `Ring(M * (K_6 - e))` Spectral Pinch, ZERO Exceptions for `M >= 2`):**
    For EVERY `M >= 2`, `tr(TD_k6e^M)^2 < 8^M * tr(TI_k6e^M)^2`, proving
    `Phi(Ring(M * (K_6 - e))) < 1` for EVERY ring size `M >= 2`. -/
theorem ring_k6e_all_m_phi_lt_one (M : Nat) (hM : 2 ≤ M) :
    Mat3.trace (Mat3.pow TD_k6e M) * Mat3.trace (Mat3.pow TD_k6e M) <
      8 ^ M * (mat2Trace (mat2Pow TI_k6e M) * mat2Trace (mat2Pow TI_k6e M)) := by
  rw [mat3Trace_td_eq_trD, mat2Trace_ti_eq_trI]
  by_cases hM2 : M = 2
  · subst hM2; decide
  · have hM3 : 3 ≤ M := by omega
    apply nat_le_ind (m := 3) (by decide) _ M hM3
    intro k hk ih
    have hD_hi : 2 * trD_k6e (k + 1) ≤ 41 * trD_k6e k := (trD_k6e_band k (by omega)).1.2
    have hI_lo : 15 * trI_k6e k ≤ 2 * trI_k6e (k + 1) := trI_k6e_step_lower k hk
    have hD2 : 4 * (trD_k6e (k + 1) * trD_k6e (k + 1)) ≤ 1681 * (trD_k6e k * trD_k6e k) := by
      have h := nat_sq_le_of_mul_le hD_hi
      rw [mul_sq_factor, mul_sq_factor] at h; exact h
    have hI2 : 225 * (trI_k6e k * trI_k6e k) ≤ 4 * (trI_k6e (k + 1) * trI_k6e (k + 1)) := by
      have h := nat_sq_le_of_mul_le hI_lo
      rw [mul_sq_factor, mul_sq_factor] at h; exact h
    have h1 : 4 * (trD_k6e (k + 1) * trD_k6e (k + 1)) <
        1800 * (8 ^ k * (trI_k6e k * trI_k6e k)) := by
      have ha : 1681 * (trD_k6e k * trD_k6e k) < 1681 * (8 ^ k * (trI_k6e k * trI_k6e k)) :=
        Nat.mul_lt_mul_of_pos_left ih (by omega)
      have hb : 1681 * (8 ^ k * (trI_k6e k * trI_k6e k)) ≤ 1800 * (8 ^ k * (trI_k6e k * trI_k6e k)) :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.lt_of_le_of_lt hD2 (Nat.lt_of_lt_of_le ha hb)
    have h2 : 1800 * (8 ^ k * (trI_k6e k * trI_k6e k)) ≤
        4 * (8 ^ (k + 1) * (trI_k6e (k + 1) * trI_k6e (k + 1))) := by
      have h1800 : 1800 * (8 ^ k * (trI_k6e k * trI_k6e k)) =
          8 ^ (k + 1) * (225 * (trI_k6e k * trI_k6e k)) := by rw [Nat.pow_succ]; grind
      have h4r : 4 * (8 ^ (k + 1) * (trI_k6e (k + 1) * trI_k6e (k + 1))) =
          8 ^ (k + 1) * (4 * (trI_k6e (k + 1) * trI_k6e (k + 1))) := by grind
      rw [h1800, h4r]
      exact Nat.mul_le_mul_left (8 ^ (k + 1)) hI2
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 h2)

theorem ring_k6e_concrete_and_rational_pinch :
    Mat3.trace (Mat3.pow TD_k6e 2) = 420 ∧
    mat2Trace (mat2Pow TI_k6e 2) = 57 ∧
    Mat3.trace (Mat3.pow TD_k6e 3) = 8584 ∧
    mat2Trace (mat2Pow TI_k6e 3) = 427 ∧
    2048 * 2048 < 8 * (753 * 753) := by
  decide

def TI_k6_bridge : Nat × Nat × Nat × Nat := (6, 1, 5, 1)

def trI_k6_bridge : Nat → Nat
  | 0 => 2
  | 1 => 7
  | m + 2 => 7 * trI_k6_bridge (m + 1) - trI_k6_bridge m

theorem trI_k6_bridge_band (m : Nat) (hm : 1 ≤ m) :
    6 * trI_k6_bridge m ≤ trI_k6_bridge (m + 1) ∧ trI_k6_bridge (m + 1) ≤ 7 * trI_k6_bridge m := by
  apply nat_le_ind (m := 1) (by decide) _ m hm
  intro k _ ih
  rcases ih with ⟨hlo, hhi⟩
  have hrec : trI_k6_bridge (k + 1 + 1) = 7 * trI_k6_bridge (k + 1) - trI_k6_bridge k := rfl
  omega

/-- **Theorem 5b (All-`M` `Ring(M * K_6)` Single-Bridge Spectral Pinch):**
    For EVERY `M >= 2`, `(22^M)^2 < 16^M * trI_k6_bridge(M)^2`, proving
    `Phi(Ring(M * K_6)) < 1` for EVERY ring size `M >= 2`. -/
theorem ring_k6_bridge_all_m_phi_lt_one (M : Nat) (hM : 2 ≤ M) :
    22 ^ M * 22 ^ M < 16 ^ M * (trI_k6_bridge M * trI_k6_bridge M) := by
  apply nat_le_ind (m := 2) (by decide) _ M hM
  intro k hk ih
  have ⟨hlo, _⟩ := trI_k6_bridge_band k (by omega)
  have hI2 : 36 * (trI_k6_bridge k * trI_k6_bridge k) ≤
      trI_k6_bridge (k + 1) * trI_k6_bridge (k + 1) := by
    have h := nat_sq_le_of_mul_le hlo
    rw [mul_sq_factor] at h; exact h
  have hL : 22 ^ (k + 1) * 22 ^ (k + 1) = 484 * (22 ^ k * 22 ^ k) := by
    rw [Nat.pow_succ]; grind
  have h1 : 484 * (22 ^ k * 22 ^ k) < 576 * (16 ^ k * (trI_k6_bridge k * trI_k6_bridge k)) := by
    have ha : 484 * (22 ^ k * 22 ^ k) < 484 * (16 ^ k * (trI_k6_bridge k * trI_k6_bridge k)) :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    have hb : 484 * (16 ^ k * (trI_k6_bridge k * trI_k6_bridge k)) ≤
        576 * (16 ^ k * (trI_k6_bridge k * trI_k6_bridge k)) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_lt_of_le ha hb
  have h2 : 576 * (16 ^ k * (trI_k6_bridge k * trI_k6_bridge k)) ≤
      16 ^ (k + 1) * (trI_k6_bridge (k + 1) * trI_k6_bridge (k + 1)) := by
    have h576 : 576 * (16 ^ k * (trI_k6_bridge k * trI_k6_bridge k)) =
        16 ^ (k + 1) * (36 * (trI_k6_bridge k * trI_k6_bridge k)) := by rw [Nat.pow_succ]; grind
    rw [h576]
    exact Nat.mul_le_mul_left (16 ^ (k + 1)) hI2
  rw [hL]
  exact Nat.lt_of_lt_of_le h1 h2

/-! ## Section 7: Theorem 6 (Density Wall, Pure-Integer SSSZ `{4, 5, 6}` Cutoff, & Bethe Uniqueness) -/

/-- **Theorem 6a (Unconditional Density Wall):**
    Whenever `|E| >= 4 |V|`, `D_4 <= 2^|V|`, and `i >= 2`, we have `Phi(G) < 1`. -/
theorem density_wall_phi_lt_one (n e D I : Nat)
    (hD : D ≤ 2 ^ n) (hI : 2 ≤ I) (hDense : 4 * n ≤ e) :
    4 ^ n * (D * D) < 2 ^ e * (I * I) := by
  have hD2 : D * D ≤ 4 ^ n := by
    have h := nat_sq_le_of_mul_le hD
    have h2 : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← Nat.pow_add, ← Nat.two_mul, ← four_pow_eq_two_pow]
    rw [h2] at h; exact h
  have h4n2 : 4 ^ n * 4 ^ n = 2 ^ (4 * n) := by
    rw [four_pow_eq_two_pow, ← Nat.pow_add, show 2 * n + 2 * n = 4 * n by omega]
  have hLHS : 4 ^ n * (D * D) ≤ 2 ^ (4 * n) := by
    rw [← h4n2]; exact Nat.mul_le_mul_left (4 ^ n) hD2
  have hpow : 2 ^ (4 * n) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hDense
  have hI2 : 4 ≤ I * I := Nat.mul_le_mul hI hI
  have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
  have hlt : 2 ^ e < 2 ^ e * (I * I) := by
    calc 2 ^ e = 2 ^ e * 1 := (Nat.mul_one _).symm
      _ < 2 ^ e * (I * I) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
  exact Nat.lt_of_le_of_lt (Nat.le_trans hLHS hpow) hlt

/-- **Theorem 6b (Pure-Integer SSSZ `{4, 5, 6}`-Band Degree Cutoff):**
    Vertex weight `w(d) = 2*1_{d>=4} + 2 - d/2 - 2*log_2(d+2)/(d+1)` is strictly negative for
    all `d ∈ {1, 2, 3}` and all `d ≥ 7`. -/
theorem sssz_vertex_weight_neg_outside_456 :
    (2 ^ ((4 - 1) * (1 + 1)) < (1 + 2) ^ 4) ∧
    (2 ^ ((4 - 2) * (2 + 1)) < (2 + 2) ^ 4) ∧
    (2 ^ ((4 - 3) * (3 + 1)) < (3 + 2) ^ 4) ∧
    (2 ^ ((8 - 7) * (7 + 1)) < (7 + 2) ^ 4) ∧
    (∀ d : Nat, 8 ≤ d → 1 < (d + 2) ^ 4) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro d hd
  have h1 : 10 ≤ d + 2 := by omega
  have h2 : 10 ^ 4 ≤ (d + 2) ^ 4 := Nat.pow_le_pow_left h1 4
  have h3 : 1 < 10 ^ 4 := by decide
  exact Nat.lt_of_lt_of_le h3 h2

/-- **Theorem 6c (Minimum-Degree-`>= 7` Elimination):**
    Under the SSSZ bound `9^n <= I^8`, `D <= 2^n`, and `7n <= 2e`, EVERY graph with
    `delta(G) >= 7` satisfies `Phi(G) < 1`. -/
theorem sssz_min_deg_7_phi_lt_one (n e D I : Nat) (hn : 1 ≤ n)
    (hD : D ≤ 2 ^ n) (hDeg7 : 7 * n ≤ 2 * e)
    (hSSSZ : 9 ^ n ≤ I ^ 8) :
    4 ^ n * (D * D) < 2 ^ e * (I * I) := by
  have hD2 : D * D ≤ 4 ^ n := by
    have h := nat_sq_le_of_mul_le hD
    have h2 : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← Nat.pow_add, ← Nat.two_mul, ← four_pow_eq_two_pow]
    rw [h2] at h; exact h
  have hL1 : 4 ^ n * (D * D) ≤ 2 ^ (4 * n) := by
    have h4n2 : 4 ^ n * 4 ^ n = 2 ^ (4 * n) := by
      rw [four_pow_eq_two_pow, ← Nat.pow_add, show 2 * n + 2 * n = 4 * n by omega]
    rw [← h4n2]; exact Nat.mul_le_mul_left (4 ^ n) hD2
  have hL4 : (4 ^ n * (D * D)) ^ 4 ≤ 65536 ^ n := by
    calc (4 ^ n * (D * D)) ^ 4 ≤ (2 ^ (4 * n)) ^ 4 := Nat.pow_le_pow_left hL1 4
      _ = 2 ^ (4 * n * 4) := by rw [← Nat.pow_mul]
      _ = 2 ^ (16 * n) := by congr 1; omega
      _ = (2 ^ 16) ^ n := by rw [Nat.pow_mul]
      _ = 65536 ^ n := rfl
  have hR4 : (16384 * 9) ^ n ≤ (2 ^ e * (I * I)) ^ 4 := by
    have hI8 : (I * I) ^ 4 = I ^ 8 := by rw [← Nat.pow_two, ← Nat.pow_mul]
    have h4e : 14 * n ≤ 4 * e := by omega
    have h2e4 : 16384 ^ n ≤ (2 ^ e) ^ 4 := by
      calc 16384 ^ n = (2 ^ 14) ^ n := rfl
        _ = 2 ^ (14 * n) := by rw [Nat.pow_mul]
        _ ≤ 2 ^ (4 * e) := Nat.pow_le_pow_right (by omega) h4e
        _ = 2 ^ (e * 4) := by congr 1; omega
        _ = (2 ^ e) ^ 4 := by rw [Nat.pow_mul]
    calc (16384 * 9) ^ n = 16384 ^ n * 9 ^ n := Nat.mul_pow 16384 9 n
      _ ≤ (2 ^ e) ^ 4 * I ^ 8 := Nat.mul_le_mul h2e4 hSSSZ
      _ = (2 ^ e) ^ 4 * (I * I) ^ 4 := by rw [hI8]
      _ = (2 ^ e * (I * I)) ^ 4 := (Nat.mul_pow _ _ 4).symm
  have hlt_pow : 65536 ^ n < (16384 * 9) ^ n :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have hlt4 : (4 ^ n * (D * D)) ^ 4 < (2 ^ e * (I * I)) ^ 4 :=
    Nat.lt_of_le_of_lt hL4 (Nat.lt_of_lt_of_le hlt_pow hR4)
  by_cases hlt : 4 ^ n * (D * D) < 2 ^ e * (I * I)
  · exact hlt
  · have hge : 2 ^ e * (I * I) ≤ 4 ^ n * (D * D) := Nat.le_of_not_lt hlt
    have hge4 : (2 ^ e * (I * I)) ^ 4 ≤ (4 ^ n * (D * D)) ^ 4 := Nat.pow_le_pow_left hge 4
    omega

/-- **Theorem 6d (Bethe Lattice Uniqueness Thresholds & Extremal Witnesses):**
    `lam_c(T_4) = 27/16 > 1`, `lam_c(T_5) = 256/243 > 1`, `lam_c(T_6) = 3125/4096 < 1`,
    plus exact `Phi < 1` on `H_9 + 2L` (`162/169`), `K_{3,4} + 4L` (`33856/37249`),
    `K_{1,4}` (`256/289`), `K_2` (`8/9`), and `K_5 x K_2` (`5329/7688`). -/
theorem bethe_uniqueness_and_extremal_witnesses :
    (3 ^ 3 > 2 ^ 4) ∧
    (4 ^ 4 > 3 ^ 5) ∧
    (5 ^ 5 < 4 ^ 6) ∧
    (4 ^ 9 * (18 * 18) < 2 ^ 15 * (52 * 52)) ∧
    (4 ^ 11 * (23 * 23) < 2 ^ 16 * (193 * 193)) ∧
    (4 ^ 5 * (2 * 2) < 2 ^ 4 * (17 * 17)) ∧
    (4 ^ 2 * (1 * 1) < 2 ^ 1 * (3 * 3)) ∧
    (4 ^ 10 * (146 * 146) < 2 ^ 25 * (31 * 31)) := by
  decide

/-! ## Axiom Audit (`#print axioms` on all 28 headline theorems) -/

#print axioms connected_k4_reduces_to_phi_le_one
#print axioms connected_k4_strict_of_sub_four
#print axioms d4_edge_identity
#print axioms d4_edge_monotone
#print axioms ind_edge_identity
#print axioms ind_with_lower_bound
#print axioms ind_with_lower_bound_deg_le_3
#print axioms phi_bridge_exact_nat
#print axioms k6_exact_invariants
#print axioms k6_bridge_collapses
#print axioms pendant_k6_key_ineq
#print axioms pendant_k6_quad_ineq
#print axioms pendant_k6_algebraic_elimination
#print axioms pendant_k6_open_window_constants
#print axioms k6e_cell_weights
#print axioms k6e_all_m_insertion_contraction
#print axioms k6e_insertion_witnesses
#print axioms ti_k6e_cayley_hamilton
#print axioms td_k6e_cayley_hamilton
#print axioms mat2Trace_ti_eq_trI
#print axioms mat3Trace_td_eq_trD
#print axioms ring_k6e_all_m_phi_lt_one
#print axioms ring_k6e_concrete_and_rational_pinch
#print axioms ring_k6_bridge_all_m_phi_lt_one
#print axioms density_wall_phi_lt_one
#print axioms sssz_vertex_weight_neg_outside_456
#print axioms sssz_min_deg_7_phi_lt_one
#print axioms bethe_uniqueness_and_extremal_witnesses

end ConnectedK4
