/-
  Transitivity Parity-Deficit Theorem (Init-only, Lean 4.37.1, no Mathlib).

  An r-uniform multi-hypergraph on vertices {0,…,n-1} is a list `E` of edges,
  each edge a duplicate-free list of `r` vertices below `n`.

  * `handshake_uniform` : Σ_v deg v = r · |E|           (double counting)
  * `deficit_eq_mod`     : if every degree ≤ Δ and |E| = ⌊nΔ/r⌋ then the total
                           degree deficit Σ_v (Δ - deg v) equals (nΔ) mod r
  * `parity_deficit_not_regular` : if r ∤ nΔ and r ≤ n, every hypergraph with
                           max degree ≤ Δ and the maximum ⌊nΔ/r⌋ edges is NOT
                           regular (so not vertex-transitive)
  * `deficient_count_bounds` : between 1 and (nΔ mod r) ≤ r-1 vertices are deficient
  * `regular_divisible`  : a regular hypergraph of degree c has r ∣ n·c
  * graph case r = 2 with n, Δ odd: exactly one vertex has degree Δ-1.
  * instance n = 17, Δ = 5 (R(3,6)): extremal 42-edge graphs are not regular,
    and every regular graph with max degree ≤ 5 on 17 vertices has ≤ 34 edges.
-/
namespace RamseyMod4.Parity

/-- degree of `v` in the edge list `E` -/
def deg (E : List (List Nat)) (v : Nat) : Nat :=
  (E.map fun e => if v ∈ e then 1 else 0).sum

/-- degree sequence on vertices `0,…,n-1` -/
def degs (n : Nat) (E : List (List Nat)) : List Nat := (List.range n).map (deg E)

/-- well-formed r-uniform hypergraph on `n` vertices -/
def Uniform (n r : Nat) (E : List (List Nat)) : Prop :=
  ∀ e ∈ E, e.Nodup ∧ e.length = r ∧ ∀ x ∈ e, x < n

theorem sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero {α : Type} (L : List α) : (L.map fun _ => (0 : Nat)).sum = 0 := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; rw [Nat.succ_mul]; omega

theorem sum_indicator_eq (n a : Nat) :
    ((List.range n).map fun v => if v = a then 1 else 0).sum = if a < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h1 : a < n
    · have h2 : a < n + 1 := by omega
      have h3 : n ≠ a := by omega
      simp [h1, h2, h3]
    · by_cases h4 : a = n
      · subst h4; simp
      · have h5 : ¬ a < n + 1 := by omega
        have h6 : n ≠ a := by omega
        simp [h1, h5, h6]

theorem sum_indicator_mem (n : Nat) (e : List Nat) (hnd : e.Nodup) (hlt : ∀ x ∈ e, x < n) :
    ((List.range n).map fun v => if v ∈ e then 1 else 0).sum = e.length := by
  induction e with
  | nil => simp only [List.not_mem_nil, ite_false, List.length_nil]; exact sum_map_zero _
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have hl : ∀ x ∈ l, x < n := fun x hx => hlt x (List.mem_cons_of_mem a hx)
    have ha : a < n := hlt a (List.mem_cons_self)
    have split : ∀ v, (if v ∈ a :: l then 1 else 0) =
        (if v = a then 1 else 0) + (if v ∈ l then 1 else 0) := by
      intro v
      by_cases hv : v = a
      · subst hv; simp [hnd.1]
      · simp [hv]
    simp only [split]
    rw [sum_map_add, sum_indicator_eq, ih hnd.2 hl]
    simp [ha]; omega

/-- double counting: Σ_v deg v = Σ_e |e| -/
theorem handshake (n : Nat) (E : List (List Nat))
    (h : ∀ e ∈ E, e.Nodup ∧ ∀ x ∈ e, x < n) :
    (degs n E).sum = (E.map List.length).sum := by
  induction E with
  | nil => simp only [degs, List.map_nil, List.sum_nil]; exact sum_map_zero _
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have hes : ∀ f ∈ es, f.Nodup ∧ ∀ x ∈ f, x < n := fun f hf => h f (List.mem_cons_of_mem e hf)
    have step : degs n (e :: es) = (List.range n).map
        (fun v => (if v ∈ e then 1 else 0) + deg es v) := by
      simp [degs, deg]
    rw [step, sum_map_add, sum_indicator_mem n e he.1 he.2]
    simp only [List.map_cons, List.sum_cons]
    have := ih hes
    simp only [degs] at this
    rw [this]

theorem handshake_uniform (n r : Nat) (E : List (List Nat)) (h : Uniform n r E) :
    (degs n E).sum = r * E.length := by
  rw [handshake n E (fun e he => ⟨(h e he).1, (h e he).2.2⟩)]
  have : (E.map List.length) = E.map (fun _ => r) := by
    apply List.map_congr_left; intro e he; exact (h e he).2.1
  rw [this, sum_map_const, Nat.mul_comm]

theorem length_degs (n : Nat) (E : List (List Nat)) : (degs n E).length = n := by
  simp [degs]

/-- deficit bookkeeping on an arbitrary list bounded by Δ -/
theorem deficit_add_sum (ds : List Nat) (Δ : Nat) (hle : ∀ d ∈ ds, d ≤ Δ) :
    (ds.map fun d => Δ - d).sum + ds.sum = ds.length * Δ := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    have ha := hle a List.mem_cons_self
    have hl : ∀ d ∈ l, d ≤ Δ := fun d hd => hle d (List.mem_cons_of_mem a hd)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih hl; omega

/-- Arithmetic core: total deficit of an extremal degree sequence equals nΔ mod r. -/
theorem deficit_eq_mod (ds : List Nat) (Δ r e : Nat) (hle : ∀ d ∈ ds, d ≤ Δ)
    (hsum : ds.sum = r * e) (he : e = ds.length * Δ / r) :
    (ds.map fun d => Δ - d).sum = ds.length * Δ % r := by
  have h1 := deficit_add_sum ds Δ hle
  have h2 := Nat.div_add_mod (ds.length * Δ) r
  subst he; omega

/-- a constant list has deficit n·(Δ - c) -/
theorem deficit_const (ds : List Nat) (Δ c : Nat) (hc : ∀ d ∈ ds, d = c) :
    (ds.map fun d => Δ - d).sum = ds.length * (Δ - c) := by
  have : (ds.map fun d => Δ - d) = ds.map (fun _ => Δ - c) := by
    apply List.map_congr_left; intro d hd; rw [hc d hd]
  rw [this, sum_map_const]

/-- Arithmetic non-regularity: degree sequence version. -/
theorem not_constant_of_deficit (ds : List Nat) (Δ r e : Nat) (hle : ∀ d ∈ ds, d ≤ Δ)
    (hsum : ds.sum = r * e) (he : e = ds.length * Δ / r)
    (hnd : ds.length * Δ % r ≠ 0) (hrn : r ≤ ds.length) (hr : 0 < r) :
    ¬ ∃ c, ∀ d ∈ ds, d = c := by
  intro ⟨c, hc⟩
  have h1 := deficit_eq_mod ds Δ r e hle hsum he
  rw [deficit_const ds Δ c hc] at h1
  have hmod : ds.length * Δ % r < r := Nat.mod_lt _ hr
  by_cases hcd : c < Δ
  · have : ds.length * 1 ≤ ds.length * (Δ - c) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have : Δ - c = 0 := by omega
    rw [this, Nat.mul_zero] at h1; omega

/-- number of entries `< Δ` is at most the total deficit -/
theorem count_lt_le_deficit (ds : List Nat) (Δ : Nat) :
    (ds.filter fun d => decide (d < Δ)).length ≤ (ds.map fun d => Δ - d).sum := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    by_cases h : a < Δ
    · simp only [List.filter_cons, h, decide_true, ite_true, List.length_cons,
        List.map_cons, List.sum_cons]; omega
    · simp only [List.filter_cons, h, decide_false, List.map_cons, List.sum_cons]
      simp; omega

/-- positive deficit forces some entry `< Δ` -/
theorem exists_lt_of_deficit_pos (ds : List Nat) (Δ : Nat)
    (h : 0 < (ds.map fun d => Δ - d).sum) : 0 < (ds.filter fun d => decide (d < Δ)).length := by
  induction ds with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a < Δ
    · simp [ha]
    · simp only [List.map_cons, List.sum_cons] at h
      have : Δ - a = 0 := by omega
      rw [this, Nat.zero_add] at h
      simp only [List.filter_cons, ha, decide_false]
      simpa using ih h

/-- Deficient-vertex count bounds: 1 ≤ #deficient ≤ nΔ mod r ≤ r - 1. -/
theorem deficient_count_bounds_list (ds : List Nat) (Δ r e : Nat) (hle : ∀ d ∈ ds, d ≤ Δ)
    (hsum : ds.sum = r * e) (he : e = ds.length * Δ / r) (hnd : ds.length * Δ % r ≠ 0) (hr : 0 < r) :
    1 ≤ (ds.filter fun d => decide (d < Δ)).length ∧
    (ds.filter fun d => decide (d < Δ)).length ≤ ds.length * Δ % r ∧
    ds.length * Δ % r ≤ r - 1 := by
  have h1 := deficit_eq_mod ds Δ r e hle hsum he
  have hmod : ds.length * Δ % r < r := Nat.mod_lt _ hr
  refine ⟨?_, ?_, by omega⟩
  · have := exists_lt_of_deficit_pos ds Δ (by omega); omega
  · have := count_lt_le_deficit ds Δ; omega

/-! ### Hypergraph statements -/

theorem degs_le (n Δ : Nat) (E : List (List Nat)) (hΔ : ∀ v, v < n → deg E v ≤ Δ) :
    ∀ d ∈ degs n E, d ≤ Δ := by
  intro d hd
  simp only [degs, List.mem_map, List.mem_range] at hd
  obtain ⟨v, hv, rfl⟩ := hd; exact hΔ v hv

/-- **Transitivity Parity-Deficit Theorem** (r-uniform). If r ∤ nΔ and r ≤ n, then no
r-uniform hypergraph on n vertices with maximum degree ≤ Δ and the maximum possible
⌊nΔ/r⌋ edges is regular; in particular none is vertex-transitive. -/
theorem parity_deficit_not_regular (n r Δ : Nat) (E : List (List Nat)) (hU : Uniform n r E)
    (hΔ : ∀ v, v < n → deg E v ≤ Δ) (hmax : E.length = n * Δ / r)
    (hnd : n * Δ % r ≠ 0) (hrn : r ≤ n) (hr : 0 < r) :
    ¬ ∃ c, ∀ v, v < n → deg E v = c := by
  intro ⟨c, hc⟩
  have hl := length_degs n E
  apply not_constant_of_deficit (degs n E) Δ r E.length (degs_le n Δ E hΔ)
    (handshake_uniform n r E hU) (by rw [hl]; exact hmax) (by rw [hl]; exact hnd) (by rw [hl]; exact hrn) hr
  refine ⟨c, ?_⟩
  intro d hd
  simp only [degs, List.mem_map, List.mem_range] at hd
  obtain ⟨v, hv, rfl⟩ := hd; exact hc v hv

/-- deficient-vertex count for an extremal hypergraph -/
theorem deficient_count_bounds (n r Δ : Nat) (E : List (List Nat)) (hU : Uniform n r E)
    (hΔ : ∀ v, v < n → deg E v ≤ Δ) (hmax : E.length = n * Δ / r) (hnd : n * Δ % r ≠ 0) (hr : 0 < r) :
    1 ≤ ((degs n E).filter fun d => decide (d < Δ)).length ∧
    ((degs n E).filter fun d => decide (d < Δ)).length ≤ n * Δ % r ∧
    n * Δ % r ≤ r - 1 := by
  have hl := length_degs n E
  have := deficient_count_bounds_list (degs n E) Δ r E.length (degs_le n Δ E hΔ)
    (handshake_uniform n r E hU) (by rw [hl]; exact hmax) (by rw [hl]; exact hnd) hr
  rw [hl] at this; exact this

/-- A regular r-uniform hypergraph of degree c satisfies n·c = r·|E|, so r ∣ n·c. -/
theorem regular_divisible (n r c : Nat) (E : List (List Nat)) (hU : Uniform n r E)
    (hc : ∀ v, v < n → deg E v = c) : n * c = r * E.length ∧ r ∣ n * c := by
  have h := handshake_uniform n r E hU
  have : degs n E = (List.range n).map (fun _ => c) := by
    apply List.map_congr_left; intro v hv; exact hc v (List.mem_range.mp hv)
  rw [this, sum_map_const, List.length_range] at h
  exact ⟨h, ⟨E.length, h⟩⟩

/-- Graph case (r = 2), n and Δ odd: exactly one vertex is deficient, with degree Δ - 1. -/
theorem graph_odd_unique_deficit (n Δ : Nat) (E : List (List Nat)) (hU : Uniform n 2 E)
    (hΔ : ∀ v, v < n → deg E v ≤ Δ) (hmax : E.length = n * Δ / 2) (hodd : n * Δ % 2 = 1) :
    ((degs n E).filter fun d => decide (d < Δ)).length = 1 ∧
    ((degs n E).map fun d => Δ - d).sum = 1 := by
  have hl := length_degs n E
  have h1 := deficient_count_bounds n 2 Δ E hU hΔ hmax (by omega) (by decide)
  have h2 := deficit_eq_mod (degs n E) Δ 2 E.length (degs_le n Δ E hΔ)
    (handshake_uniform n 2 E hU) (by rw [hl]; exact hmax)
  rw [hl] at h2
  constructor <;> omega

/-- Regular graphs on an odd number of vertices have even degree. -/
theorem regular_odd_order_even_degree (n c : Nat) (E : List (List Nat)) (hU : Uniform n 2 E)
    (hc : ∀ v, v < n → deg E v = c) (hn : n % 2 = 1) : c % 2 = 0 := by
  have ⟨h, _⟩ := regular_divisible n 2 c E hU hc
  have : (n * c) % 2 = 0 := by omega
  rw [Nat.mul_mod, hn, Nat.one_mul, Nat.mod_mod] at this; exact this

/-! ### R(3,6), n = 17 instance (triangle-free + α ≤ 5 ⇒ Δ ≤ 5) -/

/-- 17·5 = 85 is odd: any 42-edge graph on 17 vertices with max degree ≤ 5 is not regular,
and has exactly one vertex of degree 4. -/
theorem r36_n17_extremal_not_regular (E : List (List Nat)) (hU : Uniform 17 2 E)
    (hΔ : ∀ v, v < 17 → deg E v ≤ 5) (h42 : E.length = 42) :
    (¬ ∃ c, ∀ v, v < 17 → deg E v = c) ∧
    ((degs 17 E).filter fun d => decide (d < 5)).length = 1 := by
  refine ⟨parity_deficit_not_regular 17 2 5 E hU hΔ (by rw [h42]) (by decide) (by decide) (by decide), ?_⟩
  exact (graph_odd_unique_deficit 17 5 E hU hΔ (by rw [h42]) (by decide)).1

/-- Any regular graph on 17 vertices with max degree ≤ 5 has at most 34 edges
(vertex-transitive graphs are regular, so this bounds every transitive (3,6)-graph). -/
theorem r36_n17_regular_le_34 (E : List (List Nat)) (c : Nat) (hU : Uniform 17 2 E)
    (hΔ : ∀ v, v < 17 → deg E v ≤ 5) (hc : ∀ v, v < 17 → deg E v = c) : E.length ≤ 34 := by
  have ⟨h, _⟩ := regular_divisible 17 2 c E hU hc
  have heven := regular_odd_order_even_degree 17 c E hU hc (by decide)
  have hc5 : c ≤ 5 := by rw [← hc 0 (by decide)]; exact hΔ 0 (by decide)
  omega

/-- General R(3,k) form: Δ = k-1 and n(k-1) odd ⇒ regular graphs lose ≥ n/2 edges
relative to the extremal count ⌊n(k-1)/2⌋. -/
theorem r3k_regular_gap (n k : Nat) (E : List (List Nat)) (c : Nat) (hU : Uniform n 2 E)
    (hΔ : ∀ v, v < n → deg E v ≤ k - 1) (hc : ∀ v, v < n → deg E v = c)
    (hn : n % 2 = 1) (hk : (k - 1) % 2 = 1) (hpos : 0 < n) :
    2 * E.length ≤ n * (k - 2) := by
  have ⟨h, _⟩ := regular_divisible n 2 c E hU hc
  have heven := regular_odd_order_even_degree n c E hU hc hn
  have hck : c ≤ k - 1 := by rw [← hc 0 hpos]; exact hΔ 0 hpos
  have : c ≤ k - 2 := by omega
  have : n * c ≤ n * (k - 2) := Nat.mul_le_mul_left _ this
  omega

end RamseyMod4.Parity
