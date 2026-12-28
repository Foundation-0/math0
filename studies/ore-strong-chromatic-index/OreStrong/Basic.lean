/-!
# Strong edge colourings of finite graphs given by edge lists

A graph is a list `E` of edges `(u, v)` of natural-number vertices.  Two edges conflict
if they share a vertex or some edge of `E` joins an endpoint of one to an endpoint of
the other.  A strong `k`-colouring assigns to every edge index `i < E.length` a colour
`c i < k` such that edges with distinct indices that conflict get distinct colours.
Everything here is computable, so concrete instances are settled by `decide +kernel`.
-/

namespace OreStrong

/-- An edge between two natural-number vertices. -/
abbrev Edge := Nat × Nat

/-- `i`-th edge of the list (a default edge `(0, 0)` past the end). -/
def nth : List Edge → Nat → Edge
  | [], _ => (0, 0)
  | e :: _, 0 => e
  | _ :: l, i + 1 => nth l i

/-- `u` and `v` are adjacent in `E`. -/
def adjB (E : List Edge) (u v : Nat) : Bool :=
  E.any (fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u)))

/-- The edges `e` and `f` share a vertex or are joined by an edge of `E`. -/
def conflictB (E : List Edge) (e f : Edge) : Bool :=
  decide (e.1 = f.1) || decide (e.1 = f.2) || decide (e.2 = f.1) || decide (e.2 = f.2) ||
  adjB E e.1 f.1 || adjB E e.1 f.2 || adjB E e.2 f.1 || adjB E e.2 f.2

/-- `c` is a strong edge colouring of `E` with colours `0, …, k-1`. -/
def IsStrong (E : List Edge) (k : Nat) (c : Nat → Nat) : Prop :=
  (∀ i, i < E.length → c i < k) ∧
  (∀ i j, i < E.length → j < E.length → i ≠ j →
    conflictB E (nth E i) (nth E j) = true → c i ≠ c j)

/-- `E` has a strong edge colouring with at most `k` colours (`χ'_s(E) ≤ k`). -/
def StrongColorable (E : List Edge) (k : Nat) : Prop := ∃ c, IsStrong E k c

/-- Degree of `v`: the number of edges of `E` containing `v`. -/
def deg (E : List Edge) (v : Nat) : Nat :=
  (E.filter (fun e => decide (e.1 = v) || decide (e.2 = v))).length

/-- Ore-degree `θ(E) = max_{uv ∈ E} (d(u) + d(v))` (0 for the empty graph). -/
def ore (E : List Edge) : Nat :=
  (E.map (fun e => deg E e.1 + deg E e.2)).foldr Nat.max 0

/-- `side` is a proper 2-colouring of the vertices of `E` (so `E` is bipartite). -/
def bipartiteB (E : List Edge) (side : Nat → Bool) : Bool :=
  E.all (fun e => !decide (side e.1 = side e.2))

/-- No loops and no repeated edge (in either orientation): `E` is a simple graph. -/
def simpleB : List Edge → Bool
  | [] => true
  | e :: l => !decide (e.1 = e.2) && l.all (fun f => !((decide (f.1 = e.1) && decide (f.2 = e.2)) ||
      (decide (f.1 = e.2) && decide (f.2 = e.1))))
      && simpleB l

/-- `i`-th entry of a colour table (0 past the end). -/
def nthC : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthC l i

/-- Indices `0, …, n-1` as a list (structural, so kernel reduction is cheap). -/
def idx (n : Nat) : List Nat := List.range n

/-- Boolean strong-colouring checker for a colour table. -/
def checkColoring (E : List Edge) (k : Nat) (col : List Nat) : Bool :=
  (idx E.length).all (fun i => decide (nthC col i < k)) &&
  (idx E.length).all (fun i => (idx E.length).all (fun j =>
    decide (i = j) || !conflictB E (nth E i) (nth E j) || !decide (nthC col i = nthC col j)))

theorem checkColoring_sound (E : List Edge) (k : Nat) (col : List Nat)
    (h : checkColoring E k col = true) : IsStrong E k (nthC col) := by
  unfold checkColoring at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, fun i j hi hj hij hc => ?_⟩
  · have := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    simpa using this
  · have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h3
    rcases h3 with (h3 | h3) | h3
    · exact absurd h3 hij
    · rw [hc] at h3; exact absurd h3 (by decide)
    · exact h3

/-- A checked colour table gives `χ'_s ≤ k`. -/
theorem colorable_of_check (E : List Edge) (k : Nat) (col : List Nat)
    (h : checkColoring E k col = true) : StrongColorable E k :=
  ⟨nthC col, checkColoring_sound E k col h⟩

/-- Colourability is monotone in the number of colours. -/
theorem StrongColorable.mono {E : List Edge} {k l : Nat} (h : StrongColorable E k)
    (hkl : k ≤ l) : StrongColorable E l := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun i hi => Nat.lt_of_lt_of_le (h1 i hi) hkl, h2⟩

/-- Every graph is strongly colourable with one colour per edge. -/
theorem colorable_length (E : List Edge) : StrongColorable E E.length :=
  ⟨fun i => i, fun _ hi => hi, fun _ _ _ _ hij _ => hij⟩

end OreStrong
