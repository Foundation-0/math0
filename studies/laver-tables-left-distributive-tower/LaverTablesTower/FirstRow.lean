import LaverTablesTower.Period

/-!
# Exact periods by kernel evaluation

`rows M n` stores one period of each of the rows `0, …, n - 1` of the mask recursion.
It is proved to agree with the recursion, so evaluating it certifies entries of the real tables.
-/
namespace LaverTablesTower

/-- `l` is one full period of the row of `z`. -/
structure IsCycle (M z : Nat) (l : List Nat) : Prop where
  pos : 0 < l.length
  val : ∀ j, j < l.length → row M z j = l.getD j 0
  last : row M z (l.length - 1) = 0

theorem IsCycle.get {M z : Nat} {l : List Nat} (h : IsCycle M z l) (j : Nat) :
    row M z j = l.getD (j % l.length) 0 := by
  rw [← h.val _ (Nat.mod_lt _ h.pos)]
  have := row_periodic_mul M z l.length h.pos h.last (j / l.length) (j % l.length)
  rwa [Nat.mod_add_div] at this

/-- Entry `j` of a stored cycle. -/
def entry (l : List Nat) (j : Nat) : Nat := l.getD (j % l.length) 0

/-- Binary heap holding the stored rows. -/
inductive Heap where
  | nil : Heap
  | node (v : List Nat) (l r : Heap) : Heap

namespace Heap

/-- Look up index `i`: `0` is the root, odd indices go left, even ones right. -/
def get : Heap → Nat → List Nat
  | nil, _ => []
  | node v l r, i => if i = 0 then v
      else if i % 2 = 1 then get l ((i - 1) / 2) else get r ((i - 1) / 2)

/-- Store `x` at index `i`; the first argument is fuel. -/
def put (x : List Nat) : Nat → Heap → Nat → Heap
  | 0, nil, _ => node x nil nil
  | 0, node _ l r, _ => node x l r
  | f + 1, nil, i => if i = 0 then node x nil nil
      else if i % 2 = 1 then node [] (put x f nil ((i - 1) / 2)) nil
      else node [] nil (put x f nil ((i - 1) / 2))
  | f + 1, node v l r, i => if i = 0 then node x l r
      else if i % 2 = 1 then node v (put x f l ((i - 1) / 2)) r
      else node v l (put x f r ((i - 1) / 2))

theorem get_put (x : List Nat) : ∀ f h i j, i ≤ f →
    get (put x f h i) j = if j = i then x else get h j := by
  intro f
  induction f with
  | zero =>
    intro h i j hi
    have : i = 0 := by omega
    subst this
    cases h <;> simp only [put, get] <;> by_cases hj : j = 0 <;> simp [hj]
  | succ f ih =>
    intro h i j hi
    have hh : (i - 1) / 2 ≤ f := by omega
    have half : i ≠ 0 → j ≠ 0 → i % 2 = j % 2 → ((j - 1) / 2 = (i - 1) / 2 ↔ j = i) := by omega
    cases h <;> simp only [put, get] <;> by_cases h0 : i = 0 <;> by_cases h1 : i % 2 = 1 <;>
      by_cases hj : j = 0 <;> by_cases h2 : j % 2 = 1 <;>
      simp only [h0, h1, hj, h2, ↓reduceIte, get, ih _ _ _ hh] <;> grind

end Heap

/-- Follow the row of `z` from the value `s`, using the stored rows below `z`.  Matching on `s`
makes the kernel evaluate it before it is stored. -/
def follow (M : Nat) (R : Heap) (z : Nat) : Nat → Nat → List Nat
  | 0, s => [s]
  | _ + 1, 0 => [0]
  | f + 1, s + 1 => (s + 1) :: follow M R z f (entry (R.get s) (M - 1 - z))

/-- The stored rows `0, …, n - 1`. -/
def rows (M : Nat) : Nat → Heap
  | 0 => .nil
  | z + 1 => (fun R => Heap.put (follow M R z z z) z R z) (rows M z)

theorem follow_spec {M z : Nat} {R : Heap}
    (hR : ∀ i, i < z → IsCycle M i (R.get i)) :
    ∀ f s i, s ≤ f → row M z i = s →
      0 < (follow M R z f s).length ∧
      (∀ j, j < (follow M R z f s).length → row M z (i + j) = (follow M R z f s).getD j 0) ∧
      row M z (i + ((follow M R z f s).length - 1)) = 0 := by
  intro f
  induction f with
  | zero =>
    intro s i hs hi
    have : s = 0 := by omega
    subst this
    refine ⟨Nat.one_pos, fun j hj => ?_, hi⟩
    have : j = 0 := by simp [follow] at hj; exact hj
    subst this; exact hi
  | succ f ih =>
    intro s i hs hi
    rcases s with _ | s
    · refine ⟨Nat.one_pos, fun j hj => ?_, hi⟩
      have : j = 0 := by simp [follow] at hj; exact hj
      subst this; exact hi
    · have hz : s + 1 ≤ z := by rw [← hi]; exact row_le _ _ _
      have hc := hR s (by omega)
      have hn2 : row M z (i + 1) = row M s (M - 1 - z) := by
        rw [row_succ, hi, ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
      have hn : row M z (i + 1) = entry (R.get s) (M - 1 - z) := by rw [hn2, hc.get]; rfl
      have hl := row_le M s (M - 1 - z)
      obtain ⟨h1, h2, h3⟩ := ih _ (i + 1) (by rw [← hn, hn2]; omega) hn
      show 0 < ((s + 1) :: follow M R z f (entry (R.get s) (M - 1 - z))).length ∧ _
      refine ⟨Nat.succ_pos _, fun j hj => ?_, ?_⟩
      · rcases j with _ | j
        · exact hi
        · have h4 := h2 j (by simp only [follow, List.length_cons] at hj; omega)
          rw [Nat.add_right_comm] at h4; exact h4
      · rw [follow, List.length_cons, Nat.add_sub_cancel]
        have e2 : ∀ L, 0 < L → i + 1 + (L - 1) = i + L := by intro L hL; omega
        rw [e2 _ h1] at h3; exact h3

/-- **Correctness of the stored rows.** -/
theorem rows_spec (M : Nat) : ∀ n i, i < n → IsCycle M i ((rows M n).get i) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    show IsCycle M i ((Heap.put (follow M (rows M n) n n n) n (rows M n) n).get i)
    rw [Heap.get_put _ _ _ _ _ (Nat.le_refl n)]
    by_cases h : i = n
    · subst h
      rw [ite_eq_left rfl]
      obtain ⟨h1, h2, h3⟩ := follow_spec (M := M) (z := i) (R := rows M i) ih i i 0
        (Nat.le_refl _) (row_zero _ _)
      refine ⟨h1, fun j hj => ?_, ?_⟩
      · have := h2 j hj; rw [Nat.zero_add] at this; exact this
      · rw [Nat.zero_add] at h3; exact h3
    · rw [ite_eq_right h]; exact ih i (by omega)

/-- The period of a residue is the length of its stored cycle. -/
theorem per_eq_length {m a : Nat} {l : List Nat} (h : IsCycle (2 ^ m) (cmask m a) l)
    (hl : ∀ j, j < l.length - 1 → l.getD j 0 ≠ 0) : per m a = l.length := by
  obtain ⟨o, ho⟩ := isOrd_exists (cmask m a)
  rw [per_of_ord ho]
  have hz := cmask_lt m a
  have hO : Ord (2 ^ m) (cmask m a) o := fun j => by rw [row_same hz]; exact ho j
  have hp := Nat.two_pow_pos o
  have h1 := Nat.le_of_dvd (by omega) ((hO _).1 h.last)
  have h2 := h.pos
  apply Classical.byContradiction
  intro h3
  have h4 := (hO (2 ^ o - 1)).2 ⟨1, by omega⟩
  rw [h.val _ (by omega)] at h4
  exact hl _ (by omega) h4

/-- An entry `a * (j + 1)` read from a stored cycle. -/
theorem laverMul_of_cycle {m a : Nat} {l : List Nat} (h : IsCycle (2 ^ m) (cmask m a) l)
    {j : Nat} (hj : j < l.length) (hj2 : j < 2 ^ m) :
    laverMul m a (j + 1) = (2 ^ m - l.getD j 0) % 2 ^ m := by
  have e : (j + 1 + (2 ^ m - 1)) % 2 ^ m = j := by
    have : j + 1 + (2 ^ m - 1) = j + 2 ^ m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
  unfold laverMul
  rw [e, ← h.val _ hj]; rfl

/-- No zero before the end. -/
def endsOnce (l : List Nat) : Bool := l.dropLast.all (fun x => decide (x ≠ 0))

theorem endsOnce_spec {l : List Nat} (h : endsOnce l = true) :
    ∀ j, j < l.length - 1 → l.getD j 0 ≠ 0 := by
  intro j hj
  unfold endsOnce at h
  rw [List.all_eq_true] at h
  have hj2 : j < l.dropLast.length := by rw [List.length_dropLast]; exact hj
  have := h _ (List.getElem_mem hj2)
  rw [List.getElem_dropLast] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simpa using this

/-- The stored cycle of the residue `a` of `A_m`. -/
def cycle1 (m a : Nat) : List Nat := (rows (2 ^ m) (cmask m a + 1)).get (cmask m a)

theorem cycle1_spec (m a : Nat) : IsCycle (2 ^ m) (cmask m a) (cycle1 m a) :=
  rows_spec (2 ^ m) (cmask m a + 1) (cmask m a) (Nat.lt_succ_self _)

/-- Certificate form: evaluate one stored cycle to read a period. -/
theorem per_cert (m a p : Nat)
    (h : (decide ((cycle1 m a).length = p) && endsOnce (cycle1 m a)) = true) : per m a = p := by
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  rw [per_eq_length (cycle1_spec m a) (endsOnce_spec h.2), h.1]

/-- Certificate form for the entries of one period of a row. -/
theorem row_cert (m a : Nat) (L : List Nat)
    (h : (decide ((cycle1 m a).map (fun x => (2 ^ m - x) % 2 ^ m) = L) &&
      decide ((cycle1 m a).length ≤ 2 ^ m)) = true) :
    (List.range L.length).map (fun j => laverMul m a (j + 1)) = L := by
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hc := cycle1_spec m a
  generalize cycle1 m a = l at *
  subst h1
  apply List.ext_getElem
  · simp
  · intro j h3 h4
    have h5 : j < l.length := by simpa using h4
    simp only [List.getElem_map, List.getElem_range]
    rw [laverMul_of_cycle hc h5 (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h5]; rfl

/-! ### The first row in `A_0, …, A_9`

Each table is evaluated once by the kernel, in the form of a stored cycle of masks. -/

theorem cycle_one_zero : cycle1 0 1 =
    [0] := by decide +kernel
theorem cycle_one_one : cycle1 1 1 =
    [0] := by decide +kernel
theorem cycle_one_two : cycle1 2 1 =
    [2, 0] := by decide +kernel
theorem cycle_one_three : cycle1 3 1 =
    [6, 4, 2, 0] := by decide +kernel
theorem cycle_one_four : cycle1 4 1 =
    [14, 4, 2, 0] := by decide +kernel
theorem cycle_one_five : cycle1 5 1 =
    [30, 20, 18, 16, 14, 4, 2, 0] := by decide +kernel
theorem cycle_one_six : cycle1 6 1 =
    [62, 52, 50, 16, 14, 4, 2, 0] := by decide +kernel
theorem cycle_one_seven : cycle1 7 1 =
    [126, 116, 114, 16, 14, 4, 2, 0] := by decide +kernel
theorem cycle_one_eight : cycle1 8 1 =
    [254, 244, 242, 16, 14, 4, 2, 0] := by decide +kernel
theorem cycle_one_nine : cycle1 9 1 =
    [510, 500, 498, 272, 270, 260, 258, 256, 254, 244, 242, 16, 14, 4, 2, 0] := by decide +kernel

theorem per_one_zero : per 0 1 = 1 :=
  per_cert 0 1 1 (by rw [cycle_one_zero]; decide)
theorem per_one_one : per 1 1 = 1 :=
  per_cert 1 1 1 (by rw [cycle_one_one]; decide)
theorem per_one_two : per 2 1 = 2 :=
  per_cert 2 1 2 (by rw [cycle_one_two]; decide)
theorem per_one_three : per 3 1 = 4 :=
  per_cert 3 1 4 (by rw [cycle_one_three]; decide)
theorem per_one_four : per 4 1 = 4 :=
  per_cert 4 1 4 (by rw [cycle_one_four]; decide)
theorem per_one_five : per 5 1 = 8 :=
  per_cert 5 1 8 (by rw [cycle_one_five]; decide)
theorem per_one_six : per 6 1 = 8 :=
  per_cert 6 1 8 (by rw [cycle_one_six]; decide)
theorem per_one_seven : per 7 1 = 8 :=
  per_cert 7 1 8 (by rw [cycle_one_seven]; decide)
theorem per_one_eight : per 8 1 = 8 :=
  per_cert 8 1 8 (by rw [cycle_one_eight]; decide)
theorem per_one_nine : per 9 1 = 16 :=
  per_cert 9 1 16 (by rw [cycle_one_nine]; decide)

/-- The period of `1` stays below `16` through `A_8`, and first reaches `16` in `A_9`. -/
theorem per_one_table :
    (List.range 10).map (fun m => per m 1) = [1, 1, 2, 4, 4, 8, 8, 8, 8, 16] := by
  simp only [List.range, List.range.loop, List.map, per_one_zero, per_one_one, per_one_two,
    per_one_three, per_one_four, per_one_five, per_one_six, per_one_seven, per_one_eight,
    per_one_nine]

/-- From `A_9` on, the period of `1` is a multiple of `16`. -/
theorem per_one_ge {m : Nat} (h : 9 ≤ m) : 16 ∣ per m 1 := per_one_nine ▸ per_dvd_of_le h 1

/-! One period of the row of `1` in `A_3, …, A_9`; the final `0` stands for `2 ^ m`. -/

theorem first_row_three : (List.range 4).map (fun j => laverMul 3 1 (j + 1)) =
    [2, 4, 6, 0] :=
  row_cert 3 1
    [2, 4, 6, 0]
    (by rw [cycle_one_three]; decide)
theorem first_row_four : (List.range 4).map (fun j => laverMul 4 1 (j + 1)) =
    [2, 12, 14, 0] :=
  row_cert 4 1
    [2, 12, 14, 0]
    (by rw [cycle_one_four]; decide)
theorem first_row_five : (List.range 8).map (fun j => laverMul 5 1 (j + 1)) =
    [2, 12, 14, 16, 18, 28, 30, 0] :=
  row_cert 5 1
    [2, 12, 14, 16, 18, 28, 30, 0]
    (by rw [cycle_one_five]; decide)
theorem first_row_six : (List.range 8).map (fun j => laverMul 6 1 (j + 1)) =
    [2, 12, 14, 48, 50, 60, 62, 0] :=
  row_cert 6 1
    [2, 12, 14, 48, 50, 60, 62, 0]
    (by rw [cycle_one_six]; decide)
theorem first_row_seven : (List.range 8).map (fun j => laverMul 7 1 (j + 1)) =
    [2, 12, 14, 112, 114, 124, 126, 0] :=
  row_cert 7 1
    [2, 12, 14, 112, 114, 124, 126, 0]
    (by rw [cycle_one_seven]; decide)
theorem first_row_eight : (List.range 8).map (fun j => laverMul 8 1 (j + 1)) =
    [2, 12, 14, 240, 242, 252, 254, 0] :=
  row_cert 8 1
    [2, 12, 14, 240, 242, 252, 254, 0]
    (by rw [cycle_one_eight]; decide)
theorem first_row_nine : (List.range 16).map (fun j => laverMul 9 1 (j + 1)) =
    [2, 12, 14, 240, 242, 252, 254, 256, 258, 268, 270, 496, 498, 508, 510, 0] :=
  row_cert 9 1
    [2, 12, 14, 240, 242, 252, 254, 256, 258, 268, 270, 496, 498, 508, 510, 0]
    (by rw [cycle_one_nine]; decide)

/-- The power-of-two residues do not have period `2 ^ (m - k)`: in `A_3` the residues
`1, 2, 4` all have period `4`. -/
theorem per_powers_three : per 3 1 = 4 ∧ per 3 2 = 4 ∧ per 3 4 = 4 :=
  ⟨per_one_three, per_cert 3 2 4 (by decide +kernel), per_cert 3 4 4 (by decide +kernel)⟩

end LaverTablesTower
