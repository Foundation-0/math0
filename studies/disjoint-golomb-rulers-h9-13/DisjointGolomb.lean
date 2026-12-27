import Init

/-!
# Disjoint Golomb rulers: `H(9,13) ≤ 134` and `H(2,24) = 427`

A Golomb ruler is a set of marks whose pairwise positive differences are all
distinct.  `H(I, J)` is the least `N` such that the interval `[1, N]` contains
`I` pairwise disjoint `J`-mark Golomb rulers.

This module certifies two facts, using only `Init` (no external
libraries, no proof holes, no additional assumptions, no native code
decision procedures):

* `cert` + `bound`: nine explicit pairwise disjoint 13-mark Golomb rulers fit
  in `[1, 134]`, so `H(9,13) ≤ 134`.
* `cert24` + `exact24`: two explicit pairwise disjoint 24-mark Golomb rulers
  fit in `[1, 427]`, and, assuming the established fact that no single 24-mark
  Golomb ruler fits in `[1, 425]` (optimal 24-mark ruler span is 425), the
  endpoint argument below shows two disjoint ones cannot fit in `[1, 426]`,
  so `H(2,24) = 427`.
-/

/-! ## Witness data -/

def r1 : List Nat := [3,15,33,35,38,44,48,69,88,95,96,112,134]
def r2 : List Nat := [1,23,39,40,47,66,87,91,97,100,102,120,132]
def r3 : List Nat := [9,11,14,34,46,52,68,79,94,98,107,108,115]
def r4 : List Nat := [20,27,28,37,41,56,67,83,89,101,121,124,126]
def r5 : List Nat := [7,8,17,21,32,50,53,76,84,104,106,111,123]
def r6 : List Nat := [12,24,29,31,51,59,82,85,103,114,118,127,128]
def r7 : List Nat := [2,4,13,26,30,36,65,72,80,92,110,113,129]
def r8 : List Nat := [6,10,16,25,42,49,54,77,99,117,119,130,133]
def r9 : List Nat := [5,18,19,22,43,45,55,63,74,109,116,125,131]

/-- The nine 13-mark rulers, pairwise disjoint, inside `[1, 134]`. -/
def rows : List (List Nat) := [r1,r2,r3,r4,r5,r6,r7,r8,r9]

def b24 : List Nat := [2,11,35,39,40,99,124,131,142,144,154,193,207,210,254,280,288,328,334,355,370,386,405,427]
def c24 : List Nat := [1,23,42,58,73,94,100,140,148,174,218,221,235,274,284,286,297,304,329,388,389,393,417,426]

/-- The two 24-mark rulers, pairwise disjoint, inside `[1, 427]`. -/
def pair24 : List (List Nat) := [b24, c24]

/-! ## Definitions -/

/-- A list of marks is strictly increasing when every earlier mark is smaller
than every later mark. -/
abbrev StrictlyIncreasing (r : List Nat) : Prop := r.Pairwise (· < ·)

/-- All positive pairwise differences of a strictly increasing list of marks:
for each mark `a`, the differences `b - a` over all later marks `b`. -/
def diffs : List Nat → List Nat
  | [] => []
  | a :: rest => (rest.map fun b => b - a) ++ diffs rest

/-- All entries of a list are pairwise distinct. -/
abbrev AllDistinct (l : List Nat) : Prop := l.Pairwise (· ≠ ·)

/-- `IsGolomb r`: the marks are strictly increasing and all positive pairwise
differences are distinct. -/
abbrev IsGolomb (r : List Nat) : Prop := StrictlyIncreasing r ∧ AllDistinct (diffs r)

/-- Every mark of `r` lies in the closed interval `[lo, hi]`. -/
abbrev MarksIn (r : List Nat) (lo hi : Nat) : Prop := ∀ x ∈ r, lo ≤ x ∧ x ≤ hi

/-- Two rulers share no mark. -/
abbrev Disjoint (r s : List Nat) : Prop := ∀ x ∈ r, x ∉ s

/-- `Packing I J N rs`: `rs` is a list of `I` rulers, each of `J` marks inside
`[1, N]`, each a Golomb ruler, pairwise disjoint. -/
abbrev Packing (I J N : Nat) (rs : List (List Nat)) : Prop :=
  rs.length = I ∧
  (∀ r ∈ rs, r.length = J ∧ MarksIn r 1 N ∧ IsGolomb r) ∧
  rs.Pairwise Disjoint

/-- Some packing of `I` disjoint `J`-mark Golomb rulers exists inside `[1, N]`. -/
abbrev ExistsPacking (I J N : Nat) : Prop := ∃ rs, Packing I J N rs

/-- `LeastScope I J n`: `n` is the least scope, i.e. `n = H(I, J)`: a packing
exists inside `[1, n]` and none exists inside any `[1, m]` with `m < n`. -/
abbrev LeastScope (I J n : Nat) : Prop :=
  ExistsPacking I J n ∧ ∀ m < n, ¬ ExistsPacking I J m

/-! ## Certificates (kernel-computed) -/

set_option maxRecDepth 10000000 in
/-- The nine witnessed rulers form a packing of 9 disjoint 13-mark Golomb
rulers inside `[1, 134]`.  Checked by kernel reduction (`by decide`). -/
theorem cert : Packing 9 13 134 rows := by decide

set_option maxRecDepth 10000000 in
set_option maxHeartbeats 10000000 in
/-- The two witnessed rulers form a packing of 2 disjoint 24-mark Golomb
rulers inside `[1, 427]`.  Checked by kernel reduction (`by decide`). -/
theorem cert24 : Packing 2 24 427 pair24 := by decide

/-! ## Upper bound for `H(9,13)` -/

/-- If `n` is the least scope for 9 disjoint 13-mark Golomb rulers then
`n ≤ 134`, because `cert` exhibits a packing inside `[1, 134]`. -/
theorem bound {n : Nat} (h : LeastScope 9 13 n) : n ≤ 134 := by
  apply Nat.le_of_not_gt
  intro hgt
  exact (h.2 134 hgt) ⟨rows, cert⟩

/-- If 128 is the least scope for 8 disjoint 13-mark rulers and `m` is the
least scope for 9, then `m ≤ 128 + 6`.  The conclusion follows from `bound`:
the certified packing lives in `[1, 134]` and `134 = 128 + 6`, so the
8-ruler premise is not needed for the inequality. -/
theorem step {m : Nat} (_h8 : LeastScope 8 13 128) (h9 : LeastScope 9 13 m) : m ≤ 128 + 6 := by
  have hm : m ≤ 134 := bound h9
  omega

/-! ## Shift invariance

Subtracting 1 from every mark preserves the Golomb property.  This is what
lets the endpoint argument translate a ruler contained in `[2, 426]` down to
one contained in `[1, 425]`. -/

/-- `(b - 1) - (a - 1) = b - a` whenever `1 ≤ a` (truncated subtraction). -/
theorem sub_shift_eq {a b : Nat} (ha : 1 ≤ a) : (b - 1) - (a - 1) = b - a := by
  calc
    (b - 1) - (a - 1) = b - (1 + (a - 1)) := by rw [Nat.sub_sub]
    _ = b - a := by rw [Nat.add_comm, Nat.sub_add_cancel ha]

/-- Shifting every mark of `rest` down by 1 and then subtracting `a - 1` is
the same as subtracting `a` directly. -/
theorem map_shift_sub_eq (rest : List Nat) (a : Nat) (ha : 1 ≤ a) :
    (rest.map fun x => x - 1).map (fun x => x - (a - 1)) = rest.map (fun x => x - a) := by
  induction rest with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons]
    rw [sub_shift_eq ha, ih]

/-- The list of pairwise differences is unchanged when every mark is shifted
down by 1 (all marks being at least 1). -/
theorem diffs_shift {r : List Nat} (hpos : ∀ x ∈ r, 1 ≤ x) :
    diffs (r.map fun x => x - 1) = diffs r := by
  induction r with
  | nil => rfl
  | cons a rest ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [diffs, List.map_cons]
    rw [map_shift_sub_eq rest a ha, ih hrest_pos]

/-- Strict increase is preserved when every mark is shifted down by 1. -/
theorem strictlyIncreasing_shift {r : List Nat} (hpos : ∀ x ∈ r, 1 ≤ x)
    (hinc : StrictlyIncreasing r) : StrictlyIncreasing (r.map fun x => x - 1) := by
  induction r with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    unfold StrictlyIncreasing at hinc ⊢
    rw [List.map_cons]
    cases hinc with
    | cons hhead htail =>
      apply List.Pairwise.cons
      · intro b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨b', hb', rfl⟩
        exact Nat.sub_lt_sub_right ha (hhead b' hb')
      · exact ih hrest_pos htail

/-- The Golomb property is preserved when every mark is shifted down by 1. -/
theorem isGolomb_shift {r : List Nat} (hpos : ∀ x ∈ r, 1 ≤ x) (hg : IsGolomb r) :
    IsGolomb (r.map fun x => x - 1) := by
  rcases hg with ⟨hinc, hdist⟩
  constructor
  · exact strictlyIncreasing_shift hpos hinc
  · rw [diffs_shift hpos]
    exact hdist

/-! ## Endpoint argument for 24-mark rulers -/

/-- A list of length 2 consists of exactly two elements. -/
theorem exists_pair_of_length_eq_two {α : Type} {rs : List α} (h : rs.length = 2) :
    ∃ x y, rs = [x, y] := by
  cases rs with
  | nil => simp at h
  | cons x rest =>
    cases rest with
    | nil => simp at h
    | cons y rest2 =>
      cases rest2 with
      | nil => exact ⟨x, y, rfl⟩
      | cons z rest3 => simp at h

/-- Endpoint lemma: assuming no 24-mark Golomb ruler fits in `[1, 425]`, any
24-mark Golomb ruler inside `[1, 426]` must contain both `1` and `426`.

* If `1` were missing, all marks would lie in `[2, 426]`; shifting every mark
down by 1 gives a 24-mark Golomb ruler in `[1, 425]`, contradicting `hNoFit`.
* If `426` were missing, all marks would already lie in `[1, 425]`. -/
theorem mem_endpoints (hNoFit : ¬ ∃ r : List Nat, r.length = 24 ∧ MarksIn r 1 425 ∧ IsGolomb r)
    {r : List Nat} (hlen : r.length = 24) (hmarks : MarksIn r 1 426) (hg : IsGolomb r) :
    1 ∈ r ∧ 426 ∈ r := by
  constructor
  · by_cases h1 : 1 ∈ r
    · exact h1
    · exfalso
      have hpos : ∀ x ∈ r, 1 ≤ x := fun x hx => (hmarks x hx).1
      have hshiftGolomb : IsGolomb (r.map fun x => x - 1) := isGolomb_shift hpos hg
      have hshiftMarks : MarksIn (r.map fun x => x - 1) 1 425 := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        rcases hmarks y hy with ⟨hlo, hhi⟩
        have hyne : y ≠ 1 := by
          intro heq
          apply h1
          rw [← heq]
          exact hy
        constructor <;> omega
      have hshiftLen : (r.map fun x => x - 1).length = 24 := by
        rw [List.length_map, hlen]
      apply hNoFit
      exact ⟨r.map fun x => x - 1, hshiftLen, hshiftMarks, hshiftGolomb⟩
  · by_cases h426 : 426 ∈ r
    · exact h426
    · exfalso
      have hmarks425 : MarksIn r 1 425 := by
        intro x hx
        rcases hmarks x hx with ⟨hlo, hhi⟩
        have hxne : x ≠ 426 := by
          intro heq
          apply h426
          rw [← heq]
          exact hx
        constructor <;> omega
      apply hNoFit
      exact ⟨r, hlen, hmarks425, hg⟩

/-- Exact two-ruler threshold: assuming no single 24-mark Golomb ruler fits in
`[1, 425]` (the established optimal 24-mark ruler has span 425), the least
scope for two disjoint 24-mark Golomb rulers is exactly 427.

The upper bound is `cert24`.  For the lower bound, take any `m < 427` with a
packing of two disjoint 24-mark rulers in `[1, m]`.  If `m ≤ 425` the first
ruler alone contradicts `hNoFit`.  Otherwise `m = 426`, and by `mem_endpoints`
both rulers contain the mark `1`, contradicting disjointness. -/
theorem exact24 (hNoFit : ¬ ∃ r : List Nat, r.length = 24 ∧ MarksIn r 1 425 ∧ IsGolomb r) :
    LeastScope 2 24 427 := by
  constructor
  · exact ⟨pair24, cert24⟩
  · intro m hm hEx
    rcases hEx with ⟨rs, hpack⟩
    rcases hpack with ⟨hlen, hEach, hDisj⟩
    rcases exists_pair_of_length_eq_two hlen with ⟨r1, r2, rfl⟩
    have h1 : r1.length = 24 ∧ MarksIn r1 1 m ∧ IsGolomb r1 := hEach r1 (by simp)
    have h2 : r2.length = 24 ∧ MarksIn r2 1 m ∧ IsGolomb r2 := hEach r2 (by simp)
    have hdisj : Disjoint r1 r2 := by
      rw [List.pairwise_cons] at hDisj
      exact hDisj.1 r2 (by simp)
    by_cases hm425 : m ≤ 425
    · apply hNoFit
      refine ⟨r1, h1.1, ?_, h1.2.2⟩
      intro x hx
      rcases h1.2.1 x hx with ⟨hlo, hhi⟩
      exact ⟨hlo, Nat.le_trans hhi hm425⟩
    · have hmEq : m = 426 := by omega
      subst hmEq
      have he1 : 1 ∈ r1 ∧ 426 ∈ r1 := mem_endpoints hNoFit h1.1 h1.2.1 h1.2.2
      have he2 : 1 ∈ r2 ∧ 426 ∈ r2 := mem_endpoints hNoFit h2.1 h2.2.1 h2.2.2
      exact (hdisj 1 he1.1) he2.1
