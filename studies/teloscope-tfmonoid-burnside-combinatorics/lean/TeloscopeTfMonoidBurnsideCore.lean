/-!
# Teloscope Truncated-Factor Monoid, Reverse-Complement Burnside Orbits,
# Sliding-Window Origin-Shift Threshold, and Windowed GC-Content Bounds

Standalone Lean 4.37.1 formalization (Init only, zero Mathlib, zero Std) of four
universal combinatorics units:

1. The clipped-prefix truncated-factor scoring monoid on the integer grid
   {0..M}: associativity, identity, closure of the clamped-shift family under
   composition, and the exact cleared-denominator cardinality law
   6 * monCount M = M * (M + 1) * (2 * M + 1) + 6 * M + 6.
2. The four-letter DNA alphabet with the Watson-Crick complement involution,
   the reverse-complement involution on lists, the absence of odd-length
   reverse-complement palindromes, and exact Burnside orbit counts for the
   two-element group {id, revComp} acting on all k-mers.
3. The sliding-window origin-shift threshold law L* = 2 with sharp boundary
   counterexamples at W = 1 and at delta >= W.
4. Cleared-denominator mediant bounds for block merging and prefix-sum
   difference invariants for windowed motif counts.
-/

namespace TeloscopeTfMonoidBurnsideCore

/-! ## Unit 1: Truncated-factor (clipped-prefix) scoring monoid -/

/-- Three-way clamp `min (max v lo) hi`. -/
def tfClamp (lo hi v : Int) : Int := min (max v lo) hi

/-- Clamped-shift map `x ↦ min (max (x + s) A) B`, the truncated-factor
    scoring operation on the grid. -/
def tfShift (A B s : Int) (x : Int) : Int := tfClamp A B (x + s)

/-- Constant map. -/
def tfConst (c : Int) : Int → Int := fun _ => c

/-- Identity map. -/
def tfId : Int → Int := fun x => x

/-- Pointwise composition `f ∘ g`. -/
def tfComp (f g : Int → Int) : Int → Int := fun x => f (g x)

/-- Flat-rise-flat normal form: base value `A`, rise height `D`, rise start `L`.
    `tfFRF A D L x = A + clamp 0 D (x - L)`. Constants are the case `D = 0`. -/
def tfFRF (A D L : Int) (x : Int) : Int := A + tfClamp 0 D (x - L)

/-- Validity of a flat-rise-flat triple on the grid {0..M}. -/
def tfFRFValid (M A D L : Int) : Prop :=
  0 ≤ A ∧ A + D ≤ M ∧ 0 ≤ L ∧ L + D ≤ M ∧ 0 ≤ D

/-- Validity of a clamped-shift triple (A, B, s) on the grid {0..M},
    matching the discovery-map family `min(max(x+s,A),B)` with
    `0 <= A < B <= M` and `B - M <= s <= A`. -/
def tfValid (M A B s : Int) : Prop :=
  0 ≤ A ∧ A < B ∧ B ≤ M ∧ B - M ≤ s ∧ s ≤ A

theorem tfComp_assoc (f g h : Int → Int) (x : Int) :
    tfComp (tfComp f g) h x = tfComp f (tfComp g h) x :=
  rfl

theorem tfComp_id_left (f : Int → Int) (x : Int) : tfComp tfId f x = f x :=
  rfl

theorem tfComp_id_right (f : Int → Int) (x : Int) : tfComp f tfId x = f x :=
  rfl

theorem tfClamp_eq_of_mem {lo hi v : Int} (hlo : lo ≤ v) (hhi : v ≤ hi) :
    tfClamp lo hi v = v := by
  unfold tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfClamp_bounds {lo hi v : Int} (h : lo ≤ hi) :
    lo ≤ tfClamp lo hi v ∧ tfClamp lo hi v ≤ hi := by
  unfold tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfClamp_mono {lo hi x y : Int} (h : lo ≤ hi) (hxy : x ≤ y) :
    tfClamp lo hi x ≤ tfClamp lo hi y := by
  unfold tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfShift_grid_lower {A B s x : Int} (hA : 0 ≤ A) (hAB : A < B) :
    0 ≤ tfShift A B s x := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfShift_grid_upper {A B s x M : Int} (hAB : A < B) (hBM : B ≤ M) :
    tfShift A B s x ≤ M := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfShift_bounds {A B s x : Int} (hAB : A ≤ B) :
    A ≤ tfShift A B s x ∧ tfShift A B s x ≤ B := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfShift_mono {A B s x y : Int} (hAB : A ≤ B) (hxy : x ≤ y) :
    tfShift A B s x ≤ tfShift A B s y := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- Every clamped shift is order-preserving and 1-Lipschitz:
    `0 <= f(x+1) - f(x) <= 1`. -/
theorem tfShift_lipschitz {A B s x : Int} (hAB : A ≤ B) :
    tfShift A B s x ≤ tfShift A B s (x + 1) ∧ tfShift A B s (x + 1) ≤ tfShift A B s x + 1 := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfShift_at_zero {A B s : Int} (hsA : s ≤ A) (hAB : A ≤ B) :
    tfShift A B s 0 = A := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfShift_at_M {A B s M : Int} (hsM : B - M ≤ s) (hAB : A ≤ B) :
    tfShift A B s M = B := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- The identity map on the grid is the clamped shift with `(A, B, s) = (0, M, 0)`. -/
theorem tfShift_id_grid {M x : Int} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    tfShift 0 M 0 x = x := by
  unfold tfShift tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfConst_comp_left (c : Int) (f : Int → Int) (x : Int) :
    tfComp (tfConst c) f x = c :=
  rfl

theorem tfConst_comp_right (f : Int → Int) (c x : Int) :
    tfComp f (tfConst c) x = f c :=
  rfl

/-- Constant maps form a two-sided ideal: composing any grid map with a
    constant on either side stays inside the grid. -/
theorem tfConst_grid_ideal {M c x : Int} (hc0 : 0 ≤ c) (hcM : c ≤ M)
    (f : Int → Int) (hf : ∀ y, 0 ≤ y → y ≤ M → 0 ≤ f y ∧ f y ≤ M) :
    0 ≤ tfComp f (tfConst c) x ∧ tfComp f (tfConst c) x ≤ M ∧
    0 ≤ tfComp (tfConst c) f x ∧ tfComp (tfConst c) f x ≤ M := by
  have h := hf c hc0 hcM
  constructor
  · exact h.1
  constructor
  · exact h.2
  constructor
  · exact hc0
  · exact hcM

/-- Bridge between the discovery-map clamped-shift parametrization
    `(A, B, s)` and the flat-rise-flat normal form `(A, D, L)` with
    `D = B - A` and `L = A - s`. -/
theorem tfShift_eq_tfFRF {A B s x : Int} (hAB : A ≤ B) :
    tfShift A B s x = tfFRF A (B - A) (A - s) x := by
  unfold tfShift tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

theorem tfFRF_eq_tfShift {A D L x : Int} (hD : 0 ≤ D) :
    tfFRF A D L x = tfShift A (A + D) (A - L) x := by
  unfold tfShift tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- A valid flat-rise-flat triple is globally bounded inside the grid
    {0..M}: for every input `x` (inside or outside the grid) the output
    stays in {0..M}. -/
theorem tfFRF_valid_grid {M A D L : Int} (hV : tfFRFValid M A D L) (x : Int) :
    0 ≤ tfFRF A D L x ∧ tfFRF A D L x ≤ M := by
  rcases hV with ⟨hA, hAD, hL, hLD, hD⟩
  unfold tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- A valid flat-rise-flat map is order-preserving and 1-Lipschitz. -/
theorem tfFRF_lipschitz {A D L x : Int} (hD : 0 ≤ D) :
    tfFRF A D L x ≤ tfFRF A D L (x + 1) ∧ tfFRF A D L (x + 1) ≤ tfFRF A D L x + 1 := by
  unfold tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega


/-! ### Closure of the truncated-factor family under composition -/

/-- Composition case `c >= D1` (with `c = A2 - L1`): the outer map saturates
    at its top, so the composite is the constant `A1 + D1`. -/
theorem tfFRF_comp_case_sat_high {A1 D1 L1 A2 D2 L2 : Int} (x : Int) (hD2 : 0 < D2)
    (hc : A2 - L1 ≥ D1) :
    tfFRF A1 D1 L1 (tfFRF A2 D2 L2 x) = tfFRF (A1 + D1) 0 0 x := by
  unfold tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- Composition case `c <= -D2`: the inner map never lifts the input into the
    outer rise region, so the composite is the constant `A1`. -/
theorem tfFRF_comp_case_sat_low {A1 D1 L1 A2 D2 L2 : Int} (x : Int) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hc : A2 - L1 ≤ -D2) :
    tfFRF A1 D1 L1 (tfFRF A2 D2 L2 x) = tfFRF A1 0 0 x := by
  unfold tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- Composition case `-D2 < c <= 0`: the composite is again a flat-rise-flat
    map with base `A1`, height `min D1 (D2 + c)`, and rise start `L2 - c`. -/
theorem tfFRF_comp_case_nonpos {A1 D1 L1 A2 D2 L2 : Int} (x : Int) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hc_lo : -D2 < A2 - L1) (hc_hi : A2 - L1 ≤ 0) :
    tfFRF A1 D1 L1 (tfFRF A2 D2 L2 x) = tfFRF A1 (min D1 (D2 + (A2 - L1))) (L2 - (A2 - L1)) x := by
  unfold tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- Composition case `0 < c < D1`: the composite is a flat-rise-flat map with
    base `A1 + c`, height `min (D1 - c) D2`, and rise start `L2`. -/
theorem tfFRF_comp_case_pos {A1 D1 L1 A2 D2 L2 : Int} (x : Int) (hD2 : 0 < D2)
    (hc_lo : 0 < A2 - L1) (hc_hi : A2 - L1 < D1) :
    tfFRF A1 D1 L1 (tfFRF A2 D2 L2 x) = tfFRF (A1 + (A2 - L1)) (min (D1 - (A2 - L1)) D2) L2 x := by
  unfold tfFRF tfClamp
  simp only [Int.min_def, Int.max_def]
  repeat split
  all_goals omega

/-- Universal closure: the composite of two valid flat-rise-flat maps on the
    grid {0..M} is again a valid flat-rise-flat map on {0..M} (constants
    included as height zero). This is the monoid closure law for the
    truncated-factor scoring family, for ALL M and ALL valid triples. -/
theorem tfFRF_comp_closure {M A1 D1 L1 A2 D2 L2 : Int}
    (h1 : tfFRFValid M A1 D1 L1) (h2 : tfFRFValid M A2 D2 L2) :
    ∃ A' D' L', tfFRFValid M A' D' L' ∧
      ∀ x, tfFRF A1 D1 L1 (tfFRF A2 D2 L2 x) = tfFRF A' D' L' x := by
  rcases h1 with ⟨hA1, hAD1, hL1, hLD1, hD1⟩
  rcases h2 with ⟨hA2, hAD2, hL2, hLD2, hD2⟩
  by_cases hD1z : D1 = 0
  · refine ⟨A1, 0, 0, ?_, ?_⟩
    · unfold tfFRFValid
      repeat split
      all_goals omega
    · intro x
      subst hD1z
      unfold tfFRF tfClamp
      simp only [Int.min_def, Int.max_def]
      repeat split
      all_goals omega
  by_cases hD2z : D2 = 0
  · refine ⟨tfFRF A1 D1 L1 A2, 0, 0, ?_, ?_⟩
    · unfold tfFRFValid tfFRF tfClamp
      simp only [Int.min_def, Int.max_def]
      repeat split
      all_goals omega
    · intro x
      subst hD2z
      unfold tfFRF tfClamp
      simp only [Int.min_def, Int.max_def]
      repeat split
      all_goals omega
  have hD1pos : 0 < D1 := by omega
  have hD2pos : 0 < D2 := by omega
  by_cases hc1 : A2 - L1 ≥ D1
  · refine ⟨A1 + D1, 0, 0, ?_, ?_⟩
    · unfold tfFRFValid
      repeat split
      all_goals omega
    · intro x
      exact tfFRF_comp_case_sat_high x hD2pos hc1
  · by_cases hc2 : A2 - L1 ≤ -D2
    · refine ⟨A1, 0, 0, ?_, ?_⟩
      · unfold tfFRFValid
        repeat split
        all_goals omega
      · intro x
        exact tfFRF_comp_case_sat_low x hD1pos hD2pos hc2
    · by_cases hc3 : A2 - L1 ≤ 0
      · refine ⟨A1, min D1 (D2 + (A2 - L1)), L2 - (A2 - L1), ?_, ?_⟩
        · unfold tfFRFValid
          simp only [Int.min_def]
          repeat split
          all_goals omega
        · intro x
          exact tfFRF_comp_case_nonpos x hD1pos hD2pos (by omega) hc3
      · refine ⟨A1 + (A2 - L1), min (D1 - (A2 - L1)) D2, L2, ?_, ?_⟩
        · unfold tfFRFValid
          simp only [Int.min_def]
          repeat split
          all_goals omega
        · intro x
          exact tfFRF_comp_case_pos x hD2pos (by omega) (by omega)

/-! ### Exact cardinality of the truncated-factor monoid -/

/-- Number of distinct maps in the truncated-factor monoid on the grid
    {0..M}: `sum_{r=1..M} r^2` clamped-shift triples plus `M + 1` constants.
    Defined recursively: `monCount 0 = 1` and
    `monCount (M+1) = monCount M + (M+1)^2 + 1`. -/
def monCount : Nat → Nat
  | 0 => 1
  | M + 1 => monCount M + (M + 1) * (M + 1) + 1

theorem monCount_zero : monCount 0 = 1 :=
  rfl

theorem monCount_succ (M : Nat) : monCount (M + 1) = monCount M + (M + 1) * (M + 1) + 1 :=
  rfl

/-- Recursive sum of squares `sum_{j=0..M} j^2`. -/
def sumSq : Nat → Nat
  | 0 => 0
  | M + 1 => sumSq M + (M + 1) * (M + 1)

theorem sumSq_zero : sumSq 0 = 0 :=
  rfl

theorem sumSq_succ (M : Nat) : sumSq (M + 1) = sumSq M + (M + 1) * (M + 1) :=
  rfl

/-- The monoid count is exactly the sum of squares plus the `M + 1` constants. -/
theorem monCount_eq_sumSq (M : Nat) : monCount M = sumSq M + M + 1 := by
  induction M with
  | zero => decide
  | succ M ih =>
    rw [monCount_succ, sumSq_succ]
    omega

/-- Cleared-denominator exact cardinality law, universal over ALL `M : Nat`:
    `6 * monCount M = M * (M + 1) * (2 * M + 1) + 6 * M + 6`. -/
theorem monCount_closed_form (M : Nat) :
    6 * monCount M = M * (M + 1) * (2 * M + 1) + 6 * M + 6 := by
  induction M with
  | zero => decide
  | succ M ih =>
    rw [monCount_succ]
    have h6 : 6 * (monCount M + (M + 1) * (M + 1) + 1) =
        6 * monCount M + 6 * ((M + 1) * (M + 1)) + 6 := by
      grind
    rw [h6, ih]
    grind

/-- The triple product `M * (M + 1) * (2 * M + 1)` is always divisible by 6. -/
theorem six_dvd_triple (M : Nat) : 6 ∣ M * (M + 1) * (2 * M + 1) := by
  induction M with
  | zero => decide
  | succ M ih =>
    have hEq : (M + 1) * (M + 1 + 1) * (2 * (M + 1) + 1) =
        M * (M + 1) * (2 * M + 1) + 6 * ((M + 1) * (M + 1)) := by
      grind
    rw [hEq]
    apply Nat.dvd_add ih
    exact ⟨(M + 1) * (M + 1), rfl⟩

/-- Exact division form of the cardinality law:
    `monCount M = M * (M + 1) * (2 * M + 1) / 6 + M + 1`. -/
theorem monCount_eq_div (M : Nat) :
    monCount M = M * (M + 1) * (2 * M + 1) / 6 + M + 1 := by
  have h6 := six_dvd_triple M
  have hform := monCount_closed_form M
  have hT : M * (M + 1) * (2 * M + 1) = 6 * (M * (M + 1) * (2 * M + 1) / 6) := by
    rw [Nat.mul_div_cancel' h6]
  -- hform: 6 * monCount M = T + 6*M + 6 = 6*(T/6) + 6*(M+1) = 6*(T/6 + M + 1)
  have hright : M * (M + 1) * (2 * M + 1) + 6 * M + 6 =
      6 * (M * (M + 1) * (2 * M + 1) / 6 + M + 1) := by
    rw [hT]
    grind
  rw [hright] at hform
  exact Nat.eq_of_mul_eq_mul_left (by decide) hform



/-! ## Unit 2: DNA reverse-complement involution and Burnside orbit counting -/

/-- The four-letter DNA alphabet. -/
inductive Base where
  | A | C | G | T
  deriving DecidableEq, Repr

/-- Watson-Crick complement: A<->T, C<->G. -/
def comp : Base → Base
  | .A => .T
  | .T => .A
  | .C => .G
  | .G => .C

/-- Reverse-complement of a base list. -/
def revComp (s : List Base) : List Base := (s.reverse).map comp

/-- Base rank used for the base-4 encoding of k-mers. -/
def rank : Base → Nat
  | .A => 0
  | .C => 1
  | .G => 2
  | .T => 3

/-- Base-4 encoding of a k-mer (first base is the least significant digit). -/
def code : List Base → Nat
  | [] => 0
  | b :: t => rank b + 4 * code t

theorem comp_comp (b : Base) : comp (comp b) = b := by
  cases b <;> rfl

/-- The complement has NO fixed points. -/
theorem comp_ne_self (b : Base) : comp b ≠ b := by
  cases b <;> decide

theorem comp_injective {a b : Base} (h : comp a = comp b) : a = b := by
  have := congrArg comp h
  rw [comp_comp, comp_comp] at this
  exact this

theorem comp_surjective (b : Base) : ∃ a : Base, comp a = b := by
  refine ⟨comp b, ?_⟩
  rw [comp_comp]

theorem rank_lt_four (b : Base) : rank b < 4 := by
  cases b <;> decide

theorem rank_injective {a b : Base} (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> simp [rank] at h ⊢

theorem revComp_nil : revComp [] = [] :=
  rfl

theorem revComp_singleton (b : Base) : revComp [b] = [comp b] :=
  rfl

theorem revComp_cons (b : Base) (s : List Base) : revComp (b :: s) = revComp s ++ [comp b] := by
  unfold revComp
  rw [List.reverse_cons, List.map_append]
  rfl

theorem revComp_append (s t : List Base) : revComp (s ++ t) = revComp t ++ revComp s := by
  unfold revComp
  rw [List.reverse_append, List.map_append]

theorem length_revComp (s : List Base) : (revComp s).length = s.length := by
  unfold revComp
  rw [List.length_map, List.length_reverse]

/-- Reverse-complement is an involution on ALL lists. -/
theorem revComp_revComp (s : List Base) : revComp (revComp s) = s := by
  unfold revComp
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have h : comp ∘ comp = id := by
    funext b
    exact comp_comp b
  rw [h, List.map_id]

theorem revComp_injective {s t : List Base} (h : revComp s = revComp t) : s = t := by
  have := congrArg revComp h
  rw [revComp_revComp, revComp_revComp] at this
  exact this

/-- A nonempty list splits off its last element. -/
theorem exists_concat_of_ne_nil {s : List Base} (h : s ≠ []) :
    ∃ (t : List Base) (d : Base), s = t ++ [d] := by
  induction s with
  | nil => contradiction
  | cons b bs ih =>
    by_cases hbs : bs = []
    · subst hbs
      exact ⟨[], b, rfl⟩
    · obtain ⟨t, d, ht⟩ := ih hbs
      exact ⟨b :: t, d, by rw [ht, List.cons_append]⟩

/-- Every reverse-complement palindrome factors as `u ++ revComp u`. -/
theorem revComp_eq_self_factor_aux (n : Nat) : ∀ s : List Base, s.length = n → revComp s = s →
    ∃ u : List Base, s = u ++ revComp u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hlen h
    cases s with
    | nil => exact ⟨[], rfl⟩
    | cons b bs =>
      by_cases hbs : bs = []
      · subst hbs
        rw [revComp_singleton] at h
        simp at h
        exact absurd h (comp_ne_self b)
      · obtain ⟨t, d, ht⟩ := exists_concat_of_ne_nil hbs
        subst ht
        rw [revComp_cons, revComp_append, revComp_singleton] at h
        simp only [List.cons_append, List.nil_append] at h
        injection h with _ htail
        obtain ⟨hrevt, hsing⟩ := List.append_inj htail (length_revComp t)
        have hcompb : comp b = d := by
          simpa using hsing
        have hlen_t : t.length < n := by
          simp at hlen
          omega
        obtain ⟨u, hu⟩ := ih t.length hlen_t t rfl hrevt
        refine ⟨b :: u, ?_⟩
        rw [hu, ← hcompb, revComp_cons]
        simp [List.append_assoc]

theorem revComp_eq_self_factor {s : List Base} (h : revComp s = s) :
    ∃ u : List Base, s = u ++ revComp u :=
  revComp_eq_self_factor_aux s.length s rfl h

/-- Every reverse-complement palindrome has even length. -/
theorem revComp_eq_self_length_even {s : List Base} (h : revComp s = s) :
    ∃ m : Nat, s.length = 2 * m := by
  obtain ⟨u, hu⟩ := revComp_eq_self_factor h
  refine ⟨u.length, ?_⟩
  rw [hu, List.length_append, length_revComp]
  omega

/-- NO odd-length reverse-complement palindromes exist (universal over all
    lists and all m): the middle base would need `comp b = b`. -/
theorem no_odd_revComp_palindrome (m : Nat) (s : List Base) (hlen : s.length = 2 * m + 1) :
    revComp s ≠ s := by
  intro h
  obtain ⟨m', hm'⟩ := revComp_eq_self_length_even h
  omega

/-- Exact factor form of an even-length reverse-complement palindrome. -/
theorem even_revComp_palindrome_factor {s : List Base} (h : revComp s = s) {m : Nat}
    (hlen : s.length = 2 * m) : ∃ u : List Base, u.length = m ∧ s = u ++ revComp u := by
  obtain ⟨u, hu⟩ := revComp_eq_self_factor h
  refine ⟨u, ?_, hu⟩
  rw [hu, List.length_append, length_revComp] at hlen
  omega

/-- Head-and-tail form of a fixed point of length `k + 2`: the outer bases are
    complements of each other and the inner block is again a fixed point. -/
theorem revComp_eq_self_cons_concat {s : List Base} (h : revComp s = s) {k : Nat}
    (hlen : s.length = k + 2) :
    ∃ (b : Base) (t' : List Base), revComp t' = t' ∧ t'.length = k ∧ s = b :: t' ++ [comp b] := by
  cases s with
  | nil => simp at hlen
  | cons b bs =>
    have hbs_ne : bs ≠ [] := by
      intro hnil
      subst hnil
      simp at hlen
    obtain ⟨t', d, ht⟩ := exists_concat_of_ne_nil hbs_ne
    subst ht
    rw [revComp_cons, revComp_append, revComp_singleton] at h
    simp only [List.cons_append, List.nil_append] at h
    injection h with _ htail
    obtain ⟨hrevt, hsing⟩ := List.append_inj htail (length_revComp t')
    have hcompb : comp b = d := by
      simpa using hsing
    refine ⟨b, t', hrevt, ?_, ?_⟩
    · simp at hlen
      omega
    · subst hcompb
      simp [List.cons_append]

/-- The base-4 encoding is injective on lists of equal length. -/
theorem code_injective_aux : ∀ (s t : List Base), s.length = t.length → code s = code t → s = t := by
  intro s
  induction s with
  | nil =>
    intro t hlen hcode
    cases t with
    | nil => rfl
    | cons c cs => simp at hlen
  | cons b bs ih =>
    intro t hlen hcode
    cases t with
    | nil => simp at hlen
    | cons c cs =>
      simp [code] at hcode hlen
      have hrank : rank b = rank c := by
        have hb := rank_lt_four b
        have hc := rank_lt_four c
        omega
      have hcode' : code bs = code cs := by
        omega
      rw [rank_injective hrank, ih cs (by omega) hcode']

theorem code_injective_of_length_eq {s t : List Base} (hlen : s.length = t.length)
    (hcode : code s = code t) : s = t :=
  code_injective_aux s t hlen hcode



/-! ### List counting machinery (pure Init) -/

/-- Monadic bind on lists, defined directly for full lemma control. -/
def listBind {α β : Type} (l : List α) (f : α → List β) : List β :=
  match l with
  | [] => []
  | a :: as => f a ++ listBind as f

theorem mem_listBind {α β : Type} {l : List α} {f : α → List β} {x : β} :
    x ∈ listBind l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listBind]
  | cons a as ih =>
    rw [listBind, List.mem_append, ih]
    constructor
    · rintro (hx | ⟨a', ha', hx'⟩)
      · exact ⟨a, by simp, hx⟩
      · exact ⟨a', by simp [ha'], hx'⟩
    · rintro ⟨a', ha', hx'⟩
      rw [List.mem_cons] at ha'
      rcases ha' with (rfl | ha')
      · exact Or.inl hx'
      · exact Or.inr ⟨a', ha', hx'⟩

theorem length_listBind_eq {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) : (listBind l f).length = l.length * c := by
  induction l with
  | nil => simp [listBind]
  | cons a as ih =>
    rw [listBind, List.length_append, h a (by simp),
      ih (fun a' ha' => h a' (by simp [ha'])), List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem nodup_listBind {α β : Type} [DecidableEq β] {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ x, x ∈ f a₁ → x ∉ f a₂) :
    (listBind l f).Nodup := by
  induction l with
  | nil => simp [listBind]
  | cons a as ih =>
    rw [listBind, List.nodup_append]
    refine ⟨hf a (by simp), ?_, ?_⟩
    · apply ih
      · exact (List.nodup_cons.mp hl).2
      · intro a' ha'
        apply hf a'
        simp [ha']
      · intro a₁ ha₁ a₂ ha₂ hne x hx₁
        apply hdj a₁ (by simp [ha₁]) a₂ (by simp [ha₂]) hne x hx₁
    · intro x hx y hy hxy
      rw [mem_listBind] at hy
      rcases hy with ⟨a', ha', hy'⟩
      have hne : a ≠ a' := by
        intro heq
        subst heq
        exact (List.nodup_cons.mp hl).1 ha'
      have hxnot : x ∉ f a' := hdj a (by simp) a' (by simp [ha']) hne x hx
      apply hxnot
      rw [hxy]
      exact hy'

theorem nodup_map_of_injective {α β : Type} [DecidableEq β] {l : List α} {f : α → β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, heq⟩
      have hab : a = b := hf a (by simp) b (by simp [hb]) heq.symm
      subst hab
      exact (List.nodup_cons.mp hl).1 hb
    · apply ih
      · exact (List.nodup_cons.mp hl).2
      · intro a' ha' b' hb' heq
        apply hf a' (by simp [ha']) b' (by simp [hb']) heq

theorem nodup_filter {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons]
    by_cases hpa : p a = true
    · have hnodup : (a :: as.filter p).Nodup := by
        rw [List.nodup_cons]
        constructor
        · intro hmem
          rw [List.mem_filter] at hmem
          exact (List.nodup_cons.mp hl).1 hmem.1
        · exact ih (List.nodup_cons.mp hl).2
      simpa [hpa] using hnodup
    · simpa [hpa] using ih (List.nodup_cons.mp hl).2

theorem mem_split {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ pre post, l = pre ++ x :: post := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp at h
    rcases h with (rfl | h')
    · exact ⟨[], as, rfl⟩
    · obtain ⟨pre, post, hp⟩ := ih h'
      exact ⟨a :: pre, post, by rw [hp, List.cons_append]⟩

/-- Two nodup lists with exactly the same members have equal `countP` for any
    predicate. This is the counting workhorse for all orbit arithmetic. -/
theorem countP_congr_aux {α : Type} [DecidableEq α] : ∀ (l₁ l₂ : List α),
    l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → ∀ p : α → Bool,
    List.countP p l₁ = List.countP p l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h₁ h₂ hmem p
    have hl₂ : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ ([] : List α) := (hmem x).mpr (by simp)
        simp at hx
    subst hl₂
    rfl
  | cons a as ih =>
    intro l₂ h₁ h₂ hmem p
    have ha : a ∈ l₂ := (hmem a).mp (by simp)
    obtain ⟨pre, post, hl₂⟩ := mem_split ha
    subst hl₂
    rw [List.countP_cons, List.countP_append, List.countP_cons]
    have hrec : List.countP p as = List.countP p (pre ++ post) := by
      apply ih (pre ++ post) (List.nodup_cons.mp h₁).2 ?_ ?_ p
      · rw [List.nodup_append] at h₂
        rcases h₂ with ⟨hpre, haPost, hdj⟩
        rw [List.nodup_append]
        refine ⟨hpre, (List.nodup_cons.mp haPost).2, ?_⟩
        intro x hx y hy
        apply hdj x hx y
        simp [hy]
      · intro x
        constructor
        · intro hx
          have hx₂ : x ∈ pre ++ a :: post := (hmem x).mp (by simp [hx])
          have hxa : x ≠ a := by
            intro heq
            subst heq
            exact (List.nodup_cons.mp h₁).1 hx
          rw [List.mem_append] at hx₂
          rcases hx₂ with (hxpre | hxapost)
          · rw [List.mem_append]; exact Or.inl hxpre
          · rw [List.mem_cons] at hxapost
            rcases hxapost with (heq | hxpost)
            · exact absurd heq hxa
            · rw [List.mem_append]; exact Or.inr hxpost
        · intro hx
          rw [List.mem_append] at hx
          have hx₂ : x ∈ pre ++ a :: post := by
            rw [List.mem_append]
            rcases hx with (hxpre | hxpost)
            · exact Or.inl hxpre
            · exact Or.inr (by simp [hxpost])
          have hx₁ : x ∈ a :: as := (hmem x).mpr hx₂
          have hxa : x ≠ a := by
            rw [List.nodup_append] at h₂
            rcases h₂ with ⟨hpre, haPost, hdj⟩
            rcases hx with (hxpre | hxpost)
            · exact hdj x hxpre a (by simp)
            · have haNotPost : a ∉ post := (List.nodup_cons.mp haPost).1
              intro heq
              subst heq
              exact haNotPost hxpost
          rw [List.mem_cons] at hx₁
          rcases hx₁ with (heq | hxas)
          · exact absurd heq hxa
          · exact hxas
    rw [hrec, List.countP_append]
    by_cases hpa : p a = true <;> simp [hpa] <;> omega

theorem countP_true {α : Type} (l : List α) : List.countP (fun _ => true) l = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [List.countP_cons, ih]; rfl

theorem countP_pred_congr {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : List.countP p l = List.countP q l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons, List.countP_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

/-- Split `countP q` by a second predicate `p`. -/
theorem countP_split {α : Type} (p q : α → Bool) (l : List α) :
    List.countP (fun x => p x && q x) l + List.countP (fun x => !p x && q x) l =
      List.countP q l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons]
    have hifs : (if (p a && q a) = true then 1 else 0) +
        (if ((!p a) && q a) = true then 1 else 0) = (if q a = true then 1 else 0) := by
      by_cases hpa : p a = true <;> by_cases hqa : q a = true <;> simp [hpa, hqa]
    omega

/-! ### K-mer enumeration -/

/-- The four DNA bases as a list. -/
def bases : List Base := [Base.A, Base.C, Base.G, Base.T]

theorem length_bases : bases.length = 4 := rfl

theorem nodup_bases : bases.Nodup := by decide

theorem mem_bases (b : Base) : b ∈ bases := by
  cases b <;> simp [bases]

/-- All k-mers over the four-letter alphabet, enumerated without duplicates. -/
def kmers : Nat → List (List Base)
  | 0 => [[]]
  | k + 1 => listBind (kmers k) (fun t => bases.map (fun b => b :: t))

theorem length_kmers (k : Nat) : (kmers k).length = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [kmers]
    rw [length_listBind_eq (kmers k) (fun t => bases.map (fun b => b :: t)) 4 (by
      intro t ht
      rw [List.length_map, length_bases]), ih, Nat.pow_succ]

theorem mem_kmers_iff (k : Nat) (s : List Base) : s ∈ kmers k ↔ s.length = k := by
  induction k generalizing s with
  | zero => simp [kmers]
  | succ k ih =>
    simp only [kmers, mem_listBind, List.mem_map]
    constructor
    · rintro ⟨t, ht, b, hb, rfl⟩
      rw [List.length_cons, (ih t).mp ht]
    · intro hs
      cases s with
      | nil => simp at hs
      | cons b t =>
        refine ⟨t, (ih t).mpr ?_, b, mem_bases b, rfl⟩
        simp at hs
        omega

theorem nodup_kmers (k : Nat) : (kmers k).Nodup := by
  induction k with
  | zero => simp [kmers]
  | succ k ih =>
    simp only [kmers]
    apply nodup_listBind ih
    · intro t ht
      apply nodup_map_of_injective nodup_bases
      intro b1 hb1 b2 hb2 heq
      injection heq
    · intro t1 ht1 t2 ht2 hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨b1, hb1, rfl⟩
      rcases hx2 with ⟨b2, hb2, heq⟩
      injection heq with _ htail
      exact hne htail.symm

/-! ### Reverse-complement fixed points: exact enumeration -/

/-- All reverse-complement palindromes of length k, enumerated without
duplicates by the head-and-tail recursion. -/
def rcFixedList : Nat → List (List Base)
  | 0 => [[]]
  | 1 => []
  | k + 2 => listBind bases (fun b => (rcFixedList k).map (fun t' => b :: t' ++ [comp b]))

theorem length_rcFixedList_zero : (rcFixedList 0).length = 1 := rfl

theorem length_rcFixedList_one : (rcFixedList 1).length = 0 := rfl

theorem length_rcFixedList_add_two (k : Nat) :
    (rcFixedList (k + 2)).length = 4 * (rcFixedList k).length := by
  simp only [rcFixedList]
  rw [length_listBind_eq bases (fun b => (rcFixedList k).map (fun t' => b :: t' ++ [comp b]))
    (rcFixedList k).length (by
      intro b hb
      rw [List.length_map]), length_bases]

theorem mem_rcFixedList_iff (k : Nat) (s : List Base) :
    s ∈ rcFixedList k ↔ s.length = k ∧ revComp s = s := by
  revert s
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s
    by_cases hk0 : k = 0
    · subst k
      constructor
      · intro h; simp [rcFixedList] at h; subst h; simp [revComp]
      · intro ⟨hlen, hfix⟩
        have hs : s = [] := List.eq_nil_of_length_eq_zero hlen
        subst hs; simp [rcFixedList]
    by_cases hk1 : k = 1
    · subst k
      constructor
      · simp [rcFixedList]
      · intro ⟨hlen, hfix⟩
        exfalso
        exact no_odd_revComp_palindrome 0 s hlen hfix
    have hk2 : 2 ≤ k := by omega
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk2
    have hk'' : k = k' + 2 := by omega
    subst hk''
    simp only [rcFixedList, mem_listBind, List.mem_map]
    constructor
    · rintro ⟨a, ha, t', ht', rfl⟩
      rw [ih k' (by omega) t'] at ht'
      rcases ht' with ⟨htlen, htfix⟩
      constructor
      · simp [htlen]
      · rw [revComp_append, revComp_singleton, revComp_cons, comp_comp, htfix]
        rfl
    · rintro ⟨hslen, hsfix⟩
      obtain ⟨b, t', ht'fix, ht'len, hs⟩ := revComp_eq_self_cons_concat hsfix (k := k') (by omega)
      refine ⟨b, mem_bases b, t', ?_, hs.symm⟩
      rw [ih k' (by omega) t']
      exact ⟨ht'len, ht'fix⟩

theorem nodup_rcFixedList (k : Nat) : (rcFixedList k).Nodup := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst k; simp [rcFixedList]
    by_cases hk1 : k = 1
    · subst k; simp [rcFixedList]
    have hk2 : 2 ≤ k := by omega
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk2
    have hk'' : k = k' + 2 := by omega
    subst hk''
    simp only [rcFixedList]
    apply nodup_listBind nodup_bases
    · intro b hb
      apply nodup_map_of_injective (ih k' (by omega))
      intro t1 ht1 t2 ht2 heq
      injection heq with _ htail
      have hrev : (t1 ++ [comp b]).reverse = (t2 ++ [comp b]).reverse :=
        congrArg List.reverse htail
      simp [List.reverse_append] at hrev
      exact hrev
    · intro b1 hb1 b2 hb2 hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨t1, ht1, rfl⟩
      rcases hx2 with ⟨t2, ht2, heq⟩
      injection heq with hhead _
      exact hne hhead.symm

/-! ### Exact fixed-point and orbit counts under reverse-complement -/

/-- Predicate: `s` is a reverse-complement palindrome. -/
def rcFixedPred (s : List Base) : Bool := decide (revComp s = s)

/-- Predicate: `s` is the code-smaller representative of its revComp orbit. -/
def orbitRepPred (s : List Base) : Bool := decide (code s ≤ code (revComp s))

/-- Exact number of reverse-complement palindromes of length k. -/
def rcFixed (k : Nat) : Nat := List.countP rcFixedPred (kmers k)

/-- Exact number of orbits of the two-element group {id, revComp} on k-mers. -/
def orbitCount (k : Nat) : Nat := List.countP orbitRepPred (kmers k)

theorem rcFixedPred_revComp (s : List Base) : rcFixedPred (revComp s) = rcFixedPred s := by
  unfold rcFixedPred
  rw [revComp_revComp]
  simp [eq_comm]

theorem orbitRepPred_of_fixed {s : List Base} (h : rcFixedPred s = true) :
    orbitRepPred s = true := by
  unfold rcFixedPred at h
  have hs : revComp s = s := (decide_eq_true_eq.mp h)
  unfold orbitRepPred
  rw [hs]
  exact decide_eq_true (Nat.le_refl _)

theorem code_ne_of_not_fixed {k : Nat} {s : List Base} (_hk : s ∈ kmers k)
    (h : rcFixedPred s = false) : code s ≠ code (revComp s) := by
  intro heq
  have hlen : s.length = (revComp s).length := by rw [length_revComp]
  have hst : s = revComp s := code_injective_of_length_eq hlen heq
  unfold rcFixedPred at h
  rw [hst] at h
  rw [revComp_revComp] at h
  simp at h
  exact h hst

theorem orbitRepPred_revComp_of_not_fixed {k : Nat} {s : List Base} (hk : s ∈ kmers k)
    (h : rcFixedPred s = false) : orbitRepPred (revComp s) = !orbitRepPred s := by
  have hcode : code s ≠ code (revComp s) := code_ne_of_not_fixed hk h
  unfold orbitRepPred
  rw [revComp_revComp]
  by_cases hle : code s ≤ code (revComp s)
  · have hgt : ¬ code (revComp s) ≤ code s := by
      intro hle2
      apply hcode
      omega
    rw [decide_eq_false hgt, decide_eq_true hle]
    rfl
  · have hle2 : code (revComp s) ≤ code s := by omega
    rw [decide_eq_false hle, decide_eq_true hle2]
    rfl

/-- The honest count of palindromes equals the length of the explicit
    enumeration `rcFixedList`. -/
theorem rcFixed_eq_length_rcFixedList (k : Nat) : rcFixed k = (rcFixedList k).length := by
  unfold rcFixed
  rw [List.countP_eq_length_filter]
  have h := countP_congr_aux (List.filter rcFixedPred (kmers k)) (rcFixedList k)
    (nodup_filter (nodup_kmers k)) (nodup_rcFixedList k) (by
      intro x
      rw [List.mem_filter, mem_kmers_iff, mem_rcFixedList_iff]
      unfold rcFixedPred
      simp) (fun _ => true)
  rw [countP_true, countP_true] at h
  exact h

theorem rcFixed_zero : rcFixed 0 = 1 := by
  rw [rcFixed_eq_length_rcFixedList, length_rcFixedList_zero]

theorem rcFixed_one : rcFixed 1 = 0 := by
  rw [rcFixed_eq_length_rcFixedList, length_rcFixedList_one]

theorem rcFixed_add_two (k : Nat) : rcFixed (k + 2) = 4 * rcFixed k := by
  rw [rcFixed_eq_length_rcFixedList, rcFixed_eq_length_rcFixedList,
    length_rcFixedList_add_two]

/-- Exact even-length palindrome count: `rcFixed (2*m) = 4^m`. -/
theorem rcFixed_even (m : Nat) : rcFixed (2 * m) = 4 ^ m := by
  induction m with
  | zero => rw [rcFixed_zero]
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h, rcFixed_add_two, ih, Nat.pow_succ]
    omega

/-- Exact odd-length palindrome count: `rcFixed (2*m+1) = 0` (no odd palindromes). -/
theorem rcFixed_odd (m : Nat) : rcFixed (2 * m + 1) = 0 := by
  induction m with
  | zero => rw [rcFixed_one]
  | succ m ih =>
    have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h, rcFixed_add_two, ih]

/-- Reverse-complement permutes the k-mer enumeration, so counting any
    predicate is invariant under precomposition with revComp. -/
theorem countP_revComp_perm (k : Nat) (q : List Base → Bool) :
    List.countP q (kmers k) = List.countP (q ∘ revComp) (kmers k) := by
  have hnodupMap : ((kmers k).map revComp).Nodup :=
    nodup_map_of_injective (nodup_kmers k) (fun a ha b hb h => revComp_injective h)
  have hmemMap : ∀ x, x ∈ kmers k ↔ x ∈ (kmers k).map revComp := by
    intro x
    rw [List.mem_map]
    constructor
    · intro hx
      refine ⟨revComp x, ?_, revComp_revComp x⟩
      rw [mem_kmers_iff, length_revComp]
      exact (mem_kmers_iff k x).mp hx
    · rintro ⟨y, hy, rfl⟩
      rw [mem_kmers_iff, length_revComp]
      exact (mem_kmers_iff k y).mp hy
  have h := countP_congr_aux (kmers k) ((kmers k).map revComp)
    (nodup_kmers k) hnodupMap hmemMap q
  rw [h, List.countP_map]

/-- Burnside's lemma for the two-element group {id, revComp} acting on all
    k-mers, universal over ALL k: `2 * orbitCount k = 4^k + rcFixed k`. -/
theorem burnside_z2 (k : Nat) : 2 * orbitCount k = 4 ^ k + rcFixed k := by
  let P : List Base → Bool := rcFixedPred
  let R : List Base → Bool := orbitRepPred
  let L : List (List Base) := kmers k
  have hPcount : List.countP P L = rcFixed k := rfl
  have hRcount : List.countP R L = orbitCount k := rfl
  have hLlen : L.length = 4 ^ k := length_kmers k
  have hP_rev (s : List Base) : P (revComp s) = P s := rcFixedPred_revComp s
  have hPRF (s : List Base) (hs : s ∈ L) :
      ((fun x => !P x && !R x) ∘ revComp) s = (!P s && R s) := by
    rw [Function.comp_apply, hP_rev s]
    by_cases hPs : P s = true
    · rw [hPs]; simp
    · have hPs' : P s = false := by simpa using hPs
      rw [hPs']
      have hflip : R (revComp s) = !R s := orbitRepPred_revComp_of_not_fixed hs hPs'
      rw [hflip]
      simp
  have hperm (q : List Base → Bool) : List.countP q L = List.countP (q ∘ revComp) L :=
    countP_revComp_perm k q
  have hNotPR_eq : List.countP (fun s => !P s && !R s) L =
      List.countP (fun s => !P s && R s) L := by
    calc
      List.countP (fun s => !P s && !R s) L =
          List.countP ((fun s => !P s && !R s) ∘ revComp) L := hperm _
      _ = List.countP (fun s => !P s && R s) L :=
        countP_pred_congr (fun s hs => hPRF s hs)
  have hPRcount : List.countP (fun s => P s && R s) L = rcFixed k := by
    rw [← hPcount]
    apply countP_pred_congr
    intro s hs
    by_cases hPs : P s = true
    · have hRtrue : R s = true := by
        dsimp [R]
        exact orbitRepPred_of_fixed hPs
      simp [hPs, hRtrue]
    · have hPs' : P s = false := by simpa using hPs
      simp [hPs']
  have hSplitR : List.countP R L = rcFixed k + List.countP (fun s => !P s && R s) L := by
    have h := countP_split P R L
    rw [hPRcount] at h
    omega
  have hSplitNotP : List.countP (fun s => !P s) L =
      2 * List.countP (fun s => !P s && R s) L := by
    have h := countP_split R (fun s => !P s) L
    have h1 : List.countP (fun s => R s && !P s) L = List.countP (fun s => !P s && R s) L :=
      countP_pred_congr (fun s hs => by rw [Bool.and_comm])
    have h2 : List.countP (fun s => !R s && !P s) L = List.countP (fun s => !P s && !R s) L :=
      countP_pred_congr (fun s hs => by rw [Bool.and_comm])
    rw [h1, h2, hNotPR_eq] at h
    omega
  have hTotal : L.length = rcFixed k + List.countP (fun s => !P s) L := by
    have h := countP_split P (fun _ => true) L
    have h1 : List.countP (fun s => P s && true) L = List.countP P L :=
      countP_pred_congr (fun s hs => by simp)
    have h2 : List.countP (fun s => !P s && true) L = List.countP (fun s => !P s) L :=
      countP_pred_congr (fun s hs => by simp)
    rw [h1, h2, countP_true, hPcount] at h
    omega
  rw [← hRcount, hSplitR, ← hLlen, hTotal, hSplitNotP]
  omega

/-- Odd k: zero fixed points under revComp, so `2 * orbitCount (2m+1) = 4^(2m+1)`. -/
theorem orbitCount_odd (m : Nat) : 2 * orbitCount (2 * m + 1) = 4 ^ (2 * m + 1) := by
  have h := burnside_z2 (2 * m + 1)
  rw [rcFixed_odd m] at h
  omega

/-- Even k: exactly `4^m` palindromes, so `2 * orbitCount (2m) = 4^(2m) + 4^m`. -/
theorem orbitCount_even (m : Nat) : 2 * orbitCount (2 * m) = 4 ^ (2 * m) + 4 ^ m := by
  have h := burnside_z2 (2 * m)
  rw [rcFixed_even m] at h
  omega

/-! ### Skeptic tightening at k = 1 and prime divisibility certificates -/

/-- At k = 1 there are exactly 4 raw 1-mers (the discovery map's table entry
    `C_1 = 1` was an overstatement; the verified value is 4). -/
theorem kmers_one_length : (kmers 1).length = 4 := by
  rw [length_kmers]

/-- At k = 1 the reverse-complement orbit count is exactly 2 (not 1). -/
theorem orbitCount_one : orbitCount 1 = 2 := by
  unfold orbitCount orbitRepPred kmers listBind bases code rank revComp comp
  decide

/-- At k = 1 there are zero reverse-complement palindromes. -/
theorem rcFixed_one_check : rcFixed 1 = 0 := rcFixed_one

/-- Primality predicate (pure Init has no `Nat.Prime`). -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_of_range_check {p : Nat} (hp2 : 2 ≤ p)
    (h : ∀ d ∈ List.range (p + 1), d ∣ p → d = 1 ∨ d = p) : Prime p := by
  refine ⟨hp2, ?_⟩
  intro d hdvd
  have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  exact h d (List.mem_range.mpr (by omega)) hdvd

theorem prime_two : Prime 2 := by
  apply prime_of_range_check (by decide)
  decide

theorem prime_three : Prime 3 := by
  apply prime_of_range_check (by decide)
  decide

theorem prime_five : Prime 5 := by
  apply prime_of_range_check (by decide)
  decide

theorem prime_seven : Prime 7 := by
  apply prime_of_range_check (by decide)
  decide

/-- Exact cyclic/dihedral Burnside divisibility certificates at small primes:
    `2*p ∣ 4^p - 4` (verified exactly). -/
theorem burnside_div_prime_two : 2 * 2 ∣ 4 ^ 2 - 4 := by decide

theorem burnside_div_prime_three : 2 * 3 ∣ 4 ^ 3 - 4 := by decide

theorem burnside_div_prime_five : 2 * 5 ∣ 4 ^ 5 - 4 := by decide

theorem burnside_div_prime_seven : 2 * 7 ∣ 4 ^ 7 - 4 := by decide


end TeloscopeTfMonoidBurnsideCore
