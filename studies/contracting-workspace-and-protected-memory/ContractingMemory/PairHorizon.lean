import ContractingMemory.FeedbackWindow
import ContractingMemory.RoundingFloor

/-!
# Pairs of states and finite forgetting

A finite system has states `X` with a core `c x` and a workspace `w x` that determine `x`. The set
`survivors 0` contains the pairs with equal cores and unequal workspaces. The set
`survivors (j + 1)` contains the pairs of `survivors 0` that some common letter maps to a pair with
unequal workspaces, which for `j ≥ 1` must also lie in `survivors j`.

* `mem_survivors_iff`: a pair lies in `survivors j` exactly when some word of length `j` keeps the
  cores equal before each letter and ends with unequal workspaces.
* `exists_horizon_iff`: some `survivors h` is empty exactly when no pair returns to itself along a
  nonempty word with equal cores.
-/

namespace ContractingMemory

variable {S X C W : Type*}

section Pairs

variable (F : S → X → X) (c : X → C) (w : X → W)

/-- The pair recursion. -/
def survivors : ℕ → Set (X × X)
  | 0 => {p | c p.1 = c p.2 ∧ w p.1 ≠ w p.2}
  | j + 1 => {p | (c p.1 = c p.2 ∧ w p.1 ≠ w p.2) ∧
      ∃ a, w (F a p.1) ≠ w (F a p.2) ∧ (1 ≤ j → (F a p.1, F a p.2) ∈ survivors j)}

/-- After every word of length `h` that keeps the cores equal the workspaces agree. -/
def Forgets (h : ℕ) : Prop := ∀ x y, c x = c y → ∀ u : List S, u.length = h →
  SameCores F c u x y → w (run F u x) = w (run F u y)

/-- A pair with equal cores and unequal workspaces that returns to itself along a nonempty word with
equal cores. -/
def PairCycle : Prop := ∃ x y, ∃ u : List S, u ≠ [] ∧ c x = c y ∧ w x ≠ w y ∧
  SameCores F c u x y ∧ run F u x = x ∧ run F u y = y

theorem survivors_symm (j : ℕ) (x y : X) (h : (x, y) ∈ survivors F c w j) :
    (y, x) ∈ survivors F c w j := by
  induction j generalizing x y with
  | zero => exact ⟨h.1.symm, h.2.symm⟩
  | succ j ih =>
    obtain ⟨h1, a, h2, h3⟩ := h
    exact ⟨⟨h1.1.symm, h1.2.symm⟩, a, h2.symm, fun hj => ih _ _ (h3 hj)⟩

/-- The recursion on unordered pairs. -/
def unorderedSurvivors (j : ℕ) : Set (Sym2 X) :=
  Sym2.fromRel (r := fun x y => (x, y) ∈ survivors F c w j)
    ⟨fun x y h => survivors_symm F c w j x y h⟩

theorem unorderedSurvivors_eq_empty_iff (j : ℕ) :
    unorderedSurvivors F c w j = ∅ ↔ survivors F c w j = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨x, y⟩ hp
    exact h s(x, y) (Sym2.fromRel_prop.2 hp)
  · intro h z
    induction z using Sym2.ind with
    | h x y => exact fun hz => h (x, y) (Sym2.fromRel_prop.1 hz)

variable {F c w}

theorem sameCores_append (u v : List S) (x y : X) : SameCores F c (u ++ v) x y ↔
    SameCores F c u x y ∧ SameCores F c v (run F u x) (run F u y) := by
  induction u generalizing x y with
  | nil => simp [SameCores]
  | cons a u ih => simp [SameCores, ih, and_assoc]

/-- **Meaning of the recursion.** -/
theorem mem_survivors_iff (hX : ∀ x y, c x = c y → w x = w y → x = y) (j : ℕ) (x y : X) :
    (x, y) ∈ survivors F c w j ↔ c x = c y ∧ ∃ u : List S, u.length = j ∧ SameCores F c u x y ∧
      w (run F u x) ≠ w (run F u y) := by
  have hne : ∀ (u : List S) (x y : X), c x = c y → w (run F u x) ≠ w (run F u y) → w x ≠ w y := by
    intro u x y hc h hw
    rw [hX x y hc hw] at h
    exact h rfl
  induction j generalizing x y with
  | zero =>
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, [], rfl, trivial, h2⟩
    · rintro ⟨h1, u, hu, _, h2⟩
      rw [List.length_eq_zero_iff.1 hu] at h2
      exact ⟨h1, h2⟩
  | succ j ih =>
    constructor
    · rintro ⟨⟨h1, _⟩, a, h2, h3⟩
      refine ⟨h1, ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨[a], rfl, ⟨h1, trivial⟩, h2⟩
      · obtain ⟨_, u, hu, h4, h5⟩ := (ih _ _).1 (h3 hj)
        exact ⟨a :: u, by simp [hu], ⟨h1, h4⟩, h5⟩
    · rintro ⟨h1, u, hu, h2, h3⟩
      refine ⟨⟨h1, hne u x y h1 h3⟩, ?_⟩
      cases u with
      | nil => simp at hu
      | cons a u =>
        simp only [List.length_cons, add_left_inj] at hu
        cases u with
        | nil => exact ⟨a, h3, fun hj => by simp at hu; omega⟩
        | cons b u =>
          have h4 : c (F a x) = c (F a y) := h2.2.1
          exact ⟨a, hne (b :: u) _ _ h4 h3, fun _ => (ih _ _).2 ⟨h4, b :: u, hu, h2.2, h3⟩⟩

/-- `survivors h` is empty exactly when the system forgets its workspace within `h` letters. -/
theorem survivors_eq_empty_iff (hX : ∀ x y, c x = c y → w x = w y → x = y) (h : ℕ) :
    survivors F c w h = ∅ ↔ Forgets F c w h := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hB x y hc u hu hs
    by_contra hne
    exact hB (x, y) ((mem_survivors_iff hX h x y).2 ⟨hc, u, hu, hs, hne⟩)
  · rintro hF ⟨x, y⟩ hp
    obtain ⟨hc, u, hu, hs, hne⟩ := (mem_survivors_iff hX h x y).1 hp
    exact hne (hF x y hc u hu hs)

theorem survivors_succ_subset (j : ℕ) :
    survivors F c w (j + 1) ⊆ survivors F c w j := by
  induction j with
  | zero => exact fun p hp => hp.1
  | succ j ih =>
    rintro ⟨x, y⟩ ⟨h1, a, h2, h3⟩
    exact ⟨h1, a, h2, fun _ => ih (h3 (Nat.succ_le_succ (Nat.zero_le j)))⟩

theorem survivors_antitone : Antitone (survivors F c w) :=
  antitone_nat_of_succ_le survivors_succ_subset

/-- Repeating the word of a cycle gives surviving pairs of every length. -/
theorem PairCycle.survivors_nonempty (hX : ∀ x y, c x = c y → w x = w y → x = y)
    (h : PairCycle F c w) (j : ℕ) : (survivors F c w j).Nonempty := by
  obtain ⟨x, y, u, hu, hc, hw, hs, hx, hy⟩ := h
  have key : ∀ k, ∃ v : List S, k ≤ v.length ∧ SameCores F c v x y ∧ run F v x = x ∧
      run F v y = y := by
    intro k
    induction k with
    | zero => exact ⟨[], le_rfl, trivial, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨v, h1, h2, h3, h4⟩ := ih
      refine ⟨u ++ v, ?_, (sameCores_append u v x y).2 ⟨hs, by rwa [hx, hy]⟩, ?_, ?_⟩
      · have := List.length_pos_iff.2 hu
        rw [List.length_append]; omega
      · rw [run_append, hx, h3]
      · rw [run_append, hy, h4]
  obtain ⟨v, h1, h2, h3, h4⟩ := key j
  exact ⟨(x, y), survivors_antitone h1
    ((mem_survivors_iff hX _ x y).2 ⟨hc, v, rfl, h2, by rwa [h3, h4]⟩)⟩

/-- Without a cycle the recursion is empty after `|survivors 0| + 1` steps. -/
theorem survivors_eq_empty_of_not_cycle [Finite X]
    (hX : ∀ x y, c x = c y → w x = w y → x = y) (h : ¬PairCycle F c w) :
    survivors F c w ((survivors F c w 0).ncard + 1) = ∅ := by
  classical
  by_contra hne
  obtain ⟨⟨x, y⟩, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨hc, u, hu, hs, hw⟩ := (mem_survivors_iff hX _ x y).1 hp
  let N := (survivors F c w 0).ncard
  have hsplit : ∀ i ≤ u.length, SameCores F c (u.take i) x y ∧
      SameCores F c (u.drop i) (run F (u.take i) x) (run F (u.take i) y) := by
    intro i _
    rw [← sameCores_append, List.take_append_drop]
    exact hs
  have hmem : ∀ i < u.length,
      (run F (u.take i) x, run F (u.take i) y) ∈ survivors F c w 0 := by
    intro i hi
    have h1 := (hsplit i hi.le).2
    have hcc : c (run F (u.take i) x) = c (run F (u.take i) y) := by
      cases hd : u.drop i with
      | nil => rw [List.drop_eq_nil_iff] at hd; omega
      | cons a v => rw [hd] at h1; exact h1.1
    refine ⟨hcc, fun hww => hw ?_⟩
    have h2 := hX _ _ hcc hww
    rw [← List.take_append_drop i u, run_append, run_append, h2]
  let f : Fin (N + 1) → survivors F c w 0 := fun i =>
    ⟨(run F (u.take i) x, run F (u.take i) y), hmem i (by rw [hu]; exact i.2)⟩
  have hcard : ¬Function.Injective f := by
    intro hinj
    have h1 := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_fin, Nat.card_coe_set_eq] at h1
    omega
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simpa [Function.Injective] using hcard
  have key : ∀ i j : Fin (N + 1), i < j → f i = f j → PairCycle F c w := by
    intro i j hlt hfij
    have h1 := congrArg (fun z => z.1.1) hfij
    have h2 := congrArg (fun z => z.1.2) hfij
    simp only [f] at h1 h2
    have hjlen : (j : ℕ) < u.length := by rw [hu]; exact j.2
    have hlt' : (i : ℕ) < j := hlt
    let v := (u.take j).drop i
    have hv : u.take j = u.take i ++ v := by
      rw [← List.take_append_drop i (u.take j), List.take_take, min_eq_left hlt'.le]
    have h3 := (hsplit j hjlen.le).1
    rw [hv, sameCores_append] at h3
    rw [hv, run_append] at h1 h2
    obtain ⟨h4, h5⟩ := hmem i (by omega)
    refine ⟨_, _, v, ?_, h4, h5, h3.2, h1.symm, h2.symm⟩
    intro hnil
    have := congrArg List.length hnil
    simp only [v, List.length_drop, List.length_take, List.length_nil] at this
    omega
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact h (key i j h1 hij)
  · exact h (key j i h1 hij.symm)

/-- **Finite forgetting.** On a finite system the recursion becomes empty exactly when there is no
pair cycle. -/
theorem exists_horizon_iff [Finite X] (hX : ∀ x y, c x = c y → w x = w y → x = y) :
    (∃ h, survivors F c w h = ∅) ↔ ¬PairCycle F c w := by
  constructor
  · rintro ⟨h, hh⟩ hcyc
    exact (hcyc.survivors_nonempty hX h).ne_empty hh
  · intro h
    exact ⟨_, survivors_eq_empty_of_not_cycle hX h⟩

/-- The three conditions together. -/
theorem forgets_iff_not_cycle [Finite X] (hX : ∀ x y, c x = c y → w x = w y → x = y) :
    (∃ h, Forgets F c w h) ↔ ¬PairCycle F c w := by
  rw [← exists_horizon_iff hX]
  exact exists_congr fun h => (survivors_eq_empty_iff hX h).symm

end Pairs

/-- For a realization the recursion on reachable joint states is empty at the horizon. -/
theorem Realization.survivors_horizon {Q ι : Type*} [Fintype ι] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (R : Realization T q₀ G C ι) :
    survivors (fun a (x : R.reach) => (⟨R.step a x.1, step_mem_reachSet x.2 a⟩ : R.reach))
      (fun x => x.1.1) (fun x => x.1.2) G.H = ∅ := by
  rw [survivors_eq_empty_iff fun x y h1 h2 => Subtype.ext (Prod.ext h1 h2)]
  have hrun : ∀ (u : List S) (x : R.reach),
      (run (fun a (x : R.reach) => (⟨R.step a x.1, step_mem_reachSet x.2 a⟩ : R.reach)) u x).1 =
        run R.step u x.1 := by
    intro u
    induction u with
    | nil => intro x; rfl
    | cons a u ih => intro x; exact ih _
  have hsame : ∀ (u : List S) (x y : R.reach),
      SameCores (fun a (x : R.reach) => (⟨R.step a x.1, step_mem_reachSet x.2 a⟩ : R.reach))
        (fun x => x.1.1) u x y → SameCores R.step Prod.fst u x.1 y.1 := by
    intro u
    induction u with
    | nil => intro x y _; trivial
    | cons a u ih => intro x y h; exact ⟨h.1, ih _ _ h.2⟩
  intro x y _ u hu hs
  simp only [hrun]
  exact R.box_eq_of_sameCores u hu x.2 y.2 (hsame u x y hs)

/-! ## Controls -/

/-- The driven map `x ↦ trunc (4 x / 5 + 1)`. -/
noncomputable def drivenTrunc (_ : Unit) (x : ℤ) : ℤ := truncZ (4 / 5 * x + 1)

/-- The driven map fixes `1` and `2`. -/
theorem drivenTrunc_fixed : drivenTrunc () 1 = 1 ∧ drivenTrunc () 2 = 2 := by
  constructor
  · rw [drivenTrunc, truncZ, ite_eq_left (by norm_num), Int.floor_eq_iff]; norm_num
  · rw [drivenTrunc, truncZ, ite_eq_left (by norm_num), Int.floor_eq_iff]; norm_num

/-- **Control.** Rounding toward zero has only the fixed point zero without a drive, while with the
constant drive one the pair `{1, 2}` is a cycle and no finite horizon exists. -/
theorem drivenTrunc_control :
    {x : ℤ | truncZ (4 / 5 * x) = x} = {0} ∧
      PairCycle drivenTrunc (fun _ => ()) id ∧
      ∀ h, ¬Forgets drivenTrunc (fun _ => ()) id h := by
  have hc : PairCycle drivenTrunc (fun _ => ()) id :=
    ⟨1, 2, [()], by simp, rfl, by simp, ⟨rfl, trivial⟩, drivenTrunc_fixed.1, drivenTrunc_fixed.2⟩
  refine ⟨fixed_truncZ (by norm_num) (by norm_num), hc, fun h hF => ?_⟩
  have hX : ∀ x y : ℤ, () = () → id x = id y → x = y := fun _ _ _ h => h
  exact (hc.survivors_nonempty hX h).ne_empty ((survivors_eq_empty_iff hX h).2 hF)

/-- Two maps on three points. -/
def resetPair : Bool → Fin 3 → Fin 3
  | false => ![0, 0, 1]
  | true => ![1, 2, 2]

/-- **Control.** Each of the two maps forgets within two steps, while together they cycle the pairs
`{0, 1}` and `{1, 2}` and have no finite horizon. -/
theorem resetPair_control :
    (∀ b, Forgets (fun _ : Unit => resetPair b) (fun _ => ()) id 2) ∧
      (resetPair true 0, resetPair true 1) = (1, 2) ∧
      (resetPair false 1, resetPair false 2) = (0, 1) ∧
      PairCycle resetPair (fun _ => ()) id ∧ ∀ h, ¬Forgets resetPair (fun _ => ()) id h := by
  have hc : PairCycle resetPair (fun _ => ()) id :=
    ⟨0, 1, [true, false], by simp, rfl, by decide, ⟨rfl, rfl, trivial⟩, by decide, by decide⟩
  refine ⟨?_, by decide, by decide, hc, fun h hF => ?_⟩
  · intro b x y _ u hu _
    obtain ⟨a, a', rfl⟩ := List.length_eq_two.1 hu
    have h : ∀ b (x y : Fin 3), resetPair b (resetPair b x) = resetPair b (resetPair b y) := by
      decide
    exact h b x y
  · have hX : ∀ x y : Fin 3, () = () → id x = id y → x = y := fun _ _ _ h => h
    exact (hc.survivors_nonempty hX h).ne_empty ((survivors_eq_empty_iff hX h).2 hF)

end ContractingMemory
