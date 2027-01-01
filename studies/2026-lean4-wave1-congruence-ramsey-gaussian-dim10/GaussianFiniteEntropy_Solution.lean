import Mathlib

namespace OAI

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace RepeatedLocalization

abbrev Coordinate (n : ℕ) := Fin n → ℝ
abbrev GaussianBlock (n : ℕ) := Fin (n / 16) → Fin (n + 1) → ℝ
abbrev Label (n : ℕ) := Fin (n / 16) → ℝ
abbrev History (N t : ℕ) := Fin t → Fin N
abbrev Cell (n : ℕ) := Σ J : ℕ, Fin n → Fin (2 ^ J)

instance cellMeasurableSpace (n : ℕ) : MeasurableSpace (Cell n) := ⊤

noncomputable def initialCube (n : ℕ) : Set (Coordinate n) :=
  Set.pi Set.univ (fun _ => Set.Ico (-1 / (2 * Real.sqrt n)) (1 / (2 * Real.sqrt n)))

noncomputable def cubePrior (n : ℕ) : Measure (Coordinate n) :=
  ProbabilityTheory.cond volume (initialCube n)

noncomputable def chart {n : ℕ} (z : Coordinate n) : Fin (n + 1) → ℝ :=
  Fin.lastCases (Real.sqrt (1 - ∑ a, (z a) ^ 2)) z

noncomputable def cellSet {n : ℕ} (Q : Cell n) : Set (Coordinate n) :=
  {z | ∀ a, -1 / (2 * Real.sqrt n) + (Q.2 a : ℝ) / (Real.sqrt n * (2 : ℝ) ^ Q.1) ≤ z a ∧
    z a < -1 / (2 * Real.sqrt n) + ((Q.2 a : ℝ) + 1) / (Real.sqrt n * (2 : ℝ) ^ Q.1)}

def rootCell (n : ℕ) : Cell n := ⟨0, fun _ => 0⟩

noncomputable def gaussianBlockLaw (n : ℕ) : Measure (GaussianBlock n) :=
  Measure.pi (fun _ => Measure.pi (fun _ => gaussianReal 0 1))

noncomputable def exactLabel {n : ℕ} (X : GaussianBlock n) (z : Coordinate n) : Label n :=
  fun row => ∑ a, X row a * chart z a

structure BlockRule (n N : ℕ) where
  prob : (GaussianBlock n × Label n) → Fin N → ℝ
  measurable_prob : ∀ w, Measurable (fun data => prob data w)
  nonneg : ∀ data w, 0 ≤ prob data w
  sum_one : ∀ data, ∑ w, prob data w = 1

abbrev Rules (n N t : ℕ) := ∀ i : Fin t, History N i.val → BlockRule n N

def past {N t : ℕ} (w : History N t) (i : Fin t) : History N i.val :=
  fun j => w ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

def through {N t : ℕ} (w : History N t) (i : Fin t) : History N (i.val + 1) :=
  fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩

noncomputable def blockProbability {n N : ℕ} (rule : BlockRule n N)
    (z : Coordinate n) (w : Fin N) : ℝ :=
  ∫ X, rule.prob (X, exactLabel X z) w ∂gaussianBlockLaw n

noncomputable def historyLikelihood {n N t : ℕ} (rules : Rules n N t)
    (z : Coordinate n) (w : History N t) : ℝ :=
  ∏ i, blockProbability (rules i (past w i)) z (w i)

noncomputable def experimentLaw {n N t : ℕ} (rules : Rules n N t) :
    Measure (Coordinate n × History N t) :=
  ∑ w : History N t,
    ((cubePrior n).withDensity (fun z => ENNReal.ofReal (historyLikelihood rules z w))).map
      (fun z => (z, w))

abbrev Disclosure (n N t : ℕ) := ∀ i : Fin t, Coordinate n → History N (i.val + 1) → Cell n

def ValidDisclosure {n N t : ℕ} (Q : Disclosure n N t) : Prop :=
  (∀ i, Measurable (fun zh : Coordinate n × History N (i.val + 1) => Q i zh.1 zh.2)) ∧
  (∀ i, (Set.range (fun zh : Coordinate n × History N (i.val + 1) => Q i zh.1 zh.2)).Finite) ∧
  (∀ z ∈ initialCube n, ∀ w : History N t, ∀ i,
    z ∈ cellSet (Q i z (through w i)) ∧ cellSet (Q i z (through w i)) ⊆ initialCube n) ∧
  (∀ z ∈ initialCube n, ∀ w : History N t, ∀ i j : Fin t, i ≤ j →
    cellSet (Q j z (through w j)) ⊆ cellSet (Q i z (through w i)))

noncomputable def transcriptMap {n N t : ℕ} (Q : Disclosure n N t)
    (zw : Coordinate n × History N t) : Coordinate n × (History N t × (Fin t → Cell n)) :=
  (zw.1, (zw.2, fun i => Q i zw.1 (through zw.2 i)))

noncomputable def augmentedLaw {n N t : ℕ} (rules : Rules n N t) (Q : Disclosure n N t) :=
  (experimentLaw rules).map (transcriptMap Q)

noncomputable def mutualInformation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) : ℝ≥0∞ :=
  InformationTheory.klDiv μ ((μ.map Prod.fst).prod (μ.map Prod.snd))

noncomputable def finalLevel {n N t : ℕ} (Q : Disclosure n N t)
    (zw : Coordinate n × History N t) : ℕ :=
  if ht : 0 < t then
    let i : Fin t := ⟨t - 1, by omega⟩
    (Q i zw.1 (through zw.2 i)).1
  else 0

def MainStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (n N t : ℕ), n₀ ≤ n → 1 ≤ N → ∀ rules : Rules n N t,
      (2 / (n / 8 : ℕ) + Real.exp (-c * (n / 16 : ℕ))) * Real.log N ≤ C₀ * (n + 1) →
      ∃ Q : Disclosure n N t, ValidDisclosure Q ∧
        mutualInformation (augmentedLaw rules Q) ≤ ENNReal.ofReal (C * (n + 1) * t) ∧
        (∫ zw, (finalLevel Q zw : ℝ) ∂experimentLaw rules) ≤ C * t

namespace FiniteEntropy

noncomputable def uniformCell {n : ℕ} (Q : Cell n) : Measure (Coordinate n) :=
  ProbabilityTheory.cond volume (cellSet Q)

def Descendant {n : ℕ} (Q R : Cell n) : Prop :=
  Q.1 ≤ R.1 ∧ cellSet R ⊆ cellSet Q

noncomputable def threshold (n h : ℕ) : ℝ := (2:ℝ)^(-(n:ℝ)*h/2)

def Heavy {n : ℕ} (P : Measure (Coordinate n)) (Q R : Cell n) : Prop :=
  Descendant Q R ∧ Q.1 < R.1 ∧ threshold n (R.1-Q.1) < (P (cellSet R)).toReal

def FirstHeavy {n : ℕ} (P : Measure (Coordinate n)) (Q R : Cell n) : Prop :=
  Heavy P Q R ∧ ∀ E : Cell n, Heavy P Q E → Descendant E R → E = R

noncomputable def residual {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) : Set (Coordinate n) :=
  cellSet Q \ ⋃ R : {R : Cell n // FirstHeavy P Q R}, cellSet R.val

abbrev Letter (n : ℕ) := Option (Cell n)
abbrev Log (n : ℕ) := List (Letter n)
instance logMeasurableSpace (n : ℕ) : MeasurableSpace (Log n) := ⊤

noncomputable def branch {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) : Letter n → Set (Coordinate n) := by
  classical
  exact fun
  | none => residual P Q
  | some R => if FirstHeavy P Q R then cellSet R else ∅

noncomputable def attemptLetter {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n)
    (z : Coordinate n) : Letter n := by
  classical
  exact if h : ∃ R : Cell n, FirstHeavy P Q R ∧ z ∈ cellSet R then some h.choose else none

structure State (n : ℕ) where
  cell : Cell n
  event : Set (Coordinate n)
  stopped : Bool

noncomputable def update {n : ℕ} (P : Measure (Coordinate n)) (s : State n) (a : Letter n) : State n :=
  if s.stopped then s else
  let μ := ProbabilityTheory.cond P s.event
  let E := branch μ s.cell a
  { cell := a.getD s.cell
    event := s.event ∩ E
    stopped := if a = none then decide ((1/2:ℝ) ≤ (μ E).toReal) else false }

noncomputable def state {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) (h : Log n) : State n :=
  h.foldl (update P) ⟨Q,cellSet Q,false⟩

noncomputable def run {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) : ℕ → Coordinate n → Log n
  | 0, _ => []
  | N+1, z =>
    let h := run P Q N z
    let s := state P Q h
    if s.stopped then h else
      h ++ [attemptLetter (ProbabilityTheory.cond P s.event) s.cell z]

def Terminates {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) (z : Coordinate n) : Prop :=
  ∃ N, (state P Q (run P Q N z)).stopped = true

noncomputable def attempts {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) (z : Coordinate n) : ℕ := by
  classical
  exact if h : Terminates P Q z then Nat.find h else 0

noncomputable def terminalLog {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) (z : Coordinate n) : Log n :=
  run P Q (attempts P Q z) z

noncomputable def terminalCell {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) (h : Log n) : Cell n :=
  (state P Q h).cell

noncomputable def terminalLaw {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) (h : Log n) : Measure (Coordinate n) :=
  ProbabilityTheory.cond P {z | terminalLog P Q z = h}

noncomputable def depth {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) (z : Coordinate n) : ℕ :=
  (terminalCell P Q (terminalLog P Q z)).1-Q.1

def Regular {n : ℕ} (P : Measure (Coordinate n)) (Q : Cell n) : Prop :=
  P (cellSet Q) = 1 ∧ ∀ R : Cell n, Descendant Q R → Q.1 < R.1 →
    (P (cellSet R)).toReal ≤ 2 * threshold n (R.1-Q.1)

def FiniteEntropyStatement : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ Q : Cell n, ∀ P : Measure (Coordinate n),
    IsProbabilityMeasure P → P ≪ uniformCell Q → InformationTheory.klDiv P (uniformCell Q) ≠ ∞ →
      (∀ᵐ z ∂P, Terminates P Q z) ∧ Measurable (terminalLog P Q) ∧
      (∀ h : Log n, P {z | terminalLog P Q z = h} ≠ 0 →
        Descendant Q (terminalCell P Q h) ∧ Regular (terminalLaw P Q h) (terminalCell P Q h)) ∧
      Integrable (fun z => (depth P Q z : ℝ)) P ∧
      Integrable (fun z => (attempts P Q z : ℝ)) P ∧
      (∫ z,(attempts P Q z : ℝ) ∂P) ≤ 2*(1+∫ z,(depth P Q z : ℝ) ∂P) ∧
      (∫⁻ z,InformationTheory.klDiv (terminalLaw P Q (terminalLog P Q z))
          (uniformCell (terminalCell P Q (terminalLog P Q z))) ∂P) +
        ENNReal.ofReal ((Real.log 2/4)*n*(∫ z,(depth P Q z : ℝ) ∂P)) ≤
          InformationTheory.klDiv P (uniformCell Q) + ENNReal.ofReal (2/Real.exp 1)

/- Finite entropy regularization in dimensions at least three. Status uncompiled_source. -/
set_option maxHeartbeats 1200000

namespace Tree

variable {n : ℕ} {P : Measure (Coordinate n)} {Q R S : Cell n} {z : Coordinate n}

theorem measurable_cell (Q : Cell n) : MeasurableSet (cellSet Q) := by
  unfold cellSet
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  have hm : Measurable (fun z : Coordinate n => z a) := measurable_pi_apply a
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem measurable_residual (P : Measure (Coordinate n)) (Q : Cell n) :
    MeasurableSet (residual P Q) :=
  (measurable_cell Q).diff (MeasurableSet.iUnion fun R : {R // FirstHeavy P Q R} => measurable_cell R.val)

theorem measurable_branch (P : Measure (Coordinate n)) (Q : Cell n) (a : Letter n) :
    MeasurableSet (branch P Q a) := by
  classical
  cases a with
  | none => exact measurable_residual P Q
  | some R =>
    by_cases h : FirstHeavy P Q R
    · simpa [branch, h] using measurable_cell R
    · simp [branch, h]

private noncomputable def address (j : ℕ) (x : ℝ) (n : ℕ) :=
  (x - -1 / (2 * Real.sqrt n)) * (Real.sqrt n * 2 ^ j)

private theorem address_iff (hn : 0 < n) :
    z ∈ cellSet Q ↔ ∀ i, ((Q.2 i).val : ℝ) ≤ address Q.1 (z i) n ∧
      address Q.1 (z i) n < ((Q.2 i).val : ℝ) + 1 := by
  have hpos : 0 < Real.sqrt (n : ℝ) * 2 ^ Q.1 := by positivity
  unfold address
  simp only [cellSet, mem_ofPred_eq, ← div_le_iff₀ hpos, ← lt_div_iff₀ hpos,
    le_sub_iff_add_le', sub_lt_iff_lt_add']

private theorem scale_address (x : ℝ) (n j k : ℕ) (h : j ≤ k) :
    address j x n * ((2 ^ (k - j) : ℕ) : ℝ) = address k x n := by
  have hpow : (2 : ℝ) ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  unfold address
  push_cast
  rw [hpow]
  ring

private theorem grid_nested {a b m : ℕ} {x y : ℝ}
    (ha : (a : ℝ) * m ≤ x ∧ x < (a + 1 : ℝ) * m)
    (hb : (b : ℝ) ≤ x ∧ x < b + 1)
    (hy : (b : ℝ) ≤ y ∧ y < b + 1) :
    (a : ℝ) * m ≤ y ∧ y < (a + 1 : ℝ) * m := by
  have h₁ : a * m < b + 1 := by exact_mod_cast ha.1.trans_lt hb.2
  have h₂ : b < (a + 1) * m := by exact_mod_cast hb.1.trans_lt ha.2
  have h₃ : a * m ≤ b := by omega
  have h₄ : b + 1 ≤ (a + 1) * m := by omega
  exact ⟨le_trans (by exact_mod_cast h₃) hy.1, lt_of_lt_of_le hy.2 (by exact_mod_cast h₄)⟩

theorem nested (hn : 0 < n) (h : Q.1 ≤ R.1) (hz : z ∈ cellSet Q)
    (hz' : z ∈ cellSet R) : Descendant Q R := by
  refine ⟨h, fun y hy => (address_iff hn).mpr fun i => ?_⟩
  have hm : 0 < ((2 ^ (R.1 - Q.1) : ℕ) : ℝ) := by positivity
  obtain ⟨h₁, h₂⟩ := (address_iff hn).mp hz i
  have hx := And.intro (mul_le_mul_of_nonneg_right h₁ hm.le) (mul_lt_mul_of_pos_right h₂ hm)
  rw [scale_address _ _ _ _ h] at hx
  have hxy := grid_nested hx ((address_iff hn).mp hz' i) ((address_iff hn).mp hy i)
  rw [← scale_address _ _ _ _ h] at hxy
  exact ⟨(mul_le_mul_iff_left₀ hm).mp hxy.1, (mul_lt_mul_iff_left₀ hm).mp hxy.2⟩

theorem equal_cell (hn : 0 < n) (h : Q.1 = R.1) (hz : z ∈ cellSet Q)
    (hz' : z ∈ cellSet R) : Q = R := by
  rcases Q with ⟨j, q⟩
  rcases R with ⟨k, r⟩
  change j = k at h
  subst k
  have he : q = r := by
    funext i
    have hq := (address_iff hn).mp hz i
    have hr := (address_iff hn).mp hz' i
    have h₁ : (q i).val < (r i).val + 1 := by exact_mod_cast hq.1.trans_lt hr.2
    have h₂ : (r i).val < (q i).val + 1 := by exact_mod_cast hr.1.trans_lt hq.2
    exact Fin.ext (by omega)
  rw [he]

theorem first_unique (hn : 0 < n) (hR : FirstHeavy P Q R) (hS : FirstHeavy P Q S)
    (hr : z ∈ cellSet R) (hs : z ∈ cellSet S) : R = S := by
  rcases le_total R.1 S.1 with h | h
  · exact hS.2 _ hR.1 (nested hn h hr hs)
  · exact (hR.2 _ hS.1 (nested hn h hs hr)).symm

theorem heavy_covered (hn : 0 < n) (h : Heavy P Q R) (hz : z ∈ cellSet R) :
    ∃ S, FirstHeavy P Q S ∧ Descendant S R := by
  classical
  have ex : ∃ j : ℕ, ∃ E, Heavy P Q E ∧ Descendant E R ∧ E.1 = j :=
    ⟨R.1, R, h, ⟨le_rfl, Subset.rfl⟩, rfl⟩
  obtain ⟨S, hs, hsr, hj⟩ := Nat.find_spec ex
  refine ⟨S, ⟨hs, ?_⟩, hsr⟩
  intro E he hes
  have her : Descendant E R := ⟨hes.1.trans hsr.1, hsr.2.trans hes.2⟩
  have hmin := Nat.find_min' ex (m := E.1) ⟨E, he, her, rfl⟩
  exact equal_cell hn (le_antisymm hes.1 (hj.trans_le hmin)) (her.2 hz) (hsr.2 hz)

theorem letter_some (hn : 0 < n) :
    attemptLetter P Q z = some R ↔ FirstHeavy P Q R ∧ z ∈ cellSet R := by
  classical
  unfold attemptLetter
  split
  next h =>
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact h.choose_spec
    · intro hh
      exact congrArg some (first_unique hn h.choose_spec.1 hh.1 h.choose_spec.2 hh.2)
  next h =>
    exact ⟨fun he => by cases he, fun hh => False.elim (h ⟨R, hh⟩)⟩

theorem letter_none :
    attemptLetter P Q z = none ↔ ¬ ∃ R, FirstHeavy P Q R ∧ z ∈ cellSet R := by
  classical
  unfold attemptLetter
  split
  next h => exact ⟨fun he => by cases he, fun hn => False.elim (hn h)⟩
  next h => exact ⟨fun _ => h, fun _ => rfl⟩

theorem letter_branch (hn : 0 < n) (hz : z ∈ cellSet Q) (a : Letter n) :
    attemptLetter P Q z = a ↔ z ∈ branch P Q a := by
  classical
  cases a with
  | none =>
    rw [letter_none]
    change _ ↔ z ∈ residual P Q
    simp only [residual, mem_diff, mem_iUnion, hz, true_and, Subtype.exists, exists_prop]
  | some R =>
    rw [letter_some hn]
    by_cases h : FirstHeavy P Q R <;> simp [branch, h]

private theorem letter_measurable (hn : 0 < n) (P : Measure (Coordinate n)) (Q : Cell n)
    [MeasurableSpace (Letter n)] : Measurable (attemptLetter P Q) := by
  classical
  apply measurable_to_countable'
  intro a
  cases a with
  | none =>
    have he : attemptLetter P Q ⁻¹' {none} =
        (⋃ r : {R // FirstHeavy P Q R}, cellSet r.val)ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, letter_none, mem_compl_iff, mem_iUnion,
        Subtype.exists, exists_prop]
    rw [he]
    exact (MeasurableSet.iUnion fun r : {R // FirstHeavy P Q R} => measurable_cell r.val).compl
  | some R =>
    by_cases h : FirstHeavy P Q R
    · have he : attemptLetter P Q ⁻¹' {some R} = cellSet R := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, letter_some hn, h, true_and]
      rw [he]
      exact measurable_cell R
    · have he : attemptLetter P Q ⁻¹' {some R} = ∅ := by
        ext x
        simp [letter_some hn, h]
      rw [he]
      exact MeasurableSet.empty

local instance logSingleton (n : ℕ) : MeasurableSingletonClass (Log n) :=
  ⟨fun _ => trivial⟩

private noncomputable def step (P : Measure (Coordinate n)) (Q : Cell n)
    (w : Coordinate n × Log n) : Log n :=
  let s := state P Q w.2
  if s.stopped then w.2
  else w.2 ++ [attemptLetter (ProbabilityTheory.cond P s.event) s.cell w.1]

theorem measurable_run (hn : 0 < n) (P : Measure (Coordinate n)) (Q : Cell n) (N : ℕ) :
    Measurable (run P Q N) := by
  induction N with
  | zero =>
    have h : run P Q 0 = fun _ => [] := by funext x; rw [run]
    rw [h]
    exact measurable_const
  | succ N ih =>
    letI : MeasurableSpace (Letter n) := ⊤
    letI : MeasurableSingletonClass (Letter n) := ⟨fun _ => trivial⟩
    have hs : Measurable (step P Q) := by
      apply measurable_from_prod_countable_left
      intro w
      by_cases h : (state P Q w).stopped = true
      · simp only [step, if_pos h]
        exact measurable_const
      · simp only [step, if_neg h]
        exact (measurable_of_countable (fun a : Letter n => w ++ [a])).comp
          (letter_measurable hn _ _)
    have he : run P Q (N+1) = step P Q ∘ (fun x => (x, run P Q N x)) := by
      funext x
      rw [run] <;> rfl
    rw [he]
    exact hs.comp (measurable_id.prodMk ih)

theorem measurable_attempts (hn : 0 < n) (P : Measure (Coordinate n)) (Q : Cell n) :
    Measurable (attempts P Q) := by
  classical
  let stop := fun (x : Coordinate n) (k : ℕ) => (state P Q (run P Q k x)).stopped = true
  have hm (k : ℕ) : MeasurableSet {x | stop x k} := by
    have hs : MeasurableSet {w : Log n | (state P Q w).stopped = true} := trivial
    exact (measurable_run hn P Q k) hs
  have ht : MeasurableSet {x | Terminates P Q x} := by
    have he : {x | Terminates P Q x} = ⋃ k, {x | stop x k} := by
      ext x
      exact Set.mem_iUnion.symm
    rw [he]
    exact MeasurableSet.iUnion hm
  have ex : ∀ x, ∃ k, stop x k ∨ ¬ Terminates P Q x := by
    intro x
    by_cases h : Terminates P Q x
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr h⟩
  have he : attempts P Q = fun x => Nat.find (ex x) := by
    funext x
    unfold attempts
    split
    next h =>
      apply le_antisymm
      · exact Nat.find_min' h ((Nat.find_spec (ex x)).resolve_right (not_not.mpr h))
      · exact Nat.find_min' (ex x) (Or.inl (Nat.find_spec h))
    next h =>
      exact (Nat.eq_zero_of_le_zero (Nat.find_min' (ex x) (m := 0) (Or.inr h))).symm
  rw [he]
  exact measurable_find ex (fun k => (hm k).union ht.compl)

theorem measurable_terminalLog (hn : 0 < n) (P : Measure (Coordinate n)) (Q : Cell n) :
    Measurable (terminalLog P Q) := by
  have hm : Measurable (fun w : Coordinate n × ℕ => run P Q w.2 w.1) :=
    measurable_from_prod_countable_left fun k => measurable_run hn P Q k
  exact hm.comp (measurable_id.prodMk (measurable_attempts hn P Q))

theorem threshold_pos (n h : ℕ) : 0 < threshold n h :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem stopping_regular (hn : 0 < n) [IsFiniteMeasure P]
    (hp : 1 / 2 ≤ (P (residual P Q)).toReal) :
    Regular (ProbabilityTheory.cond P (residual P Q)) Q := by
  have hr : P (residual P Q) ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hp
    norm_num at hp
  have hsub : residual P Q ⊆ cellSet Q := fun _ hx => hx.1
  constructor
  · rw [cond_apply (measurable_residual P Q), inter_eq_self_of_subset_left hsub]
    exact ENNReal.inv_mul_cancel hr (measure_ne_top _ _)
  intro R hd hlt
  rw [cond_apply (measurable_residual P Q)]
  by_cases h : Heavy P Q R
  · have he : residual P Q ∩ cellSet R = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨S, hs, hsr⟩ := heavy_covered hn h hx.2
      exact hx.1.2 (Set.mem_iUnion.mpr ⟨⟨S, hs⟩, hsr.2 hx.2⟩)
    rw [he, measure_empty, mul_zero, ENNReal.toReal_zero]
    exact mul_nonneg (by norm_num) (threshold_pos _ _).le
  have hb : (P (cellSet R)).toReal ≤ threshold n (R.1-Q.1) :=
    le_of_not_gt (fun hh => h ⟨hd, hlt, hh⟩)
  have hi : (P (residual P Q)).toReal⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < (P (residual P Q)).toReal)]
    linarith
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_le_mul hi ((ENNReal.toReal_mono (measure_ne_top P (cellSet R))
    (measure_mono inter_subset_right)).trans hb) ENNReal.toReal_nonneg (by norm_num)

private structure Good (P : Measure (Coordinate n)) (Q : Cell n) (s : State n) : Prop where
  meas : MeasurableSet s.event
  contained : s.event ⊆ cellSet s.cell
  desc : s.event.Nonempty → Descendant Q s.cell
  regular : s.stopped = true → Regular (ProbabilityTheory.cond P s.event) s.cell

private theorem update_good (hn : 0 < n) [IsFiniteMeasure P] {s : State n}
    (hs : Good P Q s) (a : Letter n) : Good P Q (update P s a) := by
  classical
  by_cases h : s.stopped = true
  · rw [update, if_pos h]
    exact hs
  rw [update, if_neg h]
  let μ := ProbabilityTheory.cond P s.event
  cases a with
  | none =>
    refine ⟨hs.meas.inter (measurable_residual μ s.cell),
      fun _ hx => hs.contained hx.1, fun ⟨x, hx⟩ => hs.desc ⟨x, hx.1⟩, ?_⟩
    intro ht
    change Regular (ProbabilityTheory.cond P (s.event ∩ residual μ s.cell)) s.cell
    rw [← cond_cond_eq_cond_inter hs.meas (measurable_residual μ s.cell) P]
    apply stopping_regular hn
    simpa [branch, μ] using ht
  | some R =>
    have aux (x : Coordinate n) (hx : x ∈ branch μ s.cell (some R)) :
        FirstHeavy μ s.cell R ∧ x ∈ cellSet R := by
      by_cases hh : FirstHeavy μ s.cell R
      · exact ⟨hh, by simpa [branch, hh] using hx⟩
      · simp [branch, hh] at hx
    refine ⟨hs.meas.inter (measurable_branch μ s.cell (some R)),
      fun x hx => (aux x hx.2).2, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have h₁ := hs.desc ⟨x, hx.1⟩
      have h₂ := (aux x hx.2).1.1.1
      exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
    · intro hf
      simp at hf

private theorem state_snoc (P : Measure (Coordinate n)) (Q : Cell n)
    (w : Log n) (a : Letter n) :
    state P Q (w ++ [a]) = update P (state P Q w) a := by
  simp [state, List.foldl_append]

private theorem state_good (hn : 0 < n) [IsFiniteMeasure P] (Q : Cell n) (w : Log n) :
    Good P Q (state P Q w) := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨measurable_cell Q, Subset.rfl, fun _ => ⟨le_rfl, Subset.rfl⟩, fun h => by cases h⟩
  | append_singleton w a ih =>
    rw [state_snoc]
    exact update_good hn ih a

private theorem run_live (k : ℕ)
    (h : (state P Q (run P Q k z)).stopped ≠ true) :
    run P Q (k + 1) z = run P Q k z ++
      [attemptLetter (ProbabilityTheory.cond P (state P Q (run P Q k z)).event)
        (state P Q (run P Q k z)).cell z] := by
  simp only [run, if_neg h]

private theorem run_stopped {k : ℕ} (h : (state P Q (run P Q k z)).stopped = true) :
    run P Q (k + 1) z = run P Q k z := by
  simp only [run, if_pos h]

theorem run_stable {k : ℕ} (h : (state P Q (run P Q k z)).stopped = true)
    {j : ℕ} (hle : k ≤ j) : run P Q j z = run P Q k z := by
  induction j, hle using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [run_stopped (show (state P Q (run P Q j z)).stopped = true by rw [ih]; exact h)]
    exact ih

theorem stops_at_attempts (ht : Terminates P Q z) :
    (state P Q (terminalLog P Q z)).stopped = true := by
  classical
  unfold terminalLog attempts
  rw [dif_pos ht]
  exact Nat.find_spec ht

theorem stopped_is_terminal {k : ℕ} (h : (state P Q (run P Q k z)).stopped = true) :
    run P Q k z = terminalLog P Q z := by
  classical
  have ht : Terminates P Q z := ⟨k, h⟩
  have hle : attempts P Q z ≤ k := by
    unfold attempts
    rw [dif_pos ht]
    exact Nat.find_min' ht h
  exact run_stable (k := attempts P Q z) (stops_at_attempts ht) hle

theorem length_live {k : ℕ}
    (h : ∀ j < k, (state P Q (run P Q j z)).stopped ≠ true) :
    (run P Q k z).length = k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run_live _ (h k (Nat.lt_succ_self k)), List.length_append,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))] <;> rfl

theorem terminal_length (P : Measure (Coordinate n)) (Q : Cell n) (z : Coordinate n) :
    (terminalLog P Q z).length = attempts P Q z := by
  classical
  apply length_live
  unfold attempts
  split
  next h => exact fun _ hj => Nat.find_min h hj
  next => exact fun _ hj => False.elim ((Nat.not_lt_zero _) hj)

theorem self_event (hn : 0 < n) [IsFiniteMeasure P] (hz : z ∈ cellSet Q) (k : ℕ) :
    z ∈ (state P Q (run P Q k z)).event := by
  induction k with
  | zero => simpa [run, state] using hz
  | succ k ih =>
    by_cases h : (state P Q (run P Q k z)).stopped = true
    · rw [run_stopped h]
      exact ih
    rw [run_live k h, state_snoc, update, if_neg h]
    exact ⟨ih, (letter_branch hn ((state_good (P := P) hn Q (run P Q k z)).contained ih)
      _).mp rfl⟩

theorem event_run (hn : 0 < n) [IsFiniteMeasure P] {y : Coordinate n}
    (hz : z ∈ cellSet Q) (hy : y ∈ cellSet Q) (k : ℕ)
    (hm : y ∈ (state P Q (run P Q k z)).event) : run P Q k y = run P Q k z := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    by_cases h : (state P Q (run P Q k z)).stopped = true
    · rw [run_stopped h] at hm ⊢
      have he := ih hm
      rw [run_stopped (show (state P Q (run P Q k y)).stopped = true by rw [he]; exact h)]
      exact he
    rw [run_live k h, state_snoc, update, if_neg h] at hm
    have he := ih hm.1
    have h' : (state P Q (run P Q k y)).stopped ≠ true := by rw [he]; exact h
    have hl := (letter_branch hn
      ((state_good (P := P) hn Q (run P Q k z)).contained hm.1) _).mpr hm.2
    rw [run_live k h', run_live k h, he, hl]

theorem event_terminal (hn : 0 < n) [IsFiniteMeasure P] {y : Coordinate n}
    (hz : z ∈ cellSet Q) (hy : y ∈ cellSet Q) (ht : Terminates P Q z) :
    terminalLog P Q y = terminalLog P Q z ↔ y ∈ (state P Q (terminalLog P Q z)).event := by
  constructor
  · intro he
    rw [← he]
    exact self_event hn hy _
  · intro hm
    have he : run P Q (attempts P Q z) y = terminalLog P Q z :=
      event_run hn hz hy _ hm
    have h : (state P Q (run P Q (attempts P Q z) y)).stopped = true := by
      rw [he]
      exact stops_at_attempts ht
    exact (stopped_is_terminal h).symm.trans he

/-- The full third conjunct, with only the first conjunct and absolute continuity as inputs. -/
theorem regular_terminal (hn : 0 < n) [IsFiniteMeasure P] (hac : P ≪ uniformCell Q)
    (ht : ∀ᵐ z ∂P, Terminates P Q z) (w : Log n) (hw : P {z | terminalLog P Q z = w} ≠ 0) :
    Descendant Q (terminalCell P Q w) ∧ Regular (terminalLaw P Q w) (terminalCell P Q w) := by
  have hroot : ∀ᵐ x ∂uniformCell Q, x ∈ cellSet Q :=
    ae_cond_mem (μ := volume) (measurable_cell Q)
  have ha : ∀ᵐ x ∂P, x ∈ cellSet Q := hroot.filter_mono hac.ae_le
  obtain ⟨x, hx, hq, hs⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hw (ae_restrict_of_ae (ha.and ht))
  change terminalLog P Q x = w at hx
  subst w
  have he : {y | terminalLog P Q y = terminalLog P Q x} =ᵐ[P]
      (state P Q (terminalLog P Q x)).event := by
    filter_upwards [ha] with y hy
    exact propext (event_terminal hn hq hy hs)
  have hc : terminalLaw P Q (terminalLog P Q x) =
      ProbabilityTheory.cond P (state P Q (terminalLog P Q x)).event := by
    unfold terminalLaw ProbabilityTheory.cond
    rw [measure_congr he, Measure.restrict_congr_set he]
  rw [hc]
  have hg := state_good (P := P) hn Q (terminalLog P Q x)
  exact ⟨hg.desc ⟨x, self_event hn hq _⟩, hg.regular (stops_at_attempts hs)⟩

end Tree

namespace Drift

open Real

variable {n k : ℕ} {x : ℝ}

/-- Entropy gain beyond the depth charge on one positive child. -/
noncomputable def gain (n k : ℕ) (x : ℝ) : ℝ :=
  x * (log x + 3 * (log 2 / 4 * n) * k)

private theorem tangent {a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    (1 + log a) * x - a ≤ x * log x := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx]
    linarith
  have h := log_le_sub_one_of_pos (div_pos ha hx)
  rw [log_div ha.ne' hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul (a / x), div_mul_cancel₀ _ hx.ne'] at hh
  linarith only [hh]

private theorem entropy_floor (hx : 0 ≤ x) : -(368 / 1000 : ℝ) ≤ x * log x := by
  have h := tangent hx (exp_pos (-1))
  rw [log_exp, exp_neg] at h
  have he : (exp 1)⁻¹ ≤ 368 / 1000 := by
    rw [← one_div, div_le_iff₀ (exp_pos _)]
    linarith only [exp_one_gt_d9]
  linarith only [h, he]

private theorem log_dyadic (k : ℕ) : log ((2 : ℝ) ^ k)⁻¹ = -(k : ℝ) * log 2 := by
  rw [log_inv, log_pow, neg_mul]

private theorem threshold_two : threshold 3 2 = 1 / 8 := by
  have he : -((3 : ℕ) : ℝ) * (2 : ℕ) / 2 = -((3 : ℕ) : ℝ) := by norm_num
  unfold threshold
  rw [he, rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_natCast]
  norm_num

private theorem threshold_one : 353 / 1000 ≤ threshold 3 1 := by
  have hs : threshold 3 1 ^ (2 : ℕ) = threshold 3 2 := by
    unfold threshold
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply congrArg (fun r : ℝ => (2 : ℝ) ^ r)
    push_cast
    ring
  rw [threshold_two] at hs
  nlinarith only [hs, Tree.threshold_pos 3 1]

theorem gain_lower (ht : threshold n k < x) :
    log 2 / 4 * n * (k : ℝ) * x ≤ gain n k x := by
  have h := log_le_log (Tree.threshold_pos n k) ht.le
  unfold threshold at h
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left h ((Tree.threshold_pos n k).trans ht).le]

private theorem gain_three (ht : threshold 3 k < x) :
    (5198 / 10000 : ℝ) * k * x ≤ gain 3 k x := by
  have hx := ((Tree.threshold_pos 3 k).trans ht).le
  refine le_trans ?_ (gain_lower ht)
  refine mul_le_mul_of_nonneg_right ?_ hx
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)
  norm_num
  linarith only [log_two_gt_d9]

private theorem shortfall (hk : 1 ≤ k) (ht : threshold 3 k < x) :
    (15594 / 10000 : ℝ) * x ≤ gain 3 k x +
      (if k = 1 then 368 / 1000 else 0) + (if k = 2 then 651 / 10000 else 0) := by
  have hx := ((Tree.threshold_pos 3 k).trans ht).le
  have hb : (5198 / 10000 : ℝ) ≤ log 2 / 4 * (3 : ℝ) := by
    linarith only [log_two_gt_d9]
  by_cases h₁ : k = 1
  · subst k
    unfold gain
    norm_num
    linarith only [entropy_floor hx, mul_le_mul_of_nonneg_right hb hx]
  by_cases h₂ : k = 2
  · subst k
    rw [threshold_two] at ht
    have htang := tangent hx (show 0 < ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num)
    rw [log_dyadic] at htang
    norm_num at htang
    have hlog : log 2 ≤ 6932 / 10000 := by linarith only [log_two_lt_d9]
    unfold gain
    norm_num
    linarith only [htang, ht, mul_le_mul_of_nonneg_right hb hx,
      mul_le_mul_of_nonneg_right hlog hx]
  rw [if_neg h₁, if_neg h₂, add_zero, add_zero]
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
  linarith only [gain_three ht, mul_le_mul_of_nonneg_right hk' hx]

private theorem retry_half (hp : 0 ≤ x) (hx : x < 1 / 2) :
    0 ≤ x * log x + log 2 * (1 - x) := by
  have h := tangent hp (show 0 < ((2 : ℝ) ^ (1 : ℕ))⁻¹ by norm_num)
  rw [log_dyadic] at h
  norm_num at h
  have h' : 0 ≤ 2 * log 2 - 1 := by linarith only [log_two_gt_d9]
  linarith only [h, mul_nonneg h' (sub_nonneg.mpr hx.le)]

variable {ι : Type*} {d : ι → ℕ} {t : ι → ℝ} {p F : ℝ}

private theorem pair_bound {f : ι → ℝ} {s : ℝ} (hs : HasSum f s) (hf : ∀ i, 0 ≤ f i)
    {i j : ι} (hij : i ≠ j) : f i + f j ≤ s := by
  classical
  refine hasSum_le (fun r => ?_) ((hasSum_ite_eq i (f i)).add (hasSum_ite_eq j (f j))) hs
  by_cases h : r = i
  · subst r
    simp [hij]
  by_cases h' : r = j
  · subst r
    simp [Ne.symm hij]
  simp [h, h', hf r]

private theorem unique_charge (d : ι → ℕ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ¬ ∃ i j, d i = k ∧ d j = k ∧ i ≠ j) :
    ∃ s : ℝ, HasSum (fun i => if d i = k then c else 0) s ∧ s ≤ c := by
  classical
  by_cases he : ∃ j, d j = k
  · obtain ⟨j, hj⟩ := he
    have hiff (i : ι) : d i = k ↔ i = j :=
      ⟨fun hi => Classical.byContradiction (fun hn => h ⟨i, j, hi, hj, hn⟩), fun hi => by rw [hi, hj]⟩
    refine ⟨c, ?_, le_rfl⟩
    simpa only [hiff] using (show HasSum (fun i => if i = j then c else 0) c from
      hasSum_ite_eq j c)
  have hn (i : ι) : d i ≠ k := fun hi => he ⟨i, hi⟩
  refine ⟨0, ?_, hc⟩
  have he : (fun i => if d i = k then c else 0) = fun _ => (0 : ℝ) := by
    funext i
    rw [if_neg (hn i)]
  rw [he]
  exact hasSum_zero

private theorem retry_three (hp : 0 ≤ p) (hr : p < 1 / 2)
    (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, threshold 3 (d i) < t i)
    (hs : HasSum t (1 - p)) (hf : HasSum (fun i => gain 3 (d i) (t i)) F) :
    0 ≤ p * log p + F := by
  have hx (i : ι) := ((Tree.threshold_pos 3 (d i)).trans (ht i)).le
  have hbase (i : ι) : 5198 / 10000 * t i ≤ gain 3 (d i) (t i) := by
    have hk : (1 : ℝ) ≤ d i := by exact_mod_cast hd i
    linarith only [gain_three (ht i), mul_le_mul_of_nonneg_right hk (hx i)]
  have hy := hs.mul_left (5198 / 10000)
  by_cases h₁ : ∃ i j, d i = 1 ∧ d j = 1 ∧ i ≠ j
  · obtain ⟨i, j, hi, hj, hij⟩ := h₁
    have hone (l : ι) (hl : d l = 1) : 353 / 1000 ≤ t l := by
      have h := ht l
      rw [hl] at h
      exact threshold_one.trans h.le
    have hsmall : p ≤ 294 / 1000 := by
      linarith only [hone i hi, hone j hj, pair_bound hs hx hij]
    have htang := tangent hp (show 0 < ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num)
    rw [log_dyadic] at htang
    norm_num at htang
    have hlog : log 2 ≤ 694 / 1000 := by linarith only [log_two_lt_d9]
    linarith only [htang, hsmall, mul_le_mul_of_nonneg_right hlog hp, hasSum_le hbase hy hf]
  by_cases h₂ : ∃ i j, d i = 2 ∧ d j = 2 ∧ i ≠ j
  · obtain ⟨i, j, hi, hj, hij⟩ := h₂
    let f := fun l => gain 3 (d l) (t l) - 5198 / 10000 * t l
    have hsum : HasSum f (F - 5198 / 10000 * (1 - p)) := hf.sub hy
    have hpair := pair_bound hsum (fun l => sub_nonneg.mpr (hbase l)) hij
    have htwo (l : ι) (hl : d l = 2) : 5198 / 80000 ≤ f l := by
      have h := ht l
      have h' := gain_three h
      unfold f
      rw [hl, threshold_two] at h
      rw [hl] at h' ⊢
      norm_num at h'
      linarith only [h', h]
    linarith only [htwo i hi, htwo j hj, hpair, entropy_floor hp, hr]
  obtain ⟨a, ha, ha'⟩ := unique_charge d 1 (c := 368 / 1000) (by norm_num) h₁
  obtain ⟨b, hb, hb'⟩ := unique_charge d 2 (c := 651 / 10000) (by norm_num) h₂
  have hg := hasSum_le (fun i => shortfall (hd i) (ht i))
    (hs.mul_left (15594 / 10000)) ((hf.add ha).add hb)
  have hlog : log 2 ≤ 6932 / 10000 := by linarith only [log_two_lt_d9]
  have haux := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 1 - p by linarith only [hr])
  linarith only [retry_half hp hr, ha', hb', hg, haux, hr]

/-- Pay the residual loss from the countable family of heavy children or the stopping mass. -/
theorem balance (hn : 3 ≤ n) (hp : 0 ≤ p)
    (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, threshold n (d i) < t i)
    (hs : HasSum t (1 - p)) (hf : HasSum (fun i => gain n (d i) (t i)) F) :
    0 ≤ p * log p + F + (if 1 / 2 ≤ p then p * log 2 else 0) := by
  have hx (i : ι) := ((Tree.threshold_pos n (d i)).trans (ht i)).le
  by_cases h : 1 / 2 ≤ p
  · rw [if_pos h]
    have hlg := log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h
    rw [one_div, log_inv] at hlg
    have hf₀ : 0 ≤ F := by
      refine hasSum_le (fun i => ?_) (hasSum_zero (β := ι)) hf
      have hpos := hx i
      refine le_trans ?_ (gain_lower (ht i))
      have hl : 0 < log 2 := by linarith only [log_two_gt_d9]
      positivity
    linarith only [hf₀, mul_le_mul_of_nonneg_left hlg hp]
  rw [if_neg h, add_zero]
  rcases eq_or_lt_of_le hn with he | hgt
  · subst n
    exact retry_three hp (lt_of_not_ge h) hd ht hs hf
  have hdim : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have hper (i : ι) : log 2 * t i ≤ gain n (d i) (t i) := by
    have hk : (1 : ℝ) ≤ d i := by exact_mod_cast hd i
    have hl : 0 < log 2 := by linarith only [log_two_gt_d9]
    have hk' : (4 : ℝ) ≤ n * (d i : ℝ) := by
      linarith only [mul_le_mul hdim hk (by norm_num) (Nat.cast_nonneg n)]
    refine le_trans ?_ (gain_lower (ht i))
    refine mul_le_mul_of_nonneg_right ?_ (hx i)
    linarith only [mul_le_mul_of_nonneg_left hk' hl.le]
  linarith only [retry_half hp (lt_of_not_ge h), hasSum_le hper (hs.mul_left (log 2)) hf]

theorem progress {H : ℝ} (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, 0 ≤ t i)
    (hs : HasSum t (1 - p)) (hh : HasSum (fun i => t i * d i) H) :
    1 ≤ 2 * (H + if 1 / 2 ≤ p then p else 0) := by
  have h' (i : ι) : t i ≤ t i * d i :=
    le_mul_of_one_le_right (ht i) (by exact_mod_cast hd i)
  have hi := hasSum_le h' hs hh
  split <;> linarith

theorem additive_constant : log 2 ≤ 2 / exp 1 := by
  rw [le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul log_two_lt_d9.le exp_one_lt_d9.le (exp_pos 1).le
    (by norm_num)).trans (by norm_num)

theorem telescope (D H A S : ℕ → ℝ) (b L : ℝ)
    (hH : H 0 = 0) (hA : A 0 = 0) (hS : S 0 = 0)
    (hd : ∀ i, D (i+1) + b * (H (i+1) - H i) ≤ D i + L * (S (i+1) - S i))
    (ha : ∀ i, A (i+1) - A i ≤ 2 * ((H (i+1) - H i) + (S (i+1) - S i)))
    (N : ℕ) :
    D N + b * H N ≤ D 0 + L * S N ∧ A N ≤ 2 * (H N + S N) := by
  induction N with
  | zero => simp [hH, hA, hS]
  | succ i ih =>
    constructor
    · linarith only [hd i, ih.1]
    · linarith only [ha i, ih.2]

end Drift

namespace Tree

attribute [local instance] logSingleton

variable {n : ℕ} {P : Measure (Coordinate n)} {Q : Cell n}

noncomputable def heightAt (P : Measure (Coordinate n)) (Q : Cell n) (w : Log n) : ℝ≥0∞ :=
  ↑((state P Q w).cell.1 - Q.1)

noncomputable def charge (P : Measure (Coordinate n)) (Q : Cell n) (w : Log n) : ℝ≥0∞ :=
  (if (state P Q w).stopped then
    InformationTheory.klDiv (terminalLaw P Q w) (uniformCell (terminalCell P Q w))
   else 0) + ENNReal.ofReal (Real.log 2 / 4 * n) * heightAt P Q w

-- Only stopped logs are charged divergence. The other term records every
-- level traversed, even along a branch that has yet to stop.
def FuelBounds (P : Measure (Coordinate n)) (Q : Cell n) : Prop :=
  ∀ k : ℕ,
    (∫⁻ z, charge P Q (run P Q k z) ∂P) ≤
      InformationTheory.klDiv P (uniformCell Q) + ENNReal.ofReal (2 / Real.exp 1) ∧
    (∫⁻ z, ((run P Q k z).length : ℝ≥0∞) ∂P) ≤
      2 * (1 + ∫⁻ z, heightAt P Q (run P Q k z) ∂P)

private theorem mono_run (P : Measure (Coordinate n)) (Q : Cell n) (f : Log n → ℝ≥0∞)
    (step_le : ∀ (w : Log n) (z : Coordinate n), (state P Q w).stopped ≠ true →
      f w ≤ f (w ++ [attemptLetter (ProbabilityTheory.cond P (state P Q w).event)
        (state P Q w).cell z])) :
    Monotone (fun k z => f (run P Q k z)) := by
  apply monotone_nat_of_le_succ
  intro k z
  by_cases h : (state P Q (run P Q k z)).stopped = true
  · rw [run_stopped h]
  rw [run_live k h]
  exact step_le _ z h

private theorem height_mono (hn : 0 < n) (P : Measure (Coordinate n)) (Q : Cell n) :
    Monotone (fun k z => heightAt P Q (run P Q k z)) := by
  apply mono_run
  intro w z hw
  unfold heightAt
  apply Nat.cast_le.mpr
  apply Nat.sub_le_sub_right
  rw [state_snoc, update, if_neg hw]
  cases e : attemptLetter (ProbabilityTheory.cond P (state P Q w).event)
      (state P Q w).cell z with
  | none => exact le_rfl
  | some R => exact ((letter_some hn).mp e).1.1.1.1

private theorem charge_mono (hn : 0 < n) (P : Measure (Coordinate n)) (Q : Cell n) :
    Monotone (fun k z => charge P Q (run P Q k z)) := by
  apply monotone_nat_of_le_succ
  intro k z
  by_cases h : (state P Q (run P Q k z)).stopped = true
  · rw [run_stopped h]
  unfold charge
  rw [if_neg h]
  refine add_le_add bot_le ?_
  exact mul_le_mul_of_nonneg_left (height_mono hn P Q (Nat.le_succ k) z) bot_le

private theorem terminal_integral (hn : 0 < n) (ht : ∀ᵐ z ∂P, Terminates P Q z)
    (f : Log n → ℝ≥0∞) (hm : Monotone (fun k z => f (run P Q k z))) :
    (∫⁻ z, f (terminalLog P Q z) ∂P) = ⨆ k, ∫⁻ z, f (run P Q k z) ∂P := by
  rw [← lintegral_iSup (fun k => (measurable_of_countable f).comp
    (measurable_run hn P Q k)) hm]
  apply lintegral_congr_ae
  filter_upwards [ht] with z hz
  change f (run P Q (attempts P Q z) z) = ⨆ k, f (run P Q k z)
  refine le_antisymm (le_iSup (fun k => f (run P Q k z)) (attempts P Q z)) (iSup_le ?_)
  intro k
  rcases le_total k (attempts P Q z) with hk | hk
  · exact hm hk z
  · rw [run_stable (k := attempts P Q z) (stops_at_attempts hz) hk]

private theorem cast_integral {α : Type} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℕ) (hf : Measurable f) (hb : (∫⁻ z, (f z : ℝ≥0∞) ∂μ) < ∞) :
    Integrable (fun z => (f z : ℝ)) μ ∧
    ENNReal.ofReal (∫ z, (f z : ℝ) ∂μ) = ∫⁻ z, (f z : ℝ≥0∞) ∂μ := by
  have hp : 0 ≤ᵐ[μ] (fun z => (f z : ℝ)) :=
    Filter.Eventually.of_forall fun z => Nat.cast_nonneg _
  have hi : Integrable (fun z => (f z : ℝ)) μ := by
    refine ⟨((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hf).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    simpa only [ENNReal.ofReal_natCast] using hb
  refine ⟨hi, ?_⟩
  simpa only [ENNReal.ofReal_natCast] using ofReal_integral_eq_lintegral_ofReal hi hp

-- The finite-horizon estimates are the sole analytic input to this reduction.
theorem sufficient_fuel_bounds
    (bound : ∀ n : ℕ, 3 ≤ n → ∀ Q : Cell n, ∀ P : Measure (Coordinate n),
      IsProbabilityMeasure P → P ≪ uniformCell Q →
      InformationTheory.klDiv P (uniformCell Q) ≠ ∞ → FuelBounds P Q) :
    FiniteEntropyStatement := by
  refine ⟨3, ?_⟩
  intro n hn Q P hp hac hd
  letI : IsProbabilityMeasure P := hp
  have hn' : 0 < n := by omega
  have hb := bound n hn Q P hp hac hd
  let B := InformationTheory.klDiv P (uniformCell Q) + ENNReal.ofReal (2 / Real.exp 1)
  let r := Real.log 2 / 4 * (n : ℝ)
  let b := ENNReal.ofReal r
  have hr : 0 < r := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold r
    positivity
  have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hB : B < ∞ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hd, ENNReal.ofReal_lt_top⟩
  have hdiv : B / b < ∞ := ENNReal.div_lt_top hB.ne hb0
  have hH (k : ℕ) : (∫⁻ z, heightAt P Q (run P Q k z) ∂P) ≤ B / b := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm, ← lintegral_const_mul b ((measurable_of_countable (heightAt P Q)).comp
      (measurable_run hn' P Q k))]
    refine le_trans (lintegral_mono ?_) (hb k).1
    intro z
    exact le_add_of_nonneg_left bot_le
  let len : ℕ → Coordinate n → ℝ≥0∞ := fun k z => ↑(run P Q k z).length
  have ml : Monotone len := by
    refine mono_run P Q (fun w => (w.length : ℝ≥0∞)) ?_
    intro w z _
    apply Nat.cast_le.mpr
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have hl (k : ℕ) : Measurable (len k) :=
    (measurable_of_countable (fun w : Log n => (w.length : ℝ≥0∞))).comp
      (measurable_run hn' P Q k)
  have hf : (∫⁻ z, ⨆ k, len k z ∂P) < ∞ := by
    rw [lintegral_iSup hl ml]
    refine lt_of_le_of_lt (b := (2 : ℝ≥0∞) * (1 + B / b)) (iSup_le ?_) ?_
    · intro k
      refine le_trans (hb k).2 ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hH k)) bot_le
    · exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨by simp, hdiv⟩)
  have ht : ∀ᵐ z ∂P, Terminates P Q z := by
    filter_upwards [ae_lt_top (Measurable.iSup hl) hf.ne] with z hz
    by_contra h
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hz.ne
    have hle : len k z ≤ ⨆ j, len j z := le_iSup (fun j => len j z) k
    have he : (run P Q k z).length = k :=
      length_live (fun j _ hj => h ⟨j, hj⟩)
    unfold len at hle
    rw [he] at hle
    exact (not_lt_of_ge hle) hk
  have heH : (∫⁻ z, (depth P Q z : ℝ≥0∞) ∂P) =
      ⨆ k, ∫⁻ z, heightAt P Q (run P Q k z) ∂P :=
    terminal_integral hn' ht (heightAt P Q) (height_mono hn' P Q)
  have heL : (∫⁻ z, (attempts P Q z : ℝ≥0∞) ∂P) = ⨆ k, ∫⁻ z, len k z ∂P := by
    have he := terminal_integral hn' ht (fun w => (w.length : ℝ≥0∞)) ml
    simpa only [terminal_length] using he
  have hfH : (∫⁻ z, (depth P Q z : ℝ≥0∞) ∂P) < ∞ := by
    rw [heH]
    exact lt_of_le_of_lt (iSup_le hH) hdiv
  have hfL : (∫⁻ z, (attempts P Q z : ℝ≥0∞) ∂P) < ∞ := by
    rw [heL, ← lintegral_iSup hl ml]
    exact hf
  have hm := measurable_terminalLog hn' P Q
  have hmH : Measurable (depth P Q) :=
    (measurable_of_countable (fun w : Log n => (terminalCell P Q w).1 - Q.1)).comp hm
  obtain ⟨ih, eh⟩ := cast_integral (depth P Q) hmH hfH
  obtain ⟨il, el⟩ := cast_integral (attempts P Q) (measurable_attempts hn' P Q) hfL
  refine ⟨ht, hm, regular_terminal hn' hac ht, ih, il, ?_, ?_⟩
  · have hpos : 0 ≤ ∫ z, (depth P Q z : ℝ) ∂P :=
      integral_nonneg (fun _ => Nat.cast_nonneg _)
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [el, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_add zero_le_one hpos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      eh, heL, heH]
    apply iSup_le
    intro k
    refine le_trans (hb k).2 ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_iSup (fun j => ∫⁻ z, heightAt P Q (run P Q j z) ∂P) k)) bot_le
  · have hc : (∫⁻ z, charge P Q (terminalLog P Q z) ∂P) ≤ B := by
      rw [terminal_integral hn' ht _ (charge_mono hn' P Q)]
      exact iSup_le (fun k => (hb k).1)
    rw [ENNReal.ofReal_mul hr.le, eh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (le_lintegral_add _ _) (le_trans (lintegral_mono_ae ?_) hc)
    filter_upwards [ht] with z hz
    unfold charge
    rw [if_pos (stops_at_attempts hz)]
    exact le_rfl

-- Volumes are computed before conditioning, including at level zero.
private theorem cell_mass (hn : 0 < n) (Q : Cell n) :
    (volume (cellSet Q)).toReal = ((Real.sqrt n * (2 : ℝ) ^ Q.1)⁻¹) ^ n := by
  let a : Fin n → ℝ := fun i =>
    -1 / (2 * Real.sqrt n) + (Q.2 i : ℝ) / (Real.sqrt n * (2 : ℝ) ^ Q.1)
  let b : Fin n → ℝ := fun i =>
    -1 / (2 * Real.sqrt n) + ((Q.2 i : ℝ) + 1) / (Real.sqrt n * (2 : ℝ) ^ Q.1)
  have hcell : cellSet Q = Set.pi univ (fun i => Ico (a i) (b i)) := by
    apply Set.ext
    intro x
    rw [Set.mem_univ_pi] <;> rfl
  have hlen (i : Fin n) : b i - a i = (Real.sqrt n * (2 : ℝ) ^ Q.1)⁻¹ := by
    dsimp [a, b]
    ring
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hab : a ≤ b := by
    intro i
    rw [← sub_nonneg, hlen]
    positivity
  rw [hcell, Real.volume_pi_Ico_toReal hab]
  simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cell_mass_pos (hn : 0 < n) (Q : Cell n) : 0 < (volume (cellSet Q)).toReal := by
  rw [cell_mass hn Q]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  positivity

theorem uniform_prob (hn : 0 < n) (Q : Cell n) : IsProbabilityMeasure (uniformCell Q) := by
  obtain ⟨hpos, hfin⟩ := ENNReal.toReal_pos_iff.mp (cell_mass_pos hn Q)
  exact cond_isProbabilityMeasure_of_finite hpos.ne' hfin.ne

private theorem cell_log (hn : 0 < n) (Q : Cell n) :
    Real.log (volume (cellSet Q)).toReal =
      (n : ℝ) * -(Real.log (Real.sqrt n) + (Q.1 : ℝ) * Real.log 2) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [cell_mass hn Q, Real.log_pow, Real.log_inv,
    Real.log_mul hs.ne' (pow_ne_zero Q.1 (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]

private theorem child_uniform (hn : 0 < n) {R : Cell n} (hd : Descendant Q R) :
    ProbabilityTheory.cond (uniformCell Q) (cellSet R) = uniformCell R ∧
    (uniformCell Q) (cellSet R) ≠ 0 ∧
    Real.log ((uniformCell Q) (cellSet R)).toReal =
      -((n : ℝ) * ((R.1 - Q.1 : ℕ) : ℝ) * Real.log 2) := by
  have hQ := cell_mass_pos hn Q
  have hR := cell_mass_pos hn R
  refine ⟨?_, ?_, ?_⟩
  · unfold uniformCell
    rw [cond_cond_eq_cond_inter' (measurable_cell Q) (measurable_cell R)
      (ENNReal.toReal_pos_iff.mp hQ).2.ne, inter_eq_self_of_subset_right hd.2]
  · intro h
    have hh : 0 < ((uniformCell Q) (cellSet R)).toReal := by
      rw [uniformCell, cond_apply (measurable_cell Q), inter_eq_self_of_subset_right hd.2,
        ENNReal.toReal_mul, ENNReal.toReal_inv]
      exact mul_pos (inv_pos.mpr hQ) hR
    rw [h, ENNReal.toReal_zero] at hh
    exact lt_irrefl _ hh
  · rw [uniformCell, cond_apply (measurable_cell Q), inter_eq_self_of_subset_right hd.2,
      ENNReal.toReal_mul, ENNReal.toReal_inv, Real.log_mul (inv_ne_zero hQ.ne') hR.ne',
      Real.log_inv, cell_log hn Q, cell_log hn R, Nat.cast_sub hd.1]
    ring

-- Restricting the numerator to E and the denominator to F with E ⊆ F
-- leaves their derivative unchanged on E. Normalization adds one constant.
private theorem cond_llr {U : Measure (Coordinate n)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure U] (hac : P ≪ U) {E F : Set (Coordinate n)}
    (hm : MeasurableSet E) (hf : MeasurableSet F) (he : E ⊆ F)
    (hp : P E ≠ 0) (hv : U F ≠ 0) :
    ProbabilityTheory.cond P E ≪ ProbabilityTheory.cond U F ∧
    llr (ProbabilityTheory.cond P E) (ProbabilityTheory.cond U F) =ᵐ[ProbabilityTheory.cond P E]
      fun z => llr P U z + (Real.log (U F).toReal - Real.log (P E).toReal) := by
  have hr : P.restrict E ≪ U.restrict F :=
    (hac.restrict E).trans (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set U he))
  have h0 : P.restrict E ≪ U := Measure.absolutelyContinuous_restrict.trans hac
  have hl : llr (P.restrict E) (U.restrict F) =ᵐ[P.restrict E] llr P U := by
    filter_upwards [ae_restrict_mem hm, h0.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := U) hr),
      h0.ae_le (Measure.rnDeriv_restrict P U hm),
      h0.ae_le (Measure.rnDeriv_restrict_self U hf)] with z hz hmul hleft hright
    rw [Pi.mul_apply, hright, Set.indicator_of_mem (he hz), Pi.one_apply,
      mul_one, hleft, Set.indicator_of_mem hz] at hmul
    rw [llr, llr, hmul]
  have hc : (U F)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have hd : (P E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have hs : P.restrict E ≪ ProbabilityTheory.cond U F := hr.smul_right hc
  refine ⟨hs.smul_left (P E)⁻¹, ?_⟩
  have hleft := llr_smul_left hs (P E)⁻¹ hd (ENNReal.inv_ne_top.mpr hp)
  have hright : llr (P.restrict E) (ProbabilityTheory.cond U F) =ᵐ[P.restrict E]
      fun z => llr (P.restrict E) (U.restrict F) z - Real.log ((U F)⁻¹).toReal :=
    llr_smul_right hr (U F)⁻¹ hc (ENNReal.inv_ne_top.mpr hv)
  change llr ((P E)⁻¹ • P.restrict E) (ProbabilityTheory.cond U F) =ᵐ[(P E)⁻¹ • P.restrict E] _
  refine Measure.ae_smul_measure (μ := P.restrict E) ?_ (P E)⁻¹
  filter_upwards [hleft, hright, hl] with z ha hb hlz
  rw [ha, hb, hlz, ENNReal.toReal_inv, ENNReal.toReal_inv, Real.log_inv, Real.log_inv]
  ring

theorem child_cost (hn : 0 < n) [IsProbabilityMeasure P] (hac : P ≪ uniformCell Q)
    (hkl : InformationTheory.klDiv P (uniformCell Q) ≠ ∞) {R : Cell n}
    (hd : Descendant Q R) {E : Set (Coordinate n)} (hm : MeasurableSet E)
    (he : E ⊆ cellSet R) :
    (P E ≠ 0 → ProbabilityTheory.cond P E ≪ uniformCell R ∧
      InformationTheory.klDiv (ProbabilityTheory.cond P E) (uniformCell R) ≠ ∞) ∧
    (∫ z in E, llr P (uniformCell Q) z ∂P) = (P E).toReal *
      ((InformationTheory.klDiv (ProbabilityTheory.cond P E) (uniformCell R)).toReal +
        Real.log (P E).toReal + (n : ℝ) * ((R.1 - Q.1 : ℕ) : ℝ) * Real.log 2) := by
  by_cases hp : P E = 0
  · exact ⟨fun h => (h hp).elim, by rw [setIntegral_measure_zero _ hp, hp,
      ENNReal.toReal_zero, zero_mul]⟩
  letI : IsProbabilityMeasure (uniformCell Q) := uniform_prob hn Q
  letI : IsProbabilityMeasure (uniformCell R) := uniform_prob hn R
  letI : IsProbabilityMeasure (ProbabilityTheory.cond P E) := cond_isProbabilityMeasure hp
  obtain ⟨hu, hv, hlog⟩ := child_uniform hn hd
  obtain ⟨hc, hl⟩ := cond_llr hac hm (measurable_cell R) he hp hv
  rw [hu] at hc hl
  have hir : Integrable (llr P (uniformCell Q)) (P.restrict E) :=
    (InformationTheory.klDiv_ne_top_iff.mp hkl).2.restrict
  have hi : Integrable (llr P (uniformCell Q)) (ProbabilityTheory.cond P E) :=
    hir.smul_measure (ENNReal.inv_ne_top.mpr hp)
  have hchild : Integrable (llr (ProbabilityTheory.cond P E) (uniformCell R))
      (ProbabilityTheory.cond P E) := by
    rw [integrable_congr hl]
    exact hi.add (integrable_const (Real.log ((uniformCell Q) (cellSet R)).toReal -
      Real.log (P E).toReal))
  refine ⟨fun _ => ⟨hc, InformationTheory.klDiv_ne_top hc hchild⟩, ?_⟩
  have hscale : (P E).toReal * (∫ z, llr P (uniformCell Q) z ∂ProbabilityTheory.cond P E) =
      ∫ z in E, llr P (uniformCell Q) z ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      mul_inv_cancel_left₀ (ENNReal.toReal_pos hp (measure_ne_top _ _)).ne']
  rw [InformationTheory.toReal_klDiv_of_measure_eq hc (by simp), integral_congr_ae hl,
    integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul,
    hlog, ← hscale]
  ring

-- Integrate once against the constant function and once against the log likelihood.
private theorem heavy_integrals (hn : 0 < n) (hac : P ≪ uniformCell Q)
    (f : Coordinate n → ℝ) (hf : Integrable f P) :
    HasSum (fun i : {R // FirstHeavy P Q R} => ∫ z in cellSet i.val, f z ∂P)
      ((∫ z, f z ∂P) - ∫ z in residual P Q, f z ∂P) := by
  let S := fun i : {R // FirstHeavy P Q R} => cellSet i.val
  have hm : ∀ i, MeasurableSet (S i) := fun i => measurable_cell i.val
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hxi hxj =>
      hij (Subtype.ext (first_unique hn i.property j.property hxi hxj))
  have hs : (⋃ i, S i) ⊆ cellSet Q := iUnion_subset fun i => i.property.1.1.2
  have hroot : ∀ᵐ z ∂uniformCell Q, z ∈ cellSet Q :=
    ae_cond_mem (μ := volume) (measurable_cell Q)
  have ha : ∀ᵐ z ∂P, z ∈ cellSet Q := hroot.filter_mono hac.ae_le
  have he : (∫ z in residual P Q, f z ∂P) =
      (∫ z, f z ∂P) - ∫ z in ⋃ i, S i, f z ∂P := by
    unfold residual
    rw [setIntegral_sdiff (MeasurableSet.iUnion hm) hf.integrableOn hs,
      Measure.restrict_eq_self_of_ae_mem ha]
  rw [he, sub_sub_cancel]
  exact hasSum_integral_iUnion hm hd hf.integrableOn

-- The gain is dominated by the complete log likelihood integral on each heavy cell.
-- This comparison also justifies subtracting the countable series of gains.
private theorem real_budget {ι : Type} (hn : 3 ≤ n)
    (d : ι → ℕ) (t K : ι → ℝ) (p A D : ℝ)
    (hp : 0 ≤ p) (hK : ∀ i, 0 ≤ K i)
    (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, threshold n (d i) < t i)
    (hm : HasSum t (1 - p))
    (hc : HasSum (fun i => t i * (K i + Real.log (t i) +
      (n : ℝ) * (d i : ℝ) * Real.log 2)) (D - p * (A + Real.log p))) :
    let W := fun i => t i * (K i + (Real.log 2 + (Real.log 2 / 4 * n) * d i))
    Summable W ∧ p * (A + if 1 / 2 ≤ p then 0 else Real.log 2) + (∑' i, W i)
      ≤ D + Real.log 2 := by
  let G := fun i => Drift.gain n (d i) (t i)
  have hx (i : ι) : 0 ≤ t i := ((threshold_pos n (d i)).trans (ht i)).le
  have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hb (i : ι) : 0 ≤ Real.log 2 / 4 * n * (d i : ℝ) * t i :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hl (by norm_num)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (hx i)
  have hg : Summable G := by
    refine Summable.of_nonneg_of_le (fun i => (hb i).trans (Drift.gain_lower (ht i)))
      (fun i => ?_) hc.summable
    simp only [G, Drift.gain]
    linarith only [hb i, mul_nonneg (hx i) (hK i)]
  have hbal := Drift.balance hn hp hd ht hm hg.hasSum
  have hw : HasSum (fun i => t i * (K i + (Real.log 2 + (Real.log 2 / 4 * n) * d i)))
      (D - p * (A + Real.log p) - (∑' i, G i) + (1 - p) * Real.log 2) := by
    refine ((hc.sub hg.hasSum).add (hm.mul_right (Real.log 2))).congr_fun fun i => ?_
    simp only [G, Drift.gain]
    ring
  refine ⟨hw.summable, ?_⟩
  rw [hw.tsum_eq]
  by_cases h : 1 / 2 ≤ p
  · rw [if_pos h] at hbal ⊢
    linarith only [hbal]
  · rw [if_neg h] at hbal ⊢
    linarith only [hbal]

private theorem weighted_ofReal {m D : ℝ≥0∞} (hm : m ≠ ∞) (hd : m ≠ 0 → D ≠ ∞)
    {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (m.toReal * (D.toReal + x)) = m * (D + ENNReal.ofReal x) := by
  by_cases h : m = 0
  · simp [h]
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm,
    ENNReal.ofReal_add ENNReal.toReal_nonneg hx, ENNReal.ofReal_toReal (hd h)]

private theorem lift_budget {ι : Type} (hn : 3 ≤ n)
    (d : ι → ℕ) (m K : ι → ℝ≥0∞) (p A D : ℝ≥0∞)
    (hp : p ≠ ∞) (hA : p ≠ 0 → A ≠ ∞) (hD : D ≠ ∞)
    (hfin : ∀ i, m i ≠ ∞) (hK : ∀ i, m i ≠ 0 → K i ≠ ∞)
    (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, threshold n (d i) < (m i).toReal)
    (hm : HasSum (fun i => (m i).toReal) (1 - p.toReal))
    (hc : HasSum (fun i => (m i).toReal * ((K i).toReal + Real.log (m i).toReal +
      (n : ℝ) * (d i : ℝ) * Real.log 2)) (D.toReal - p.toReal * (A.toReal + Real.log p.toReal))) :
    p * (A + (if 1 / 2 ≤ p.toReal then 0 else ENNReal.ofReal (Real.log 2))) +
      (∑' i, m i * (K i + ENNReal.ofReal (Real.log 2) +
        ENNReal.ofReal (Real.log 2 / 4 * n) * ↑(d i))) ≤ D + ENNReal.ofReal (Real.log 2) := by
  let b := Real.log 2 / 4 * (n : ℝ)
  let x := if 1 / 2 ≤ p.toReal then (0 : ℝ) else Real.log 2
  let W := fun i => (m i).toReal * ((K i).toReal + (Real.log 2 + b * d i))
  have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hb : 0 ≤ b := mul_nonneg (div_nonneg hl (by norm_num)) (Nat.cast_nonneg _)
  have hx : 0 ≤ x := by
    unfold x
    split
    · exact le_rfl
    · exact hl
  have hi (i : ι) : 0 ≤ b * d i := mul_nonneg hb (Nat.cast_nonneg _)
  have hw (i : ι) : 0 ≤ W i :=
    mul_nonneg ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg (add_nonneg hl (hi i)))
  have hs : Summable W ∧ p.toReal * (A.toReal + x) + (∑' i, W i) ≤ D.toReal + Real.log 2 :=
    real_budget hn d (fun i => (m i).toReal) (fun i => (K i).toReal) p.toReal A.toReal
      D.toReal ENNReal.toReal_nonneg (fun _ => ENNReal.toReal_nonneg) hd ht hm hc
  have ha : ENNReal.ofReal x =
      (if 1 / 2 ≤ p.toReal then 0 else ENNReal.ofReal (Real.log 2)) := by
    by_cases h : 1 / 2 ≤ p.toReal <;> simp [x, h]
  have he (i : ι) : ENNReal.ofReal (W i) =
      m i * (K i + ENNReal.ofReal (Real.log 2) + ENNReal.ofReal b * ↑(d i)) := by
    unfold W
    rw [weighted_ofReal (hfin i) (hK i) (add_nonneg hl (hi i)),
      ENNReal.ofReal_add hl (hi i), ENNReal.ofReal_mul hb, ENNReal.ofReal_natCast, add_assoc]
  have hr : 0 ≤ p.toReal * (A.toReal + x) :=
    mul_nonneg ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg hx)
  have hw' : 0 ≤ ∑' i, W i := tsum_nonneg hw
  have h := ENNReal.ofReal_le_ofReal hs.2
  rw [ENNReal.ofReal_add hr hw', weighted_ofReal hp hA hx, ha,
    ENNReal.ofReal_tsum_of_nonneg hw hs.1, tsum_congr he,
    ENNReal.ofReal_add ENNReal.toReal_nonneg hl, ENNReal.ofReal_toReal hD] at h
  exact h

theorem split_budget (hn : 3 ≤ n) [IsProbabilityMeasure P] (hac : P ≪ uniformCell Q)
    (hkl : InformationTheory.klDiv P (uniformCell Q) ≠ ∞) :
    let E := residual P Q
    let p := P E
    let b := ENNReal.ofReal (Real.log 2 / 4 * n)
    let L := ENNReal.ofReal (Real.log 2)
    p * (InformationTheory.klDiv (ProbabilityTheory.cond P E) (uniformCell Q) +
      (if 1 / 2 ≤ p.toReal then 0 else L)) +
      (∑' i : {R // FirstHeavy P Q R}, P (cellSet i.val) *
        (InformationTheory.klDiv (ProbabilityTheory.cond P (cellSet i.val)) (uniformCell i.val) +
          L + b * ↑(i.val.1 - Q.1))) ≤ InformationTheory.klDiv P (uniformCell Q) + L := by
  have hn' : 0 < n := by omega
  letI : IsProbabilityMeasure (uniformCell Q) := uniform_prob hn' Q
  have hr := child_cost hn' hac hkl (R := Q) ⟨le_rfl, Subset.rfl⟩
    (measurable_residual P Q) (fun _ hz => hz.1)
  have hc (i : {R // FirstHeavy P Q R}) :=
    child_cost hn' hac hkl i.property.1.1 (measurable_cell i.val) Subset.rfl
  refine lift_budget hn (fun i : {R // FirstHeavy P Q R} => i.val.1 - Q.1)
    (fun i => P (cellSet i.val))
    (fun i => InformationTheory.klDiv (ProbabilityTheory.cond P (cellSet i.val)) (uniformCell i.val))
    (P (residual P Q)) (InformationTheory.klDiv (ProbabilityTheory.cond P (residual P Q))
      (uniformCell Q)) _ (measure_ne_top _ _) (fun h => (hr.1 h).2) hkl
    (fun i => measure_ne_top _ _) (fun i h => ((hc i).1 h).2) ?_ (fun i => i.property.1.2.2) ?_ ?_
  · intro i
    have h := i.property.1.2.1
    omega
  · have h := heavy_integrals hn' hac (fun _ => (1 : ℝ)) (integrable_const _)
    rw [show (∫ _z, (1 : ℝ) ∂P) = 1 by simp] at h
    simpa only [setIntegral_one_eq_measureReal, measureReal_def] using h
  · have h := heavy_integrals hn' hac (llr P (uniformCell Q))
      (InformationTheory.klDiv_ne_top_iff.mp hkl).2
    rw [← InformationTheory.toReal_klDiv_of_measure_eq hac (by simp), hr.2,
      Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
    exact h.congr_fun fun i => (hc i).2.symm

-- A partition argument with lower integrals also works for unbounded continuation
-- costs. A zero mass needs no continuation hypothesis.
private theorem weighted_integral [IsFiniteMeasure P] (E : Set (Coordinate n))
    (f : Coordinate n → ℝ≥0∞) :
    (∫⁻ z in E, f z ∂P) = P E * ∫⁻ z, f z ∂ProbabilityTheory.cond P E := by
  by_cases h : P E = 0
  · rw [setLIntegral_measure_zero E f h, h, zero_mul]
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h (measure_ne_top P E), one_mul]

private theorem partition_integral (hn : 0 < n) [IsFiniteMeasure P]
    (hac : P ≪ uniformCell Q) (f : Coordinate n → ℝ≥0∞) :
    (∫⁻ z, f z ∂P) =
      P (residual P Q) * (∫⁻ z, f z ∂ProbabilityTheory.cond P (residual P Q)) +
      ∑' i : {R // FirstHeavy P Q R}, P (cellSet i.val) *
        (∫⁻ z, f z ∂ProbabilityTheory.cond P (cellSet i.val)) := by
  let U := fun i : {R // FirstHeavy P Q R} => cellSet i.val
  have hm (i) : MeasurableSet (U i) := measurable_cell _
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (Subtype.ext
      (first_unique hn i.property j.property hi hj))
  have hs : (⋃ i, U i) ⊆ cellSet Q :=
    iUnion_subset (fun i => i.property.1.1.2)
  have ha : ∀ᵐ z ∂P, z ∈ cellSet Q :=
    (ae_cond_mem (μ := volume) (measurable_cell Q)).filter_mono hac.ae_le
  calc
    _ = ∫⁻ z in cellSet Q, f z ∂P := by rw [Measure.restrict_eq_self_of_ae_mem ha]
    _ = (∫⁻ z in residual P Q, f z ∂P) + ∫⁻ z in ⋃ i, U i, f z ∂P := by
      have he := lintegral_inter_add_sdiff (μ := P) f (cellSet Q) (MeasurableSet.iUnion hm)
      rw [inter_eq_self_of_subset_right hs, add_comm] at he
      exact he.symm
    _ = _ := by
      rw [lintegral_iUnion hm hd, weighted_integral]
      exact congrArg (fun t => P (residual P Q) *
        (∫⁻ z, f z ∂ProbabilityTheory.cond P (residual P Q)) + t)
        (tsum_congr fun i => weighted_integral (P := P) (U i) f)

private theorem compare_children (hn : 0 < n) [IsFiniteMeasure P]
    (hac : P ≪ uniformCell Q) (f g : Coordinate n → ℝ≥0∞)
    (a : ℝ≥0∞) (c : {R // FirstHeavy P Q R} → ℝ≥0∞)
    (hr : P (residual P Q) ≠ 0 →
      (∫⁻ z, f z ∂ProbabilityTheory.cond P (residual P Q)) ≤
      (∫⁻ z, g z ∂ProbabilityTheory.cond P (residual P Q)) + a)
    (hc : ∀ i : {R // FirstHeavy P Q R}, P (cellSet i.val) ≠ 0 →
      (∫⁻ z, f z ∂ProbabilityTheory.cond P (cellSet i.val)) ≤
      (∫⁻ z, g z ∂ProbabilityTheory.cond P (cellSet i.val)) + c i) :
    (∫⁻ z, f z ∂P) ≤ (∫⁻ z, g z ∂P) +
      (P (residual P Q) * a + ∑' i : {R // FirstHeavy P Q R}, P (cellSet i.val) * c i) := by
  have h (E : Set (Coordinate n)) (d : ℝ≥0∞)
      (he : P E ≠ 0 → (∫⁻ z, f z ∂ProbabilityTheory.cond P E) ≤
        (∫⁻ z, g z ∂ProbabilityTheory.cond P E) + d) :
      P E * (∫⁻ z, f z ∂ProbabilityTheory.cond P E) ≤
        P E * (∫⁻ z, g z ∂ProbabilityTheory.cond P E) + P E * d := by
    by_cases h0 : P E = 0
    · simp [h0]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (he h0) bot_le
  rw [partition_integral hn hac f, partition_integral hn hac g, add_add_add_comm,
    ← ENNReal.tsum_add]
  exact add_le_add (h _ _ hr) (ENNReal.tsum_le_tsum fun i => h _ _ (hc i))

private structure Reached (P : Measure (Coordinate n)) (Q : Cell n)
    (j : ℕ) (w : Log n) (μ : Measure (Coordinate n)) : Prop where
  law : μ = ProbabilityTheory.cond P (state P Q w).event
  prob : IsProbabilityMeasure μ
  path : ∀ᵐ z ∂μ, run P Q j z = w
  level : Q.1 ≤ (state P Q w).cell.1
  ac : μ ≪ uniformCell (state P Q w).cell
  finite : InformationTheory.klDiv μ (uniformCell (state P Q w).cell) ≠ ∞

variable {μ : Measure (Coordinate n)} {j k : ℕ} {w : Log n}

private theorem descend (hn : 0 < n) [IsProbabilityMeasure P]
    (hw : Reached P Q j w μ) (hl : (state P Q w).stopped ≠ true)
    (a : Letter n) (E : Set (Coordinate n)) (R : Cell n)
    (he : branch μ (state P Q w).cell a = E)
    (hr : a.getD (state P Q w).cell = R)
    (hd : Descendant (state P Q w).cell R) (hs : E ⊆ cellSet R)
    (hp : μ E ≠ 0) :
    Reached P Q (j+1) (w ++ [a]) (ProbabilityTheory.cond μ E) := by
  letI : IsProbabilityMeasure μ := hw.prob
  have hm : MeasurableSet E := he ▸ measurable_branch μ (state P Q w).cell a
  have hg := state_good (P := P) hn Q w
  have hu : (state P Q (w ++ [a])).event = (state P Q w).event ∩ E := by
    rw [state_snoc, update, if_neg hl]
    change (state P Q w).event ∩ branch (ProbabilityTheory.cond P (state P Q w).event)
      (state P Q w).cell a = _
    rw [← hw.law, he]
  have hv : (state P Q (w ++ [a])).cell = R := by
    rw [state_snoc, update, if_neg hl] <;> exact hr
  obtain ⟨ha, hf⟩ := (child_cost hn hw.ac hw.finite hd hm hs).1 hp
  refine ⟨?_, cond_isProbabilityMeasure hp, ?_, hv.symm ▸ hw.level.trans hd.1, ?_, ?_⟩
  · rw [hu, hw.law, cond_cond_eq_cond_inter hg.meas hm P]
  · have hac : ProbabilityTheory.cond μ E ≪ μ := cond_absolutelyContinuous
    filter_upwards [hw.path.filter_mono hac.ae_le, ae_cond_mem (μ := μ) hm] with z hz hzE
    have hlet : attemptLetter μ (state P Q w).cell z = a := by
      apply (letter_branch hn (hd.2 (hs hzE)) a).mpr
      rw [he]
      exact hzE
    rw [run_live (P := P) (Q := Q) (z := z) j (by rw [hz]; exact hl), hz, ← hw.law, hlet]
  · rw [hv]
    exact ha
  · rw [hv]
    exact hf

private noncomputable def rate (n : ℕ) := ENNReal.ofReal (Real.log 2 / 4 * n)
private noncomputable def bonus := ENNReal.ofReal (Real.log 2)

private def Within (P : Measure (Coordinate n)) (Q : Cell n)
    (w : Log n) (μ : Measure (Coordinate n)) (k : ℕ) : Prop :=
  (∫⁻ z, charge P Q (run P Q k z) ∂μ) ≤ rate n * heightAt P Q w +
    (InformationTheory.klDiv μ (uniformCell (state P Q w).cell) +
      if (state P Q w).stopped then 0 else bonus) ∧
  (∫⁻ z, ((run P Q k z).length : ℝ≥0∞) ∂μ) + 2 * heightAt P Q w ≤
    2 * (∫⁻ z, heightAt P Q (run P Q k z) ∂μ) + w.length +
      if (state P Q w).stopped then 0 else 2

-- A stopped witness identifies the terminal fiber even before termination
-- has been proved almost everywhere.
private theorem fixed_bound (hn : 0 < n) [IsProbabilityMeasure P] (hac : P ≪ uniformCell Q)
    (hw : Reached P Q j w μ) (hk : ∀ᵐ z ∂μ, run P Q k z = w) :
    Within P Q w μ k := by
  letI : IsProbabilityMeasure μ := hw.prob
  have hc (f : Log n → ℝ≥0∞) : (∫⁻ z, f (run P Q k z) ∂μ) = f w := by
    have he : (fun z => f (run P Q k z)) =ᵐ[μ] (fun _ => f w) := by
      filter_upwards [hk] with z hz
      exact congrArg f hz
    rw [lintegral_congr_ae he, lintegral_const, measure_univ, mul_one]
  unfold Within
  rw [hc (charge P Q), hc (fun v => (v.length : ℝ≥0∞)), hc (heightAt P Q)]
  constructor
  · unfold charge
    rw [add_comm]
    refine add_le_add (le_refl _) ?_
    by_cases ht : (state P Q w).stopped = true
    · have hp : μ ≪ P := hw.law.symm ▸
        (cond_absolutelyContinuous (μ := P) (s := (state P Q w).event))
      have hroot : ∀ᵐ x ∂P, x ∈ cellSet Q :=
        (ae_cond_mem (μ := volume) (measurable_cell Q)).filter_mono hac.ae_le
      obtain ⟨x,hx,hxw⟩ := ((hroot.filter_mono hp.ae_le).and hk).exists
      have hstop : (state P Q (run P Q k x)).stopped = true := by rw [hxw]; exact ht
      have hx' : terminalLog P Q x = w := (stopped_is_terminal hstop).symm.trans hxw
      have he : {y | terminalLog P Q y = w} =ᵐ[P] (state P Q w).event := by
        rw [← hx']
        filter_upwards [hroot] with y hy
        exact propext (event_terminal hn hx hy ⟨k, hstop⟩)
      have hlaw : terminalLaw P Q w = μ := by
        rw [hw.law]
        unfold terminalLaw ProbabilityTheory.cond
        rw [measure_congr he, Measure.restrict_congr_set he]
      rw [if_pos ht, if_pos ht, hlaw, add_zero] <;> exact le_rfl
    · rw [if_neg ht]
      exact bot_le
  · rw [add_comm (w.length : ℝ≥0∞)]
    exact le_add_of_nonneg_right bot_le

-- The past depth charge is the same on all branches. The future charge
-- on each heavy cell includes its new depth increment.
private theorem join_cost (hn : 3 ≤ n) [IsProbabilityMeasure P]
    (hac : P ≪ uniformCell Q) (hkl : InformationTheory.klDiv P (uniformCell Q) ≠ ∞)
    (f : Coordinate n → ℝ≥0∞) (x : ℝ≥0∞)
    (hr : P (residual P Q) ≠ 0 →
      (∫⁻ z, f z ∂ProbabilityTheory.cond P (residual P Q)) ≤ x +
        (InformationTheory.klDiv (ProbabilityTheory.cond P (residual P Q)) (uniformCell Q) +
          if 1 / 2 ≤ (P (residual P Q)).toReal then 0 else bonus))
    (hc : ∀ i : {R // FirstHeavy P Q R}, P (cellSet i.val) ≠ 0 →
      (∫⁻ z, f z ∂ProbabilityTheory.cond P (cellSet i.val)) ≤ x +
        (InformationTheory.klDiv (ProbabilityTheory.cond P (cellSet i.val)) (uniformCell i.val) +
          bonus + rate n * ↑(i.val.1 - Q.1))) :
    (∫⁻ z, f z ∂P) ≤ x + (InformationTheory.klDiv P (uniformCell Q) + bonus) := by
  have h := compare_children (by omega : 0 < n) hac f (fun _ => x)
    (InformationTheory.klDiv (ProbabilityTheory.cond P (residual P Q)) (uniformCell Q) +
      if 1 / 2 ≤ (P (residual P Q)).toReal then 0 else bonus)
    (fun i => InformationTheory.klDiv (ProbabilityTheory.cond P (cellSet i.val))
      (uniformCell i.val) + bonus + rate n * ↑(i.val.1 - Q.1))
    (by
      intro hp
      letI := cond_isProbabilityMeasure hp
      rw [lintegral_const, measure_univ, mul_one]
      exact hr hp)
    (by
      intro i hp
      letI := cond_isProbabilityMeasure hp
      rw [lintegral_const, measure_univ, mul_one]
      exact hc i hp)
  rw [lintegral_const, measure_univ, mul_one] at h
  exact h.trans (add_le_add le_rfl (split_budget hn hac hkl))

private theorem retry_bound (p : ℝ≥0∞) (hp : p ≠ ∞) :
    p * (if 1 / 2 ≤ p.toReal then 0 else 2) ≤ 1 := by
  split
  · simp
  next h =>
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hp (show (2 : ℝ≥0∞) ≠ ∞ by simp))
      (show (1 : ℝ≥0∞) ≠ ∞ by simp)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    linarith only [lt_of_not_ge h]

private theorem join_length (hn : 0 < n) [IsProbabilityMeasure P]
    (hac : P ≪ uniformCell Q) (f g : Coordinate n → ℝ≥0∞) (x y : ℝ≥0∞)
    (hr : P (residual P Q) ≠ 0 →
      (∫⁻ z, f z ∂ProbabilityTheory.cond P (residual P Q)) + x ≤
        2 * (∫⁻ z, g z ∂ProbabilityTheory.cond P (residual P Q)) + (y + 1) +
          if 1 / 2 ≤ (P (residual P Q)).toReal then 0 else 2)
    (hc : ∀ i : {R // FirstHeavy P Q R}, P (cellSet i.val) ≠ 0 →
      (∫⁻ z, f z ∂ProbabilityTheory.cond P (cellSet i.val)) + x ≤
        2 * (∫⁻ z, g z ∂ProbabilityTheory.cond P (cellSet i.val)) + (y + 1)) :
    (∫⁻ z, f z ∂P) + x ≤ 2 * (∫⁻ z, g z ∂P) + y + 2 := by
  have h₁ (ν : Measure (Coordinate n)) [IsProbabilityMeasure ν] :
      (∫⁻ z, f z + x ∂ν) = (∫⁻ z, f z ∂ν) + x := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h₂ (ν : Measure (Coordinate n)) [IsProbabilityMeasure ν] :
      (∫⁻ z, 2 * g z + (y + 1) ∂ν) = 2 * (∫⁻ z, g z ∂ν) + (y + 1) := by
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' 2 g (by simp),
      lintegral_const, measure_univ, mul_one]
  have h := compare_children hn hac (fun z => f z + x) (fun z => 2 * g z + (y + 1))
    (if 1 / 2 ≤ (P (residual P Q)).toReal then 0 else 2) (fun _ => 0)
    (by
      intro hp
      letI := cond_isProbabilityMeasure hp
      rw [h₁, h₂]
      exact hr hp)
    (by
      intro i hp
      letI := cond_isProbabilityMeasure hp
      rw [h₁, h₂, add_zero]
      exact hc i hp)
  rw [h₁, h₂] at h
  simp only [mul_zero, tsum_zero, add_zero] at h
  have h' := h.trans (add_le_add le_rfl (retry_bound _ (measure_ne_top P _)))
  rw [← add_assoc, add_assoc _ (1 : ℝ≥0∞), one_add_one_eq_two] at h'
  exact h'

private theorem pay_level {u v x d : ℝ≥0∞} (hd : 1 ≤ d)
    (h : u + 2 * (x + d) ≤ v + 2) : u + 2 * x ≤ v := by
  apply ENNReal.le_of_add_le_add_right (show (2 : ℝ≥0∞) ≠ ∞ by simp)
  rw [add_assoc]
  refine le_trans (add_le_add le_rfl ?_) h
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_right bot_le hd)

-- Induct backwards from the given horizon. On a live edge the law of
-- the continuation is the restriction associated with the new letter.
private theorem live_bound (hn : 3 ≤ n) [IsProbabilityMeasure P]
    (hw : Reached P Q j w μ) (hl : (state P Q w).stopped ≠ true)
    (ih : ∀ (v : Log n) (ν : Measure (Coordinate n)), Reached P Q (j+1) v ν → Within P Q v ν k) :
    Within P Q w μ k := by
  classical
  letI : IsProbabilityMeasure μ := hw.prob
  have hn' : 0 < n := by omega
  let S := (state P Q w).cell
  let E := residual μ S
  have hr (hp : μ E ≠ 0) := ih _ _ (descend hn' hw hl none E S rfl rfl
    ⟨le_rfl, Subset.rfl⟩ (fun _ hx => hx.1) hp)
  have hc (i : {R // FirstHeavy μ S R}) (hp : μ (cellSet i.val) ≠ 0) :=
    ih _ _ (descend hn' hw hl (some i.val) (cellSet i.val) i.val
      (by
        change branch μ S (some i.val) = cellSet i.val
        simp only [branch, if_pos i.property]) rfl i.property.1.1 Subset.rfl hp)
  have hrc : (state P Q (w ++ [none])).cell = S := by
    rw [state_snoc, update, if_neg hl] <;> rfl
  have hrs : (state P Q (w ++ [none])).stopped = true ↔ 1 / 2 ≤ (μ E).toReal := by
    rw [state_snoc, update, if_neg hl]
    change decide (1 / 2 ≤ (ProbabilityTheory.cond P (state P Q w).event
      (residual (ProbabilityTheory.cond P (state P Q w).event) S)).toReal) = true ↔ _
    rw [← hw.law, decide_eq_true_eq] <;> rfl
  have hrh : heightAt P Q (w ++ [none]) = heightAt P Q w := by
    unfold heightAt
    rw [hrc] <;> rfl
  have hcc (R : Cell n) : (state P Q (w ++ [some R])).cell = R := by
    rw [state_snoc, update, if_neg hl] <;> rfl
  have hcs (R : Cell n) : (state P Q (w ++ [some R])).stopped ≠ true := by
    rw [state_snoc, update, if_neg hl]
    exact Bool.false_ne_true
  have hch (i : {R // FirstHeavy μ S R}) :
      heightAt P Q (w ++ [some i.val]) = heightAt P Q w + ↑(i.val.1 - S.1) := by
    have h₁ : Q.1 ≤ S.1 := hw.level
    have h₂ : S.1 ≤ i.val.1 := i.property.1.1.1
    unfold heightAt
    rw [hcc, ← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ≥0∞)
      (show i.val.1 - Q.1 = S.1 - Q.1 + (i.val.1 - S.1) by omega)
  unfold Within
  simp only [if_neg hl]
  constructor
  · apply join_cost hn hw.ac hw.finite (fun z => charge P Q (run P Q k z)) (rate n * heightAt P Q w)
    · intro hp
      have h := (hr hp).1
      simp only [hrh, hrc, hrs] at h
      exact h
    · intro i hp
      have h := (hc i hp).1
      rw [hch i, hcc, if_neg (hcs _), mul_add] at h
      exact h.trans_eq (by ac_rfl)
  · apply join_length hn' hw.ac (fun z => ((run P Q k z).length : ℝ≥0∞))
      (fun z => heightAt P Q (run P Q k z)) (2 * heightAt P Q w) (w.length : ℝ≥0∞)
    · intro hp
      have h := (hr hp).2
      simp only [hrh, hrs, List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.cast_add, Nat.cast_one] at h
      exact h
    · intro i hp
      have h := (hc i hp).2
      rw [hch i, if_neg (hcs _)] at h
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.cast_add, Nat.cast_one] at h
      refine pay_level ?_ h
      have hi : S.1 < i.val.1 := i.property.1.2.1
      exact_mod_cast (show 1 ≤ i.val.1 - S.1 by omega)

private theorem remaining_bound (hn : 3 ≤ n) [IsProbabilityMeasure P] (hac : P ≪ uniformCell Q)
    (m : ℕ) : ∀ (j : ℕ) (w : Log n) (μ : Measure (Coordinate n)),
      Reached P Q j w μ → Within P Q w μ (j+m) := by
  have hn' : 0 < n := by omega
  induction m with
  | zero =>
    intro j w μ hw
    exact fixed_bound hn' hac hw hw.path
  | succ m ih =>
    intro j w μ hw
    by_cases ht : (state P Q w).stopped = true
    · apply fixed_bound hn' hac hw
      filter_upwards [hw.path] with z hz
      have hs : (state P Q (run P Q j z)).stopped = true := by rw [hz]; exact ht
      exact (run_stable hs (Nat.le_add_right j (m+1))).trans hz
    apply live_bound hn hw ht
    intro v ν hv
    rw [show j + m.succ = j + 1 + m by omega]
    exact ih (j+1) v ν hv

theorem fuel_bounds (hn : 3 ≤ n) [IsProbabilityMeasure P] (hac : P ≪ uniformCell Q)
    (hd : InformationTheory.klDiv P (uniformCell Q) ≠ ∞) : FuelBounds P Q := by
  have ha : ∀ᵐ z ∂P, z ∈ cellSet Q :=
    (ae_cond_mem (μ := volume) (measurable_cell Q)).filter_mono hac.ae_le
  have he : cellSet Q =ᵐ[P] univ := Filter.eventuallyEqSet_univ.mpr ha
  have hw : Reached P Q 0 [] P := by
    refine ⟨?_, inferInstance, Filter.Eventually.of_forall (fun _ => by rw [run]), le_rfl, hac, hd⟩
    change P = ProbabilityTheory.cond P (cellSet Q)
    unfold ProbabilityTheory.cond
    rw [measure_congr he, Measure.restrict_congr_set he, Measure.restrict_univ,
      measure_univ, inv_one, one_smul]
  intro k
  have h := remaining_bound hn hac k 0 [] P hw
  rw [Nat.zero_add] at h
  have h0 : heightAt P Q [] = 0 := by
    change ((Q.1 - Q.1 : ℕ) : ℝ≥0∞) = 0
    rw [Nat.sub_self, Nat.cast_zero]
  have hs : (state P Q []).stopped ≠ true := Bool.false_ne_true
  obtain ⟨hc, hl⟩ := h
  simp only [h0, mul_zero, zero_add, add_zero, if_neg hs, List.length_nil, Nat.cast_zero] at hc hl
  constructor
  · exact hc.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal Drift.additive_constant))
  · rw [mul_add, mul_one, add_comm]
    exact hl

end Tree

theorem finite_expected_regularization : FiniteEntropyStatement := by
  apply Tree.sufficient_fuel_bounds
  intro n hn Q P hp hac hd
  letI := hp
  exact Tree.fuel_bounds hn hac hd

end FiniteEntropy

end RepeatedLocalization

end OAI
