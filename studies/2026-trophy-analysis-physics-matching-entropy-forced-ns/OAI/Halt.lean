import OAI.Transport

/-! Bounded simulation and a rational name for the halting signal.
The simulation leaves a terminal configuration fixed. Index zero tests
the initial configuration before any successful transition. -/

namespace OAI.BalancedTransport

variable (M : FiniteMachine) (w : Input M)

def simulate : ℕ → TapeConfiguration M
  | 0 => initialConfiguration M w
  | n + 1 =>
    let c := simulate n
    (machineStep M c).getD c

def stopped (n : ℕ) : Bool := (machineStep M (simulate M w n)).isNone

def stopTimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun j => stopped M w j)

def signalApprox (n : ℕ) : ℚ :=
  if h : (stopTimes M w n).Nonempty then
    (2 : ℚ)⁻¹ ^ ((stopTimes M w n).min' h + 1)
  else 0

theorem mem_stopTimes (j n : ℕ) :
    j ∈ stopTimes M w n ↔ j ≤ n ∧ stopped M w j = true := by
  simp [stopTimes]

theorem simulate_reachable (n : ℕ) :
    Relation.ReflTransGen (fun c d => machineStep M c = some d)
      (initialConfiguration M w) (simulate M w n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    simp only [simulate]
    cases hs : machineStep M (simulate M w n) with
    | none => exact ih
    | some d => exact ih.tail hs

theorem reachable_simulate (c : TapeConfiguration M)
    (h : Relation.ReflTransGen (fun a b => machineStep M a = some b)
      (initialConfiguration M w) c) :
    ∃ n, simulate M w n = c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [simulate, hn, hs]⟩

theorem halted_iff : (∃ n, stopped M w n = true) ↔ Halts M w := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, simulate_reachable M w n, by simpa [stopped] using hn⟩
  · rintro ⟨c, hc, hnone⟩
    obtain ⟨n, hn⟩ := reachable_simulate M w c hc
    exact ⟨n, by simp [stopped, hn, hnone]⟩

theorem bounded_halt_iff : (∃ n, (stopTimes M w n).Nonempty) ↔ Halts M w := by
  rw [← halted_iff]
  constructor
  · rintro ⟨n, j, hj⟩
    exact ⟨j, ((mem_stopTimes M w j n).mp hj).2⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, j, (mem_stopTimes M w j j).mpr ⟨le_rfl, hj⟩⟩

noncomputable def firstStop (h : Halts M w) : ℕ :=
  Nat.find ((halted_iff M w).mpr h)

theorem firstStop_spec (h : Halts M w) : stopped M w (firstStop M w h) = true :=
  Nat.find_spec ((halted_iff M w).mpr h)

theorem firstStop_le (h : Halts M w) (j : ℕ) (hj : stopped M w j = true) :
    firstStop M w h ≤ j :=
  Nat.find_min' ((halted_iff M w).mpr h) hj

noncomputable def signal : ℝ := by
  classical
  exact if h : Halts M w then error (firstStop M w h + 1) else 0

theorem signal_of_halts (h : Halts M w) :
    signal M w = error (firstStop M w h + 1) := by
  simp [signal, h]

theorem signal_of_not_halts (h : ¬ Halts M w) : signal M w = 0 := by
  simp [signal, h]

theorem signal_nonneg : 0 ≤ signal M w := by
  by_cases h : Halts M w
  · rw [signal_of_halts M w h, error]
    positivity
  · exact (signal_of_not_halts M w h).ge

theorem error_antitone : Antitone error := by
  intro n m h
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) h

theorem signal_le_half : signal M w ≤ 1 / 2 := by
  by_cases h : Halts M w
  · rw [signal_of_halts M w h]
    exact (error_antitone (Nat.succ_le_succ (Nat.zero_le _))).trans (by norm_num [error])
  · rw [signal_of_not_halts M w h]
    norm_num

theorem signal_pos_iff : 0 < signal M w ↔ Halts M w := by
  constructor
  · intro hp
    by_contra h
    exact hp.ne (signal_of_not_halts M w h).symm
  · intro h
    rw [signal_of_halts M w h, error]
    positivity

theorem signalApprox_of_halts (h : Halts M w) (n : ℕ) :
    signalApprox M w n =
      if firstStop M w h ≤ n then (2 : ℚ)⁻¹ ^ (firstStop M w h + 1) else 0 := by
  unfold signalApprox
  split
  next hs =>
    have hj := ((mem_stopTimes M w _ n).mp (Finset.min'_mem _ hs))
    have hlo := firstStop_le M w h _ hj.2
    have hle := hlo.trans hj.1
    have hhi := Finset.min'_le _ _ ((mem_stopTimes M w _ n).mpr
      ⟨hle, firstStop_spec M w h⟩)
    rw [ite_eq_left hle, le_antisymm hhi hlo]
  next hs =>
    rw [ite_eq_right]
    exact fun hle => hs ⟨_, (mem_stopTimes M w _ n).mpr ⟨hle, firstStop_spec M w h⟩⟩

theorem signalApprox_of_not_halts (h : ¬ Halts M w) (n : ℕ) :
    signalApprox M w n = 0 := by
  exact dite_eq_right fun hs => h ((bounded_halt_iff M w).mp ⟨n, hs⟩)

theorem signalApprox_realName : RealName (signalApprox M w) (signal M w) := by
  intro n
  have hpos : 0 ≤ error n := by unfold error; positivity
  by_cases h : Halts M w
  · rw [signalApprox_of_halts M w h n, signal_of_halts M w h]
    split
    next =>
      push_cast
      simp [error]
    next hlate =>
      rw [Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by unfold error; positivity)]
      exact error_antitone (by omega)
  · rw [signalApprox_of_not_halts M w h, signal_of_not_halts M w h]
    simpa using hpos

/-- With the machine and input fixed, the bounded name is primitive recursive
in the precision. This pointwise argument uses the two possible signal forms. -/
theorem signalApprox_primrec : Primrec (signalApprox M w) := by
  by_cases h : Halts M w
  · have hp : PrimrecPred (fun n : ℕ => firstStop M w h ≤ n) :=
      Primrec.nat_le.comp (Primrec.const _) Primrec.id
    exact (Primrec.ite hp (Primrec.const ((2 : ℚ)⁻¹ ^ (firstStop M w h + 1)))
      (Primrec.const 0)).of_eq (fun n => (signalApprox_of_halts M w h n).symm)
  · exact (Primrec.const (0 : ℚ)).of_eq (fun n => (signalApprox_of_not_halts M w h n).symm)

theorem signal_computableReal : ComputableReal (signal M w) :=
  ⟨signalApprox M w, (signalApprox_primrec M w).to_comp, signalApprox_realName M w⟩

end OAI.BalancedTransport
