import AbelianWalsh.Data1
import AbelianWalsh.Data2
import AbelianWalsh.Data3
import AbelianWalsh.Data4
import AbelianWalsh.Data5

/-
Every subset of `F_2^k` with `k <= 5` is in the five-rule family or has an excluded minor.
-/

namespace AbelianWalsh

/-! ## Masks of the excluded sets -/

theorem mask_exchange2 : Bad 3 (setOf 3 86) := by
  rw [show setOf 3 86 = exchange 2 from funext fun x => eq_of_beq ((allV_iff _).1
    (by decide +kernel : allV 3 (fun x => setOf 3 86 x == exchange 2 x) = true) x)]
  exact ⟨3, _, .refl, .exchange 2 (Nat.le_refl 2)⟩

theorem mask_exchange3 : Bad 4 (setOf 4 21846) := by
  rw [show setOf 4 21846 = exchange 3 from funext fun x => eq_of_beq ((allV_iff _).1
    (by decide +kernel : allV 4 (fun x => setOf 4 21846 x == exchange 3 x) = true) x)]
  exact ⟨4, _, .refl, .exchange 3 (by decide)⟩

theorem mask_six : Bad 4 (setOf 4 854) := by
  rw [show setOf 4 854 = six from funext fun x => eq_of_beq ((allV_iff _).1
    (by decide +kernel : allV 4 (fun x => setOf 4 854 x == six x) = true) x)]
  exact ⟨4, _, .refl, .six⟩

theorem mask_eight : Bad 4 (setOf 4 863) := by
  rw [show setOf 4 863 = eight from funext fun x => eq_of_beq ((allV_iff _).1
    (by decide +kernel : allV 4 (fun x => setOf 4 863 x == eight x) = true) x)]
  exact ⟨4, _, .refl, .eight⟩

theorem mask_exchange4 : Bad 5 (setOf 5 1431655766) := by
  rw [show setOf 5 1431655766 = exchange 4 from funext fun x => eq_of_beq ((allV_iff _).1
    (by decide +kernel : allV 5 (fun x => setOf 5 1431655766 x == exchange 4 x) = true) x)]
  exact ⟨5, _, .refl, .exchange 4 (by decide)⟩

theorem mask_fifteen : Bad 5 (setOf 5 489335) := by
  rw [show setOf 5 489335 = fifteen from funext fun x => eq_of_beq ((allV_iff _).1
    (by decide +kernel : allV 5 (fun x => setOf 5 489335 x == fifteen x) = true) x)]
  exact ⟨5, _, .refl, .fifteen⟩

theorem all_nil {p : Nat → Prop} : ∀ r, r ∈ ([] : List Nat) → p r := fun _ h => absurd h List.not_mem_nil

theorem all_cons {p : Nat → Prop} {a : Nat} {l : List Nat} (ha : p a) (hl : ∀ r, r ∈ l → p r) :
    ∀ r, r ∈ a :: l → p r := by
  intro r hr
  rcases List.mem_cons.1 hr with h | h
  · rw [h]; exact ha
  · exact hl r h

/-- The first level holds the empty set alone. -/
theorem good0 : ∀ r, r ∈ [0] → U 0 (setOf 0 r) :=
  all_cons (by rw [setOf_zero]; exact U.empty) all_nil

theorem good1 : ∀ r, r ∈ Data1.good → U 1 (setOf 1 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InU.ok 0 Data1.table [0] m c) Data1.good Data1.goodCert = true) r hr
  InU.sound Data1.table_ok good0 h

theorem good2 : ∀ r, r ∈ Data2.good → U 2 (setOf 2 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InU.ok 1 Data2.table Data1.good m c) Data2.good Data2.goodCert = true) r hr
  InU.sound Data2.table_ok good1 h

theorem good3 : ∀ r, r ∈ Data3.good → U 3 (setOf 3 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InU.ok 2 Data3.table Data2.good m c) Data3.good Data3.goodCert = true) r hr
  InU.sound Data3.table_ok good2 h

theorem good4 : ∀ r, r ∈ Data4.good → U 4 (setOf 4 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InU.ok 3 Data4.table Data3.good m c) Data4.good Data4.goodCert = true) r hr
  InU.sound Data4.table_ok good3 h

theorem good5 : ∀ r, r ∈ Data5.good → U 5 (setOf 5 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InU.ok 4 Data5.table Data4.good m c) Data5.good Data5.goodCert = true) r hr
  InU.sound Data5.table_ok good4 h

theorem bad3 : ∀ r, r ∈ Data3.bad → Bad 3 (setOf 3 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InBad.ok 2 Data3.table Data2.table [] [86] m c) Data3.bad Data3.badCert = true) r hr
  InBad.sound (by decide) Data3.table_ok Data2.table_ok all_nil (all_cons mask_exchange2 all_nil) h

theorem bad4 : ∀ r, r ∈ Data4.bad → Bad 4 (setOf 4 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InBad.ok 3 Data4.table Data3.table Data3.bad [21846, 854, 863] m c)
      Data4.bad Data4.badCert = true) r hr
  InBad.sound (by decide) Data4.table_ok Data3.table_ok bad3
    (all_cons mask_exchange3 (all_cons mask_six (all_cons mask_eight all_nil))) h

theorem bad5 : ∀ r, r ∈ Data5.bad → Bad 5 (setOf 5 r) := fun r hr =>
  let ⟨_, h⟩ := allOk_iff _ _ (by decide +kernel :
    allOk (fun m c => InBad.ok 4 Data5.table Data4.table Data4.bad [1431655766, 489335] m c)
      Data5.bad Data5.badCert = true) r hr
  InBad.sound (by decide) Data5.table_ok Data4.table_ok bad4
    (all_cons mask_exchange4 (all_cons mask_fifteen all_nil)) h

theorem fine0 (S : Subset 0) : Fine 0 S := by
  refine Or.inl ?_
  cases h : S ()
  · rw [show S = fun _ => false from funext fun _ => h]; exact U.empty
  · rw [show S = comp (fun _ => false) from funext fun _ => h]; exact U.empty.compl

theorem fine1 (S : Subset 1) : Fine 1 S :=
  fine_of_data (by decide) Data1.table_ok (either_fine good1 all_nil) (by decide +kernel) (by decide +kernel)
    Data1.levels_ok Data1.reps_ok (by decide +kernel) S

theorem fine2 (S : Subset 2) : Fine 2 S :=
  fine_of_data (by decide) Data2.table_ok (either_fine good2 all_nil) (by decide +kernel) (by decide +kernel)
    Data2.levels_ok Data2.reps_ok (by decide +kernel) S

theorem fine3 (S : Subset 3) : Fine 3 S :=
  fine_of_data (by decide) Data3.table_ok (either_fine good3 bad3) (by decide +kernel) (by decide +kernel)
    Data3.levels_ok Data3.reps_ok (by decide +kernel) S

theorem fine4 (S : Subset 4) : Fine 4 S :=
  fine_of_data (by decide) Data4.table_ok (either_fine good4 bad4) (by decide +kernel) (by decide +kernel)
    Data4.levels_ok Data4.reps_ok (by decide +kernel) S

theorem fine5 (S : Subset 5) : Fine 5 S :=
  fine_of_data (by decide) Data5.table_ok (either_fine good5 bad5) (by decide +kernel) (by decide +kernel)
    Data5.levels_ok Data5.reps_ok (by decide +kernel) S

end AbelianWalsh
