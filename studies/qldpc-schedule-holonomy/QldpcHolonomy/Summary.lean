import QldpcHolonomy.Witness
import QldpcHolonomy.Unstructured
import QldpcHolonomy.TwinCover

/-!
# The main statements in one place
-/

namespace QldpcHolonomy

open FinGrp

/-- A collision-free commuting schedule of depth `D`. -/
def Tanner.Schedulable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] (T : Tanner E C Q)
    (D : Nat) : Prop := ∃ τ : E → Nat, T.Proper τ ∧ Depth τ D ∧ T.Commutes τ

/-- The lift of `T` by `v` has a collision-free commuting schedule of depth `D` that is pulled back from
the base. -/
def LiftSchedulable {E C Q G : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] [FinGrp G] [DecidableEq G]
    (T : Tanner E C Q) (v : E → G) (D : Nat) : Prop :=
  ∃ τ : E → Nat, T.Proper τ ∧ Depth τ D ∧ (T.lift v).Commutes (pull G τ)

theorem LiftSchedulable.schedulable {E C Q G : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]
    [FinGrp G] [DecidableEq G] {T : Tanner E C Q} {v : E → G} {D : Nat} (h : LiftSchedulable T v D) :
    (T.lift v).Schedulable D := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  exact ⟨pull G τ, (proper_lift_iff T v τ).mpr h1, fun p => h2 p.1, h3⟩

theorem Depth.mono {E : Type} {τ : E → Nat} {D D' : Nat} (h : Depth τ D) (hD : D ≤ D') : Depth τ D' :=
  fun e => Nat.lt_of_lt_of_le (h e) hD

theorem twin_two_mul_le {w : Nat} {G : Type} [FinGrp G] [DecidableEq G] {a b : Fin w → G}
    {σ : (Bool × Bool × Fin w) × G → Nat} {D : Nat} (hp : ((twin w).lift (twinVolt a b)).Proper σ)
    (hD : Depth σ D) : 2 * w ≤ D := by
  have h := checkDeg_le_depth ((twin w).lift (twinVolt a b)) hp hD true (0, one)
  rwa [Tanner.checkDeg_lift, twin_checkDeg] at h

/-- **Theorem D, pulled-back schedules.**  Let `w ≥ 1` and let `a, b` be separated voltages in a finite
group.  Every check and data qubit of the lift has degree `2w`.  The base has a commuting schedule of
depth `2w` if and only if `w` is even.  The lift is a CSS code, and it has a commuting schedule of depth
`D` pulled back from the base if and only if `2w + 1 ≤ D`. -/
theorem pullback_gap {w : Nat} (hw : 0 < w) {G : Type} [FinGrp G] [DecidableEq G] {a b : Fin w → G}
    (hs : Separated a b) :
    ((twin w).Schedulable (2 * w) ↔ w % 2 = 0) ∧ ((twin w).lift (twinVolt a b)).Orth ∧
      (∀ k c, ((twin w).lift (twinVolt a b)).checkDeg k c = 2 * w) ∧
      (∀ q, ((twin w).lift (twinVolt a b)).qubitDeg q = 2 * w) ∧
      ∀ D, LiftSchedulable (twin w) (twinVolt a b) D ↔ 2 * w + 1 ≤ D := by
  refine ⟨⟨fun ⟨τ, h1, h2, h3⟩ => ?_, fun h => ⟨_, blockSched_ok w h⟩⟩, twin_orth a b,
    fun k c => (Tanner.checkDeg_lift _ _ k c.1 c.2).trans (twin_checkDeg k c.1),
    fun q => (Tanner.qubitDeg_lift _ _ q.1 q.2).trans (twin_qubitDeg q.1), fun D => ⟨?_, fun h => ?_⟩⟩
  · rcases mod_two_cases w with h | h
    · exact h
    · exact absurd h3 (twin_base_odd h h1 h2)
  · rintro ⟨τ, h1, h2, h3⟩
    have h4 := twin_two_mul_le ((proper_lift_iff _ (twinVolt a b) τ).mpr h1) (fun p => h2 p.1)
    refine Nat.lt_of_le_of_ne h4 fun e => ?_
    subst e
    exact twin_no_pullback hw hs h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := zipSched_ok w
    exact ⟨_, h1, h2.mono h, h3 G a b⟩

/-- **Theorem D, all schedules.**  If in addition the group has odd order, the lift has a commuting
schedule of depth `D` of any kind if and only if `2w + 1 ≤ D`. -/
theorem odd_order_gap {w : Nat} (hw : 0 < w) {G : Type} [FinGrp G] [DecidableEq G] {a b : Fin w → G}
    (hs : Separated a b) (hG : (FinGrp.elems (G := G)).length % 2 = 1) (D : Nat) :
    ((twin w).lift (twinVolt a b)).Schedulable D ↔ 2 * w + 1 ≤ D := by
  constructor
  · rintro ⟨σ, h1, h2, h3⟩
    refine Nat.lt_of_le_of_ne (twin_two_mul_le h1 h2) fun e => ?_
    subst e
    exact twin_no_schedule_odd hw hs hG h1 h2 h3
  · exact fun h => (((pullback_gap hw hs).2.2.2.2 D).mpr h).schedulable

/-- **An infinite family.**  For every even `w ≥ 2` the base has a commuting schedule of depth `2w`, and
its lift over the cyclic group of order `w² + 1` is a CSS code with the same degrees whose least depth,
over all schedules, is `2w + 1`. -/
theorem gap_family {w : Nat} (hw : 0 < w) (he : w % 2 = 0) :
    (twin w).Schedulable (2 * w) ∧
      ((twin w).lift (twinVolt (cycA (w * w) w) (cycB (w * w) w))).Orth ∧
      ∀ D, ((twin w).lift (twinVolt (cycA (w * w) w) (cycB (w * w) w))).Schedulable D ↔ 2 * w + 1 ≤ D := by
  refine ⟨⟨_, blockSched_ok w he⟩, twin_orth _ _,
    odd_order_gap hw (cyc_separated (Nat.le_succ _)) ?_⟩
  rw [Cyc.order, Nat.add_mod, Nat.mul_mod, he]

/-! ### Two terms: ℤ₄ against ℤ₂ × ℤ₂ -/

/-- The product of two finite groups. -/
instance prodGrp (G H : Type) [FinGrp G] [FinGrp H] : FinGrp (G × H) where
  mul p q := (p.1 * q.1, p.2 * q.2)
  one := (one, one)
  inv p := (p.1⁻¹ᵍ, p.2⁻¹ᵍ)
  mul_assoc _ _ _ := Prod.ext (assoc _ _ _) (assoc _ _ _)
  one_mul _ := Prod.ext (one_mul' _) (one_mul' _)
  inv_mul _ := Prod.ext (inv_mul' _) (inv_mul' _)
  elems := pairs elems elems
  nodup := nodup_pairs FinGrp.nodup FinGrp.nodup
  complete _ := mem_pairs.mpr ⟨FinGrp.complete _, FinGrp.complete _⟩

theorem z4_no_colouring (c : Cyc 3 → Bool) : ¬ TwoColouring (cycA 3 2) (cycB 3 2) c := by
  intro h
  have h1 : c (.of 3 0) ≠ c (.of 3 1) := (h (.of 3 0)).1
  have h2 : c (.of 3 1) ≠ c (.of 3 2) := (h (.of 3 1)).1
  have h3 : c (.of 3 0) ≠ c (.of 3 2) := (h (.of 3 0)).2
  revert h1 h2 h3
  cases c (.of 3 0) <;> cases c (.of 3 1) <;> cases c (.of 3 2) <;> decide

/-- **The smallest separated case.**  Over ℤ₄, with `H_X = [1+x | 1+x]` and `H_Z = [1+x² | 1+x²]`, the base has a
commuting schedule of depth four and the lift has none, even if the schedule need not come from the
base.  Separated voltages with two terms each need a group of order at least four. -/
theorem z4_gap : (twin 2).Schedulable 4 ∧
    (∀ D, ((twin 2).lift (twinVolt (cycA 3 2) (cycB 3 2))).Schedulable D ↔ 5 ≤ D) ∧
    ∀ {G : Type} [FinGrp G] [DecidableEq G] {a b : Fin 2 → G}, Separated a b →
      4 ≤ (FinGrp.elems (G := G)).length := by
  have hs : Separated (cycA 3 2) (cycB 3 2) := cyc_separated (Nat.le_refl 4)
  refine ⟨⟨_, blockSched_ok 2 rfl⟩, fun D => ⟨?_, fun h =>
    (((pullback_gap (by decide) hs).2.2.2.2 D).mpr h).schedulable⟩, ?_⟩
  · rintro ⟨σ, h1, h2, h3⟩
    refine Nat.lt_of_le_of_ne (twin_two_mul_le h1 h2) fun e => ?_
    subst e
    obtain ⟨c, hc⟩ := (twin_two_iff hs).mp ⟨σ, h1, h2, h3⟩
    exact z4_no_colouring c hc
  · intro G _ _ a b h
    have e : ∀ g : G, sum (fins 2) (fun s => sum (fins 2) fun t => ind (decide (a s * (b t)⁻¹ᵍ = g))) ≤ 1 := by
      intro g
      have hb := sum_ind_le_one (l := pairs (fins 2) (fins 2)) (nodup_pairs (nodup_fins 2) (nodup_fins 2))
        (fun p => decide (a p.1 * (b p.2)⁻¹ᵍ = g)) (fun p q _ _ h1 h2 => by
          have := h p.1 p.2 q.1 q.2 ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)
          exact Prod.ext this.1 this.2)
      rwa [sum_pairs] at hb
    have t := sum_le (l := FinGrp.elems (G := G)) fun g _ => e g
    rw [sum_const, Nat.mul_one, sum_comm] at t
    refine Nat.le_trans (Nat.le_of_eq ?_) t
    have inner : ∀ s : Fin 2, sum (FinGrp.elems (G := G)) (fun g =>
        sum (fins 2) fun t => ind (decide (a s * (b t)⁻¹ᵍ = g))) = 2 := by
      intro s
      rw [sum_comm, sum_ext (g := fun _ => 1) fun t => ?_]
      · rfl
      · rw [sum_single FinGrp.nodup (FinGrp.complete (a s * (b t)⁻¹ᵍ)), decide_eq_true rfl]
        · rfl
        · intro g _ hg
          rw [decide_eq_false fun h => hg h.symm]; rfl
    rw [sum_ext inner]; rfl

/-- `a = (0, x)` and `b = (0, y)` in ℤ₂ × ℤ₂. -/
def kleinA (s : Fin 2) : Cyc 1 × Cyc 1 := (.of 1 s.val, .of 1 0)
def kleinB (t : Fin 2) : Cyc 1 × Cyc 1 := (.of 1 0, .of 1 t.val)

theorem klein_separated : Separated kleinA kleinB := by unfold Separated; decide

/-- **Breaking the symmetry can help.**  Over ℤ₂ × ℤ₂, with `H_X = [1+x | 1+x]` and `H_Z = [1+y | 1+y]`,
the lift has a commuting schedule of depth four, but none that is pulled back from the base. -/
theorem klein_symmetry_breaking :
    ((twin 2).lift (twinVolt kleinA kleinB)).Schedulable 4 ∧
      ¬ LiftSchedulable (twin 2) (twinVolt kleinA kleinB) 4 := by
  refine ⟨(twin_two_iff klein_separated).mpr
    ⟨fun g => decide (g.1.val = g.2.val), ?_⟩, fun h => ?_⟩
  · exact show ∀ g : Fin 2 × Fin 2, _ from fun ⟨x, y⟩ => by
      rcases fin2 x with rfl | rfl <;> rcases fin2 y with rfl | rfl <;> decide
  · exact absurd (((pullback_gap (by decide) klein_separated).2.2.2.2 4).mp h) (by decide)

/-- **Theorem E, the contrast.**  Collision-freedom and, without parallel edges, crosstalk-freedom pass
to every lift of every base.  Commutation does not, even when the base has no parallel edges and the
lift is a CSS code. -/
theorem local_global_dichotomy :
    (∀ {E C Q G : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] [FinGrp G] [DecidableEq G]
      (T : Tanner E C Q) (v : E → G) (τ : E → Nat),
      ((T.lift v).Proper (pull G τ) ↔ T.Proper τ) ∧
      (T.Simple → T.Strong τ → (T.lift v).Strong (pull G τ))) ∧
    (fourQubit.Simple ∧ Obstructed fourQubit fourVolt fourBad 4) :=
  ⟨fun T v τ => ⟨proper_lift_iff T v τ, fun hs h => strong_lift T hs v τ h⟩,
    fourQubit_simple, fourQubit_obstructed⟩

end QldpcHolonomy
