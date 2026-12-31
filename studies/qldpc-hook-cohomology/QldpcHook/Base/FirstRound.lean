import QldpcHook.Base.Holonomy

/-!
# The first-round obstruction

Suppose an X-check `x` uses the edge `e` in the first round and a Z-check `z` uses the edge `f` in the
first round.  Every path through `e` is X-first and every path through `f` is Z-first.  So a holonomy
fibre made of one path through `e` and one path through `f` is odd, and the lift cannot commute.
-/

namespace QldpcHolonomy

open FinGrp

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]
variable {G : Type} [FinGrp G] [DecidableEq G]

/-- The fibre of holonomy `k` consists of the two paths `(e, f')` and `(e', f)`. -/
def CrossPair (T : Tanner E C Q) (v : E → G) (x z : C) (k : G) (e f' e' f : E) : Prop :=
  ∀ p q, (T.path x z p q = true ∧ hol v p q = k) ↔ (p = e ∧ q = f') ∨ (p = e' ∧ q = f)

theorem first_round_odd (T : Tanner E C Q) (v : E → G) (τ : E → Nat) {x z : C} {k : G} {e f' e' f : E}
    (hf : CrossPair T v x z k e f' e' f) (he : τ e = 0) (h0 : τ f = 0) (h1 : τ f' ≠ 0) :
    T.fibreX v τ x z k = 1 := by
  have key : ∀ p q, ((T.path x z p q && decide (hol v p q = k)) && decide (τ p < τ q)) = true ↔
      p = e ∧ q = f' := by
    intro p q
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, hf p q]
    constructor
    · rintro ⟨h | ⟨_, rfl⟩, hlt⟩
      · exact h
      · rw [h0] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inl ⟨rfl, rfl⟩, by rw [he]; exact Nat.pos_of_ne_zero h1⟩
  refine (sum_single T.nodup (T.complete e) fun p _ hp => ?_).trans
    ((sum_single T.nodup (T.complete f') fun q _ hq => ?_).trans ?_)
  · exact sum_eq_zero fun q _ => ind_false fun h => hp ((key p q).mp h).1
  · exact ind_false fun h => hq ((key e q).mp h).2
  · exact ind_true ((key e f').mpr ⟨rfl, rfl⟩)

/-- `x` and `z` are cross-linked by the voltages if, for every X edge `e` at `x` and Z edge `f` at `z`
that end at different data qubits, some holonomy fibre is one path through `e` and one through `f`. -/
def CrossLinked (T : Tanner E C Q) (v : E → G) (x z : C) : Prop :=
  ∀ e f, T.kind e = true → T.chk e = x → T.kind f = false → T.chk f = z → T.qub e ≠ T.qub f →
    ∃ k f' e', CrossPair T v x z k e f' e' f

/-- **General obstruction lemma.**  Let `x` and `z` both have `D ≥ 1` gates and be cross-linked.  Then
no collision-free base schedule of depth `D` pulls back to a commuting schedule of the lift. -/
theorem cross_linked_obstruction (T : Tanner E C Q) (v : E → G) {x z : C} {D : Nat} (hD0 : 0 < D)
    (hx : T.checkDeg true x = D) (hz : T.checkDeg false z = D) (hl : CrossLinked T v x z)
    {τ : E → Nat} (hp : T.Proper τ) (hD : Depth τ D) : ¬ (T.lift v).Commutes (pull G τ) := by
  intro hc
  have first : ∀ k c, T.checkDeg k c = D → ∃ e, T.kind e = k ∧ T.chk e = c ∧ τ e = 0 := by
    intro k c hdeg
    obtain ⟨e, _, h1, h2⟩ := exists_round T.nodup
      (fun e => decide (T.kind e = k) && decide (T.chk e = c)) τ D (fun e _ _ => hD e) (fun e f _ _ h1 h2 ht => by
        rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at h1 h2
        exact Decidable.byContradiction fun hne =>
          hp e f hne (Or.inl ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩) ht) hdeg hD0
    rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at h1
    exact ⟨e, h1.1, h1.2, h2⟩
  obtain ⟨e, he, hex, he0⟩ := first true x hx
  obtain ⟨f, hf, hfz, hf0⟩ := first false z hz
  have hq : T.qub e ≠ T.qub f := fun hq =>
    hp e f (fun h => by rw [h, hf] at he; exact absurd he (by decide)) (Or.inr hq) (he0.trans hf0.symm)
  obtain ⟨k, f', e', hcp⟩ := hl e f he hex hf hfz hq
  have hpath := T.path_iff.mp ((hcp e f').mpr (Or.inl ⟨rfl, rfl⟩)).1
  have hf' : τ f' ≠ 0 := by
    intro h0
    refine hp f' f (fun h => hq ?_) (Or.inl ⟨hpath.2.1.trans hf.symm, hpath.2.2.2.1.trans hfz.symm⟩)
      (h0.trans hf0.symm)
    rw [hpath.2.2.2.2, h]
  have h1 := first_round_odd T v τ hcp he0 hf0 hf'
  have h2 := (lift_commutes_iff T v τ).mp hc x z k
  rw [h1] at h2
  exact absurd h2 (by decide)

end

end QldpcHolonomy
