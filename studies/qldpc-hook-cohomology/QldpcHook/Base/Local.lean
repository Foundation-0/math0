import QldpcHook.Base.Tanner

/-!
# Theorem E: the local constraints

The collision-free condition always lifts.  The crosstalk-free condition lifts when the base has no
parallel edges.  If the base has parallel edges that the lift separates, it never lifts.
-/

namespace QldpcHolonomy

open FinGrp

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]
variable {G : Type} [FinGrp G] [DecidableEq G]

theorem touch_lift {T : Tanner E C Q} {v : E → G} {p q : E × G} (h : (T.lift v).Touch p q) :
    T.Touch p.1 q.1 := by
  rcases h with ⟨hk, hc⟩ | hq
  · exact Or.inl ⟨hk, (Prod.mk.inj hc).1⟩
  · exact Or.inr (Prod.mk.inj hq).1

/-- Two different lifts of one edge never meet. -/
theorem not_touch_same {T : Tanner E C Q} {v : E → G} {e : E} {g h : G}
    (ht : (T.lift v).Touch (e, g) (e, h)) : g = h := by
  rcases ht with ⟨_, hc⟩ | hq
  · exact (Prod.mk.inj hc).2
  · exact mul_right_cancel (Prod.mk.inj hq).2

/-- **Theorem E, collisions.**  A schedule is collision-free on a lift if and only if it is
collision-free on the base.  There is no condition on the group or the voltages. -/
theorem proper_lift_iff (T : Tanner E C Q) (v : E → G) (τ : E → Nat) :
    (T.lift v).Proper (pull G τ) ↔ T.Proper τ := by
  constructor
  · intro h e f hne ht
    rcases ht with ⟨hk, hc⟩ | hq
    · exact h (e, one) (f, one) (fun he => hne (Prod.mk.inj he).1) (Or.inl ⟨hk, Prod.ext hc rfl⟩)
    · refine h (e, (v e)⁻¹ᵍ) (f, (v f)⁻¹ᵍ) (fun he => hne (Prod.mk.inj he).1) (Or.inr (Prod.ext hq ?_))
      exact (inv_mul' _).trans (inv_mul' _).symm
  · intro h p q hne ht
    refine h p.1 q.1 (fun he => hne ?_) (touch_lift ht)
    obtain ⟨e, g⟩ := p
    obtain ⟨f, h⟩ := q
    have he : e = f := he
    subst he
    rw [not_touch_same ht]

/-- **Theorem E, crosstalk.**  Over a base without parallel edges, a crosstalk-free schedule pulls
back to a crosstalk-free schedule on every lift. -/
theorem strong_lift (T : Tanner E C Q) (hs : T.Simple) (v : E → G) (τ : E → Nat) (h : T.Strong τ) :
    (T.lift v).Strong (pull G τ) := by
  rintro ⟨e, g⟩ ⟨f, k⟩ hne ⟨⟨d, l⟩, h1, h2⟩
  refine h e f (fun he => hne ?_) ⟨d, touch_lift h1, touch_lift h2⟩
  subst he
  by_cases hd : d = e
  · subst hd
    rw [not_touch_same h1, not_touch_same h2]
  · rcases h1 with ⟨a1, a2⟩ | a <;> rcases h2 with ⟨b1, b2⟩ | b
    · exact Prod.ext rfl ((Prod.mk.inj a2).2.trans (Prod.mk.inj b2).2)
    · exact absurd (hs e d ⟨a1, (Prod.mk.inj a2).1⟩ (Prod.mk.inj b).1.symm).symm hd
    · exact absurd (hs e d ⟨b1.symm, (Prod.mk.inj b2).1.symm⟩ (Prod.mk.inj a).1).symm hd
    · exact Prod.ext rfl (mul_right_cancel ((Prod.mk.inj a).2.trans (Prod.mk.inj b).2))

/-- Two parallel edges with different voltages destroy crosstalk-freedom, for every schedule: the two
lifts of one edge are joined by a lift of its parallel partner and share a round. -/
theorem not_strong_of_parallel (T : Tanner E C Q) (v : E → G) (τ : E → Nat) {e d : E}
    (hc : T.SameCheck e d) (hq : T.qub e = T.qub d) (hv : v e ≠ v d) :
    ¬ (T.lift v).Strong (pull G τ) := by
  intro h
  refine h (e, one) (e, one * v d * (v e)⁻¹ᵍ) (fun he => hv ?_) ⟨(d, one), ?_, ?_⟩ rfl
  · have he := (Prod.mk.inj he).2
    rw [eq_mul_inv_iff, one_mul', one_mul'] at he
    exact he
  · exact Or.inl ⟨hc.1, Prod.ext hc.2 rfl⟩
  · exact Or.inr (Prod.ext hq.symm (inv_mul_cancel_right _ _).symm)

/-- **Exact form.**  Let `τ` be crosstalk-free on the base, and let the lift separate parallel edges.
Then the pulled-back schedule is crosstalk-free if and only if the base has no parallel edges. -/
theorem strong_lift_iff (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (h : T.Strong τ)
    (hv : ∀ e d, T.SameCheck e d → T.qub e = T.qub d → v e = v d → e = d) :
    (T.lift v).Strong (pull G τ) ↔ T.Simple := by
  refine ⟨fun hl e d hc hq => ?_, fun hs => strong_lift T hs v τ h⟩
  by_cases hvd : v e = v d
  · exact hv e d hc hq hvd
  · exact absurd hl (not_strong_of_parallel T v τ hc hq hvd)

end

end QldpcHolonomy
